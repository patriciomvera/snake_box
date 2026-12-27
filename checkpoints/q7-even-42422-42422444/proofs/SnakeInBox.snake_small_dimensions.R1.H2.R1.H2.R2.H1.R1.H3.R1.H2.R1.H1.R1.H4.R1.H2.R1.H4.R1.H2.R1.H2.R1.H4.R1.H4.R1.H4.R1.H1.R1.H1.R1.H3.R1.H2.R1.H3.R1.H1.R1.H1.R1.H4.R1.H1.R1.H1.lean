import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342681) (lf 138002266783818) (lf 57349)) (node (lf 10773132750418740527108) (lf 900818891721736244) (lf 999910174930747466) (lf 10773132750418740527108)) (node (lf 1441187619047604256) (lf 7379562419573154644020) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407143526567) (lf 1008916274808094792) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 13490135177) (lf 10201415691) (lf 882806691161735176) (lf 13490135177)) (node (lf 1417261) (lf 1026937273474383956) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 837769593363054646) (lf 7047028805) (lf 7047028805)) (node (lf 1859795) (lf 1144030862041235540) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 963870384875814966) (lf 7453178241490100633620) (lf 12013723795)) (node (lf 3691421747) (lf 102261695397916) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 864793390150582330) (lf 5704818709) (lf 5704818709)) (node (lf 17249067257) (lf 134702523547656) (lf 17249067257) (lf 17249067257))) (node (node (lf 85231410240267290920763402) (lf 1117009264881107028) (lf 909811792090808346) (lf 85231410240267290920763402)) (node (lf 136901614280857) (lf 864785691555921964) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701903) (lf 1035933474257207360) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 1130534358689366042) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597573) (lf 3391845) (lf 138002265882694) (lf 1597573)) (node (lf 125905692565637) (lf 1008906382290452534) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602264933595545760) (lf 9150485879449511854132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449960523) (lf 1117009263874179148) (lf 7449960523) (lf 7449960523))) (node (node (lf 11543904397) (lf 125351036682251) (lf 1071931485487693832) (lf 11543904397)) (node (lf 846773498580123812) (lf 1026943870544150624) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119860593516738) (lf 8043681236124437119030) (lf 119860593516738) (lf 119860593516738)) (node (lf 7986798679) (lf 9371981935014948159574) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 1026922976333217803) (lf 1071957876316946452) (lf 117110136283283)) (node (lf 169328347856932) (lf 109958276907036) (lf 169328347856932) (lf 169328347856932)) (node (lf 135254830145746) (lf 1026922976333365306) (lf 135254830145746) (lf 135254830145746)) (node (lf 3318163) (lf 1130488178260787212) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 1144034160575987723) (lf 828755801064947750) (lf 1279039888305586188)) (node (lf 103916399583387) (lf 1026915279751970860) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699579599) (lf 9371909865326282195008) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 1130494776941264932) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 6493884492663606050824) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 105563317436480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 9371900851529957670964) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438291535) (lf 1117015860944044108) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433735) (lf 981879285827190828) (lf 5903633720499123699724) (lf 1433735)) (node (lf 11879702699) (lf 900814488306286620) (lf 11879702699) (lf 11879702699)) (node (lf 1695947) (lf 9371900852629469298742) (lf 1695947) (lf 1695947)) (node (lf 206716307161192) (lf 8486529217773582450784) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84023517546408279781031942) (lf 105560230330379) (lf 101165136658454) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 1008923970718318620) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449786155080) (lf 8265123232001670463546) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3162383) (lf 1103473178103300116) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884652048) (lf 136347495776267) (lf 7453340383171314171946) (lf 10625756950164884652048)) (node (lf 1564735) (lf 9150566939844758159404) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1144019866924957760) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 134701315047462) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3441023) (lf 693629114103578632) (lf 319495)) (node (lf 101166882259080) (lf 1035937875659374664) (lf 101166882259080) (lf 101166882259080)) (node (lf 8412670170696942895236) (lf 9150611980239078457396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974899) (lf 8265123246295321624660) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 1008905281637974068) (lf 765688907164893196) (lf 11879456905)) (node (lf 11879702701) (lf 100060658843676) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 9150611981338590085174) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 1144050653250650218) (lf 1810621) (lf 1810621))) (node (node (lf 88520954912905) (lf 123151745384459) (lf 7453223280784909303834) (lf 88520954912905)) (node (lf 9076653869361651826838) (lf 136347495776284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 1116994970223198266) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 134700241584150) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 126454038577180) (lf 122058139566174) (lf 6644097059)) (node (lf 106115691372719) (lf 8264961099116549947444) (lf 106115691372719) (lf 106115691372719)) (node (lf 125909316706469) (lf 9150539933640156676168) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 1130534359763107882) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3473755) (lf 138004682702958) (lf 548869)) (node (lf 15369281699) (lf 981883685014552628) (lf 15369281699) (lf 15369281699)) (node (lf 106115691389089) (lf 8265006135112823734324) (lf 106115691389089) (lf 106115691389089)) (node (lf 130857387704486) (lf 1026930673317609544) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 352267) (lf 94560953008139) (lf 1071957875511640072) (lf 352267)) (node (lf 24741897609229) (lf 1144030863786229844) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 864791189114060854) (lf 13490495625) (lf 13490495625)) (node (lf 2040053) (lf 981902373625217110) (lf 2040053) (lf 2040053))) (node (node (lf 7748434236364146507923) (lf 1035927978913873974) (lf 720657308937617428) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 105558217064476) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 7822320309438543102010) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105593) (lf 1103489669972656136) (lf 2105593) (lf 2105593))) (node (node (lf 12483518610) (lf 1026938371845161046) (lf 828759099197227040) (lf 12483518610)) (node (lf 16711622809) (lf 9150449846254446313516) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418639) (lf 7896161332227578953792) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309863) (lf 1130496975696117792) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3309929) (lf 16845176902) (lf 1335443)) (node (lf 56628540137507) (lf 1144014371111813174) (lf 56628540137507) (lf 56628540137507)) (node (lf 1597507) (lf 981883680853688372) (lf 1597507) (lf 1597507)) (node (lf 61030076801099) (lf 1035945568885194828) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647185) (lf 139646432673803) (lf 6051198665889813790732) (lf 647185)) (node (lf 846773498580074636) (lf 1144037460855996512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860593516738) (lf 954863182198439990) (lf 119860593516738) (lf 119860593516738)) (node (lf 16712130791) (lf 8412724223781565628506) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283269) (lf 1116994971229945914) (lf 999880487445512212) (lf 117110136283269)) (node (lf 99517816152213) (lf 117653516156956) (lf 99517816152213) (lf 99517816152213)) (node (lf 135254830145686) (lf 7896161328929044070458) (lf 135254830145686) (lf 135254830145686)) (node (lf 3383707) (lf 1130493675819008012) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1117015861950873696) (lf 855785095410728998) (lf 6375612447)) (node (lf 9224227824150620029098) (lf 1144008871808434220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144037465621446862) (lf 9371927879724791709760) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3506485) (lf 1130507971080994852) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 5903624711100845686792) (lf 10000343173)) (node (lf 12416589991) (lf 1008911879848591424) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 963869283418030132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114718439) (lf 1117018059967332428) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 1035922481355735084) (lf 828747003226963980) (lf 1187857)) (node (lf 11745452199) (lf 864790088797028380) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 9371909859828724056118) (lf 16040714443) (lf 16040714443)) (node (lf 140754200461496) (lf 9371981940512506298464) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 118209782145171) (lf 109960223096904) (lf 855766399552307222) (lf 118209782145171)) (node (lf 101717107957911) (lf 1008926169741606940) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 9150566947541339553850) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 134700107087892) (lf 3293455) (lf 3293455))) (node (node (lf 123705863905425) (lf 94568200896540) (lf 882802288686039088) (lf 123705863905425)) (node (lf 69823350956091) (lf 9371954890327439704108) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1008916274136842312) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 1130525563401519142) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 10201653276) (lf 7231844327605877866504) (lf 1368199)) (node (lf 58827831894059) (lf 116558433779788) (lf 58827831894059) (lf 58827831894059)) (node (lf 98530627489893313900199942) (lf 1116991671688314932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023669) (lf 9371927890719907987540) (lf 2023669) (lf 2023669))) (node (node (lf 1450129) (lf 98965107064884) (lf 101164465848332) (lf 1450129)) (node (lf 12953460911) (lf 1026920777309929500) (lf 12953460911) (lf 12953460911)) (node (lf 6107586627) (lf 9371981917422762115126) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640414) (lf 1103464381204840456) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6789122479188201341064) (lf 126450682920971) (lf 6494019610548032061466) (lf 6789122479188201341064)) (node (lf 101717107974297) (lf 8043591158634331406380) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029609626) (lf 7822320312737077985344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375389) (lf 1130493676758532122) (lf 3375389) (lf 3375389))) (node (node (lf 15235063971) (lf 810742501127651372) (lf 909831583300108350) (lf 15235063971)) (node (lf 140200551866551) (lf 9371765743541136310324) (lf 140200551866551) (lf 140200551866551)) (node (lf 134155788124324) (lf 8412679177889687191624) (lf 134155788124324) (lf 134155788124324)) (node (lf 3293511) (lf 1130511270421233712) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 1130514569895690302) (lf 548875)) (node (lf 12148121765) (lf 98966247915572) (lf 12148121765) (lf 12148121765)) (node (lf 106115557171377) (lf 900818886621462580) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 1144024264971468872) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 100059182235659) (lf 882780298453483528) (lf 42334217805837)) (node (lf 3288702989) (lf 1035945572240769110) (lf 3288702989) (lf 3288702989)) (node (lf 58829174317131) (lf 8265006136212335362102) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023543) (lf 1008923971389489238) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 864793387331960843) (lf 8781397857995132813332) (lf 29139004465157)) (node (lf 12550856883) (lf 1026926274868150300) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653250196) (lf 8412616119798322495546) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105537) (lf 1103503963624030216) (lf 2105537) (lf 2105537))) (node (node (lf 119859250946194) (lf 1144031962157006934) (lf 855771897110446112) (lf 119859250946194)) (node (lf 32439015923739) (lf 8265042159511796252716) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195727) (lf 8486457142587358347328) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 1103489671583268896) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3457387) (lf 138002266128458) (lf 1089541)) (node (lf 10847144912192639614982) (lf 954865385785163834) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6644392003) (lf 1116991671688069172) (lf 6644392003) (lf 6644392003)) (node (lf 876621) (lf 1008926169741606988) (lf 876621) (lf 876621))) (node (node (lf 385031) (lf 837764092583575559) (lf 828743704692031500) (lf 385031)) (node (lf 4228259887) (lf 126454038610022) (lf 4228259887) (lf 4228259887)) (node (lf 5167947789) (lf 1116992771199696950) (lf 5167947789) (lf 5167947789)) (node (lf 17114783959) (lf 1026940568922259546) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230218758660702340) (lf 105562176585792) (lf 693636810684973078) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 139646433067036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885333) (lf 8486457139288823463994) (lf 8120885333) (lf 8120885333)) (node (lf 3260681) (lf 1130507969470382092) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 125351439925259) (lf 999900283486847014) (lf 4228112407)) (node (lf 9224227823600260169882) (lf 8043744281021662281772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556818464) (lf 9371954901322555981888) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424567) (lf 1130534359360454692) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 666607518621007880) (lf 11074117765)) (node (lf 11879620745) (lf 1116998270905679936) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182403) (lf 981883681927544884) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718383) (lf 136347495776332) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731785) (lf 819754091852234763) (lf 828750301761896460) (lf 2214731785)) (node (lf 16040452263) (lf 981883680853491740) (lf 16040452263) (lf 16040452263)) (node (lf 1843407) (lf 981884781439172662) (lf 1843407) (lf 1843407)) (node (lf 2105595) (lf 1035953265735155812) (lf 2105595) (lf 2105595))) (node (node (lf 963870386017198214) (lf 1026930675263766600) (lf 82470351978518) (lf 963870386017198214)) (node (lf 105015642841239) (lf 1117012562409111580) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275482) (lf 1008908578226700346) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 1130488178931875862) (lf 3227925) (lf 3227925))) (node (node (lf 123156108083344) (lf 105563317338140) (lf 909831590682116158) (lf 123156108083344)) (node (lf 69823216705591) (lf 1116987273641803820) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 1117002666804346952) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 1130500274902138922) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 100065759780918) (lf 747672309632122888) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 125354526933068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821735768159698950) (lf 7379535399074901999670) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 9150593983432754987092) (lf 2007219) (lf 2007219))) (node (node (lf 5570207763) (lf 1144013269854748683) (lf 909804097522712588) (lf 5570207763)) (node (lf 106114751766673) (lf 864793387331960860) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 7379562422871689527354) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388959) (lf 1130491476527284232) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 828750302635278472) (lf 139647037456460) (lf 855785094605422618) (lf 828750302635278472)) (node (lf 136902151184567) (lf 8043600165833586163756) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 8412616123096857378880) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 138001058578458) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 954857689203769388) (lf 999906875724578884) (lf 12013887651)) (node (lf 1144019871287689398) (lf 7822257255745224917044) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 61029942616135) (lf 9371909869724328706120) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 1130525564072607792) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 1130534361105285182) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 864791194214334518) (lf 15369412773) (lf 15369412773)) (node (lf 141300197695665) (lf 8265042163909842763828) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621353597059760200) (lf 1008922871206674508) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95117487743109) (lf 117656804573212) (lf 74773770584072) (lf 95117487743109)) (node (lf 95119232770189) (lf 1008926173499752538) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979607107) (lf 9150449851752004452406) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147447) (lf 1026938369899003990) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 954865381221548043) (lf 855785094202769428) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 954873077803057180) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 954865381221695546) (lf 5839052823) (lf 5839052823)) (node (lf 3227907) (lf 1130534357481406472) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1035947770123173978) (lf 87967910117408) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 954857684640301100) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862863) (lf 8043744292016778559552) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 1130525562998865952) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 138004682096744) (lf 4630585349)) (node (lf 12282355879) (lf 102264782798906) (lf 12282355879) (lf 12282355879)) (node (lf 14161633475) (lf 8265096207105371308084) (lf 14161633475) (lf 14161633475)) (node (lf 630829) (lf 1144034160575987788) (lf 630829) (lf 630829))) (node (node (lf 81605370723245044590002182) (lf 94567060308012) (lf 7453151215494289850380) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 139648178307178) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 8265096208204882935862) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 9371981937213971415130) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256632915856606773254) (lf 963875882433953856) (lf 8191102048734865047574) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 1035944469373550620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510256201) (lf 8043744288718243676218) (lf 6510256201) (lf 6510256201)) (node (lf 3195149) (lf 1130525561656688652) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732817) (lf 126450951569419) (lf 91266445000742) (lf 35736342732817)) (node (lf 12953559221) (lf 9150548925446248644652) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490593) (lf 9371972915721065496640) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391803) (lf 134702523793446) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 675614717875765256) (lf 13221798021)) (node (lf 101166882275492) (lf 963880281621315656) (lf 101166882275492) (lf 101166882275492)) (node (lf 125908377182341) (lf 8486511179185817124916) (lf 125908377182341) (lf 125908377182341)) (node (lf 1958065) (lf 8412679184486756958292) (lf 1958065) (lf 1958065))) (node (node (lf 10805715085) (lf 900818890580885556) (lf 8191075021639542636556) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 1116991671687872540) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843345) (lf 8486511180285328752694) (lf 1843345) (lf 1843345)) (node (lf 2105565) (lf 1144039658134257764) (lf 2105565) (lf 2105565))) (node (node (lf 101715094462613) (lf 1144024265575612488) (lf 828750302701420570) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 1117015860944044060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 9371972912422530613306) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 134700241305622) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 117657945423900) (lf 122058139484230) (lf 1335331)) (node (lf 96114251522628260181950494) (lf 7379517383576880857140) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7047258149) (lf 8265096218100487585864) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 1130514568553513002) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187370117) (lf 117657945825366) (lf 765686710423339016) (lf 110511187370117)) (node (lf 95669055742114) (lf 139648178307148) (lf 95669055742114) (lf 95669055742114)) (node (lf 40136939708425) (lf 8043618185729653817398) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 9150611997831264501844) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 864791188308672523) (lf 828747003763834900) (lf 10403094675)) (node (lf 1581233) (lf 963872580610506780) (lf 1581233) (lf 1581233)) (node (lf 14698569923) (lf 8043645209526441345082) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099734106334) (lf 1130494775062216712) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 50029859676187) (lf 1008922871206674443) (lf 101165405372442) (lf 50029859676187)) (node (lf 12953526453) (lf 837764093791649836) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 954868679756578880) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 1130514567479771162) (lf 3277089) (lf 3277089))) (node (node (lf 55528894275619) (lf 1116987275789402156) (lf 111057654333510) (lf 55528894275619)) (node (lf 1581121) (lf 8486340042399976734772) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 9150566955237920948296) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 134702926594110) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 138003608961118) (lf 90117)) (node (lf 10773348923200854310916) (lf 98966247669812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926222913568) (lf 864790089602433076) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 9150593976835685220424) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7379382255801213173892) (lf 136349643497592) (lf 101164197134344) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 1035944472729141332) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899512329) (lf 9150422830154240180278) (lf 4899512329) (lf 4899512329)) (node (lf 1859763) (lf 9372062998708729348180) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 6125039689778361270292) (lf 14161207443)) (node (lf 3959857203) (lf 1116994970222805020) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 9150449853951027707962) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105599) (lf 138001058430984) (lf 2105599) (lf 2105599))) (node (node (lf 85232590831888008332066826) (lf 1144030862041055243) (lf 828752502127362080) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 7822284272944942678060) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451415) (lf 105560230428736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 1103472079396962336) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204359) (lf 3457383) (lf 134705073340486) (lf 1204359)) (node (lf 125906229436549) (lf 1026920780799967286) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595480224) (lf 9371846808334429126708) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449960491) (lf 1144030862041055308) (lf 7449960491) (lf 7449960491))) (node (node (lf 139275) (lf 126452897726492) (lf 5534689831825006821388) (lf 139275)) (node (lf 792728653582860428) (lf 1035951069798908000) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13826089154) (lf 8265042165009354391606) (lf 13826089154) (lf 13826089154)) (node (lf 7986798647) (lf 1117010363385987158) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516071190661) (lf 102261695397895) (lf 855765297758978068) (lf 99516071190661)) (node (lf 169328347856916) (lf 1117002666804314140) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060220809366) (lf 102261695545402) (lf 122060220809366) (lf 122060220809366)) (node (lf 3449251) (lf 1103469879031496716) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 1026943869403299936) (lf 7453250308979743342630) (lf 2214846491)) (node (lf 105015911276715) (lf 1035922479140929580) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708973774) (lf 8265123235300205346880) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375413) (lf 1130496975964553252) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 630578719320277000) (lf 4630683653)) (node (lf 11879637157) (lf 954868684320047168) (lf 11879637157) (lf 11879637157)) (node (lf 55530505183301) (lf 8043744285419708792884) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438291503) (lf 1144037459110920268) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695879) (lf 1008900883591462956) (lf 6493929530858903093260) (lf 1695879)) (node (lf 11879702695) (lf 981879282806915100) (lf 11879702695) (lf 11879702695)) (node (lf 1827023) (lf 8043744286519220420662) (lf 1827023) (lf 1827023)) (node (lf 140754200477940) (lf 1026943867457142880) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 100615582834835) (lf 1116998269764829248) (lf 999900282413105174) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 1026938369496236060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054145634376) (lf 8412697184591615311930) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3211535) (lf 1103478675661520916) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 139647037456490) (lf 93465468256298) (lf 87046201075363972919820304)) (node (lf 35738356244535) (lf 9371927868729675431980) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 9372062987713613070400) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 137999849930790) (lf 3162431) (lf 3162431)))) (node (node (node (lf 581639) (lf 3473791) (lf 693629116385280008) (lf 581639)) (node (lf 1400875) (lf 109961364193352) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 9371972909123995729972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811059) (lf 8412697198885266473044) (lf 811059) (lf 811059))) (node (node (lf 1187977) (lf 1008905279020367883) (lf 7453250294686092181516) (lf 1187977)) (node (lf 11879702701) (lf 954863182198259740) (lf 11879702701) (lf 11879702701)) (node (lf 5704933443) (lf 9371972910223507357750) (lf 5704933443) (lf 5704933443)) (node (lf 1153058959936684220) (lf 1103458883646619656) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 101715631349909) (lf 125353386082380) (lf 6272640667264605274138) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 1144050653250650140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1144016568390074426) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 1130534358420930582) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 10201415708) (lf 130854232637544) (lf 11208532131)) (node (lf 140200686117047) (lf 8412535051706494795828) (lf 140200686117047) (lf 140200686117047)) (node (lf 134155788370116) (lf 9371900862525073948744) (lf 134155788370116) (lf 134155788370116)) (node (lf 3211591) (lf 138001058758704) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 1103489673596534846) (lf 155655)) (node (lf 99517413499043) (lf 1008905282778824756) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744825) (lf 864790091615698996) (lf 141300197744825) (lf 141300197744825)) (node (lf 135255434215590) (lf 9150611991234194735176) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 614411) (lf 98965106622492) (lf 7231979435594699227144) (lf 614411)) (node (lf 3020251173) (lf 981902376712224854) (lf 3020251173) (lf 3020251173)) (node (lf 13490487432) (lf 7822284278442500816950) (lf 13490487432) (lf 13490487432)) (node (lf 2007269) (lf 9371927891819419615318) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 100064618692662) (lf 828752501322055700) (lf 1220629)) (node (lf 12550840499) (lf 954868679756480540) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269653364884) (lf 7896107285733515526202) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018081) (lf 134699301781512) (lf 17249018081) (lf 17249018081))) (node (node (lf 14631002258) (lf 1035945571099918422) (lf 855785095008075808) (lf 14631002258)) (node (lf 9150449853405433594008) (lf 900814488574951468) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 105784551419033653416149022) (lf 8043735284817523802176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 1130500274231050272) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3342697) (lf 138004682096710) (lf 1597587)) (node (lf 56628540203047) (lf 864793393237590074) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 1008905279020564532) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 117654858416204) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253963) (lf 810742494416699403) (lf 6124985642184786214924) (lf 253963)) (node (lf 1433647) (lf 125354526982244) (lf 1433647) (lf 1433647)) (node (lf 5167996997) (lf 1008906378532192310) (lf 5167996997) (lf 5167996997)) (node (lf 16712130775) (lf 8486511200076538052698) (lf 16712130775) (lf 16712130775))) (node (node (lf 810731505810817156) (lf 1144016568994218042) (lf 81370840350740) (lf 810731505810817156)) (node (lf 103916265447573) (lf 125351037075484) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 8043735281518988918842) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 1130494775330652172) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1144037459715145824) (lf 882806693175001126) (lf 2080595991)) (node (lf 9224227824150620029082) (lf 7896161321232462676012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144036915530088654) (lf 8412724209487914467392) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3522869) (lf 137999715713060) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 828743704423596040) (lf 11074084997)) (node (lf 11879637129) (lf 1026926278358106176) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115941660810297348) (lf 9150548929844295155764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911055) (lf 1144039658134208588) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957193) (lf 1144008871808172039) (lf 7010456379322219577356) (lf 1140957193)) (node (lf 12819226795) (lf 900818886352863260) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 8265123229802647207990) (lf 16040845519) (lf 16040845519)) (node (lf 2089211) (lf 1117015860944126048) (lf 2089211) (lf 2089211))) (node (node (lf 819738705199775878) (lf 954873081225707592) (lf 882787995034877974) (lf 819738705199775878)) (node (lf 105015777091751) (lf 1026940568519524380) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 9371927876426256826426) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 134700107366420) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454617) (lf 98966247473180) (lf 999895880608301104) (lf 123708011454617)) (node (lf 69823350956087) (lf 1026915280154820652) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 1026930672914759752) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 134701315325990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 10200776715) (lf 720650711867850760) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 117657945423948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217785703672605851654) (lf 1144013269855191092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056437) (lf 8412724220483030745172) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 1116991671687872519) (lf 855760899712466956) (lf 1204243)) (node (lf 12953460909) (lf 100062672109596) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 1116992771199942710) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640382) (lf 1130485978969063432) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 720660063086346376) (lf 7114162187) (lf 828755800259641370) (lf 720660063086346376)) (node (lf 136901614297269) (lf 8412526040109193527340) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224362949183415074970) (lf 7896107289032050409536) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391773) (lf 1130494776270176282) (lf 3391773) (lf 3391773))) (node (node (lf 11476983971) (lf 837764098891923500) (lf 999903577189695550) (lf 11476983971)) (node (lf 140200551866543) (lf 7084387492795500675124) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 8486466154184659615816) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 134701986136112) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 1130525565012131902) (lf 286739)) (node (lf 11611185285) (lf 1116991673835913268) (lf 11611185285) (lf 11611185285)) (node (lf 106115557171361) (lf 7822320306140008218676) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498697) (lf 9372062992111659581512) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 80999653353768227677749252) (lf 102258473926667) (lf 8191237149027105013768) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 117657945587798) (lf 97318390292645) (lf 97318390292645)) (node (lf 50032947060803) (lf 8412580088802280210486) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523817079) (lf 9150593984532266614870) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190509573) (lf 900822189115768890) (lf 828755799856988180) (lf 46731190509573)) (node (lf 12282388643) (lf 105560230330396) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 900822187169611834) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 1130525561388253192) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 1144031961552699403) (lf 882793492593016864) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 8412616112101741101100) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202833862875) (lf 954868681233039424) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 1130511269347491872) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3506539) (lf 1130534361910591562) (lf 872488965)) (node (lf 10847144912193109417990) (lf 963872585039921210) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624713411) (lf 1144013269854945332) (lf 13624713411) (lf 13624713411)) (node (lf 876589) (lf 1026940568519524428) (lf 876589) (lf 876589))) (node (node (lf 385055) (lf 837764092583575563) (lf 7010429357724455305228) (lf 385055)) (node (lf 7449485359) (lf 1117019161626607718) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 1144014369366573110) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 9150612001129799385178) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087049461892) (lf 105558217064459) (lf 720658408449245206) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 963886874261880860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272585) (lf 954865382698156090) (lf 6510272585) (lf 6510272585)) (node (lf 3293449) (lf 134699570216972) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1117018060974129252) (lf 101166210678822) (lf 6375596055)) (node (lf 12953559227) (lf 8412679162496524402732) (lf 12953559227) (lf 12953559227)) (node (lf 15101321437) (lf 8486529200181396406336) (lf 15101321437) (lf 15101321437)) (node (lf 3473719) (lf 1130496976098770982) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 828744803935240200) (lf 13221601413)) (node (lf 12416491657) (lf 1144019868669952064) (lf 12416491657) (lf 12416491657)) (node (lf 125908377215173) (lf 9150566944242804670516) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773452495) (lf 139646433312844) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473609) (lf 837768490630152203) (lf 7010483400919983849484) (lf 3288473609)) (node (lf 16040583343) (lf 1008905279020367900) (lf 16040583343) (lf 16040583343)) (node (lf 1843401) (lf 9150566945342316298294) (lf 1843401) (lf 1843401)) (node (lf 2056413) (lf 9150621013826612281444) (lf 2056413) (lf 2056413))) (node (node (lf 963870385950048390) (lf 1035937874518523976) (lf 909809595080851478) (lf 963870385950048390)) (node (lf 105015642742935) (lf 1144034160575987740) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 9150593969139103825978) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 1130491477466808342) (lf 3162391) (lf 3162391))) (node (node (lf 123158188531864) (lf 109961363914780) (lf 104465953521726) (lf 123158188531864)) (node (lf 96111964126363120197550110) (lf 1144008871808679980) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 1144024264971223112) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 138001058709546) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188989884648439812) (lf 105563317919808) (lf 7453232278088559411208) (lf 1188989884648439812)) (node (lf 102816082665643) (lf 126454038577228) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 837769591349788726) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 9371954912317672259668) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 837769590141796359) (lf 675621312663830548) (lf 1812127763)) (node (lf 12953460909) (lf 900822184887795740) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 864793388137316410) (lf 14698602707) (lf 14698602707)) (node (lf 140204310388927) (lf 1103472077786349576) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 828750302635262088) (lf 963886877550231636) (lf 101165405093914) (lf 828750302635262088)) (node (lf 12416639129) (lf 8412535047308448284716) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 900825485704495168) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 1130507970409906202) (lf 3178785) (lf 3178785))) (node (node (lf 15235113123) (lf 963864888458526764) (lf 107759119417412) (lf 15235113123)) (node (lf 1144019871287689390) (lf 7896044232040197341236) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61029942616103) (lf 8265123239698251857992) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 134701986414640) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 134703328313412) (lf 1106053)) (node (lf 15369281669) (lf 100065759297590) (lf 15369281669) (lf 15369281669)) (node (lf 141300197695649) (lf 8412616116499787612212) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621361843598311496) (lf 1026937269984591948) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 94567664820356) (lf 117653515763723) (lf 1071931485487415304) (lf 94567664820356)) (node (lf 103915460059277) (lf 1026940572009267290) (lf 103915460059277) (lf 103915460059277)) (node (lf 99739700883462732043010058) (lf 9371810780636921724982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 9150611998930776129622) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 963872583899070522) (lf 882806691967041556) (lf 10182981059645083369476)) (node (lf 6863008549520194945170) (lf 963880277192015900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641470487) (lf 963872580610654266) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 1103463281961631756) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 119853881704459) (lf 999887085186564128) (lf 1279039888305635348)) (node (lf 105016045559979) (lf 963864884029259820) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245099727) (lf 8265105220901695832128) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211569) (lf 134700912672800) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 5460866824533992112136) (lf 1409392645)) (node (lf 15503581351) (lf 1116994972370796602) (lf 15503581351) (lf 15503581351)) (node (lf 15235375299) (lf 8412670159695316156468) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 1026943867054456908) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 954857688062918700) (lf 8191020978444014092300) (lf 1187975)) (node (lf 4228243495) (lf 1144050654995529848) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 8412670160794827784246) (lf 6375989319) (lf 6375989319)) (node (lf 9372063017957162926262) (lf 1117012562409242714) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10256777031044682629126) (lf 1008911876090232839) (lf 7453250300183650320406) (lf 10256777031044682629126)) (node (lf 1499191) (lf 116555346771996) (lf 1499191) (lf 1499191)) (node (lf 8120967253) (lf 8412679170193105797178) (lf 8120967253) (lf 8120967253)) (node (lf 3244301) (lf 137998105378828) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777233) (lf 1117019160485757030) (lf 909828291207708714) (lf 53328528777233)) (node (lf 12953559213) (lf 8412697176895033917484) (lf 12953559213) (lf 12953559213)) (node (lf 15101304993) (lf 9150620994035402981440) (lf 15101304993) (lf 15101304993)) (node (lf 3440955) (lf 138001058676774) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3359103) (lf 5903651732698609958920) (lf 1105927)) (node (lf 96768164659336) (lf 981894680130830408) (lf 96768164659336) (lf 96768164659336)) (node (lf 1026937276696404162) (lf 1008905279691817012) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2105521) (lf 963886875604074580) (lf 2105521) (lf 2105521))) (node (node (lf 11879456909) (lf 98965106819124) (lf 828752500785184780) (lf 11879456909)) (node (lf 1369121227842879504) (lf 1144013269854748700) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123159128375440) (lf 9150593966940080570422) (lf 123159128375440) (lf 123159128375440)) (node (lf 2105533) (lf 9372063007504822370404) (lf 2105533) (lf 2105533))) (node (node (lf 88520954929289) (lf 116557292929100) (lf 7010483408616565243930) (lf 88520954929289)) (node (lf 9076653869361651925158) (lf 1144037459110920220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 1035930175990972474) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293463) (lf 137998776188950) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 119856968712220) (lf 12348883014) (lf 2617548835)) (node (lf 106115691405495) (lf 819754093328646196) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731139018789) (lf 8412670170690432434248) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 1130525563669954602) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490004101) (lf 123155503964256) (lf 792708305905909768) (lf 13490004101)) (node (lf 102266259734699) (lf 963886878691082324) (lf 102266259734699) (lf 102266259734699)) (node (lf 7047028807) (lf 8264979114614571089974) (lf 7047028807) (lf 7047028807)) (node (lf 2056419) (lf 9371972926716181774420) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 7010456383720266088468) (lf 12013707411)) (node (lf 1450129) (lf 981886979388424220) (lf 1450129) (lf 1450129)) (node (lf 14698569875) (lf 8265006138411358617658) (lf 14698569875) (lf 14698569875)) (node (lf 9445881521099734106302) (lf 1130496974085505032) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50029725442067) (lf 1026937272333533268) (lf 7231979445490303877146) (lf 50029725442067)) (node (lf 106115288703129) (lf 8043618180232095678508) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034767) (lf 963875879145537600) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 1130525562596212762) (lf 3195173) (lf 3195173))) (node (node (lf 29140078338053) (lf 1144008873553674284) (lf 122052770775110) (lf 29140078338053)) (node (lf 35738356162593) (lf 837768493851426868) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798918) (lf 9371927884122838220872) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178841) (lf 138001461477438) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 16443179112) (lf 155653)) (node (lf 11611185315) (lf 954862087250280500) (lf 11611185315) (lf 11611185315)) (node (lf 106115691421881) (lf 7822284277342989189172) (lf 106115691421881) (lf 106115691421881)) (node (lf 135255904018658) (lf 9371954905720602493000) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 106507) (lf 139648178380926) (lf 999900281473581064) (lf 106507)) (node (lf 26941055131661) (lf 116558433960020) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 9371783759039157452854) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 8412697199984778100822) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 1026920779659116598) (lf 828750302298767380) (lf 12013756563)) (node (lf 3557187619) (lf 1144016568389681180) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 9371810782835944980538) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067233) (lf 1103486371437723656) (lf 17249067233) (lf 17249067233))) (node (node (lf 85232590957989897410068490) (lf 981902375571374166) (lf 828753601639006240) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 8412580083304722071596) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451407) (lf 1116998268757835840) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 1130493677161185312) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3178857) (lf 138003608223814) (lf 1335431)) (node (lf 8412526040113556504708) (lf 100065759543350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933327044768) (lf 954862082686812212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181459499) (lf 1008923970718318668) (lf 7181459499) (lf 7181459499))) (node (node (lf 253969) (lf 7113768971) (lf 5682263784414951669772) (lf 253969)) (node (lf 846773498580123788) (lf 123155503726688) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14631420107) (lf 9150485880549023481910) (lf 14631420107) (lf 14631420107)) (node (lf 7986667575) (lf 1144031961552863318) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235077) (lf 102263641948218) (lf 882786895523250196) (lf 117108257235077)) (node (lf 1387137825643986964) (lf 1144024264971190300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553951382) (lf 1116994970222952506) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3514795) (lf 1130491476795719692) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 123154362876000) (lf 828759099599880230) (lf 2214846487)) (node (lf 105015911276699) (lf 94565114150956) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479638) (lf 8412697187890150195264) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3391797) (lf 1130500274499485732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 630578721601978376) (lf 4630814725)) (node (lf 12416508069) (lf 963875883574804544) (lf 12416508069) (lf 12416508069)) (node (lf 55531042054213) (lf 8265105214304626065460) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503516619794991923246) (lf 1035953265466703948) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 1008900880973791243) (lf 675616914617319436) (lf 1695919)) (node (lf 12819243183) (lf 94565113888796) (lf 12819243183) (lf 12819243183)) (node (lf 1958095) (lf 8265105215404137693238) (lf 1958095) (lf 1958095)) (node (lf 1153058410315284664) (lf 9150612004428334268512) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 118207768879251) (lf 1144019867529101376) (lf 855766397270605846) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 117654858416156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248285167688) (lf 8486484160886587736122) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3244303) (lf 134702523645972) (lf 3244303) (lf 3244303))) (node (node (lf 10625756967207516225552) (lf 139646433312779) (lf 909820590197129258) (lf 10625756967207516225552)) (node (lf 35738356244527) (lf 8412724198492798189612) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 954873077803089992) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 1103492970520854566) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122439) (lf 3506559) (lf 6272613635771236352008) (lf 1122439)) (node (lf 32438747504683) (lf 1117002668952191048) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026937276696404100) (lf 1035926877456089140) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 679987) (lf 981901274113589332) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1026919680147488820) (lf 765688909446594572) (lf 11879587985)) (node (lf 12953460911) (lf 981884780365135900) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 1035927976967716918) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 1130480481410842632) (lf 2089087) (lf 2089087))) (node (node (lf 101715094446217) (lf 125351037075467) (lf 828753601236353050) (lf 101715094446217)) (node (lf 106115288719541) (lf 7084360466799689891884) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675210) (lf 9372062984415078187066) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 1103469879971020826) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 136349643374620) (lf 882809985267433534) (lf 11476967587)) (node (lf 140200686117039) (lf 819754095341912116) (lf 140200686117039) (lf 140200686117039)) (node (lf 134155788370084) (lf 8043744296414825070664) (lf 134155788370084) (lf 134155788370084)) (node (lf 3227975) (lf 1130507971886301232) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 1130511271360757822) (lf 155659)) (node (lf 125905692565667) (lf 1026919681288339508) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691323553) (lf 9150449850652492824628) (lf 106115691323553) (lf 106115691323553)) (node (lf 135255904018598) (lf 9371981927318366765128) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 1155085) (lf 98959536390155) (lf 855758700689211400) (lf 1155085)) (node (lf 26941055082509) (lf 1008923974476496982) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 7896071254737473241142) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 8412724221582542372950) (lf 2007253) (lf 2007253))) (node (node (lf 29139004465171) (lf 1116992772206690358) (lf 828753600833699860) (lf 29139004465171)) (node (lf 12148170915) (lf 981890277923356700) (lf 12148170915) (lf 12148170915)) (node (lf 1098995421161226388) (lf 8043681238323460374586) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018049) (lf 137997836664840) (lf 17249018049) (lf 17249018049))) (node (node (lf 14631256219) (lf 117654858416139) (lf 101165807747104) (lf 14631256219)) (node (lf 1531963) (lf 7822320301741961707564) (lf 1531963) (lf 1531963)) (node (lf 105785658223678075989245982) (lf 8265096213702441074752) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 138001058627616) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3391851) (lf 1130525565817438282) (lf 1597603)) (node (lf 10846928735012479320070) (lf 900822190256619578) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033730115) (lf 1026919677798481972) (lf 5033730115) (lf 5033730115)) (node (lf 13355938164155175485482) (lf 1117010363385823308) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385035) (lf 819749699241558060) (lf 6272559594774731063308) (lf 385035)) (node (lf 3288719403) (lf 1117018062114979940) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 1026920777310109750) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 1008926170412744794) (lf 16712130743) (lf 16712130743))) (node (node (lf 954846693886673028) (lf 1144016568389681163) (lf 6272586621870053474326) (lf 954846693886673028)) (node (lf 101716973625493) (lf 7114162204) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272597) (lf 8265096210403906191418) (lf 6510272597) (lf 6510272597)) (node (lf 3211529) (lf 1130496974353940492) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1144037459110920203) (lf 101166210400294) (lf 4228112411)) (node (lf 9224227824150619963546) (lf 954857686116761644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 8486511185782886891584) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 1130514568150859812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 7231790284410349322248) (lf 13221568645)) (node (lf 12416508041) (lf 1035933477612863552) (lf 12416508041) (lf 12416508041)) (node (lf 117111478853827) (lf 8265123228703135580212) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911023) (lf 126450951569484) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 1144008871808172043) (lf 693631313126834188) (lf 2214731789)) (node (lf 16040452267) (lf 98961147199516) (lf 16040452267) (lf 16040452267)) (node (lf 15101190345) (lf 8412697182392592056374) (lf 15101190345) (lf 15101190345)) (node (lf 2056411) (lf 1144037459111002208) (lf 2056411) (lf 2056411))) (node (node (lf 963853893275631750) (lf 963880280480464968) (lf 909809593067552790) (lf 963853893275631750)) (node (lf 105015777091735) (lf 1035947767908483100) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 8412724206189379584058) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 137998642249748) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454609) (lf 100065759117340) (lf 96764003139632) (lf 123708011454609)) (node (lf 69823350956079) (lf 9150611975841031946284) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007363) (lf 1035937872303718472) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 137999850209318) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188959098322862084) (lf 94568200896523) (lf 720650714149552136) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 119856968712268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821732469624815622) (lf 9372062981116543303732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007267) (lf 8486511196778003169364) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1116991672695062580) (lf 999876089399001100) (lf 1543675923)) (node (lf 11879686289) (lf 1116992771199516700) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 1144014369366818870) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 1130488177992351752) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 828750302635278484) (lf 136348502523980) (lf 765696606027989018) (lf 828750302635278484)) (node (lf 12953526455) (lf 810742498040643628) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 8043681241621995257920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 1130496975293464602) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 900814493675225132) (lf 104460584534078) (lf 12013854883)) (node (lf 140200551833775) (lf 7379535397975390371892) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029942616163) (lf 963880278534307912) (lf 61029942616163) (lf 61029942616163)) (node (lf 3162443) (lf 138000521019440) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 134702925938750) (lf 548883)) (node (lf 15369347237) (lf 1144013271600185396) (lf 15369347237) (lf 15369347237)) (node (lf 106115557105825) (lf 7896107282434980642868) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500755017) (lf 963886874261880908) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 105557411463179) (lf 882780300735184904) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1117010365533585494) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 8486367065097252634678) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147495) (lf 9371954913417183887446) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 102259682131979) (lf 828759098391920660) (lf 46732801187861)) (node (lf 12282388627) (lf 1116998268757737500) (lf 12282388627) (lf 12282388627)) (node (lf 6376054855) (lf 9150485882748046737466) (lf 6376054855) (lf 6376054855)) (node (lf 3187075) (lf 134699302060040) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 1008926169741606919) (lf 882793494874718240) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 8486403088396713525292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162959) (lf 9150539929242110165056) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 137999447277600) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3539307) (lf 138003608305758) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 981886983549435962) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161584323) (lf 7896161325630509187124) (lf 14161584323) (lf 14161584323)) (node (lf 827469) (lf 119853881704524) (lf 827469) (lf 827469))) (node (node (lf 647199) (lf 864785695515344940) (lf 7231790286609372577804) (lf 647199)) (node (lf 3154468903) (lf 1144040759390879846) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 7896161326730020814902) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 9371972930014716657754) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087250813060) (lf 954868683179196480) (lf 8191075027137100775446) (lf 954862087250813060)) (node (lf 9002839869819446395028) (lf 981901273039798300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967255) (lf 9150539925943575281722) (lf 8120967255) (lf 8120967255)) (node (lf 3326217) (lf 137998105100300) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1144039658738401380) (lf 1071957877524906022) (lf 6375858207)) (node (lf 12685107381) (lf 8486466138791496826924) (lf 12685107381) (lf 12685107381)) (node (lf 17248821471) (lf 1026926275271098432) (lf 17248821471) (lf 17248821471)) (node (lf 3522871) (lf 1103478676869480486) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 675614715594063880) (lf 11074183301)) (node (lf 12416589961) (lf 109961363947592) (lf 12416589961) (lf 12416589961)) (node (lf 117111478853765) (lf 9371927873127721943092) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203773452463) (lf 1144050653250650188) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288604689) (lf 864790093561856052) (lf 720652910891106316) (lf 3288604689)) (node (lf 1450033) (lf 1026919677798285340) (lf 1450033) (lf 1450033)) (node (lf 15101141137) (lf 9371927874227233570870) (lf 15101141137) (lf 15101141137)) (node (lf 2056381) (lf 9371981942711529554020) (lf 2056381) (lf 2056381))) (node (node (lf 88520954929301) (lf 109960223342664) (lf 999881587628425238) (lf 88520954929301)) (node (lf 135802505322663) (lf 1026943867054456860) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 1026922976736215098) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 1130496975025029142) (lf 3211543) (lf 3211543))) (node (node (lf 123158188531856) (lf 10201169948) (lf 107764488126532) (lf 123158188531856)) (node (lf 96114251527134608856825886) (lf 6863008549512073887796) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7047258211) (lf 7896161336625625464904) (lf 7047258211) (lf 7047258211)) (node (lf 3522881) (lf 1130507971483648042) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989885118226438) (lf 109961364430920) (lf 747672311913824264) (lf 1188989885118226438)) (node (lf 102815948431523) (lf 10201415756) (lf 102815948431523) (lf 102815948431523)) (node (lf 4899528773) (lf 7822257256844736544822) (lf 4899528773) (lf 4899528773)) (node (lf 2023651) (lf 8486529211176512684116) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 837769595309211702) (lf 5903651739295679725588) (lf 5570224147)) (node (lf 11879686289) (lf 102259682131996) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 7822284280641524072506) (lf 14430134467) (lf 14430134467)) (node (lf 140204310257855) (lf 1130493675550572552) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 1008922871206674439) (lf 909828290133966874) (lf 1269787)) (node (lf 16711622839) (lf 819749697295401004) (lf 16711622839) (lf 16711622839)) (node (lf 123160135155924) (lf 9150485886046581620800) (lf 123160135155924) (lf 123160135155924)) (node (lf 3211553) (lf 1130511268944838682) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 1008900884732313644) (lf 999906876395864132) (lf 8338730055520019054755)) (node (lf 1144019871287656622) (lf 8264979113515059462196) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 57731273252903) (lf 8486484168583169130568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 138000521297968) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 134703328591940) (lf 1204357)) (node (lf 99517413499013) (lf 954863186761908278) (lf 99517413499013) (lf 99517413499013)) (node (lf 7121298999747529801888) (lf 8486403092794760036404) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621361843598295112) (lf 1035944469373550668) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 9664831620) (lf 119852807454731) (lf 909801898499457032) (lf 9664831620)) (node (lf 97318390243469) (lf 1117012564556841050) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 7822320307239519846454) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800663) (lf 1035945569153761366) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516071190675) (lf 981886982408585274) (lf 909828289731313684) (lf 99516071190675)) (node (lf 1482805) (lf 1008916274136809500) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 981886979388571706) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 1130484879725854732) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 1117012563415990362) (lf 828753601907441700) (lf 1279039888305635340)) (node (lf 105016045559963) (lf 981879282807177260) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 8412679173491640680512) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244337) (lf 137999447556128) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 5682227753418909384712) (lf 2483134469)) (node (lf 15503646887) (lf 1144016570135068730) (lf 15503646887) (lf 15503646887)) (node (lf 1017928978064244931) (lf 954862084163272756) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 69826438324327) (lf 1035951066443415628) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 963864887317676076) (lf 666609717644263436) (lf 1433745)) (node (lf 7449468967) (lf 837764092583575580) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 954863183674900534) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 1144034160576118874) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238822162438) (lf 1008911878707740736) (lf 792716002487304214) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 1117009263874179100) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120868937) (lf 963872581952913466) (lf 8120868937) (lf 8120868937)) (node (lf 3260685) (lf 1130534357749841932) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 1144040758250029158) (lf 101166479114282) (lf 53330676293661)) (node (lf 12685058221) (lf 8486484153190006341676) (lf 12685058221) (lf 12685058221)) (node (lf 17248821409) (lf 9371981922920320254016) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 1130507971215212582) (lf 3473723) (lf 3473723)))) (node (node (node (lf 73735) (lf 3383707) (lf 6272586614173472079880) (lf 73735)) (node (lf 101166211170440) (lf 1008916277895102536) (lf 101166211170440) (lf 101166211170440)) (node (lf 954873085387358340) (lf 9150593965840568942644) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17181819056) (lf 9150548947436481200212) (lf 17181819056) (lf 17181819056))) (node (node (lf 1187981) (lf 954862086109429812) (lf 828753600296828940) (lf 1187981)) (node (lf 11215908654132681342992) (lf 837769590141796380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 9371954895824997842998) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 1117019159479009382) (lf 2007261) (lf 2007261))) (node (node (lf 101715631349911) (lf 117656804573260) (lf 720660607472500762) (lf 101715631349911)) (node (lf 9076653869361651925142) (lf 125351439925276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 9150620990736868098106) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 1130514567211335702) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 123155503644700) (lf 130854232637510) (lf 2885984291)) (node (lf 106115691405487) (lf 7822239241346715402292) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778560549) (lf 8486457146985404858440) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 134701583761450) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10268844169) (lf 125354527219812) (lf 7453277314084833198088) (lf 10268844169)) (node (lf 102266125508770) (lf 981901277200597076) (lf 102266125508770) (lf 102266125508770)) (node (lf 4899528713) (lf 8412553067204515938358) (lf 4899528713) (lf 4899528713)) (node (lf 2056403) (lf 9371981933915436531796) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 100064618446902) (lf 7231817312605183361044) (lf 14161191059)) (node (lf 12953460881) (lf 1008908577555300380) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 8412580091001303466042) (lf 1744981) (lf 1744981)) (node (lf 9445881521099733975230) (lf 1103478674856214536) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738724379) (lf 1035944471588290644) (lf 7453340374375221149722) (lf 50031738724379)) (node (lf 12416622745) (lf 837764095804915756) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 1008911876090331200) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 134700510019610) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 837768496938434612) (lf 1071978764487606342) (lf 55528894341157)) (node (lf 175926223028272) (lf 9150422829054728552500) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 8412724213885960978504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277145) (lf 134703329247300) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 16845832296) (lf 286725)) (node (lf 12148056227) (lf 963869286505037876) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389105) (lf 8043645206227906461748) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 8486529204579442917448) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 221195) (lf 139648178307083) (lf 101164197412872) (lf 221195)) (node (lf 3288703019) (lf 1117009266021957716) (lf 3288703019) (lf 3288703019)) (node (lf 7047028745) (lf 7379562420672666271798) (lf 7047028745) (lf 7047028745)) (node (lf 9224480056518695862450) (lf 8486484176279750525014) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 1026920777309929483) (lf 7010483405318030360596) (lf 14161240211)) (node (lf 3959873587) (lf 900825483422728220) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 900822185156345914) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249067201) (lf 1130507969201946632) (lf 17249067201) (lf 17249067201))) (node (node (lf 120409073868947) (lf 1008923973335646294) (lf 828755800662294560) (lf 120409073868947)) (node (lf 136902151184537) (lf 864785693569187884) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825364451359) (lf 1144019866924712000) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 1130494776672829472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3228009) (lf 16442523718) (lf 1597575)) (node (lf 1368103) (lf 1116992773347541046) (lf 1368103) (lf 1368103)) (node (lf 9445602263833815416992) (lf 963869282075770932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181262891) (lf 1026938369496236108) (lf 7181262891) (lf 7181262891))) (node (node (lf 385041) (lf 136348502523932) (lf 5903624713299868942348) (lf 385041)) (node (lf 846771849111306380) (lf 1117015863091724384) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14631395522) (lf 9371846809433940754486) (lf 14631395522) (lf 14631395522)) (node (lf 17114800375) (lf 9372062999808240975958) (lf 17114800375) (lf 17114800375))) (node (node (lf 117110136316053) (lf 102261695397899) (lf 909808493555925012) (lf 117110136316053)) (node (lf 169328347742228) (lf 116553870311452) (lf 169328347742228) (lf 169328347742228)) (node (lf 135254360342678) (lf 1144016568389828666) (lf 135254360342678) (lf 135254360342678)) (node (lf 3547567) (lf 1103472078054785036) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 123152416636939) (lf 8781442903887011250214) (lf 4228128799)) (node (lf 105015911211163) (lf 1116987273641558060) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479630) (lf 9150566950839874437184) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424565) (lf 138001058660388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 5682263782215928414216) (lf 9463472261)) (node (lf 11208532105) (lf 981890282084319296) (lf 11208532105) (lf 11208532105)) (node (lf 97926090784102505085681668) (lf 8412679166894570913844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13503584176538181550126) (lf 125351439925324) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 113261375783046) (lf 1026915282100977708) (lf 6272586616372495335436) (lf 113261375783046)) (node (lf 16040468655) (lf 819754091852234780) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 9150548930943806783542) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284664) (lf 9371972933313251541088) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 118209782161559) (lf 1144019866924613643) (lf 8191210135125922136086) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 1117010363385823260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248956272712) (lf 981886980462428218) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3260687) (lf 1103489670777962516) (lf 3260687) (lf 3260687))) (node (node (lf 106113677861009) (lf 1144050653854679160) (lf 101166881767472) (lf 106113677861009)) (node (lf 35738356244511) (lf 1008900881645305900) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 963880277192048712) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 1130514568285077542) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3539327) (lf 6493974564656153624584) (lf 1237127)) (node (lf 58827831877675) (lf 1144024266716463176) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630687899719) (lf 9371981916323250487348) (lf 56630687899719) (lf 56630687899719)) (node (lf 1666396739890462770) (lf 9150566961834990714964) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1319057) (lf 1026919677798285323) (lf 101164465569804) (lf 1319057)) (node (lf 1450159) (lf 1008906378532012060) (lf 1450159) (lf 1450159)) (node (lf 5839151171) (lf 9150620988537844842550) (lf 5839151171) (lf 5839151171)) (node (lf 69826438225983) (lf 1103463281693196296) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349897) (lf 126452897726540) (lf 7453232287984164061210) (lf 101715631349897)) (node (lf 12416639157) (lf 810742496027377708) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675162) (lf 900825483691229248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293467) (lf 1130491477735243802) (lf 3293467) (lf 3293467))) (node (node (lf 12013838499) (lf 139648178307100) (lf 882809987549134910) (lf 12013838499)) (node (lf 105015911309487) (lf 9150404814656219037748) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099004218327990436) (lf 8265105225299742343240) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 1103489672657010736) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3211615) (lf 138001460543550) (lf 286731)) (node (lf 125906229436579) (lf 1035926880543096884) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744801) (lf 9371810779537410097204) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365720846502) (lf 1117002666804592712) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 24740957921293) (lf 100059182235655) (lf 855758702970912776) (lf 24740957921293)) (node (lf 3288703013) (lf 1026938372986011734) (lf 3288703013) (lf 3288703013)) (node (lf 50033081294923) (lf 8043645207327418089526) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007221) (lf 8486511197877514797142) (lf 2007221) (lf 2007221))) (node (node (lf 46732801122323) (lf 1144014369970962486) (lf 7010510426915794632724) (lf 46732801122323)) (node (lf 12148170899) (lf 1008911876090232860) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 8265042167208377647162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105569) (lf 1130514566271811592) (lf 2105569) (lf 2105569))) (node (node (lf 119859250946194) (lf 1117010364392734806) (lf 101165808025632) (lf 119859250946194)) (node (lf 34638576050203) (lf 7896107278036934131756) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 8412670166292385923136) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195179) (lf 1130507970812559392) (lf 3195179) (lf 3195179)))) (node (node (node (lf 873787397950718084) (lf 3441003) (lf 134703731245130) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 102264782553146) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033746499) (lf 98963160662068) (lf 5033746499) (lf 5033746499)) (node (lf 876645) (lf 1144031961552699468) (lf 876645) (lf 876645))) (node (node (lf 647179) (lf 819749693805658123) (lf 6493920523659648335884) (lf 647179)) (node (lf 3288719399) (lf 1144039659879252068) (lf 3288719399) (lf 3288719399)) (node (lf 5167996941) (lf 100062672289846) (lf 5167996941) (lf 5167996941)) (node (lf 17114783975) (lf 9150593986731289870426) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087250813074) (lf 900825487650652224) (lf 828747003898052630) (lf 954862087250813074)) (node (lf 103915996881045) (lf 136347495530524) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167561) (lf 8412670162993851039802) (lf 5839167561) (lf 5839167561)) (node (lf 3227913) (lf 1130500272888872972) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1035953267681312868) (lf 909828290939273254) (lf 6375596059)) (node (lf 9224218816401005428890) (lf 9150539918246993887276) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338081) (lf 9150593972437638709312) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 1130525563267301412) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 666607516339306504) (lf 10000375941)) (node (lf 12416589989) (lf 105563317682240) (lf 12416589989) (lf 12416589989)) (node (lf 125907571876035) (lf 8412697181293080428596) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114718415) (lf 1117019159478976588) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 819754097288069172) (lf 7453178237092054122508) (lf 3288473613)) (node (lf 12819226791) (lf 954862082686615580) (lf 12819226791) (lf 12819226791)) (node (lf 1695945) (lf 8486484158687564480566) (lf 1695945) (lf 1695945)) (node (lf 2056379) (lf 9372063005305799114848) (lf 2056379) (lf 2056379))) (node (node (lf 7896026202252887867526) (lf 1008916276754251848) (lf 999881586957139990) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 119853881704476) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 8486511182484352008250) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 1130534358286712852) (lf 3195157) (lf 3195157))) (node (node (lf 105563922038928) (lf 102264782405660) (lf 104465953243198) (lf 105563922038928)) (node (lf 34638576148527) (lf 1035922479409578028) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 109958276939848) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 1130534359494672422) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 98966248153140) (lf 828753600028393480) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 123155503644748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98531217821735768226848774) (lf 7084387493895012302902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007251) (lf 1008922871877861460) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1144013270459334708) (lf 76972793839628) (lf 1812111379)) (node (lf 1450157) (lf 1144014369366392860) (lf 1450157) (lf 1450157)) (node (lf 14295916739) (lf 9372062982216054931510) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884026638398) (lf 1103469878763061256) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 828746454143238280) (lf 136347495530507) (lf 828759098794573850) (lf 828746454143238280)) (node (lf 106115288719513) (lf 819749695282135084) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305051) (lf 8265042170506912530496) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 1130500273828397082) (lf 3490077) (lf 3490077))) (node (node (lf 15235080355) (lf 94568201158700) (lf 999903577860980798) (lf 15235080355)) (node (lf 864796144299327662) (lf 837768491838160948) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 57731273482279) (lf 9150548940839411433544) (lf 57731273482279) (lf 57731273482279)) (node (lf 3195211) (lf 1130514568956166192) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 138001460822078) (lf 548899)) (node (lf 12148056197) (lf 837769596450062390) (lf 12148056197) (lf 12148056197)) (node (lf 106115288670369) (lf 8043681235024925491252) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738633) (lf 981901273039798348) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 116553869918219) (lf 999873890375745544) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 1144031963297857622) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829979639883) (lf 864791191127326774) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147479) (lf 8486529212276024311894) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122309) (lf 954865384644313146) (lf 7010555462912068419604) (lf 46732801122309)) (node (lf 12550824099) (lf 1144019866924613660) (lf 12550824099) (lf 12550824099)) (node (lf 6376054807) (lf 9371846811632964010042) (lf 6376054807) (lf 6376054807)) (node (lf 3195139) (lf 137997836943368) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1026940568519524363) (lf 999887084515278880) (lf 15944730714125)) (node (lf 1414164371814563866) (lf 900814490588217388) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202833862871) (lf 9371900858127027437632) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326251) (lf 1130514567882424352) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 1130534363252768862) (lf 2483101701)) (node (lf 15503515811) (lf 1026922979823222842) (lf 15503515811) (lf 15503515811)) (node (lf 15235326147) (lf 8043735278220454035508) (lf 15235326147) (lf 15235326147)) (node (lf 827437) (lf 1117012562409111628) (lf 827437) (lf 827437))) (node (node (lf 647215) (lf 900814492534374444) (lf 666609715362562060) (lf 647215)) (node (lf 4228243499) (lf 136349643374698) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 8043735279319965663286) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 1035947768177016922) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 954868679756480523) (lf 828753600967917590) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1008922871206674460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120885321) (lf 9371900854828492554298) (lf 8120885321) (lf 8120885321)) (node (lf 3178765) (lf 1130514566540247052) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1144039658134208523) (lf 882796791127900198) (lf 1318945)) (node (lf 12685107373) (lf 963864885371519020) (lf 12685107373) (lf 12685107373)) (node (lf 15101321377) (lf 9150611986836148224064) (lf 15101321377) (lf 15101321377)) (node (lf 3359035) (lf 1130500274633703462) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 8191029983444245594120) (lf 13221666949)) (node (lf 828759099600830600) (lf 954873082366558280) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907571875973) (lf 8412724202890844700724) (lf 125907571875973) (lf 125907571875973)) (node (lf 1144045712428351662) (lf 8265105231896812109908) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9731940489) (lf 864790088797028363) (lf 7453205258689818394636) (lf 9731940489)) (node (lf 35737416605713) (lf 98963160465436) (lf 35737416605713) (lf 35737416605713)) (node (lf 1646737) (lf 8412724203990356328502) (lf 1646737) (lf 1646737)) (node (lf 2105589) (lf 1117018059967381604) (lf 2105589) (lf 2105589))) (node (node (lf 84122774184073) (lf 1117002667811340360) (lf 6272613645666841002010) (lf 84122774184073)) (node (lf 135802505322647) (lf 123152416636956) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287405265141786) (lf 9150611983537613340730) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 1130507970141470742) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453030032) (lf 116558433779740) (lf 111063023042630) (lf 1008911880453030032)) (node (lf 96114251527134608588390430) (lf 7084369478396991160372) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778806309) (lf 8043735289215570313288) (lf 6778806309) (lf 6778806309)) (node (lf 3547567) (lf 138000118366250) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268778629) (lf 116558434197588) (lf 765686708141637640) (lf 10268778629)) (node (lf 837765199746654370) (lf 136349643374668) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57729259987013) (lf 7896044233139708969014) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 1026937270387376212) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 837769590141796363) (lf 6125012668180596998164) (lf 10134659219)) (node (lf 12953460881) (lf 954865381221548060) (lf 12953460881) (lf 12953460881)) (node (lf 14430134419) (lf 7896071256936496496698) (lf 14430134419) (lf 14430134419)) (node (lf 140203773386943) (lf 1103473177297993736) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 32437673631771) (lf 1008922873824018516) (lf 999900282681540634) (lf 32437673631771)) (node (lf 136901614297241) (lf 7084387488397454164012) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 9371846814931498893376) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 137999044624410) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 1026915283241828396) (lf 999910174259494982) (lf 1351717)) (node (lf 1144019321196298414) (lf 8412553066105004310580) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 61029808365607) (lf 981894677043822664) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424597) (lf 1130534360165761072) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 138001863475268) (lf 1335429)) (node (lf 125906229502117) (lf 981884784526180406) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545776) (lf 900818888634728500) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449960547) (lf 116555346772044) (lf 7449960547) (lf 7449960547))) (node (node (lf 94567664820356) (lf 123151744991243) (lf 999873891047030792) (lf 94567664820356)) (node (lf 103915460010125) (lf 1144034162321113178) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291233317385788735498) (lf 7896107283534492270646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800631) (lf 9150621006130030886998) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235091) (lf 981886979388424203) (lf 101165002719252) (lf 117108257235091)) (node (lf 29140480991253) (lf 1026930672914726940) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631447) (lf 1008908577555447866) (lf 122609976631447) (lf 122609976631447)) (node (lf 3285391) (lf 1103466580496564236) (lf 3285391) (lf 3285391))) (node (node (lf 1279038238836817932) (lf 1144034161180262490) (lf 101166076461092) (lf 1279038238836817932)) (node (lf 103916399648923) (lf 1008900880974053420) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699612367) (lf 963875880487796800) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260721) (lf 1130534359092019232) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 5903588682303826657288) (lf 4630618117)) (node (lf 127005875364007) (lf 900825488791502912) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 9150539922645040398388) (lf 1613893) (lf 1613893)) (node (lf 69826438324271) (lf 123152416637004) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695889) (lf 981879282806915079) (lf 8781316788803793485836) (lf 1695889)) (node (lf 7449600047) (lf 864785690750451740) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 9150539923744552026166) (lf 7449862223) (lf 7449862223)) (node (lf 8121147497) (lf 9372063002007264231514) (lf 8121147497) (lf 8121147497))) (node (node (lf 10256777044239291965446) (lf 1026926277217255488) (lf 8191147084731138834454) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 1144030862041055260) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967241) (lf 9371909862027747311674) (lf 8120967241) (lf 8120967241)) (node (lf 3293453) (lf 1103472078591655956) (lf 3293453) (lf 3293453))) (node (node (lf 10625612834976808796176) (lf 136348502524010) (lf 855777392386883626) (lf 10625612834976808796176)) (node (lf 864795044787683500) (lf 981879283881033772) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1153045214564941984) (lf 1116998268758081600) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506491) (lf 1103489671985922086) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3408255) (lf 828747002958528520) (lf 188423)) (node (lf 101166882275464) (lf 1026930676404617288) (lf 101166882275464) (lf 101166882275464)) (node (lf 1026930679425286276) (lf 1026919678201331764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974931) (lf 9371909876321398472788) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 963869285364187188) (lf 747674508655378444) (lf 10805715081)) (node (lf 1369129474381430800) (lf 900819985864507420) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5839167571) (lf 1026920777712959542) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 9372063008604333998182) (lf 2007229) (lf 2007229))) (node (node (lf 101715094462601) (lf 123154362794060) (lf 828752501724708890) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 1117018059967332380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 9371981919621785370682) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 1130525562327777302) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 125354526933020) (lf 111063023288394) (lf 2886000675)) (node (lf 140200686117051) (lf 8043600170231632674868) (lf 140200686117051) (lf 140200686117051)) (node (lf 13134550210374361710628) (lf 954873079279550536) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342661) (lf 138000118644778) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490069641) (lf 126454038847590) (lf 792708308187611144) (lf 13490069641)) (node (lf 102266259726498) (lf 1008922874964869204) (lf 102266259726498) (lf 102266259726498)) (node (lf 57729259986953) (lf 8486340043499488362550) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056371) (lf 1117009263874359380) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 693635711173345300) (lf 10403111059)) (node (lf 1466419) (lf 1026922976333217820) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 8486367067296275890234) (lf 5704933397) (lf 5704933397)) (node (lf 9445881521099197104318) (lf 1130500272620437512) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 50031738740763) (lf 116555346771979) (lf 882790194058133530) (lf 50031738740763)) (node (lf 16711622837) (lf 9371783753541599313964) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 1026926274868248640) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309861) (lf 137999044902938) (lf 3309861) (lf 3309861))) (node (node (lf 55528894275589) (lf 864790094702706740) (lf 130849266532422) (lf 55528894275589)) (node (lf 175926223028256) (lf 9371783757939645825076) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214755541699262988326) (lf 8486511190180933402696) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293529) (lf 16443179078) (lf 3293529) (lf 3293529)))))))
set_option maxRecDepth 524288 in
private def p36882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b47d88f190f0200dc06887150e5601b2465c6cf0d9610241f94177a5663f840bb82831f620a1479e8051055a1b3c3668f9f255a026c95c818d06760d341a58f811ec63f3c07981df11954b3e0bb92b31fc202f41628ff705060a147d88f3d256b014404d4bb581ee052a465c061027208b43acc759106e1e1a460c13900da1d4c45fc8550e551c7e3ba826990ae1d3a0bbc6cf0d9605dc5da83f082ef0fe49598fe10d9a1b3c0bb8b7b177e09a446088bf256a0224365867d0ce6232c96780bd018a0b141f08ff70e3e3e7c90b9037257a4afc0698f1902b64ac6290815091971b5436886cf0d96232c1fb836d25624b2617c8426a5633d8c36681770d9619f43399217206e40ac295851d1761232e1fc92b31fc21b34367817716f62efc13488bf256a02249694177a56a4acc7f080890d9e1b2c0bb88cb16fe2f4c13492b107f24b24969c0bd018a0b147fb871f1f3e102480452b18d9e1b2c1f892b10d9e4acc7f081770d960fcc16783f10cfe19cc1af837313f54b269598fe102ee4b24968c40720114b261fc92b31fc21b3c3658b7f17a609a44658089256a3fdc36a86d10d9a0fdc1b68427242e40dc95e92d3257d4ace36792c482ef4acc1fc8177256a1b343658089259240dc96b80bd018a0aac16782c51f9e3fdc03092d0a5af0fe403386cf0d960fdc19d83531f9e01840ef82b5045a1e0438a879925ae3fdc96982d8a5af0bdc96ac4c3018d4b26044817700ce4ad436786cb257a4b241fb833b06a63f3c03081df056a08b43c2871b0e8a02e406492c7018e3e04260854d20654b4e0648ff7019e034c79e8f19259b011c04f52c98d9a03149638f810a9a129481952b3a59205de95a86cf0d9a1b2c7b18177206e4b4c1f980c5059616ac7f08513259a03ac07992b2a5a705dc81b8f6300be4ad436686cb07f24b3c05e80c505560b141658ff71fc20224968c71f242e3e7a967c6cf0d960fdc1b69008a59b017c36786cb07e20fcc19d82ab059e05047e7875b03be08b4955c7210f1105de2c1857702ee4aac33e86730a5618bc5db482d90b220b2965c78901721c843a452c98d9e1b2c95883f0a58f1b3c36692c0a58b0b2c13d52b5a55a3e7c9618f8103563d8c80486cf0d960d3420483f0a55b1b3c36681a3034a3e049608f629587077c11641778d9e1b343658bb507e20fe495c92ad018a0aac16782c505963f3c7fb8fe100c2077c04492b5014a0b643cc87150f1a09ac9618f8102fe05dc56152c38d9e1b340c652c181fe064295ac3f90d9a1b2c38f8f9f242e40dc95e92bf019e034c79e8f19256a026a95fc2d901721e647a7c8550e811c7e36786cd0d96035416c87990f3e1c5438f87410ef202e495e90370b4e16b40e18f4f031a3e02956cbb525593d3e0c981951e9e3cf4027809aa57b12ec81552bb8d9e1b2c06083f6a5731b3c36592b7817a0fda95ac67b0cd6012c02685e6a5674abc7c04bb5a5622ed2957c6cf0d9a06425dad2b31f9e19f433d86731ec640e43038527176a14648154bb5976a17d481552aba5564aba959c34b20114aae95592b1869a4022957cf630cfa19cc293902b0a322eca955c6cb0d9e4aac1f852ad8d9e1b2c1fb52aba0120e0c4fb52a98d9e1b2c16983f2a54f1b4436583e105f2197426286568f6b1c0c32486fa8e4f1c9c3da5273a4e61eda0f7c68d0d8d07b60f681ef0d0d4a9603e8170a5470e543328550a543051c1af529f82fa066a94ec6930dd94a6e191929990921e9642c87a4a52b1a3c94a529789ae031a391c84b0e461f441fe529586120cca949c3f3018a16a2948c709251f1ab493543718d5a1a2438683710d8d4a3634487090d894a2e34487090d854a263328322a50f07a401752858e521f32941c7d307fd4a062708550a4ff1a7c376527d8e521f341ff527b87fe0d1493cc7cd0f5b21743d65277837a0ffa3d3c7a707fe1c8c3e8527590b649ce42e87a28e4b1f4c392881b0b6149c61808322a4df1c3434483850d8d210e42186668fef21343fb4803900621743b4526d90ba200a935c6890d8549a639187b10689499e36783ab075a0c5c13c52658eda498e42687a685d30bf417480c6a4c300a401585d084ef0b2c13b525f859209e292ec6750cda1c2c36145e38d16178a92dc69f07960d0a92cc01d0056117292bc1e703ca491292ac1e5052e09da929c3df07550ca619480fb02554946347837907720cc2927c155249b03dc09546c98e161b22000c00700020abc117924b85b649263c0924790aa1e621d7c6cf076e0eba922c6cf075d1f0e42a87c2a4870eec3715241817e07420b0c06501be0584041523f8fce48f641b8758a4770ed4185833083d3079c0f48686a473132c06352378cea48d63408524a467130c2d152318e1a1b22917c57d0b6148b606f815b03a148ae2a486cb242e4872914c0bb03a92e265c483b71a05489e34486c8a44b1a2435386c6a4471b2c3678d628a5314a433b8522a44316f42dd86e2a43f16d42d986e2a43b3c3c2a68f12a4371a3c10c85e8a43310cc11152178b6e485626185a68943019407184890105088e26084a0841f088c107802ea4270b3413d482190b22082908c4cd09aa031a907c85d10b54836083818aa41713bc278802ea4130c1c1e18392a40f07ac1648240a40b15e4272854ea407480c29a85371add480e6b5853f1b35) (ReplayFast.packedGroup 6 0x34c9c38f6b1ee63dbc15886cf124e248c911879b1ed94e0e15886cf031e249c4919223050209ec7b6828327063da4776824501a63dac3cdc1df04e21e443c7884510ae1e143cd938595860f2c16f53498d9e4b0c7b893491471063e961818ea6ff1b2c9bec2f907e5063e0c78f7085cb1a742bf86ec831f063c9bd934c831f4df40c793850f6e21743e682e51fca4dfc1278fa907fa4e4a9bfc18f1ff50b969be818f1ee60a041728fd5270a1edc42e87a305064dfc9c6c30306414df6961937ca713404425c901885cb1b3c172538783ca09f2132c6cb0d9e09929bec33b031e1b2c3678f7304cb4dec1fb418f85021b5436586d10d9e0f04132818f06760f441e189c31b824b0c7b6827d04f600a40f582c11ed6107c19f838302963d42172c27d00524aba0c7c26507824e143db885d0f460a0436a867f0ce61b44367818f270e0f249be938d258e0d7464b841f05ca09ec7e9538784ca0f049c392c727194df6335867b26fa0db41b38c0b064207dc2f29390a6fb19ac33d8c9726fa0c840fb9388831f09941e0867f0ce6063a9c2c67f0ce64e141e0826507320c1c0c7c303271a4b1c9c383c9271e063c122937d06c6325a0c7d2c70daa19ac366867f0ce61b3c1ae8be5031e0cca9c7c67f0ce64e3c9be925106ba2f929c7c6d50cd619fc6058c9706ce0cc29c6c2810d9e3db413e827b003e079405e82c11ed23dbc146809f1e41099613292c3271e4e341e493951ee24e0c122824f1dda3dac7b7805d01a61c5656187150f014e567b48f71272719ac33d85e52722325c66f81fd26f94e461b68367181607f46da538d8cd619ec3658ced27223da49c9836727194e4e36a866b0cfe19ec365833127194e467b886cb0502093c1b68f6f1b820a141fd8f2127223d9a9c7d2c307820a0436a86cb0da20f441e18dc1271e3dc41278f6f08460a14790939181b24ad29c7c66b0cfe19ec3658f6924a24e3663581fd0bca3b629c5c2f9083d4e260fe85e519bd4e1e335867f0cf619cc3658ced06ba0d8c12285e50c6e3b629c2c395060e0c0c9bf538384aa094c7b782831ed14dfe9bf9381a5863dca0c7c0f9031d4dfe36586cf26f64b0c1f98f7126fb0db41bc8be4a6f70b4c16292aca6f34d342135377860e0f441ca485b90ba216c94e474f8e9e215c396537586060e543db885d108e1b029b9cf6d0c563de290ed21d1dd94dc636686cb242d4d8e9b182d5255a4dbe16984c526db19ec33986cb26d7182c32b5369898a031a989d3131f663f5c11985f51fbd4d9e16a825ea6cb132c2d3536385aa4a9e95682d30d961b3c95483f7047a4a9a9b0c4bb1f854d7e36586cf069a0fda9aec0d725994d460339350a69b1b2c367934ca6a30d340a5534586064d427a9d3451ea2068c7a952d381724b4c3c7533f90aa1e327d1cfa3267e3cb2973c2cb0d9e09ec13f828103b24b9a9adc8450f093e8e14682851f454d663bb9357908a1cba99ec06126794d5602f80b925ea05029a9c7410e2b1c543cc82dea6a30c849398394a69f21743db50298be617e4814534d87e60db41fb534b81aa034c77853498d9e1b2c1c1837307e14d1e1909341a5321b0239cd3410e714d160d281ab1ecd4d0e3c79341a5f60b6a99fc2831e5105860248160a67b00d4036533ba5361b0299cc6cf0d9619fc33988cb06be0fda99bcfc70bf2408299ac8570e714cce19d8ac2a6633dac2fc8f768e531ca442d86eca65f037495a532d811201840ef930d265709b43c1932990ae1e3a979d2f30f094c9e030930ca64b037404d53238e82215439b532189824c2a975c4b9097a4082390c7810f121c54390872b0fd24baa98fc74501711c6e05c87410e8a1c5438d872b0fca4bae9758070a63b02e42358745263721143f25319853209ea98bc78910261fa298ad2ef05b54c4e03080631f854c46117930f83b209fa986c1df045d4c2e36684a4a61310240e75307885e14742385305805209fa981c5f31fe94c0605c87410e2a4bfe3cc82daa5fb01b40028138a5f7215c3cd52f98982031a978d2f101714bde4228756a5eb1d5c979c8450e894bc63a3923d02714bbe39087a0a5db06ac0d78f5ea5d7002423552e9810e02247b6475390aa1d4a96fc06d1e9f02e47a7872aa5a320dc3b252ad8da21972178c6cf255905de36a86cf02ee4b7c17882cf25a20a84956c1eb04fd492636786cb080e0d2c1f842f1a5be3ec47e781db00c205dc14086d50d9e1b2c17880a501664ab47cf92cf1fee0a8416583f707e6402619d83f924910bc60bb82f11fee0b1436786cb05d60fca178d2df1f623f3c0ed817705021b5436782d505420b2c13f8029255e3e0404382f125ce03547cf88cb20110bc636782cb04fe009417884b3018d4b9e15780610d9e1b2c05c92bf0e8a0fe438d83f10f0a0cec11652dfa5be0144178809c917f22fc3c052e5835604e2924c2d9249208b2971c8550f014b4616286cf0d964b441f952e190ae1d8296fc17725ba0b1436786cb07e605dc96892dd8daa1b3c15282a925b70b2c96c42f182ee1b5436786cb017a0fcc17880dd054a0aa496cc1e504fd4b5e42a87e0a5a7215c3a152cf8d9e1b2c162840d07e505de0bb9008a57719fc339806700d20d7c95d4177a5663f8436786cb259e232c7cf81771fee101c1f8833b069a0d2c7b18fcf00be077c15a824f04aa)) (q (ReplayFast.packedGroup 6 0x204c3a480b909764082a02d2cf1fdd500e2a684c526165006262865927ea4ffc063806926d94fd6367827f004a4fd29ffcfef1fb20f0436a86d10d9e039c06e8f9708464ff679b82a516ef0a145bb53f58daa1b3c13d827f018e07949fa53fb804e031a9fcc4a520214fde262867b0ce61b2c36782d307ee195c1a9860aa7eb037415453f38d9e0b3413f802d0d9a132425453f18cae17ac96553e985624fa29f7c4c50cf619cc365932d059a4daa9f6c6591fd93d8e81b851d1ec54fae7ed854d26423f629f4c6591fa11d2e3a580b8a7cf0e3c137c62b093209ba9f2cf5f0a9a3d729d8d3b11faa0ae480c43d98dce0f629f1c0b90e8221543958070a7c3017409d53df88fe092480353dd831e4dcc7c053db8c56127a5a9c6cd0d961b9c2a68b52a7630adc9d85249a492400a137c26f0c72127224cc2b7071e005400b8185093209c29ecc47f0e37017438d52eba5d640ac25a9032a7af1d0405c4b7787f60e3c5bb53d5a76a0ac47ea53d381724c043a088550f324bf47ea82831f514f4625d8f76a6a702e41fd9352a79f4f3c15e82bf1f794f3e7e782bb20314f3636686cb1faa3f64373854d1d714f2e36586cf0dce0e3c3118d62a5974b2c11753c98c764ab2420c8591082199a9e3c2ef04f51cfe049873f0f114eb636686cb0d9e4eb41e183cb1a954f1636686cb0d9e323c6d483d119f14ef602e93bca7870e3c1e953c1a6ae1e729dfc05d00e94ef601b806ca777034415788c0a77317ac32b53b79fc24e747d853b5856e0ab47f253b38c5640b29d8c2bf1fc14ebe9968fd71fda3e5480782b701a64bf61fd82de9183017497e88130f1208b4009800711814bf602e87330eb64bf295ec4bf25794bce9798232a75b1b3436586cf19aa0f2463c53ab858a0fda9d4d2f70ec54e9e3a4826b0f2b204c3ca539d83ca4e723eec8450fb94e961608fb28fd71f2c3f553a38d9e0a5413d5323a64602e29d0c74301714e7e7e8838f1fc94e76367829304f94e6e02e80cb012601bc9ccd3570e754e5e0798138a72b0e3c135539389ca15e42a85391858a0fca9c7c08904d5270e4e180b8a707192c9bec67b0ce618129a6c3c907f94d26160827ea65b1b3c911532b90be1ee642c87b8a56b20dc3c952a78f2a1cfe409873e853b036c14e92b4a4fb4b3c7b7524790961f42911c1eb059209fa6e0ca11192f2a1408a89e2938720dc3a349258d261b02485c85f100b216440247b7a4fa1eda425c84d10951fd63a480b88f374b1c7b8478d90b21fd2178c3030645063e961818e84cb0b3432e418f84ca1b3c7b9890b031e0fe464b93492445063e0c782651ee6242c492879b1ede0ac436a86d11386107c1788f6d25d24cb41508f6b04a6077c776826d01a61e3492382d885e31b4436a879b04ca3dcc48589c30846107c1c182f10d960b347c08ab90d9a1b2c99549c38d9e270a485c2f10f363dbc1328f730562063c33f8673067608e47b5835b00c20db41b9890b059a3e046e08f67034e0fec06a8941257e12f47bb4dc19f021b34365934d254e4cac6e0534d9f021b34365922326571b9c90b8f7aa54f1b2c1e48ab8921701847b692e903be4cac56142f184ca1e6c0c782f112163daa178cf730daa1b2c36886cf05e24cb49538b7d17a60f245c3836d083d4a9e36a92a6a65b3dcc36a8925254f0a841228f709387325c68049258d961b3c9be8b7c92171e6c13286d50da2089c95383f9083e108c1b6838507061e6c7b782651ee60ac40c786cd0d9624944858ced269a1e0442a879905b2032406384c5242e3e043738f7a924b24943cd8f6f04ca3dcc158818f0daa1b2c36783d1067e2f4c4e18ee11ea2052c014827f1eda0a8499682151efe184476c49258f363dbc1328f730562063c36a86cf16fa24946408d61067e3d440a5802904fe3db4150932d042a3dfc3088d54a54f3dac3cd8f6f04ca3dcc158818f0daa1b3c9538f672706488c5be89271a020f2c640934d1ee21e141b988450f2209bc7b6827f03ca0aa406c81cea7074a9c7b382651ed61e6c7b78f73031e19fc3398c9706b60dcc9c180c9039d4e0e64b833b0562492c9a6c0610d9e2b0c116930f1ed94a9e1328f6b00c21e6c7b78f730562063c36586cf034e0fec06a8d011282370416c92bf07a21e7425988450f0a08cc9b686411f0109963cd826526c63dba132d37b0cfe19cc9638265269a4a9c1af5285880e3dc23cdc2f9031e1e6c928d37b0d961b3c1f9479b85de49447b9879b0d962f4c1e482f9170d49463cd867f0ce61b2c963925104920d8c9428c9705d64df65e983d116e9325e3658c9707860f446e04c978d9633b41e48c96a50b19ec3359251049e1794963867f0ce609241b18fa9202e4df494285d919bd4a163cd82d5060e4a141ca537d85f20bbc5c3528587fa4a143db5251a58e1e6c33f86730d960d7492882eb17a64df45ba52518cfe19cc1ae879b0d96494464b8dc126fb0f447fd52518cfe19cc1ae879b0d963fec1e483c319d91e6e36782ef16f9063e36586cf0f36063c9bd937c831f1e6c0c792230cd619fc33d86cf25863dcc7b8824f1ed217946aa81fd17f649441b38d0126930f2c640479ba5861e6a491d29906411e6e7b88f6f031e4d247b986cf05024e0c05e879b1ed20a0c1468f6d1e4209f400f809e8f37063c9a48f6f0d9e0a0412282531dda) (q (ReplayFast.packedGroup 6 0x1b3c24784971a4501d636686cb0966169c2d681ad00ba12d4975847d242e50047cb82c71fde0fec03a9359038909be13e82b7035a021c02e80b90e86215c3b0878f0fde12649d7826f20414ebe24c827d056e021c0d6805d01721d0442a87990782191c81593af27d240829d7d3ed26e24eba9f6c2d527d94fa636686470d9609f415b8087035a017405c8745108a1e143a188570f1e0e3c1e086d50da21b3c7e181df04e2125481593e9242e108c6938cf307962b0a9f4c2c727d240ac02e86cb27e14fa6265902a893309f415b8087035a017405c8745108a1f943a18857071e191c36686cb09324e0c2d5851308fa11a43c78087002e188c13853838986191a818c00900e109be1c782b7035a021c1374499a062126481982d1280140c613e82b7010e06b402e80b90e8a21143c284991f8e4c342fa90309e530b1c9b5449984fa0adc04381ad00ba02e43a288450fca1d0c42b878f0ec2191c24c8f2884fb191c3668fb104f94c463668fb1898e129213ec64726224bac7d882bf035a191c043805d01721d1442287e504fa4cb47ec8fd7085e3ca6261849380ba1b34365940484fb3ec415f81ad0c8e4fa42498f29035a021c15f805d01721d0442a87990e561b3c7f69383050209f40f293bd1f554e0e15f82da9e530afc04381ad00ba02e43a288450f0a1d0442a872b1e523f1c99b822f000e01b2794c08700ba02e43a288450fca1b34365842f1e524e0c06294058b56144ca0253838e822154395805d0d9e09fc0f28fa1006e11f40384f29885e017405c8745108a1f9436686cb0d9e17e423885130b56031413f81d92595124e043805d01721b3c160939d274609ec13f828103b23ca42499020a6f703a406344938e86215c38b874110aa1cdc043805d1f563cd401b84929e53021c02e80b90e86215c38b874110aa1cdc79480371f5a3f1c795842f26f53eb602e93829e531d0c42b87170e82215439b808700ba3eb4794842f00664dee9bd8092a7d30afc04381ad00ba02e43a288450fca3f647d98fd700ba1b34365842f0bf211c42899319898616aa7d8c647262240cc9758fe1265a0f049e781ad010e017405c87410e8a2154422872b0fca40ac217847d00ba1b3436586cf08d201c42898033006e16ac79e8fb1018a4c629dbc74110aa1cac9de93b6a62306b4043805d26224cb47eb941128121f94422874527d202e2988c659281a50449885417867e2302a08d40327de3f5aa01c4b52805503615882bb1f6d4c4626581ad010e017436580b90e8a21143f2878528123f5c98893b9859a4ee29fac2cd27e94c4602e86cf1f863f5c1669310a8131b3436584cb0b56144c02e9403085e501623e8468a8074fbc7ec53fb867e4d52323d3210c8d492681b9249057212f4043805d03be4e0e2fc92ca9ab7130425247a185864d7a323c7a10c8e40dc33d86730d9e40b49c180d101a6032c7cc8ff11e724b3c80993a31fb618ac1c790250c0a40d42f88d5aa7cf3f2481b867b0ce61b3c812860f279717e46ad53a385824e8a9c1c647205a4e0c9e59012a4933f2492492aca7971e8432392ad0d961b3c162940907e54e0e3d08647206e12e4043805d035a0afc05c874310ae1d843c787ef27064cb49f38fdaa7071e8432390370972021c0d6805d057e02e43a188570f1e3f249c18fdb0c560e3c0ef8270a707191c3d090370972021c0d6805d057e02e49c18ff1057e1b3c980828104fa07941478faea7071d0c42b87170e82215439b8647010e017436782c1274609ec13f8f390502076401984938e92024c249937b82f60062323d3210c8d4d7e36684c101d24fec25452bd8bea40e280cc17720311d2601980968c8f15349c1937b0a9a191c7ec87a126bd191e3d092bd010e06bc9c182ab00ba15341608fef01a64cb481982cb20221b9c99b80b90e92204c41c8646a7071e842a69033257a06bc043805d0d961b3ca068fd905724e0c9e5901107ee0ceca0280b90e861d1442b88450f1e1d5c3c294112805501606880d3280a3e5a9e5cfd90d961b3c1c786e71256031c07493fea7071e842a69033281a3f6415c92bd035e021c02e93cb017203440698f971fde4b3c808838f0dce408436586cf270640c42f88d5ea7971e842a69033281a3f6415c81af00ba1b2c3678745108a1d5c3c2941520220fdc19d93cb28223f1aa0ac749102620e481982b9257a1b9c81090330c8e17c48185413a06619ec33986cb0d9e504aa06c7a10a9a40cc95e81af010e503406980cb1fde4e8c79b537ba6f64042a09c60f266e357aa08c353272e4f92a01c2b90d961b3c7e3940320220fdc19d93caa8073f1c0ef82b9010e0e3ca01826aa81b0174367932d04fe3f1c0ec82bd266e4b2a9e5c05d15854d7e9e590328f431e84976c4c926151e863d0808700ba40b497682ab058e0b4416982cd1fe23f248098fdb01a6077c0d69025096a4b2c2fa9034a5db13143d0902d010e01ac36586cf0cb23fc49fa90351fb650340d692ed20264d7c1fb940f86a6097aa06c2ad0d96195c2f590252817034c25a93d8a813101c80147a18f4203142a681af010e1b342529408a03f11fc23c901ea8130b4416382ab1fde3f1c8189021280f034c25d85f527b1500e31982708f4315340d7808700ba1b2c3679403098a19649fa930b20223f647f783f301a60ab41fc82df0f42) (ReplayFast.packedGroup 6 0x9ac140828505063cae795932f1f4149263a288450f0a1d0442a879900ba2b0c986833b0bea0b7c9d690169ea72c0426293ef1ea63f540d6847d0ead2c060bb92ad160205dc16984c50d96195c36783f70cf619cc305834b1fc52c060bb92ad02ee3fb40bb8fe5035a4fbc7e8847d160140961c7833f18f13a2637385f91d712c06043805d02ee4ed405c874310ae1d843a088550e56098c0bc939f030a00140374757810e017405c8745108a1e143a188570ec21d0442a87990e5605e47d98fd500e200140038185045a0f0c16f44939fca1cdc7fb4177892601a4161817709664dea0bbc493058605dc0d68b01259e4dc49bf417789260b0c99680690d961b3c0bb8e8907ee0cec1a9937b010e01747eb863f057202e43a288450eae4f6a744c17709260b0c996806902f24dec3f7c4c31fae18fc80790250e6f1b3436586cf071e1b9c6a5463f898a40aa0bbc49305864cb40bc80870d9a1b2c36787ef07820fdc19d8353276219640bb8e8901e618fc92485ab0e6e144c15c9354a7631fbc24986cb05861b3c1fb835306764cb40bc84c502ee3a2431f84c3249118fe339867d0aee14ac31f4e898fde124c36582c30d9e0fdc1a9932d02f2021c02e8f5526be0ae47ae80b9274a4f7c3a1463f810e1b3436580f30a3a3a24745863f26a91fbe24982c30fde01a49bd47ef89264cb4043805d276e13149d880b90e86215c3f784c509264cb426193f0a76f124c161932d02f2021c02e84c5276202e43a188570fde4edc7ea901926be4e9480853b7810e017405c874310ae1e3c3b081790d9a1b3c9db838f1a8e0614009827ca76f124c161932d02f21b3436593b70dce4d7c75e86211fb14fc60bc8087206e3f6c99093a520594f6e9cb8f5aa74b10bc9ed5249a4923f6a9bfc1ad035e404a249c493261f1b3c162937ea5e71b2c16286cf07e6101c9678f8c9f574bcc05c4bbd856a2b0a249c179092603a47d584b317793eae24980e902f23eac80984c317793eae24980e902f206bc7d58bbd8cb2403c80c8fbd0d9a19ec33986cf0bf2183c4cc8eb71a8a031c1608fd505c6099c5de4fab89263ef4043805d09821314808900f279e406421785f901721d1442287e508d611fc80b449389261964323c6cd096612949754493a61e130c0d6808700ba19649e780b90e8a21143f2864709261d0442a87730e561b3436585a70b5a485c7ca81c1277a06547d5829d1e69191e36686cb0b56144c02e902b08fa191a987c1790d9a1b2c367930f0cb24fc47e48fcf0dce03a46a5899f018e0e3c9d253f1835a021c02e930f0cb24f3c9f880b8a7ef03a49e44b53832a2d4a9f8d3cf02f21b3433d86730d961b3c307938327e217e44cc8d451d720e3c9b6c6e726da3f6a9f8c74310ae1e3c0bc80870d9a1b3c9db838f03be09f46a3530f898a4f3c81881ad010e017405c8747106e20440bc867b0ce6183c9878fc91f9e145497a530f835a021c02e80b90e8a21143c280c502f21b3436586cf27e217e46a28eb9071e0f443738fdb261e08d29f8c1ad010e017405c81790d9a1b3c81b93b7098250541c786271a8d4fb63f193df90ae1fba9e4c2c1018d4f1e07280c6a7071b3436586cf204a40ac3738d4b133e0e3c7eb936d85824db29bcc05d01721d0442a872b00e2001c965536d8d9e09ec9b5c2f5018d4bd6373858ca06303140bc86cd0d961b3c812902b0dce352c1c793c71fad3cc67d993a31e55191e234846f085210bca029337206509be79893a31fa905e636586cf0c8e09bc0bc80c901a2034c24c93af058a0fcc20384c3257505e681893c902f21b2c9c186cf058a4fb2818c64704de406432c81791f3f406436582d30d9e0fcc36686d50da2485c9bc417984de05e480747a181724bd409d4179a70605e43d092ad0d9a191c36585ab04de021c339867d05a2195c39b85eb26e24bb4580852727ee3f949da9017281640423d0c1790f424ab224cc6cd0d9612623d0d3831ea61e8425a86cd04de4db416993f895830a145604f538cf619cc36582ab26d51e8623e86470d9a1b2c9c185ab0a26021c02e87a10fc302e43a0874510aa211439587e5206211a23d0c26f0c8e1b3436581a326da0b4c24cd2171f1d05e636686470d964e0c2d5826f010e017433986cf0cfa05e43d082c326e2196480c92eb0e6e0ae458080b90fc212648084b0182ea1b2c36781a31ea63e3c1a983f68fc310bc289805d0e8a21143f293df08d11cde99686cd0d9616ac33986cf0cfa3f5424cc3f706a6149a0bcd38304de191c043805d0932406425e93f109261f9442287450172068c0bc93711f2e3e3c162935e82f309bc9c18499203212f404393f100ba191c24987e5108a1d1405c817902fe068c3f088550e6e1b3c2468f9f1e7a00cc04a84951601124e25e86cd0d9616ac289805d092610a42179405266e11f423754058d9a12a29f8c6cb0d9e0aac9e793ed87e6101c07492bba576031a249c4bd092509be32386cd0d9609bc06893ed242e3e529f6c64704de034406580d3275e3cf41c780c927064fa49908f9ea7d301a416180c69f3f1b3433d86730d961b3c24c860f242e3e5c7cf8f870c564f2a9d7c6cd0d96485c7c54f3d8d9a1b2c90b8f8927463c92794cfe127463cf224cc67b0ce61b2c794427d8c6609aa137c6472622191c1378075204209f4137838f091f)))) (q (q (ReplayFast.packedGroup 6 0x12f405c874110aa1cac260940508663dd401c847900dd01c6366878900ea017436588cb014a02d40bc84c70b5650147988513085210cc9638f751eee407c01c871500e1232e2c4940d00ea232c7f68f771f86034c9638f3c919716243c486cd0d9e232c111c1910056088a465d40d0f0201d402e8f811ede3dac99884bd01a61304a0284331eea11e49bc8721001e08ba3c0c07500ba13249f99405005610cc9578f751ede3ddc7b58f6d007211e406980710e5621543c088cb26191e263c48f3b1eb64cb49618b00837f0fec0df4f5b9e7616249e792c325d601d436686cb1f023de47b58f5b034e05e490b8f669eb717e404580751ede034c9ec8f7e9e7713142c492c31e753cf6a0b8f5a9e7701d47bc807527ea3db4313818e9e6301d436686730d9619f40bc8eb78a4e16aa31fd3b527aa3f422c4c075031e1b3436786590c7e3dcc80c81910056162431582232021162631f858905823f5231fc6590c7e4cb416192c31d6d18fe31f8789a58601d47bb463f8cb24f3c31f807500ba1b3436586cf1e6216ac2898f3b095200b40158429255e3e047b59331097a11c43f488130f124d2403a805d261a3db279dc63f0d9a1b2c79885ab0a2619649e786730cfa3cec96385269e774bac03a805d1f023dac7bc8b010bf210bc9ce84711ed21fa40ed88130f1208ba798d3210cb218fc96186730cf6183c03a86cb1f023dac7bd8b0101d21b9c2fc82c1137a031a580c07527b918fe31f80c5018619649968eb7258e1b34367819100524df45804f2981124d5275bc075031e3e049af93728c7f01d426180c5031e1b343678eb70c7e3ddc0c8802904fe3f5c315935f20413ade062935f00ea05e432c93cf258612cc0628075031e1b3c7c08f6b1ef24dcc04593a304fe3c840ec80cb1f5935067f085f91f6533a6373833f19d12c0633f8673048209241ae48cb8bea3dfa38ac4690d8b4b5c395458980ea1b343678f731faa124e982819082f306c40da8f5f258e3dea03ac07501920344069817909263e2c95682d3098a232c95d449382f201d406892f282f301d406980d102f2162438a86c5275e124c7f846c58e2a05e42c486cd0cf619cc58082c326be1b1480c9011201e18ac80b86050be23ada362c17900ea2c04161935f0e2a032436686cf071e351c9f484c30d8a1cdc9d946c582f2162458086cf0d9a19ac33d86730da2090c12485e5207218143628d431a8a18446a44b018e2a05e42c48b0120324c84808862b1a733ef480c86cd0cf619cc307900f0bf23ada580c6cf0d9a05e438a838f0b121b2c6a58d470cf619cc3078d450c7a3f3c95e902a8eaf4af47e7471582f201d4069858901a21b343658715275e3f947fb8fd11fe24cb43738fb70eae4c0c75c475780ea034c38a85891fa24cb433d86730c0d1c560bc807501961624068867b0ce63ca479e826f0e2a01a499682c31fb64d7c9bd87ef1fbe18142f893cc8e2b01d40658f3101a23cf42c48f2902f21c543ab9382923b0b9c06347578d9a19ec33986cb0bf2183c4cc936d1d711c560bc85890d9a19ec33986cb0c1e40c42fc8eb90e2a1b9c23f90348e2b1b342678df48b1301d406981790daa1b3436886cf098a19645808fe5071e16246a04647a5c21f8a2c4c4c50cb201d40698b011fca0e3c36781790d9a032448e80c705a203447c5867f0ce60d8c1ad836d02ef05740e7407582ee4ab403a8757096605dc36586cf0c760b4c1f983f70cae0fe419d858925da08f41e080b71f3e191c38a93611f91191e7f784b71fe1162631d83c11e6a4bb47ec84b71f3e3f6a248c3fb19f101d63ab86471e761d5c03a82d125da124480784b52021124697681790d9a1b3c1c794011a8e124468e407580ea403c03a92491e7605dc0bc86d50d9a1b2c36886cf071e162490b842319f20fec7ca45898b121b3c36681791e760e3c92481770daa1b4469c8d41a6de107c1c18a349a730e3c36781790d9a19fc339835b06da0dcc67c83fb1f32039c0e745898eae12cc9858f3b071e1b3c0bc86cd0d96352c3ab85811a82162469c84b70aee098c0bb86d50da24ffc9c2936f0846072c51a53858da619fc33986d106c60d6c0a3836d2623073c2df40758eae12cc36684b527f21d5c25d84b5270a4c4403a5385a64240b29bfc28516f549260bb92491fd94dbe9d693c4a4931d5c0bb84b509763fbc9888ff09e771d5c79d86469f430fec9e24f5386e60d6a79dc75702ee3cd47eb84bb28064c447ed4f3589664fd2580d3f51fa11d5e0bb92ad0eae1b2c36782d307ee131432b823d16013cae16983f706760fcc1fc871580ba1c52580d36f0eaf3cac7d0808700ba2c040bb8757265a4f5405c874310ae1e3c3b086cb05a23d4c79a84c50cae17ac80793d9202d3cd6168806902f2021c365838f030a004c1358285098a4bb432b80c7280217ac06e8f3b28163cd27a9c2d1265a1b2c26286570bd63f5c9ec8fde8eaf1d5c795c17725591d5e7d081771ea61d5c9da900f010e017405c874310ae1e3c3b08b0102f21b3436586cf071e352c0c2801304d60a0414282831e56017405c8745108a1e143a088550f324e123abc4c502ee1d5c9fa8fd48eaf3e842628b0102ee0ac49fa8757090e3f7a7d0c1ad034612649bf4f539ea605dc9da8b0102f2021c02e80b90e86215c3b0878f24923ef41c781850026) (q (ReplayFast.packedGroup 6 0x1b5436686cf054a1d1c3ab8285019e2dec4588b7d0a9a125c7e480b903be4e9a3a3c0710d9a1b3c90e937f1dc91cde1c780e70d9a1b2c90b80710daa1b3c77f8ff10a9a1d0412982a11f4a2dec14492cd1e5d124607386cd0d96485ca0681ad00e21b5477d8fd11f663f6c03084b70a9a1d042488047138512460388efb02ce1b3436592171fb6039c0438f2d019e02e43a38837102207442d6858b0a2a3f5a0e1c0e10daa1b3436886cf0846070c7d98fb71f0e07d61c788ca83871b4436a80e108461314a0680870d9a1b2c36780610922169c2d585ad0f0203740e1838f03be2bec58081f5157a2c3439b87ef05ae3e341358791108a1e141168b1387962dfc12982a0961b12d47ca4b0180e21b343678ef111970fec68088cb19f12bee0708491281a1b4436a8423098a1b3436585a70b5a1e0406e80711dfe011c7f189c384a60a8404f47ef8d9e270a39bc1df071e01840d680870e6d070e36684c50d96169c2d685ab0da21b54211940d00e21b3c77d8fd11f120fec06a81f50386270a0fac04700ca19fc33d86730cfa1d049b783630292051c250843d04a607d20e1c1ad010e05f40e18779106e1d1ca0880b88f0301840d680870daa1b3c15287ef071e077c3c08afb16023c9414280cf16fa09ac24b92d296030e3c57d8abd8d9e0fec4e1cd01119712546794781871e01c43678eff1f163cbc0ca8abd05121e047d247ef835a021c3668fd11e5a3e240ca80cf07f6070c5898b0d0ef2125c4e147458e8e02e2248c0610da21b540708423281a06b404386cf09221fbc3a2838f1602232c2a68f9907f60354680849701721d0c42b87610f1e01d41418faf04a6400a465c0470da21b54211866b0d9a19fc33d86730d9e1d049b78cf906c60fec0af84a104a6179c7c98f8511963e72580c0470cd61b3433f867b0ce61b3c7f8854d0e824dbc1b1815f0942094c7f485e71f4a3fd4465c5db1a851d1636886d5084650340d680871fa23e247ed93eb01aa3e8425b80b906761d14422878526251fbe36a86cf054a1fbc1c788cb15f615347cc8b771e712bee36686cf19f22dec1fd82851e49232e36686cf1f163cbc7f881950a9a2bea3f7c6cd1fa23cb47c48fdb032a0fec2a68b0c892301c436686cf1df63bfc778921d071e12423cdc0df25991e061298fe28e6f1cdc05c47578daa0a9436686cf1e5e3ce42a68b7b1f46094c3a0c6d50cfe19cc368835b083e4dba39bc74310ae1e3c135826f85024b320fac1f5005d088e0388f19243a3c4c77887371df64e8c5a98ee481c30384038822281c30384131875704de4e747d4803d1f7a018432c93892032404404393cf0d9e0b0413f81d9201e10bc2fc87411eae03cc0d580190e2e215c3a187e301724c1c066849920251d060388f0701c21b3c160827f004a1f943a047578d9e0384160827f004a1f9433f86730f360d8c32c867b0c1e1b2c3ab8fc71eba40cc99b8ce920591d5e36780e1058209ec32c86730f3619fc1b187570e2a1e023abc6730cf6183c36687571f9e3f0c7e48fcd0a9a17c466747578cfa19cc29586cd0eae333c66190291ec640aa3abc54d206e40a43ab479b8d9e0384160827f004a1e6c3f2c0e925a91e6e32c86cf01c20b0413f87410ce619ec30780710d9a1b2c77c8f191e1a48747448f128f030bac9b747418052009433f86730cfa09541ad852102a5025e99180968e2b15349f2833f1f91038603880e10e2a3c1a070c6730cb219ec307878127ba19fc07083630d9e0e3c3a08fc71eba40cc99b833f18fd1d063c0865927ba03843a084c30f131b3433986cb0cfa3ada3c0c6590cfe19cc07083631faa3f647d98f55067e3f8433d86731fae183c6a087578c42339238ac2551ff5162633f867306c601c436686cf1df23bac783921d204903862c4865927ba1d5c38a80e100ce24723a0c38f0d961b3c3a0862b1ac61b9c9f347418ce619ec307902b206e15343a047578b1219642618757202240b4819838f0dce504a3abc757202640dc1c7862b27cd1d5e339867b0c1e15343f787411a7218ac80c47418d9a1b3c1c787370eae351238ac0710cf619cc3678ef91e0e3c3c78c838f0c56183c9e58f0c8c7f1e3c0388ef91e0e077c1c7862704e116260388efb04aa3f4a111ceed04aa3dc203ac26b0026077c0c28fc70a9a3f22038d2c300e218fc96187152586088c2c480a5016601c403a805d0d961b3c7b58f6f0e824acc165827f05020fcc1fb81d920111d0603a8589014a02cc03886cb0d9e2c047958f6c8b134b0c038863f2586162438ac22300ea3dac7b782af0f024ab22c4d2c300e2162431fc6cb0d9e0b3c1fb834b00ea3dc22c4c5892586034c068807100ea49f47b345898b124b0c36780710d960aac1f980751ed60abc9428f6e8b134b0c1118071078201d47b78f791ed6162425b84b91f3e3dea2c4c0751ef2022c038805d0d961b3c05c92e70e8a2c047b6884505a61e1499983f6844701c403a867f0ce61b2c36782c507e60fdc203879b06bd01c603a93810b1201d436686cb0f1201c4996863f25da088c0d38179098e169c79892c70b6e3d9a111c6cd00ea1b3c38a82231eed1c5638a92c300ea017436686cb1ede3d449748f8101a612f405c8745108a1f942609405085210cc7ba847908d2144c28e85ab1ef51c5603a805d258e3dbc9748f8101a6) (ReplayFast.packedGroup 6 0x22c24e446980c611a2238c06308e111be031846e84630184118423580c208d2119c0610465050602f81408277017c09d413d80be04f209fc05f027d04e602f81388937022c24d4095810a0252138c08904e1127e045849e8c7f1a2431f4827909a210a3d8c84d0f611dae42c876a8e33211438c481d908a209a3bec8450ef91d4642287508fdb21549eb47d790aa1fb23eac7d70fa91f063eb87c08f571f5c3d547718fae1dc240dc81d1035202e40e880a8ff320743fc476f903a1dba415c83d1061208e41e88228ccf217433347cb8f9620ea414c7cb105520563e5881490031f2c40047df8f961f7a409c8131071204640988288eff204c3bf47fd906e20423edc8370ff91de641b87788e2f215c38b477b90ae1f6a38ec8570ef5199e41f866680331c7400c47198e32006238bc717003122c60308bbc8fdf03cc02f92e48e5f068c39747c98d5249aa0f7c6ab03dd1ed636587b48d931a24364432980aa0ca23e2c6892461179634585e4866b1a3c19a43378d1e0cda120c06904811bfe36586fe8df71b2c37d43ab8d9e0eaa37cc6cb0df11bf636586fc8a171a3428545678d9a159a2b4c6cd0ad115ae366856a8acb1b342b2415180ce05420a9c06702a5020e0328082829f019c0a7414d80ce05322f4c68b0bd1179e34585e68a231a34288450d8d1a1432284c68d0a11143e346850e86671a3c19943398d1e0ce2198c68f06611b1e34486c687631b3c1d843ad8d9e0eb21d4c6cf075115b6366856c845f1234117479b8d524a2a3c9c68f24751e3e03492068f0b01c4789478180e23c3a3b2c0711e191d860388efe8ebf01c477c475780e23baa3a3c0711dd91d0e0388f168e830b4c9b4414b80ce05740a5473f850a0b6a39bc06702aa2ed2397c08701de064c0c0471580ce052a361c72f108a1e7416f466b81a64cf231fc6ab0d850b7615880d505b9162697d878e894306b4030833f272d12662db923285bb0fec16e4497a5ee1f1a248d2b50ec9123e40987c8883b0aec03081ad2786107456144258db21b8420f441d8f0a21143e3426b884a1b6c20e422fa61e01d20fac8550ebd070e15780cf15860a1439f41798056118a03ad2c300e9027e0388f0280eb01c403a809f1dda09347b8409f80ea01c40bc809f00ea4cb436a86cd0d9607d411781c3049a091c1509001242e0e3c36686cf1fc6400c2a68b7b05063e9a0e1c22f071e07d404f8075265a01c413581c3048a3c0a0e1c0711dfe1b5436686cf1dea0a840e1426b80e248aa117c075265a01c477d824d1fa507d603a824b03e9088e016846283eb01c41248f02813f027c03a807102f33c1c1268ffa813f1b4436a8179084601d4996807103ea3c3c7cb809f265a1b549ae8247054107d60bc92ad00ea05e436886d5084607d416884c501c601a406341f5a65a01c436686cf1df63bfc0fa8ef082f305e403a82c300d21f920bcc07500e205e41258f0682f301d4038817904963c3a0bcc0750cb2092c11140e1a5a609c203ac6cd0d9608bc90b822f00ea3de404580e1255a3dcc2488f711ed63dbc2628f7b27a205e40388eed281a059c1298f69091e033c790804704d5123e0ed80610d964b2c98085eb0506123c32b44919ed63dec0388eed0daa19ac33d86730da219f420f816704a609bc7b48f750bce3dfc2ed8f770a42182c2fa85151d2d123e1668f6c845f01d47bc80e11ee650347b78f671ee63dac11784b51eed08be04580d5034e01849a9407581c201d4808822f255a06dc24c90130a9a3fec0388f070cd619ec0b3825304de40342f393ef1f523f9436a86cd1faa0a841418bbb0bb6405a137c04d094108be03a80e120224ab47fd8fe51f1e3ef4137822f096a403a117c0711e0e094c7d481db099603540d182af00c2021c36592cb277208ba13ec2cd0cad08be0d1808701aa0abc0308071045e3c1a137cf8f0346021c80984b7098a4fd40388f071fca035403082af045f094c9e941c385062dea03ac0e100ea4ab205cc061045d01d607086d50d9e01d4166827b04fe00940f282a9017203649b440b981c201d436a82cd0d9e09ec13f81e5055200941408f35281a06b404381c3017201c477c8ef1269601841fd92be838701c477f80b981ae4da203ac0e1281a06b404380710daa01d47878fc71fb201840ef838f038602e43cd82a104a64002135c0df00ca020c26981d681733f647f786d50d9a1b2c36782a51e6e0a140678b7b04d62dfc3c788570e8602e42c292172059070e7ec838f1f8e077c7f7940d035a021c36a86cd0d961b4436784231f2e0fec06a8d010386132c2d385ad038a1de441b879304f9070e36686cf19f21b2c68286d30da240b42be85bf19f5027e7ec8fef0daa1b3c9fe407581c21b5436686cb0386485c07384910e6e125c04f804700ea270c3a040758e6e0e3c07386cd0d96485ca0681ad010e1b54367854d1f92018403a88570e861e0c3e2848f017209bc2c482d720062c4c5614589871e1fba137c0650d9a1b2c90b940d035a1b5433986d10cfa0fe420f93c302ce0cec958871480eb021c3b0878f04de01d204fc0e70d9a1b2c90b80e1281a021c0388ef90b12487403081df0e8218fc0ae88570f061f1404f933326dd027e033838f035a021c1fc93c30676052c00e80eb030a1d9441b879304d60a0404f4497871e0384a0681ad010e))) (q (ReplayFast.packedGroup 6 0x113e2278457005d05e600e8178a76f0f2c1ff53b5a0de46ac23c91aca76746848d7862b23694ec61088338a75f114c24553ad8aee16c29d3c08104c11ed635787b4a74b072c21353a38102122a9cfc2190bc94e7688290f9032a42c28e0c6b50a4d468e42487a5271944ee1338495238244ec19f91a2a7371c1c37e537f8aee1542934c7092705441e1c493829f9f12d47e750fb860e1a649cd50d3a1f64dfc883819721a5456e9348860a1f743ec8ad539b872a49a43dd50338d1e40ca9ccc5970b7d4e5e2be8550a72b13cc2b54749806601bc9cc8748a7131a641838323161a0d129c2c699060e0f0c93d53838d561b1a9c0c82710c14b361dd92cc8e1b1c3436350fba1f60664865537f83260654859537d8d621bf20f8c1f103e61a1a24fc4b5085e11c49f6849ea6f312e421785f908e14dd62fc846ea6e703cc3d0536f811612dc3f6536d819e035481f420183b608029b5c3a703114d8634d86eaa6bf0b1420683ee87230e444205353a1d200ec88f53498096020a9a1c70f0cb9216e42d8846a67b019c29453379f5a11a2485c90b0aa14cce4008734a2230abc1599110a54f165c0e947cb850a4a9a3cbc7cb0f2d4cc602a8130a54f024c953938ea6471c2c3715321817a073a98bc1ab01e6060277fc0431dfd4c5616580c6a62714042a1474f890614043a7806ea61f03b407990a48e9f1d3c08c530d8e2e1cb2985c7cf07fd1e8602f87a0a60f016401753058e0a1be2981c59707e14bf62e692fb8d6e1a1a2c4c2ad05b216249c752f5897a17c423552f381fe054a976c3a705960fba975c3a704ed4b9e93187d0a5cb0f6c18883a8a5a70e0419952cd85d6109a3e2c3850f894b2e1088330a593049c1bd8332a58f1c3437152bf8ae61b8a95ec5730a114aee356928c826b13cc2b3412f826a007409752b58a124ace34085e2a5630b2c1fa44658d124ac21c3c70d070e1b1a22dc45b00421192958c7090dc54a16219845ca4fb49ac929c6750bc9492e34185e6a493178c33a926aa47715c4276850a8aaf160c2ab523989da143a919c3c9072d48c610f8336a4571ae41ae52258e220be432e521d85f209aa90bc453240f13ac28651c988a6144281cc30107960d1221ac6810bca178c02c843508b940de2b9903589d6142a819c3b90dc540c61848334a05b0ee4199502b8f76498c17850298d72051c1ae50258e1e1b8a810c6b9028e149280fc4530bc540662be8552a02f1c44964501385960fca808c7110dc5403e2e585c9005d40362768564a0131a2c371500385c64daa800c3b70dc53fee32880c69fef491c1ff49b9822a067a4b4c9b90c6225a27fad34f0ed13fc618183989fdf0b347f6c1e504f13fa6175841e9fcb021c0428fe3837a06727f0c4c31fbf13640634fdb89c215527ecc2cb074e0fda7ebc0610fd24c6c955931f001e02e27eac08b09721fb27e9c0d9018d3f46029809c9a83039c6a04fcf885e11fc7d74fcd81ce4b527e4c05f0a3a20fc91f81409f8f066404943d385620fec1e94fc38072034c242806e9f7b0ac41fd87f5091e0f4a7dbc4ad007e025a7d9c03908f23ebe2358fad8d8a01ba7d5c47d090647227d4c04701393e9e011818a9f4b03fc0c44fa38abe48327d0c7c50d9207527cfc1590e293e761b981529f3306c419f81389f2f13cc2b7858f0ac93e560b987149f2703e40c44f8f8312063408385649f1b4c543ad4f8b881a075a7c4c5d10d0d3e1e07281ce81c3022415b838f01c13e1619f80ed11621d6409c4f7f96ee11727bdc4eb0a113dd628b813a9ee716643828f718c9e1be27b7c6750d8d3da618483309ecf16dc0eb441188221b8a7b1c6b10e0a165c37e4f5f80de3d769cc80949eb7015407b832d1eaf05640954f55880e0fba77ac2b503be0224030931f0fea4d6c3ca8ef49ea3019c0634f3d8cb61b8a79dc0c509b53ce638386fa9e6f0b143f2477d83ba09b43be8202803307043bc80189e6b10ac2344f3181ee054a797c0670e810d5e1ab83510d0d3cb616992388e771d4439d4f2b86060e4a792c3210f4a1f3c1fe4f21827648f400c4f1981ba027278bc02d08bd3c4e15785f3249602e2787c13b0ea61d32786c51d02813c1e01482249e070b4c32e4eff8a02046277dc13b2752060a6a2cd4507dd3be619d93549deb08b4138833b1de30e341f74eed8dee16aa775c1e904493b96347868907153ade33387a29d131bdc1f94d6387e20fbc3588d4585a61be26a0c5b703a934e635886f89a031bdc16983f499f700a40808333044933e616980c699d31d4c3f74ce5871a0fe41f74ccfa6ae01b25ded3150e652ed607381d096f71f541ff4b77886e10d43434b538e024892589c7050d62165c37c4b0d8f5a1e8a580c2ad050607749a1826c95f71c24913477d8efa1e4239cc0e709b50d86067873901250d661ac867906c12b0e1198abda62e11aa0e1c0850385025e04280969387018496548cb80c23eaa42ec69926e92166045940a90af0abca03472180c61c8242ac0892729213615892fc908b022c9d24843897e4bd241fc4b7260d20f6042939a907706949f04839834a4eea3a4c0850e9120de038921c90631b3c929406d80ba01b2039c05d00e501be02e806e8303021c0c0422d80c208b2136c08904d9060e0438182830b021c0c2446d80c611b2235c06308d5024e0428092893b) (q (ReplayFast.packedGroup 6 0x16bc4c350278aee4cf4811c0650a2a11ec4c385af20d93cf60328ef5a10611ec84347898f121b5ca328f3c9d1301c403380650a2a11ec4c7899120b224944d2884906fa0dcc3d288df24e22402464c483090e47ca3c4c4730f121184a3488bd88fa22b6241901a8f13519437144a18a2e261a038c4a108fa01c2306c02300360ef409544b983be270a202c2b5264d01c625094450942121c24194610c1a1e242db85b30e1e01c4033919922a247cc81380d1034a22b437184b923da41242028593243247e225cc06722a206940688069289a46e2202c0692372030420283ef1a020e6c8ff91c3097218ac77a48ad80ce45440d280d100d246e419d8839239a019c8a88069237219648ff82bd1181228e29b852f13011e26387807108e64764811848323e2519c3c485be90b706c4a0b481990b624923c4c6e30657058c011801b065604aa250c60d28c2415c034806700ca16d42db84a1210641bc829817108f626942cb9383110a220c34989250a7a211c43b920f28961ba42fc887e8943518430690570b6e1e2440c847300d201940138023003622f423d84811e1641c4835909128da117c821921f09421964304909b0be6259c4518091032a232483083b7031112863c480651e16487c19585b720d601a4838806720aa16d4011801b0cba4dcc831946b042a12848308189074204ac1ce907706e64234142833f11591286066806500ce41540d2806920e203040ca81c10eee1dd497b92e109424c5c846838d1d11418e0349450917b22f4032946d208922f6034806520ea0194a3790990f1211cc230921f010a16dc033806500b641648368519034a033445e865921420af425e85f928ad22f603285b720da033403390590a32008c83f906328e641e414288bd0b1e062c90c909ca8e703040128278a0c701942db906d019a019c82c8519076e3e4c831909d032a48642c78898a8e30a34980546f80ca425684c84752129515e3d09457002a11c2a36c0bb00360272a34c0651e133c2c23a8f08a6e70194a34509d80d2019c032847b20b241d4836909d20c6146415781a5011612d49b947898186019c3c4546b865a008c00d8383025551a683f847b20f5424e03294650ec11186013801b0d1a1a2c230505788e60194842909708ea424ca33870f20ad519e013801b0a0e117282bd057267a16fc0b18878a8cb030c0328027280a08be1178780a8c71e94938546188e6516e06180bb09b51836a2d80650c1a413aa2dc47d28b5517e355945d8e1649aaa2dc06520a311ec82854598cce211a4d2c51910f1268e4d1862f1349515e3f3931b247a4c7c006813a903316b430d80c300ce14fc29c85331302263c29494390b4e48ec30d806700ca14fc40c8883036e05c41c1944e903314fc29c8533110626044c7812723c223b435c890d0b62206493854558b8e1792a29c6810cea149aa28c06504b5513e45381bd1285513615d9416a8971ad48f054498e224f4aa23c47d0c1944ae3d283268c1b121c89546098c1a19d43045445890e11f48ed5443802211c239dc1990e754336866915d032e4352866c19903264332a20c6930dd150fe0ed9412a83b1abca0e543d87924a72a1dc42f093541260609048a8731ac48f05049880a0fd281fd03d209240ec0ca9046a07b40f481f819720b540f60cc819320791cee04a873b023150de3d382f08e1b2d4c3864faf802e001c7d7543587122bea792c3011e493ece2158fb2a85f3adc190461b8c3644e689c942f2863030c03385a92862169aa16c87b10ea14cc43c51e180ce45562758526a273030c355942c8c3750d48f0943728720e2482b8067229e11f405d81d7226a0344033914f00d244e435e93bf22aa1ccc2fa88110c3550e61c291e0a86f47841c294350a3250dc43d88730176075c8cb81bd10d150de1c491e0a0af019c03290570a32425aa1ac0670a5247841c48878a8671a9ca17c70124d54786a1780670a5201a48ec91432362146494686a9131617d48f0542f8186019ca1787010b52169c355943189e6149aa17c0c30d8e4e0ca16c6a70b5150ae11a8759028150a605d81d0a84f196412f470d818201a403383590d5a0d7c386831107e550961e5927f28470ff4a10c7d510cd507e0fb82d504b520669318818a83b01a4324860ca8370ecc21154198b8e182aa0ac469001201ba1e9c1a707a5504e15789c28e431c8405c527b835606b493d541184fe09e4188940d876e0eaa1d2c3a50311502e215847508d150260ed9407857a02e2a01c04701ae020a3f8c7dd0fe13dc63818f70a80302fc05e86f70cad1f2e35986fa8ecf1c643c8826c8abf157c0c8473d87be16740c84181871e0a1439e8181000a004c3e5473d8ece4b443ca873d10aa001c04953ff8a9a06121ecc1b5057e0f623e5c2ad0f954ff60d580f302814fe621d868682ab05540a653f5856a08d29f8c1eb04f14fbe0d881409df706ac07981931df54fae34393e7899210ec25153e58b2e4f862758520a7af4f5c3df52e587664b92506ca0d13be4f7608a8a80a7b7019c03281cb02d521be4348877022a21ba9ebc80b0aa14f562a88803900606729e9c6cf07661b8a9e8c649279f1abc37c53cd89d64f2e35c8686a4871c4c921539b8d660f8c9cd53c589e614aa9e1c5c70bc54a162f285e300b24a129ddc6b90a414ee61878121066d) (ReplayFast.packedGroup 6 0x3e2e0728f8a9f8f03bc81248c988fa23227c0c1af27fd3de634693cc840300dc1004f77897a4dd27b6c2c5278d3dae38293989df300ec7e3455789ca155a42ac2b710a9213606a884c908b12d44224843836a210a41fc063107d20f6019883c82d340dc0b4409580760252418c6b127c91e26069936c8f0b0ee49644781879649fa3b2c0d901391d7e1d988308eaf021c0458f791eee02247b6932d1ed64fcc7c0867b0ce644923a3c6cf004a030413f8023255e4ba403380650eae1d1c0798765004e1b3406184a90f0212d484980690ebe0abc36587890f0a16ac28981ab00ea4ce49a58ef907ed428638390a087370b2c1cd51b78e164e0a8bfc70327a1453e0278f18924344e4490514b8bf21c8289cc08701123fc2898c4cb059a031a892c5f90c1e25a2876c679075143ae188835aa1c34eec39b50df8d5249ba862c67724d542861f187ca8fc31f840018011266d3ce63588f38a13b1a0c305509b81a61c8284bc68506bd4246215846ca10b05447988172a10303740504faf85060b72390cfaf0e4141fe26586f70b4d41e60ef93f4a0ef1ac4279859d0a4141d62ce8134a0e31c1437e506180aa04ca82ac115140214f4509505393ae274c29e89e4a09f15cc285504d8d421a5c34e8ede963f306c6ed8115163d157e083855e9f53035c7d45049809203dc0ab812ca07b13b42b34fab8b9e00ba0f5c1eb24bd3e9e0f8827e8e7b0e9c165834d01fe054c1f78fd9032213cc39e86b10a413e7e26385610b4d3e6607b83491f3d3dd60f182409eb34454825825122153cce9d481849e1f1c743c149a583a2490c0e74977934a25dc29a8972934b14ec2988986915b170c30894590d81228e43d80670a5a14ec43c8883227214a2038c5f9280d016e02d807108fa019c032847b20b1216e2b0818a87370e6c92a466b834a03543d045bd86764bb2038c07108fa016a2dac38d031105a60338529018648eca1c85a680e301c402d847b0a3205a4085806900ce16d40db866b28c216f42dd85b727b64cf449c8389131e14f44b9850b0cee1a1442d83ff07820d8c37e89010796264242dc7d110961b04492869513224f444c5466b80ce21e429485770b6e19aa2dac5190216019c032816b10f214a42bb866b0b1e51b47d385b48cd721ec30d853f110516d6032903d10d10cf605d81ce82d3019402d81690679118628c813a82d3511402d8071021611cc06180bb00ce0194013801b09b6117481b81690b6e05bc842851510f105a60328067288a414c02d8071021605a44d243418366147409d405b80e2019c02d914111460194085816f285216dc99e8f0f23b1016e45185b500e23ccc1a0885b114601c42da846101da034c085847300d2016c7ac8487237247e4157866b0e561d4c7cc91ed0812350445691fa9eb3009c00d8ef5a43248ec22e48ad83664dba230c06708c1216e45185b500e23ccc456840900d2019c7d580d30906452c8db91e5055e216a456cf331f5622b403480670906452c8db80ed0cd61cac3a9922900ce452c03491b71f3247940328765244216dc77a91f122fe06bc7ba4f33821611cc06180bb004e006c46484db08ba117c2dd850b0d02333e12785e4914716d445184872331228e0338023199e06940d181a7226245144518ccf034a019c0d4914f1eb201943b2921f28c1333e23980c30176136c2da807101a200d47998ccf0eed3cce2d685b500e203440348067004607040cc946d21be433486281891e660e741d090eb1f0a4382799c07128da06640858067218a3ccc0328765243e43b40b5933d1e1f145c43c45b580e216d478740958332033404a50278d720d8a787c06508e6009c00d8f0f09fa140422e90909e1f019408590271e1e51b48214f0f80ca019c82a80ed1f4e41840d58f0f2049409e033923b12e614a42bb858f0c3625dc29f8980a04b00ec0cb8118a0471d443b14ef58046228e1ce81888b6b228c038810b1dea0194033905502d6145c29b852f212e220c43b85b50b6649ac33b850a8e7700ec066873a9deb019403390550b6e145c84b48a380ca019c82a85170a6614dc30d89a8906f01a435a860a8f1315dc061806700ca009c011867d0ce61b343ab9405255e14ac28e88371309106619f88388823162c40a875c86571064208407188e6030c05d802700360cac038878908ba15cc26d478980ca0cf4841848323a90cf623e8475210101c619580710aee4cf42398027003651842b9845d0046006c19e8133025a0e0445189730a7a263a19ec065067a413c2419124867b11f423a904c86570cac23e832b00d20cf424391b8867b0cac033833d08c3121c8a8433d8f120cac19e8341890e473219ec2af0656034c03881b308c215dc99e88c106820cf4243851710f20e241be898f2676237a744c0d3055e1fb43d0872b000a01b2230d4450657019477a902700e215dc99e8473065650b40b1902300ce0194824432b80e215dc813832b267a11cc032907108c2409423d87430dc61c143858e88a04b11cc838846100ca1d94812507180ca51bc82bc47b09024242828c6810bcd0cae36d832b0b7d409e03290269e7b1c4c37184130b7d1e2603287891e7a409e828904e9e7b511c3c4c0710f123cf4a2286db0aee11cc06180bb065616fc26d4f3d8db615dc99e806700ca3cf419585bf204e412682a906b0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c46df456397a218e4728455d8c6218bc3198ba08ab72db431c8c2e80a3014404e43af876e1b3c2ad94f9075e11942ae83ad248a0c442b1944b0946009c80180c701ba0a922b1d4f90ac60fd21d7c835076e156ca7c86cf075e501c9e694cf0c62386429a90771c290ebe41a83b70ab653e41d78563285239fca6c90ed1cb550a641a855b285151ae3188d78a8530edca618ecb8c6218bc70d4835876e156ca7c86cf106a1c0ca609429280e53c4a358ecb022a53ec5b0546f85aa0a82765d4fb28de3b2aa7dc5310a7641dc74854f18d9e0edc2ad94f9106a53c4a03c56f280e128c0138fdea9e3156c1db94c329de14eca7a48358ab653eca7883b70ac653e41d79501106a19c434583a907ea53f4a7955019d9614c474890eda77643b2a7fc6311af953c61db855b0ac653e41d794f1106a19c434583a907ea53bca7ec5310a7a4eec26084d309b2253406354f1876e156ca7850ed8a420fd487654fb876e156c2d694f1a98653c2a7cc0bd018a0b8c25182a5004202722b1c2f329d90ebe3428563075d530e17794c2a8db0f2ca3654f1a9e253dea7a8ec30c6a38faa7ac6310c5e38eaa78d4f10a7653cea698ed6a9a353445ae54d5a9aa36d2a78c53b29df18c43178e48a9db0a8415282131e3153a6318862f1afd4f3683b93cca9c314fc6ef54cf8c623882612c6311849532e29d8b56a98f19d42f1546b98d214ec62d52c784c2497e7d482a88ab7437c2ad51f182ea04d286fc4c110c74fcc25148358e1e15bc800455b906a53742ad4835876e47c4a1482f30e2220d486f925e906b156c31786351ca214f4a7484d31b9d156e1db91f10d9e20d473b88631dae4b1c2b7855b1d8614b4a328e9890c714f429d8e0909a63b0a41ad4eb076e47c4a1494c705e61c4413a82730d9e123443192c70aba51ac86f86311656392c6568e45022a1a7c41a48638c62392429e94e109a6372a41ac2630c7a4f9441788351056498c3b888630dd60f0421181b7033649c40ba946b195950a638886cf07be50a437e855d0ebf19e43af54698982128a9f5c6110d81497e32e84c104f947c61db91f124be4fac31794db0c5e18d4728907729954fae9f58e771dae533c27986b128d14fae9f594eb8c62386a9f5c6311c9214c483b8e26a4bf1c0c36786890d4e497c23286f90746156c9f554e587d21acc37e54df985a18c462f51f1a9be47c4279827329ca18bc29093bb0cf219a435583f5281a1574800870f0c6a53a2944d2890a0553a672894e78a7638faa72d1f109e609cc29093bb0cf219a435583f5281a1574800870f29c218c476b94e38a763b0aa70ce490a7638ea8f8d1f129bf535ca6ec62f29b718d470f54d98a6e14d46ef84d31cdd535e70d86311ced47c61db86cf23e211942b794d70c5e18d4715852d1c7d535ea6b86311d3214b476154d79c7614b471354d58c6a360a8f8d1f10c5e534ca65d4cb0a6214f42698deca9a718d472854d18c6a2cb28f8d4d10e1e15bc2df80e70982134c4a891f0a9a3532c762852d1d35533e76b85311d3151cea398c6aa98f531c62f94cd8c6a30baa65c53b0a623a443178e8ca99318bc3188b2aa98f18c43178c2ca98b2dec43354c3842a0a82a60d0ed0df952fe2988b40a97b14c474854bb811a3f8a48cc89313722462a5cc9b91fea44e2800c6cf200143868708528a96f1b2c3588686a96b0bc4191830118f952ce0de8aa08c1f1ad430753d187764f42a37cb611b7e06f4a3754b1954214fc52f54af823e00baa56c65f0dd9278e0de89e2a95714d474c54a988661422a53c53f0a6e3a424abc05b12ad529602d892e92ab016c4aa54a382fa3fc2a4cd4991cfd52861e086eca93f06dc1ff53238d124c8aa4ec4f5005d526e3178e7aa93318bc73c54978c5e3ad2a4ac62f1d65524e17782a8a9231a7c1e586eaa91f1a64360548d887612a2a45c7070df1522635a8520a90f49cc795529985e24a64492548589920b34a4253f3887610cc2f141f383e64fcaa42c27f005a12a29bad37510c1520e0a38528a90314ec29e8e009d6f0c0475b9270a8ff1a0433a8520a8fb49c4a3dd2750dd551e621f85e2a8ef0d74a3ac0ff031551ce1e58be4a8df0f041f48ceb28db1e9c938546b87b65042a34c5310a423a62a33c8490d8147f62c191fca8cb1aac290546184aa0aa28fec46723f9516608a89e69bab14d429f8dd4a8af00bc18c945189ee1a1aa25c6a71ee1501e7b88703280d511e93892e70805511620192470d8150b6015818aa8531c0c37e94078cd21b8a842d08502e14b1e34492c6a7ff3fc4939938ca7eb1c0c37f53f383ca17922fdc4670bf54f962e2863d0c594f6e29d8e8ca7a30bac1545011877640429e6ce6f1cfe4ea629a8e5aa73308842f35375909624929b9d26324e14db630a8ec0a69704544ee5339842a179a99bc3c92689236602d88d8a65b08542f44e0b8a7214ec7055327842a179298bc21505514ba602d894aa59306f40cd52af810205aa92fc6a70df9495607c81329bdf14e429d852d1bdd487e29c852d14b147fe29a8a7aa3e7315c3178c5aa3e309cc06351d5837a462a4a8c05b12aa18bc4a851cd98c218bc63451c38a7214ec61051b98a76284a892c62f183d0606158818081c306b40704cfb81ee33ea0e1c0610385424e26484a2a04b03440e04fc983663f227c2c1b11f09) (ReplayFast.packedGroup 6 0xbab0dc7b91082152c1ca561985a6195a81cc69f2071585e6b283c319dd58561e483feac270c249e55611828a05aab07d5770ad55836079866a961b1574586903899473274651853b1949580eb01865cabdf1adc95486869a0757bc681554f879231c2aa5d54f2a95342629f8d08ac170d7c0818686ac1302f41f954518d725142b03c30d061e00ba954c3132551579603480c12bc94c960299324ac0b02f405f8656ac07131426d52a9862a00ba84cc4c309b5416682c851d213136ee95480749abb295c29d8a5c8ddf1ba4377869b1aba0f246dd4e8980c23a22681cd0307a23262b00d3b9066e0c3401745799356267c2bc8990abf7113cafcc6b909ee0c543435567abf657e4ab355ff8d724a82afec14706b14eee9dd86b92acb1a141ad4c7787920f2c63b555daaca32fa6d7d55d1aea365429c8daeaabb557429e853b1add57ee7098e830a723b3aafcc53d0a763812af6d4912bda1baaac4c3c3147955e6ac48a990b062a3290fd21f2af157de54f95f58af22a5aaf9c31b0d0d1f8603187e0abe333d41e88c8aabdf0f2caf6c3c9190557ae3d8886081f703ec07e8686abd302fc0eb5487a71a0f24a434c7b86060c0463d51a3a3462492af3c1010a4d579603383f306b13a8634a8ea0a6eb4dd4a2055e387ba031aaf0c63114d1577e53e85311515577600d802700ca576e231848aabb32a142988a92ab9b573454355d793e214f44f655d5950a14f453155d38a7a29eaae8c9f30a6e27b272dce5b0a7a14c46f64e5b9bbe14dc72d4d699ad214dc6c455cf863e140aae6ca650a5e2a52ae5c7150a4d22de02d88b6ab931c2c94755c7817a0fd2ae2c4d11fbd570e12f934904b157061bc9016ab7f15dc3c055bd87960ff2addc59722fd56e64309490ab6f508437554c587965314a4855b5817e16aaad9c3eb0ca21beaaa2c3eb2a8a0ea2ad8c5351cb156be31a8c28ab5b1ad43438fab8b9a3eaaabac5cf2ae956aea93802eab530db49c5c7112715569e1038217005d569635b823d2b47173430555a186021a7c413559f8706405aacec6331b69566e5e686331dad5666381864922fe565e79b865c97a318dc3178bd0977f18dc3178bbeab2b193c2d154f98c6e53e2ac9c531151956461ff8d94ab1f1a7c3528e94aafb55f43d1542f860250ba485c69d09ca160c48586ec96d72dac3198c5eab1b0e24946558b8f0249d42ae55898afa15fc545558786ee1b1a973d2e70645561626385a2ab07013c0985579aaf2295aabdd57b14b93ce63838f390b461bfaac0c4f50d0d55fe13487e2aafb49b42a8557b8a5e2a32abcc53314f54ac622785e2a48b491495883aaa4cf0f7c9335577898e128a2fec84f104617f2abac2370c1555ce0f29546aae315442bb86fcaadf1ac4a034b6f8c662dba876d0ed0c7218c45d650ed9c3e18cc5cc455ba1da156a813c147204d55b600f802d08b907ce0f98278aa7f013412d52fb8d16171c97d539789c24e5aa96d53f2a5955ae10d85e8aad314ec29e8a5caacf39cc29f8de2aacb336c29c8ca4aa07540c75d556386021a641a155618e6e148aaaed55d1b19557e75784e11ce1470e8e18c2118ba14e461f51c3aabe470c29f8c12aabf306429e8c38aabb14fc6b45559997214f46514e03954e299429c8a8690eb016c43a4def80ca019c0b84dd59c0637bc6ea9558aab70c5c1d44e03aaba556c701555d9cae39c429b8dd8aab714c429e8de69c07380c2978e92aab339742998de0aaaf14d460a5553aaa6282aaaac421049e108aaa9c535140d554618b83aaaa9f14d429f8a58aa9b13aca5b554b94ba14dc5464319817e168a18bc317063200ba933c3ab0cf2499a3afc75f280d5526549849514d5551e1608278a4cf1c1c1ef9267075a551616686fa8e3f046438f81c0a80f1c1c1ef86fc97a710cc2514ba997a618c43198ba897a72f4c31c8e528ac7501c2b155438d6e08f42e38606aa832efc31c8e34a847508c375553f8c6618c45cf553d88a64f0aa9dc1f7268d54e618883e9075554de147855ca8cb13aca3253eb8e024faaa9accdf2a6718d465755319c5618d474c552f9b0618e45c3552d9c7e18e45e3552b8a6a14fc6f655298c6e2e1a12bc2e704ad52a66ad83af0ae213b4a549468aa4f1adc2e78686aa4b49141d582cb04f1548e0c583b0a88b06f4a2255218a6e3a32a8fc4332a3b015c22f551b8b9608242f2551989da15c428455178b9608342f255158d6a1a1a5e5c37317954a0e3b79282aa27042c91d55118c6232b2a87c6311c4d543629a8e26aa1715c4276805900aa143a391c7230d81542618883b09e4b0f2c792481390261fa2a83c62f16bd30c63188c30aa0b18f434d86e8979708f45e555038c662f02a80c1bd28d953f631a8c5ea9f700a413c43af875e356a408c8110fd117ee2e2863d0bf55386a708e6ea9f318bc5d6549ba9363a02a78c55d051e0ff2a6cc23906b1533e35b835ea98707dc2f254c18d564a2aa25d44b16da18dc62f491d85f62472a25c62f0c662daaa14cb270c622cea9f5c6a70df12e9634a93ea8abb0c0419043afa1be0ebc2ae8ba4a7f310e49fc455da1be1572a03c6310c662e9a2aec3af0ab94f6e29893daa79b14ec76350ed8c6618c45b34e518aba2e92723c3b306220f6c1d54bcb8d6e43aa5d2cbcb0c6e18d45d24bcb979618e472348359b0a)) (q (ReplayFast.packedGroup 6 0x19c8ec91b106b25a8c1e088190c1617d44c54629883615e430d888b11ca267430d8883018616a446d84e508c61a7430d810b10f6243418092710f46483c93686670dd2481431489be91b7019c46d914290f7186c231816306de513c43d48db8a324762445c61b11c2118a20dc0c30b52222c46d841a91c314d447648dbaa32118c29a861b12ae231e22988c712d9106e30d846302d2263c44c869309da237c2b8856702ea042c03480670046062446d8939037a4b24a36841b0ed2240417f920f29420d8a46dc68d2891222e231857f2a32016c4b888fc88370c8c44c87a90ede4b220b4c1690d4e106c355861b08c6019c0329229111605ac481488b883648a40b4806700ca008c00d812b071205c20b4c41b08c6030c47085350a7614fc0b48939126a24bc358933d0b4e24c4a8c84530c6a24fa0b4c46311c214d44b3841b2452118c470853f0a76030c011801b0d721ac499e85a7111604ac0b4887691174cf42bb806700ca008c00d816b0266546449e888b11f6114c46d493d927a2562445c06900ca0f2c3c0942510ce0b543ea825b111607dcac548e18836118ca2788e0928b49d417848e191da106c4a2846300ce0194453922911c2263c441816b021621ec359890d24e21ea440d85b10a2e1454899487b931e118c061806710f616a489a8519232d238635c86b1121a271ca3688e1022a26024a2c4631286186c35386ab128a15fc49c49b58786261a4d9c0670a522402445d277111526be49c83cb120126ae25e81db157926a63dc898693470454938496780b62534032897712bb2574245805b129a114c4b349898a6a21e24c3c303072925c6229895d12cf18d44c449638312159a49ec45312e218d44da48e58a6a118a20dc41b11ca24f443c48e588c614d4472495f8a6a237a4a7c067067e450a49ec3832d4124160ba93768af3118c2bc857f0afa2612481c8850afe21e2472c7c511c923f64a6857f12b12396b508383110521ee4e3857f131d106e20d887b11c31aac35880c312ae4cf44b685a72a32114c463c635136521ee20d86b10d6a030c02d887b12a64cf44b385a72a32114c31a89ae90f7106c358887b28b61ac435c80c3267a05a42d3810b2a32114c46d8301118e258c94d8ba4918f15c433487470c6a18e480888c691b723f431a890490f7030c99e85a72a32236422988db0c6a239220dc6ab08c6106c476853b11b9106e231841b00ce0194011801b11c204cc43d816e91c314ec43b487b8a760e0c43b441b81861ac499e85a70d56260447088830d561ae435886b513764cf433486790e8e019c032816b02de1024209841b114e045443d83ab0ab21b8a470c023003604ca461c005027521ee48689c7018201a449483f705e20f443d1910f2246483c2fc9360894313ccb52446388c6240c25089870d721d1c034806700360094a2985270cde1a14b0e837310f5118e250898700d2019402d894f1352122c4d1825b2d4e24f423188e104320cb40b495dc88c707dc4af84a1130e4cf42bb80270036562c4d5943908c6085431c88c2ad4f0e0c43d56a58b3a14aa4d4c06900ca097c4d1c2ef118618e44af44a19346144c25089a900ca016c4a793af12ed5a8e03480670d0619d41af56a180d2019417c825ea61b15c43715141a61a01ba250d1410c3615dc99e84a0a283186c2bb8067228214a428a8986a28321ec1c4806722815a7e38187caad3b1c44179865cad37027415455b38e0656caae0c3b92b813be60668ef8a6c715bc9b1415581ee0552978c05f25e149ee0d1927a9f7b069c7de561d8d72582c1af904d2c392af62fc8abd00e15a660d29620ad2f0bbc1088260ad2b012404152cb877a4b2ab49c6af0caa1beab48c1f704c60a8ab47d5990f695a362f1951b089d5a2e08a82f0ad130ef4371568780ae1172b42c0e726d1499693282f0aa8b1bec1669545075a04140c5568385a6039c0635681839a59e27fbcff70d8159fe38286cb0dc53fee3278ffaacfb194437f567b858e4f1ab3cc3e5018d4b9e9739614a73f171c9cf54e18102051c0b75481a9025382b3bc14928a559d60a48526ace70bec12c567186ba09141b1566fa5525142b36c14306bd59ae123835eacd319dc33c8108accf172422885e2accb099c7954181819e0602b31c5e90bca172422e4bf98c2a2fe2b30c4592ad54b3e967807492ab18cc4aa4b79ac6a2de2b2fc35f06ba08e41f9565d8c66575ab2dd2e10e59596629e85311be1595e3018686acab15dc2df4a178792285ab29c6b92ca3051c293564f8472195ab26c5c72c9708f4aaec6b70c15328e651955cac93488c30396478c9a09fab22c3150321585eb0b8dc29e7709fc05e8f3a894b129403a5581828a0422826c6b92b013a868268ea0ac870a9c15482e304fd59063268604ac7f0c2497e547b879251ec9c64d699ad214c429e8d6aa6c7163c09a4b818c622e023b0d3630ec158f62338ea6ac770a0c1fe56398b1e16fab1bc45109de143ab1ac6390c66348a5bccb7d0c622de2b19c6390c66360ab18c6db0cb958be1e48394ac5b130c2d4562b87862fa29e5c4f3279558a6b029602ac4f01642f1562581fe1c52b11c433005d34266848d0f0a7a34b2684c53b1a115886076813aac3f0b2c13f5405a80a01d221cc439095155660a6835e9947556429f8ca28f4f1e9c190561d80ce) (q (ReplayFast.packedGroup 6 0x2cba813c6510cb93b6e5a096e50d161a24346868f1cf2318408b8eda9e0b0dcca704edb817a1a2c33886df0dae1a2430e82e71052197439a82cd05a60b447fd8073204e0ea476d8f0519c20f446ab510fadca19a433786112dde14ecb7685270a4204dc0a3857709a602f434586710dbe1b5c66b82e70602197416682d31ff60ea4763910f13155bbe345868d29ad5bb6345868f09a6315ab74cb412dd65ba2b73d6e72dd719a433784c30a415ba65a096e7a52e5b96334866f00ce149ab71c63116c12d06344868d0d1e2d046258e5d9cba04545a356e185ce08e412f4b418d1e5b8429e8b41182a045458d4b41adc214ec2698b40adc31a343458e590c6a3852afbc64d2d09395e326865c97e71b7433686690dae16fcb208fe0940f1a343478a0713b2045453d48a78086229a5a0c68d0d1e2d0462281151cad2be6346868f17e62be408a8d28aaf355e4afb8aa8adbf0de49c556dd81f2216aa37c3c324120ff4131946e9e2f007c78b56db82fa4d12b6cc21f28a95b5e0859034acdf59bc017567b899659eab6ac25904b602041c556d389e610e28d3c2b9056a0ab48d342d985b24ef2b68c4eb2ca54c3634686cd26195b3e2be94408e3f03b40d2871ead9b15bc0c547f18dc20a92224c42d093a1fc422456cba80a10cc03a4f5789d640d428480571ead5b262759020ad8f40dc2b996bb80ae14228e7c3d1060e0e4a864d1cf2d764322b62c79d05b53da61b38f68aacb0b34b4251cf833243228b6d1cf0bea46a2119c2bb0465452e33b9564958717d415d8ac29b7b0224043916c99ff1ad4aba95a3005d32566de8cff07a23252686c4bd2295099e1338d07092a3432b61c0cb00dd5b06166827ead7f0db411e8258a84350849db510981ce16fa7b2c36d04d53c8e59d849516693c7e7918f6503323c7a791c19703263c8a881d103216d43de87b90aaa20744240ca90fea1ef43dc0ca9102a19343440c990c8ad7b11d42158abd83be12f455e56bb832e4562b5cc03700dd5ade014812a812700cc04956b581e604ea90ec36d24395ace2b985bea78315240c55151890e11f48a842d9a7820b62b58c5190a853d5e07b8f56ad5f00cc03756ad8206054ab55c4c117a55a8600e96a0ad530c1c1ca56a780b200bc2289462a18f022404390c68b1307741418588ad4300ac22f565b805a00ac18d8b76ac7f0ab416f524d81fe0532024c049249904c602481309d833b0473a853b1da558762f994090f1620a430c55dd9fae11aca79c011295f005c4e14a45948a06f44ec54a194a62aa40de89e6a8b710ccabb4813902619121a3c05f00c20d1a38cc3bb05d60a82273d2f70e32139cb10441b8c4a106aa27c56f0b26159a94dc57120e92ef60a38170974f034c5de806e84470164111822497332e645cd944f174e14d45cf853709a62e2a5ccd44f174e2e6433a86b51746184430a8ba117164a6c2f14b99a89e2e9ca2d8b8b0c2e18545d08ba327865154a8d821b117214f429f8b9913de2e7c22894af206d516ea278ba728b62e8c3088ba12a3622e44f780810916113c946c4f72519516ea2d8e50a8c70164112545ba89e2e9c9e1929b88a64a6c5cc544f95f60e244f753e38c96181a7b7c37f04324e4c19886db1ede17929c9c6830bc9465e1be91968667581c017811d06654a6e29d84d3173d4a360a2852686d71ab41b5522fa73e39421b5c36b25194816093850ca32f0864a8d921b0bca0cd421b8057023a00ba21dc6810ace15ac21d9576a2b74e0437651438d0a19e4292513593ea14ec4f851338d1e58fa891c58b03064b84407510f9a9a0f4466b509b8dc2142a4dfc3b9137d40f60fb901185f21c44a2a865d0bd2131432b960505a2096412d8383009a12240414f5f89ee149a786c3b32d0a108a586c4cf04f90d961b29294937f0d947b449bb87760bcc3888422935f0c1c7f183c30ed24d3c1ca49a980ce554407f802e933b1a7c5864991855e426a4c5c69f22b649fa4b8d4ef29e525b67e6852092cf039c97c495d80ba4f8a4a7c03501de064c06881832cb601ba49ec1b30a2e588249cc4bb2815046e3aa8269023524be071806525a9246e16480c691fb12d4217846891c303bc0d1818291bf120c2568f5e91b703fc42d474f806a1d3a463c1b31e19229e21584750a02111a451c0dd0982027401084a8913326a43e748798ae240f2314c62910f121ee069806e8d3b1c0c37e462988c6030c29a94331105106e2eb877c870f07dc12e40c388c6019c03280c3070e05bc20d88831206186a20dc06700ca05bc4c44387870e118c02d80650a6a25dc4ae894c870f118c1c380c300ce019420d857f0a5a186c441898112ae05ac91d81b7133a18a41e085b1102e20149c98175118e143428888a70d0a1b840be83ab125118a6172857990ca206c917441b8186263c30d8579247625cc1c488a2870f22141c38389138d0e1e47289908187030c1c3899108c6019c29a89c7110a186c0b185170a2a16bc8994387818626440b4846300ce019429a89c7110a0e1c91481708187008c00d8133018616a40b4846300d2106c2bc861b0c52237c4c7869d1202226443d894f23612266085929d1117518c42f487b8d3a26bc1c188788d3b01a4033869d10f60f041b1831112360f2449c836f10f121ee94e886510f2206c1b78899127206f42d8469d80d2) (ReplayFast.packedGroup 6 0x33f2ac4c3cb079231f2529ca172b12294aac8cf7504c1285e50b8a2893eb27d431c8a6eab0f340cb0b554f9b2e36c429d8dc2aa0f14ec604853b022a2c3aa17cd95162a04546065135a26a27e24f4d42f151127264f889c9022a27a2a4dd0c9220944561fd90c92229526606a8b0092c710ac97a474981961d221d7d577094e0ebc4b1548180ae04caa2cc01508d128662dd8738942f285c50c542fa8b22852a10c10503114e66071969493ab277c31a89d4a703140423a8a56a5cf0f2caa74da1998234dc1e18d969a7f34fc66483c31b41473631b8635171547263569586a24b4a1422d510f837a4a7a881c633290143362759514a13b1a64a174f9d82e63e740b55055847a097a819c45325664af2817c4531ef540762b991c8a0371c448195015a8421e02805c2ef04493fe6177865c905319e43418604806700cc30e96c310521cd27fbd34f2cc93fa61e891709fcf0c0c9734fdd84de17a27e5c5b724593e6e26981d49f2343348814f8584b651541204f7d8cf242727b5d0a90bb642d27b0c56f0ad53d4e0ca81c09e470eec7f44f1f847a182c341835a8c8f20fc3238f809e0713cc2b64ed3805a00ac18d4ec1823e05140b74e5d876e397413a955a9cbb00bc0c395509c3b11649cc42a7854e036c04e4dd9877a08441504d398b3a34e264ac3c92b6e5852630c3c911325852625c29526b92d7e06f9348827b03b409e423183b608c2503c69926821572456d2d70ff51b1636288fc8dd32c4c7b583ab85a65a1218fc3ab140e1a3434786e90d120c7c4568a052372312a456c3ab0d1a1ba4503831f022a1a3c3458a0d0d1a2d7a18fc68d0d1e1a2c506868913ae279482989cb0a0213fc76089e10b861a5436088ad10920c7c41085de9897282c269905496bf18d45344b279bb2045458e4b1f89162be606e8fd092ef1a2c344868f18c204545af496d836258821d5c6df12da1bbc26983aa8ddf072cacf43ab92da1ba464a86dd0cd21b5c33789772dca134406383ab0a4a16fc0ad8f1e875725dc4b6858f0aee0eac6258f630dd21a2c3448e5d15f218ec326818d163e2c9c0db86ef1643541c5b046ef8d161a243478b210dde219c3ea91cd0d121a3408a910f2b212c86344868d0d1e31b408a8e82963f1a2c3468b21163e4dd4a4d4b1f8d161a34347853d022a449458f4b218d161a343478e1d0a7a2c7c3178b209c3b1a349ba8b3e964f1a2c3468d5b08b640747cd8f7d205e14040c98f23164d2be636b901a875725dcb728c4b12da325434586710dbe0eac1d48e1d0b2a2be270ec6dd0cd21a3c3378525028a062ca54856492ef312c4bb896d0ce21b7c70e83a9192a1a2c2688af9818e09cc72849778d121a3c4bb8c4b192a19a436b8e1d15f23b4c7fd86fa95f31a346b48c4b1e060dcc7fc83c915f13c0e3468d690dd231dc80a4ed38d121a3475396591cbd3976334867104723d4a625cc4b1c3b016cb72894c989732546258f2d0dae565a625c96d192a1b7436b85bf09a2031c7b68f0292ef25dc6254e0b9ff62c4a4bbc6890d1a39724b6c6e912ee25b24c7c6991fed16862d08f7092db1a343448dd5192a1b7c4b6959f1f3636bc4c796e52dd6031a4c7c6d705ce3fcc32e83fb1c1525b636b896d05ce3c7c32e815b059a0b441698f611fba3f2c7c2901492db5b94334866f12d925de3748c950102133c70e8f1f0d121a340638ed312ee263a78fc6d705ce197416682d105a63f747e5825f202a3e140ae8f609c3b11cc37480811e2a00d4039873325de133c64a810b0dae05ac7cd8067018e0b9c7f9865d109a382e1699014992b136426b8ab2957739e47058ec495672aec346868b192a2acc5a0c53d1681325634786890d1a470c64a8e71022a2d6264acabb0a721a24345868d29312aee64a8ab31575325634586890d1a2fce6fe8e0b1bb52ace346862f29011ba63748ab31c3a2fcc345868d0d1e52043178b1e97e71a2c346853d0c2e2d0629f8e6a95671ba4559847b09023c7a559cab316821ba470e96e50dba1a2c36b868d17e614046ed86111bba32542df93811fc1325626c84d10dae576a5f9cf1f2dca1a2c33486710dbe1b5c346866f0a4e14840a3859709b23f842db845b05ce567c5f98f910cba3f9c1688f2f059a3efc80583a90bea0fec64a4ab38dd238743468ab30d121a3c5008a57022a414a559c68b0d1a14f45594e1d8d161a3455d847b09023872aedd5f72036031a9c0c64d20370b9c32e4f1f8d161a3470ec45b20352aee344868d0d1e3784610811516452ace30b8a808dd32d0470e96e7017a5b947608f1f0ce21b7c36b82e70cba18ec7fd82cd05a60ea4aed85770d161a24346868f150e284c5598aad157628ec27f85c30d361ba41819380abb719a43378520a21f1a243468cbf1d060f4469a4ed3adca3b4a78fc68b1e3e134c29d8edb0c222a8278fc68b0d1a2a0c3088a809db714ec5514ed3899e031a760d6e50d1619b4334868d0cde181430585270a4208f416884cb0e2a007401580c700fe576a70ec66d0cd25ba4b20868b0d123b6c70e8ed30c6a393a70ec68b0d121a342698ec11e3e18d470e4f1f8a7618d471e4edb96825ba48878f1f1db5538631a8cb09e3f02f4040810b0ce21b7c36b84d305ce197416682d305a20ea412f825b070607540b58fa500a23c7a76dc47301025ba476d86890c6a)))) (q (q (ReplayFast.packedGroup 6 0x42e426190bb0a9a42fc304841d214e035485790ab216e17e45a681bb04a23aac85484cd0505052e25980e1216607ac77690b1069a052a776c4c101fe429404381eb09661c6c85580610e8a4b4477690bf263e4c6c85c90b70bf210bc984846a9ddb03ac01484cb099242ec77690b890ab061425a87fd8a921e5625490b881c300ac3fe884301fe429404381eb035a1c6c85580610202424c3fa8795078200a49fb90ad03be215431980e0a127504485d84b7212642e2a08d0b72aee12d485c4843804603249b447fd81fe429438d90ab004642fca0880c9018e130c26090b7217642e42a6851526f21ff44215411a82242faa15d4af08e1504638d90ab2e1603fc85281ad07821c6c8558061020207ac01493f7215a077c1c7941104e218ac85c84b9005612cc2515411810e07ac994971527414fde13f940d04f11c6eb76871a8f2f17c485e471ba16e3c6c78e8103020200a412083b1217e17ac07f90a50e362b0c81d84bd01d600a426084c3217242ec85e842f0a9a11fc23587970fc642b49708eed9f020e3413f471b8046031cb898023018e032478d8f1d020604040148241076242fc25e85eb01fe429404381eb1dda11f438d4eed8046031c3e3c1a32e211806071903b08fe4efa0f5c7c703d642fc15993f083d7131415580230052031c0f5827f285642b20f5c2ab0046031c3e3802b003a00a478e8f1b062e07ac1d882410cae0bec1f496f7215d0ec6300965683d700ac011801d062e0e343e382ab01d600a408184fb020e13dc85184a9214a42e49fb85eb216e07ac3238eed217507aea0681eb07614fde120865707d25044a8447c7a156008c237c2bd217e13149fb40b3816606d40a5834d21650f5e37290a7034a0cec06490af21620d2c8598f6707f60f5c3e39357048a5bd2141d0ab03b642dc038878b0fd611bc14196f888df12f42fc930908dd5bc61639368ac7f03440374b958c7618221cdc78b25c61fac395846b001201ca141c0e3098642dc20e90a700ca42f423d80c72de242bc06a828307360b4416690b3215642b41fd85f5080a4d6c3ce963e850742f485b90bf0be242bc03280e3018e0aacb8d891b048e08ec85682a321520a0c5ca571ba17a42dc85f85f1097a107485390af01aa42ac30496e92bba298412c81a502be428ab8cd2ab20f15c5e06a80d3214e107481d42df85660b7aa09c0d528251ff63fe87e6ae1b147423753f1ac3a42ba16cd03b21660fec15880d1282a42a416c828105064fc485656f5a77a42a2b0ec249216150ae1568fcf81d242ba7b5c47f016e029c1558069085e3dac2f5878f04823dd4856802921520ab401b90af00de1cac96b84690a26054c851851d01d23cb485d4f6b814e3f3c01b970c9ecf0ac415f90af217e03a426293e881cb03947a84811a16a10ac408441d883a2b0e12690b0883b3dac85590bd01be0194a1590b50902131485b842b083a42b498a82cd21663f347a890bb214612ec19f8ac2883b42ac85e90b70bea3daca1590b50902037c032968505a642ccb7a961d080a428c3c587eb2122144c28a8151249a42ec19d90a51ece0fe420e561d867e22c43c587eb0a3242427b5cf6b28575bd41374f6ba17a42ac85f90b509025ba48548f6b2c39004e0d8805f067e50ac98f935526b6004c11a542b801a003ca1553fd85560b0c16290ab2166077c19f82350eb24ff2b8ac4bd216d5c4e071903aaddf0ab4b7748bf917e01ba9c7c4071a013396156828305b233949c7571181ce429ab87c3a724453d567aa90b0ae1b42c412290a8ae1717cc85e5709add242a2b83c015002e04ec3ac80b88fd31f9c3f4923d255604ec00980b8ae0b069c15887ecae07022415b931ead2b5a54b80c15d21614fde15782b5215e4fdc8565695828e050cb4a80e31f395a56033833b2d2a40ec0b9834f215642dc05480b7096611f425e90bf018e0b3485681df045a5bfe45f93beadfb42c41a790aaa60f2ddc98356fb8bea42f2497c4bb125e42ea20bc41721615be628a90baadef0ac485956f582ce42c2b79d0af2de3095485856ef85060b6ab76c34f216120462f890b51ed611dc97a88110c311e5e2f8862b0a2a127a322c2b904da1e5c32256eb869642c225cc08909714bae2fc84bd26364d6c235801700e13c4eb5590b4873701940718f2c84ef17cc13b8089010e003c85690a51e260e9c165828104f509de1578061138650fc98081d903be42a414090ad07364bac13b83a32a495ba612990b0adcf15842545417a82e428ab72c6f72c31505612290b0a61311ec85e52a7a1622af60af879188fa40ea39ec4bd27ce42fa0a5c73d214e052c0ae80ff02a242940d781ad217642cc2049309254e571a39ec1a30352069c85290bb21665894979815f0a2640ec85b847d0e7a4c6c9ab94148e7b1cf485696250f221e7455e90ab059e09141248383215242bc1f781dd05060e349c74abda5e61cf485690b72c4a057c81d847d0a262af485f8d0107f2101c7bbc2df215d2af655e8f7700123eb2b61c071216d5a560af90b0accb17e421584bd08e1590606384c31ee155a617d80e304c1380e7018d5d9aba55a429f8a7eac2f275c4ee853b13c9576eaed89f70c7229c2aedc6372b6f18d44f7559789d614926ecc2ef1bb14e766d5853b1b1d36e6864939c99c7338c6dc83c31ab1324eac48c9307a2) (q (ReplayFast.packedGroup 6 0x429c2c690af216e191c85f85f901c2428c0f590b107b2034430043d9836614741eb42718b1a42bc85b8647217e17e413880e121460f64264846106760cfc7aa90b284e342dc07090a301d60b0416290ad21660cfc13888c687b3191c85f858d215e42dc07090a301d60e3438d82c521660cfc1ec8497118d1c6e85b8647217e17e407090a3036614740f5802312ce42e43f4883e8c8f163485780e1214606cc85b851d03d603ac16388430f4212a60bb90a5005600a4044808b215a12a485c460184aa40ea2c6d7170993038485181b3216e14740bb90a503d600ac01483d70bf242fc2c48089011642b485c82cd0953132413f81870951162607090a303d606cc85b851d099b03ac3d043d79fae53cc2384177a16e0384851805f03d6021c0d583d72156191c857858d2e2e17ac0bb90bb0a3a12ec3a587eb285505de323858d07ae03840ba9669216e05dc25a90b90e7a182a0bbc4cd217e162485986f70c8e42bc0bb80232e2e180406380e1214606ac043817500be07ac075802b003a4e84970871b06760fdc1c68317030a04242a484f72b691c6e04383d72156038485181ab0c8e42bcb8b858d0bd607ac46545898c8e42bc1eb90ab01c2428c19f85888c8f133485f8023058e4dec300c4cd098a42fa2c6c4cd217e131485b80e12146133485f90af02ee18041eb90ab067e42cc38d90bb0a3a008c0639717035607ac043805f0c8e1d2c40a802b2c0a1b942c685490a9a1e5238dc0232802031a323c0e121460f5c8558601067e42cc8578177099a42fc85b8023096612ec063940121751806857817707ae42ac85b80e12146008c30084b3125e031c073903b1072429a300d0af2e2e1f1a2c4c1772e2e0f5c85587c701c2428c01184b3018e038c073903b0832429a0bbd717099a42fc1eb90ab01c2428c0d590b703d603ac01580c505a60b3485990ad067e0e3c0bb88550f8d13361eb90ab01c2428c0d590b703d617e425e84cd0c0242bcb8b871b067e16248594601899a42dc1eb90ab0bf2038485182c1215a14649fe44cda16e0f5c85585f901c2428c07580230c021334064971708c2031c857833f0986130485990b1217642e42038ef10c8d133685b84bd07ae42ac07090a30356021c02f81eb0fea4aac3a290af099a01c481d8783800e4b7a3a2c0e121460f5c85590b1216e12f40d581eb010e017c3fa92ab0bf2093ca0490a88e3742dc25e80e1214606ac0f5808707ae42ac2fc88ca8c0342dc25e83d7215617e407090a30356021c0f5833b1196118685b80e1214603ac01180c9018e130c26090bb1f9242e21ebd0b701c2428c0758023005211841eb80c92e2e42bc16193e92de21f9412084c1217e42ec19d90b9217a17c47e443d782ea11841eb80e1214606ac04390b703d6180485f90b1049a42f481d85f127b1180604380e1214606ac0f5817508c20f5c85b80eb00520b44120833b0f050f5e85b80e12146008c01484b3097a12ec85f90bb05a25a143f28241018e0c540718109207613ec27b83d72b6911860ba80e10e3605d43a282cf0ffa038485181ab216e03ac01184c5217a031c300872b0ea611823fec0e110861c6a3a2c74521791f1e85b80e12146021c0d580eb03d61e0e28c93548e8b05d407080230e360b443a284b3018e039c07480e3214e0b64857474581c205d438d82d1108617ac07090a30356021c85b81eb216209349ec903a8e3759a441486050d0204222c4c2c5059642bc856971709710b7e07090a300463cdc07490b327d20cfc855427783d61e3c856808912b909c63ac9078845b587485541778ec64d6c0ef814b867e08b2070d0b701c205dc85f82d121560b3485681df03d6052cb7d80b8829703840bb90bf05a242ac03080ff214a0b4c85982cd215a0e3c16390af2e2e052c062808703d603ac015878326b64b8442a931e82ef09c43c180e102ee42bc16190ab058242b40ef96c284e303fc85280e102ee42bc16290b3058242b41c782c32156077c0a580c503d603ac015932925c209c40c2862b0ff905de85b82772156162481d805d01fe429407082cf21665c5c0a580bd010e07ac25e87f525de0b7c1fc83fb214e05dc85842dfae2e0b7a2c4c0ff214a038413b90ab059e42cc16490ad071e42cc20e90a707f65c5c2c4824721511336b8b85f9287e5c2213bd71500c25c5c0a580ff214a021c0f587f525de09dc85984cd2076107442690a6899b052c03080ff214a021c0f5931f216e11f49754277ae2e09dc85e414b81c202f407f90a503d6008c05281af034606b485d90a721663cb420e82cf217e40ec85590b7020711f468640e1a16e038485f80230206031c064871b215603fc85281eb0bf212f426640e18296040c07090b3005658642f590b70e8a128c85c47458046040c06380c90e3642ac07f90a503d612d4266c7c7261257720a5c0230206031c06480e121661c6c855806101fe429404381eb01d600ac01486f7217606bc25190b9096e4dbc3a287f50f324b449558f81071a09fc85688b106760fbc1fc82e91eed040e081814b215a12cc05f80e121661c6c85580ff214a07ac79784c3216e42fc85d85f9035e12e2081c0e121661c6c85580ff214a040c42190bf0986130485b90bb0ada42e42fc854d169a40ec06980d1215e429c28a847d172a3a1c6fa8145099a3e2a5a6d0a50982) (ReplayFast.packedGroup 6 0x131423f82d9097642ec00985b70a32040c85986f71e5a16a40edd453106d040e19f82330f0e4b8c91e872b27de001443d40e5850640ec03880a521560abcb8b810281c301c405290ab055e0a0c81d971700ba038485f85f9097a25a43c189c281c3428c03880a521560abc141903b2e2e42f42fa847f12d2264442c8857217242ec00980e1215a5bfc20240e1aaca009cabb40b38ab2062a052c0a5059242b416890bf00e25c5c141903b217a50548548b012dde18ac3ce90b926ae5aac7e190b4814b01a497c90b9216e01a405292d52175029603490bd096a01c4b8b82832076031c26290bf0be20acc42c90b1016606cc8514071a15e01c485e40738efe1cca038c22d00e217d485b4071850640ec052806700d2428c03990ab216e11fc07080e512120cfc85990b1049e42a40ed803700de1cac96b92e300e202e485f80b7271e5c3485d40e5814a0a0c81d90b708fe01a4855806700e60cec07290a9049e42c2070c2832076029485b847f00d242ac03380731efa038419d86b706be093c85480e5846200dc45f40e1a162029407080690c1203049c7840722fe0fd2070c283207601a4855806700e642cc15d80e4814b08b407090bf050640ec15e80a5018e092485b84bd05b1029615e8283207612cc05290b705b311fc39040a5850640ec052807285070a0cb79427784ee0622141c0e3083a429c03290b705b20a0c85f84c5018e0b4416682d3215642b4859840526b61e747d79708850742dc85e96e9215220442448ac305050b6607190bd00ca17d42f890ab217e0b449b44277871a0f4a138c37304d505de12290a90e664bbc395933f02ee42cc13b90a3069e09c213bc72b267e05dc859824521521ccc9778753036209c419d813f0a3242da138c78f215a039c7d790a682ef02f412290a901920d2c120878f03b233948564071a5c64b5c038801725e9039685181b1282d029606890a72e025c5c857806b049242dc23f80c900ce5bc485f85f10fca034485380e50022053438a82712bd21ae429092110d0218145304073a16e428c28c90a32e2e42bc0358249216e11fc05480a5014e01cc85d87e500d242ac2fa97070fd211aa039d0a300d6092485b847f015201cc0bb970d00d217d4855407388fe1f9c3f5923d0e6a0d04002807284e35c5c85780d1082e429a124d03b2e2e42bc05482c705860b0485f90ab215a17cc20290b708fe0e6a0bbc0c92e2e42bcb7890bf018e42dc2608177085e42e20f5d36b214905de23f92f481c303a4b784013a14e40ec05480b5016e03840348013215642bc858817721664e3c19d88c082ef02a405a8069020f513485540e181c20b1c3f24013802602a405a801100d242ac85b8839083212d402d833b216642e49df8d010dee1cc41fc885b07ee1de498790a5071a07142d6810681c3429c81d90af01c242ac0bb903b00260b620bbd0a72076038485580130dee3f840bb8f9f217212d485b41778dee004c98790a5020e0e34b7583f681c3004c41c841921620cec85986f71a020fdc205838d01c24c3c8528fe1020f1bdc05a84b30b5241fc28985491e6620ea070cf1b1fc241fc2ac93d280270b4416990ab083242ca008c02b216e05dc8528011096612ec25a90bb2dce42e2008c0e1214607ac0758023002242ec1388013020e42fc25484cb018e039c3f290a70cd642ba0a0d6fb07ad041e85b8249215617e400890bb0026041c13880e1214607ac01183d7034a3f34853401384e2092485590b701c2428c0f5827702820f6485f85f9002642cc16590ad080a1e2c3f593792cca42e490c90b48283031413882492156004485d90b701c2428c07580a52e2e42bc16f82c70582050485f90ad0eb617e4b8c43d984e2092485580e1214607ac07582d3059a42cc85681b1067e3ca213bc271049242ac00890bb02ee429407090a303d603ac2b090b9011609dc1ec90bf05a642cc0d893fa87b309dc0bb90a5002242ec2b090b90a9209c412490ab216e038485181eb0bf2004c24f90b30c560b2c8564277818a09c400890bb01c2428c07580a52e2e42bc16f82c70582050485f90ad0eaa4f7c0bb90a5216e15242b088452171092607090a3216e146412482c3215e5c5c07090a3059e42cc0d882c9215a02241ec4271a16e038428c90a28493004485d8107216e038485180231f9a130c85380c7034a038c81d8519002242ec0bb90a5216e038485181eb01d61e843f0808b08f242e485a85612431041e01180c925a9004613890ab00225c5c9f8401182ee42942bb801104920cec014827121560b3c1208f1b1e3a041c08283b104ee42b4044858887b307ac2664277a5da3f6438393ce849309c48558011059e038485181b3216e14740bb90a503d603ac124935501125c3c8564249a16e210c124401184e242ac85b802304ee00440649717215e5bc41618249a17e1e5c2304011a166092485b80eb01c2428c13b88c70eba1fac97b8271215606cc28e8177214a041402f81eb00524d54b818011215a11c416485eb0952090485f835d24561acc3738992849309dc85b80eb01c2428c463875d0fd609c485581b30a3a07ac12483d9215e11a4b8b801126a909de13890ab01c2428c0d990b70a3a07ac19d961d215e42c4b8b824d048a0f6481d90a9006e01bc39a827712ba1fac2f5944287b309343c8427184e2))) (q (ReplayFast.packedGroup 6 0x1ca2329c98b10be219c3d287b90faa0bc4b0a8efb2c5d191e1bb938285cb0f24172462b9c26381429a8df08c0308f430183b103da0c6a2fcc2f7084d17360d281c08b7b1a0c18a8313256116d611685d124c2007c095458d8e123fe22c5c6af0b32194c37c45898c221a549a344218e0e108420f967b0df5157e94e885f0f722014951455993c22a0c08a8a0e8143036405044cd82b60d62264c4bb0b5e145423488ad0a8512e66a286fc81531f8c3968469015201ba259c3c307a235da254c4b70b5e162a24fc0ef0e9d125e23c8fad11f912460ea80bd07dd123e07e949c88e3071c95243f586e60fd2237c27d2c320ea2235c309226656aa230c6350c623b6220ec3bb261910667c99394882f403c10f85e68817013c04e4141843e1b840a0924b066d083e27d84f9041d101e3479607280a1a1a1fac6b5047a4a840a386850a4d0f6635887030df50f5663b8c8c87a718e431a8bba87370e9c2af4369ad9a59fa1b2c70f257d0d7631a862f1c690d3e1099492867f1c0c173902685bf5a34a8d900f089e55aa16cc55d24ea5242164c3bd2c0e0cda13bc30906d2048c19a420984ee1a5475582090d32332caa18ea904ee18d471842778d2e09dc1048b130592310c34c8cc30d2a3a1c11995431d0a18dc5d842c984ee08245898697151609dc1048b130d2e1a6466186910e0a1bec37c89850b320fb406381c900fa0dcc164810b02e50b2634c869704ee08245898cc306e61a4438286f9130a166437d83ed018e01f41f18d990d2a3a1c11e83c10cc20c8c3d287cf26ce0ff213bc20904ed0af611e860884ef1a4c13b8eb50c5e3af2141c5cd0c0909de349869919aa1a54aa18eb884630c241b495fe84131a5c34a86990d2619843488231133e3a2c66a8eb904ee315475e82830d16171ca2a93c303ee016411e80110412568c5e1802f25520524a2883212ce21b3c3d183c11fee352a141c693292d09de34c869319aa0d9c34986951d72192c326869919aa1a5c745899f0d220c2411e835f2b4605247a895a72ce509261de923084670ef41088f688463192434a8eab0d2a1a5c743899909b2382a116c02b004204aa10ecedb1505078e0f18aa7150e14b454a41eb862259120f1c1e32b2629fa0f1c53b23fd07165348a6f0a7629da0d8c6770d0a0d720bbc3b30311052e7b98fde8283114422c85072c0104e63479688820f114c081d2b30a1903961be969681c319d480f40b9a4ea49fa052d34d2c2a0354a1f84b9290d00de8e7937704da12440c140178c6e2f22009c21d02520cda008c21528a9003607c818a8013285c52983cb07a228aa003c3b906c900160028007215600247b390b28013001c855961d001a0cec00390ab050640ec00280b70012032485782b3055a42fc85690b7217a1e3c7b585eb21723ecc789400d802e428c141903b000a00240648011014a42bc15682b1215a42cc85b90bd08fe4efc9b5872b19d24292003c005001202ec2374005800a42dc00b90a300120a0c25e84bb01ce42fc00990ba800b03940068007215602e405290af002e428c00480c9050640ec02e92df0062001401c803725e242d4854833b028102e60088089010e07ac85640078012032405290af01720fe4361800901920a0c81d806d01ca000c00340b9801a005c851800901c202e400340e58012005c85180b9834a5c42003c0a5215e005c851800901920a0c81d805d0fda4c7c96f8e890e564d6c00393bf0172119c85b40e1802e428c00480c9050640ec0448087015642b485285bd1181003600b90a300120324141903b216606c408393f100120324141903b00ba005c85190b30362003498f92f701ca42ac19f80e081cb039400b90a3216606c4141903b00ba0024064800d0fda1cac08190b5027200c401b90a90283078c00480bd01760a0c81d8011048217acb1190b9216e216485e4139802e428c85981b1050640ec02e80090192003496f4103850640ec01c8102801b42cc00b90a30006003c00690a902061cac971814b282a42aa081c00901920a0c036903a801b00248599711050640ec04390a5011642e40068017214606c400480c900220fec9de872b0e62062442d87c30ea61de41c690bb107607142bf83d481cb42cc0048fcf01ca021c852800d0676005c85181b10012004407390a702721d6c247827681cb0cec00b90a30362002406482832076017498f92f701c3005c851800901920a0c81d805d0022039c07490a7215e1fbc7de85b52149005e00480e9216e42bc07290ab055e038428981030e564b5c97193092df602e400b846c82070a0c81d80090192040a072c01101ca5bb438a40e5a16e0024064828320760394395810388fa4efa072c0e1215e144c00480c9050640ec96b90b1157a091447e90a921724ef40bb85eb21223c4a070c01102a65bf485b96fb014a42bc1578283207642dc0088153029a5a5400480c9254e1c82052c0e9001101c629a853b1b11002685b801100e202d407080090a260534b4a815280e3029485596fb00e20abc141903b2e2e11f4390400981c2019c07284b5001242e2072c071014a42ac157971702810026141903b25f211f403880a521560abc141903b2e2e343485f90bd059a17d485684050f164b8c3f5872b08da002443d40e180e2029485582af050640ecb8b90a301c217ac07290bf217a) (q (ReplayFast.packedGroup 6 0xef45668c1f0aee24125edc3bb076e0ef41d7859b0dc214ac62d8cb3191232a45ed8ae1186631ca62dc6e10a561b6c6598c8919522f6c5708c73195604542c785bf036e3f9a619c11518b514ae279859d0a5641d222bc6db0dbe1b841dd83b7077a0ebc2cd84f31992317c3178d8308ae2cc67118b311866349c659811506020f0c19187a30f4a4d3c3e789b507fe05d40de93631c8533261dd83bd075e166c1db86e1199232246bc8c03161233cc180811507a20c8c3d1920f269e49fc9bb857723e1332636d83bd075e1b841db859b199233a46548bdb15c231cc08a8fe7036e06f4b1c8caa99d318bc1de8ce9031d24163c0885910be30ac3dc890526c533a6289828119d2307c2bb878110c2219c3d887d5192533a61e5869f0db61e8c3d2920f0f9e1bac1fe8ce58c76338e16a865c999332b45958c2d1c360454a80946d1c76330e0db963898bf13cc72584578b3a34e422b8c5e99270c041e59039284a0ffc92d8323191b5a6406a82af1f1931968018c64988718bc69145238c5e063a15dc2bb056e468220cc16923c10ebe62183af2476599c37083b7083255dc29147e18fc22a924a2c945287931ae156877c875f310c1d7932c88af4f9c2b243af88ae13cc1de83b70dc249645b68433075d31a60c9961488af310c36d9517042a17a422b82ef1e3231963c8865c98bf13cc83a9421296d316e0de8fe698a34f3473d4c499926338a621cc1f0b1e166c31a8631185e3b0c76b8c3d8a7639da617c6db0c7d2f4e9648ff517f52ec608a8bb08b37307c2cd8bd2983f1b841db852389e604d47d28522981713cc2ce929b0a571ac47d2852a97f70f244c34bd389e61b841db850924762f4c20c4be59a5e353429d8d56978719e4338867f0d0a3e9a3acd6a9072606ac3ac840497771a0c33c867f0d0a07c4b244bb187a251f25b6c1890ad52d36a4a8eba96271a643498cc89603047c092802e925f068c49748158ae620523fec5710ff9253e0d1894e88e30e0c2384ad78d1a433250bca170f6906060d68180958712d4a1d441d8e2210721bbc37725750a0e35a828280270ef4009404982ae012255ec0cb2d5d2a0e35a95a29273145449c48e18326238248dc0691235270e35e89c28b171c142c54a7f8ae240322d0c6b10b41298604290c694b313acb63474181ce1d1c3a043eb87d65512529c1e51e750e9618a960a820b04141d24a17a83a5662508c01d19f5283e347961293c71b349e549c38d263a823c3c7872b99267e1d9926693330c4ca9349919bca37ec2bf8df288231044b104985ab22097a4b3c0d91fa1258e2b0958492bb0154943492f819a3d4a474c389236d06ae0d596b4918305949cc4093850a024a458c0cf28e102ce07c80b290f711dc4b148578cee425a422cfa121091f864f18a4e831f1f8463487e518b62574508818f11821f8463488e92d1e22c46328c1f0c22317c4228106831f1f9462d8c6b10ae15fc624857d18a213cc3f08c69031e230429f853b183e30f4a44857118ca40bc3088c5e90af1f84634818f18d6215c60587e518b614d429d8c49187a2844b64887a91831f8463487e518b6230429a8c4891831f8463487e518b624bc460495d8a7630f2497c9670782257463586b10b4224bc3f08c6910ae302c474898f17ca0fb494b496792ba31ac3f08c690fca316c47483d91ff614fc26b8c1e92bb1b943f08c69031e24bc42b8c0b0fca316c29d8c3d14225b245f29473131d24be42b8c0b0fca316c0de8ad683df1ccc0f749098cee4a2a465c7b10685231e2bf885890f72f9442c8ad688431c1c210485790ae231ca668c5f0fca316c474887b0a76312461e8a11203e13ac42a9217023e403a463c7e518b6230629f8c1e8f171e2cb4e48bf8c9242822cfc59f1ee122c647486152d1e31920c7c577031d21ee3f28c5b0a6a215e3e28c68831f063c3f28c5b10ae14cc60f48578fca144c26785a8831f1f9462d8c4914221d2c634853f0a76307c61e8c2f031e0384a7e418f942231243a58c690fca316c29f8c1f0a7630f4275885518d6215c43d8be5031e2b5c275868d0fca316c47488591816020417c8ec104c207a4017844d274521ee5f28ad718d61f9462d88590706302a42cc1bd2029215e5088c490e9631a43f28c5b0a765b4461e4855824a1154286484588a6047c092900f0bc5210eb568f310a1520fe2268508906f1ad49f0482987121b223fed5192d5640323f2c7e118d21ff450884d3183e1f9438785370a7a312461e8815ad9240dc275877e9023442498847fd89a6307c2b9853d18790d963468364831f2b5c36786cd031e2fec0be8c508fdf3fec32e47e99f2615aa3f2c4d3183e30bc2d987e118d215dc38785370a7a312461e858f0b2e1a346288c6b15ae18e45b6900117f605f40c7855f24860f2460547e1a86a28423e3c11503351f0e75f817d16c51e5e31795288f2b365c08a8b168b9f173c13f431b82020c6a3c8c2a905460edcb60478b898a0eec9c59683202d1e1e3c385372ba51e1e52b853114b11e0e90f957b14fd1dfeab085be8e9f149c07b95ca8e971aacac6474586060c9239ed1a1071e46a2210c4210df91cce27590350a12015c22f802b086e10cc293815926a21c547cc80751ef11ca693c83428e430f04b54471b860e2102373c78d2b9e2102361c69306064e343d387a30b5e) (ReplayFast.packedGroup 6 0xfee2bb859713ce2a7c5448c8f14290b861de8d570b2e27a2167c17d14f905ee36d8cab02f50a7e3ca8528836304bc52c812a82f705ec1b981b085372fc429e8bec852f00ac0108132838b403c56441b18dc205ec35c83bd03623d5c8aa41b1876e28ec1db8a31076e14f42698a2c82f7071435c83bd076e0eec37086db1022165caf2817b14b240dc116812b2552060607b965e82f71b6c37083bb038a20441db80b9031a00f41de812f139e379487c81812096017404383b7077a273c6f2812f0b6e44140dc8195146228ec51a80050a7a05ec451829b053e2be488e91132216446c21681dd008a45020c0c3bd025e0edc05c818d1bca43e41dd86db0dc220442cb95e50b2a0b3c07180c70302011c002819522090606071826f00d60ef4097803d076e08e41708f19036209640fb82970302205479790c921ee3e4488d91132d7a44820c0c12f07f645648c391892936060486843fb825e0fec88a86e91eb12056097911921a61ba609a89ca83631ae40d842cf8dc21b7c36a80df134907161de83b707761b8436f86d5028e1ba40e28807059e450c2ca80c7047257f47968c64900f006c01180651c691ba60e480e317790b3e81495ff059e1ba41f941c5828e1ae452c903710620714564403d8daa0eec1db803d100e205447486db0dbe1b841de80b928be40dc085883114b20a0443283230f461eac9a7885316122c5c5838b14962f0c8c3d588530f521dbc3d1926d124a2c5c6d4929f02fa06dc2df85770aa2197c99d4b099a0a24945c448e985fe0c041818f7918dd21961dd83b710ca23a4515ccfd0c6a33ca432c3bb076e02e401e8831206e042c36a86df077a517c403881514b20bc43d1934f10ca28ac583cda71b8605f44c38d03159357e4b68812a945700f4418903702160eec1db80b9100e205443282f10f464d3c47484d31456185c30a8a4b1b4a36cc1fa817d1892261a515cd710c5e35ca474c815264d21961dd8865264e2c42432c6351611205601e867523c22052403c3bd07762b2405c8c07076e2fac0be86db0daa1b7c01e945f181a23544188c0f206e296440a8807025603e4afc838b07e23fa45eb48079062201c60748159b3240dc52c843728a603dc269900f08bd201e40a85770abe0f44b688bd68f2b16fc0ae8810807b0eec01e83259af218c46c9403d807a1b8436d83bb102223a41dd83b7077a02e401e83250dc21b6c2df81b70502134c3ca880717123034a17929f0eda498cb4548078a7a33c4600864782fa04545ed4221a01e08842f44325a8be21946d3403d81720ef41db83bb0aee00f45238a4313a228ac270817d0aa2201c931968b13fd00f62cb83bb0db600f432383251b2e370c29e84d31aed0c961dd803d0db6191c05c83251b4e362c432c53d09a635b2192c3250aee0eec583866509c22c2c0be88650aa60eec36d803d0c8e3654192857719320e643e08867288218846c94c998c4e364a432c3bd0776301436d803d0c8e36541928577101a202c3e088651fe251043118d92960f0c941de86db007a191c2bb83bb160e36546028b0b0d260c0c0be8551100e203441387c11fe218946c94b07864a0ef436d803d0c8e0eec2bb84d30f2a05f42a88807101a1fdc3b88b070a7a50bc6c284410a052c1e6008d67022a26e425885028f2b2c5429e8b06864b1b6c01e8647064900f605c83b70b2e15dc1de83bb0f2a23a401e4c8f82fa1384abe82f0883705f42708eaa807b0edc1de83bb05020c9401e8b15161614f42698b06807b106c647803d1915106e1e8841b1b2a3a846c5441b8d3e0f4401e8c070dda04544454325876e0eec1408b8919ea14f42698cf0856f37ec3bb403d89c205f42a88807101a498c3b887c126ee34bc7f8898719320c0c08a89b9056e1a4c1928827007a106a3cacc9b162e34146078da91b2e1e54270817d0aa24dcc4034eaba7ae5aa2750c17d0abd10e621c85268363149c0d882cf10ad3a2e08a8d349d133a1480a8e8797aa2b7408a8c749d0b2ffc58281151a6d33065f48aef022a330271ac13302dd388e9818d629c170814109802e9bf74bdc0d54df5a4b2520253eca7d022a28226f2c13513f9366627592bc8727356431a8d2682ff06dcb2a401981aa0e541c9817f03ba00626c4c57726f9355e37086df0daa1b6c88489a50b7d284e54389e5022a284a6a2d62b17fd34be5f5937717ad34360858f049a0350f49958bfa99f7404c1514ca987865aa2632c6db1951307eb0a8da107fd166e0de9614875f1b6c63241c58d06597a05cc0b92522307c2c780b90d72166c1d784f32ca20712674c683062a4ac241cd16922ae458c896883920b933265508cc38c5e2a92655c375270532a6801865c98bf18bc7294c5b9c8614ec7114c33897e10425edd2650f8d2cc631d858c920b10fc99644579a6e14ec6b24135939e045451840b98b360ebc1de83b707761b8436d852b17b602e46798b3117de346457a81152a0251b46618d1e81732f6c22b83b707761b842cd83af077a241461983d11af2300c5848135022a15dc05c82f098671b842958d86920b2f6c22b83b70dc214ac2cd83af0a92144c1de83c3120a04d42bb8b310ca70f0c18386530f0104d609a81751f4a4d1491b94c2920b0ebc1de89051856163c60f4905a9821b841db852b0b360ef44828c6d0a763102482cbdb075e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185460d8117842a0bbc2f4865d2a2e2be43c840f38d320f0c183938906461e8c3d287ad269e1f3cab196a907fe0ff4157927b01e603547c6813a821f00641db86db0dc20eec01882e128be05ec01e83bd0502043c14d8699022e13ac81b877f0b2a066c5ff83012676076c68b86151abe31943268fe083b740bc1c9419ba06e13ac3bf83cb0aee4a7443387d510c21ec442f87a5284a0b5440c85131926134c32e8fe117da19345fc4117807a006436d86e1076e0ef4a2f83bb00620b84087829b01720d440ed81170aee16fc39b8528822f0edc1de80b9007a1b6c37083bb00620b8400c945f021e0a6c0cd9015022e06dc2ca85be83371a646a58bff1a6e0c0493884e126761e8c3d486670baa1fe42e08d5928f2140a08bc3bd0db61b841db803d28be0eec01882e10032043c14d817b0502066c08b429b9aca2ff4a369271036e1e8c2df920f2b7d076e0ed817b053616540cd429b877600c41db86db0dc20b841f8810f053e44620edd45f077a0edc05c810f007a1b6c37083bb00620b8400c83f105360d4488c81db0aee0a7a1a8c699079635146d08d4b06021384938933b0f461ea433387f90b821754281947918910a6e6b28bfd111652420edc3bd076e02e4087803d0db60eec01882e100320a0434c81171a962ffc69b830124e2138499d87a30cce17042ea93271ab1045e289949110be218443387a50f621f5464984d30535043e1db803d0db61b841dd803105c2517c00c817b0a260ef4140810b206e3a141e5869f022e043c375885f10c2219c3d287b10faa0ffc0db85bf09a615dc649829a822f2ff47458b02821f18ec2688c648033517c018803d01720ef41db83bb0032043c08590371d0d043e01e83bd00620edc1dd80b928be00645ea8c830db61b841708c850d26043c2df81b7022e076c375863b1ff1076e05c83b700620eec1de803d28be006463c86db0dc20b846428bd51906043c0ed85870b0a16fc0db835108061f3c3e887a510960c9c49281f70bb25624a3f85e486a30edc6418c8506a2214c49284d325ce185430b8c7f002256221a8c3b7190a0ef45ea8add0ee21eac0d08327076e23cc1e688f71161076e2df81b7022e076ca20411790ce045c5bd41db8b7e06dc31d81db0f9e338c20141db8f4a201419186650a9e1884640410f807a0ef401883b7077602e40bd945f00322f5464186db0dc20b8464285770b2a043c08b9441033718ec632411790be21843d2878d10960c8c19389250cca07dc2ec95890bd2515421f8c7f0a06185463a902f18e1043e1de83b717aa206494e885f0f4a0c9c0fb85d918fa17a4a8b8af9075d006636d86e105c2066c1e483510aee043c00c894515da334c0be81db17f500661e4810f0b5a042c81b8018821f2f7c5638ea117cd006600c81150a3e32fc0c98d0080330c0c1e48ae51122223c5768ae30d2650f4270810f022e217c4308867104e1e943dc88050faa0c842a79615269a10c400c43518db61b842df81b706a2042c81b83fb0a3e2bb4571853d09a62b7a28fc115196e05f463043fb821640dc5f38bdd0a7a134c5ec435187923f9c5ef8ac717ce05f494f86930ed2483c9a786eb2466188c3f242e18d620d420cdccd515de2fa4170817d05e21e8c3d4926d269e1dbc7f8819b036e16fc2bb85530c4e33b21a8c59709710b86085903719810b3e18387a50f720c8cb54810b02fa40dc43241db8f7e1f044058867295a15420bdc6db0c7e076c99e85970aee1b6c1dd83b70062388c0348023003600f41de82cf02f6042c09982e123c224ac48789bd138e23bc3488307078645b499d417b859e4cf42cb86db07760edc0188e2300ce01941de903702de21bc0bd42e180ce01941de83b7021618341708171036e4052167d33d0b2e15dc1dd83b70062019c032803d077a0e2c02d82cf02d6042c269895712b223644a2891285c323d4467894512190b3e1dd8d412679076e03381da8363016c47d901512b105ee1c58009223100c6018817b00ce01a4a29955c82f700c426c84d1018e1934632403189b20ef451a8147029206c481b86db0dc20eec4088577076e3e940bd803d0172144c36f86d5134a134c1a882e10a3e228ca018f190062517c1fd8a13059e0f24680855f14110fee167905321fa43d487f9047220206e424b42e18dc21b6c1de8147029206c481b83bb102205ec05c83fb077a051c0a481b1206e0b8228fca350a3e0ef40a38149036240dc36d86e1077620442bb817b007a0f243a48559141a1a6c376886110962e94a2f8a128e9305ec01e83c9028e1b7c37086d5134a0d4436d84d3077620442ca85970aee0ef40a481b1076e3e9403380b9050200143a4808300960bbc01887950546445c06390d312360b3488883608e93051c0a481b1000a40dca2f82cf21fa411c24184b10e91147e99683518dc21b6c26983bd028e05240d890370776204428f85950aee0edc7d2806702f61ae401e80b915f25304583834906a22c241e482cf22e12c262cb89e907f52c1eab6845b0dbe1b5434385e1075d0b3e82982cf02fa28244a28a9c946b14a42cb83bb076e1ae42938685146a0d8c1f980c10b2a0b4c6324a358a5208e40348fe0939f05f4733811518a523a61ff924712492196734811518a9205659f853d16491e561db83bb272233ea110c2210bc51ba6629929f15b1) (ReplayFast.packedGroup 6 0x100c3e787a50f7220140ed41e185aa1b6c37e857700322cdc05c8e6102fa0edc36f86d503c23fc49ff87bf03ee202c1518551059a13747d341e185aa098c15181f7271a1e8c93685530c4e39ba0efc3030eda1da4931926d269e076e9c685510aa60e64274862703ba1d9a09ac0310d7a0064370810b206a328c35c80b9007a0c0c36d82810a7614fc58c8dd7022206f40be8c612ace05ec1e083c50dfa15dc0cd840303b63f8c9ea876d0ed2197c931884b24da4d3c360938d0aa60e6409a86270ef9076e16a8577163202e46eb817d060602342d888170f4a1ee49c696910731066e0de872482f722641ff41358c22285c6ee411382161af400c86e1206a380a087ca730c622ac205bc6b90df9029652a863114c500f637083b7077a0064018810b206a3a1c68480a517e23c1409a403180320ef41db8031007a029629d8afd022a2fd201ec6e1076e00c4085803d206a2bda01ec6e107760edc1de8031007a042c00c80b9206a245c6968d2b037a3424018833b077a0edc1dd86db014a15dc2be8d6326fa3a12052c6e107760edc1de8031007a0cec36d8e890b62207c3ea840305aa135c3f7403d82162bc45f58115206a33d2018c01901720eec018833b02161af41de83b70dc240d46d780a52a0e36346c58c05126a05f4521803d2a9e02dc42e83c107b2033e26b8ffa816f0eec50b8d910c22363c1778081067e0854a8b8f84807b57c401e40a5961e14ec585403d8afa3a8201bc6e12dad00c601883c3060e1a6408580190a260ef43708281206a00dc3dc92092d5200f44c783ff270a1f443e687d303561ec440d87550eb61d741a193292556200415a81df04da189433384ff0a26101430a85b10a8500f61838699078600dc3dc96a924f603bc90487a50d7a064cb0b803d068a1ec43e883fd01aa0ab416d879d0f3e1d443bc81c10a762b3c08c80410ab900f60c981b701de02243d2810b00be04dcb4c8efb02d61d54134871d01023bfc8e1855d0082077410187170232175c27486e6806f0f0c1838699006d00c61e183070d32144c1408031006f1ebc3e78343068a0ffc64683fc806302e408586e10a2640d42bb803707860c1c34c83bd0dbe0a043dc92092d5203bc93d803107fe4e143e887cd026e06ac3d89143246e1d541a1932925c20ad40ef826d0c4a586c333818309ba52dc432403187861ee4b54801902161b8481a86990b5e064c59b84ff006100de1e183070a260a0401b943d202a50944c5885f01aa5a643dc875b24124bbc15682da806f02e400c810b0dc240d41de803d012e02947308979166e05f42c38585136a1ee401b40a58aee0f0c361857d0b5e07dc4c793850bb204dc73192370bc9025e61c857d186d00f61838699003202e41de853b09fe00f46268ad311c605f42c3858526ee1eec3dc884b0f62209c3e7892524b607842f795bd2826585201ec0b900321a6408a8b49113e161c2c28031006f0f0c3d787cf1092217cab195bd124a524415785f3014900c63dc871b241218945ab40198172144c1de83b707761b6c14085ad007a00c4a2f82e10032043c18383c302f6042c81b80970d32044c0cd81db0f4a1ee42ae92092d520774077927b019e0a6c3299123166a02dc27f85010dce189401b429b8786076c3dc96a901de1e942ae920903ba010434c8307053e0b3c80a829b2c350b3e37086db036e16fc08c85770e9a262c3a99698853f0f0c0ed87a50aba1ee490481dd0d321b8436d84e10a021b9c312829b036e16fc2bb949928490a6e3128699078632544c79015097e17b4322419b8db60b840859037012e066c26988148337144c36d82e1021640dc089869907860fc4167811510ca1ebc3e78849183e05f4ab183fd0d8206340db9345044e0b5486981f72daa2be46f1848122f5044e1e186e10db6044c56d8c55188205f420d96a90aee1ee42df87cf293d044e34c83c30b5a076c3dc92092d52033c5678ad109c20e44312818e819f0c1c34c927b02fa064c64a901518664e1204bc10b206e0f0c36d86e105c20fc4289818d033631b46298ad911d630fc34f811302fa106c28093770aee161c2c2917b0f821ee42df921915f2219c3e781b722fa432caf68401095e033c15980968337066c741811516c5066e1e183070d3e066cb0a8c61192a40543e789cf16a2586c30f8b6083370f0c18385ad036e16fc2bb8781284a262c42f80d5034a5a643dc92f72d521ddc4e781c082f7006401e810f07860c1c36d86e107760edc01882e128be02e428983bd02f6066c19187a30f4a483c3d6934f0f9e4824b5491390f861a7c7f395ed0f0240e49a684bf057258320cdcc6d18a62b640be93770f7e1f043b788670dd205fc3c0417b803200f408780b9076e1b6c37083bb00620b8428983bd050203cc0cd84d302f5076e37086db0f9e217c1ff817f2879066e34c83c3131e1b040db8849108e16fc3dc920f0aee5aa4a1e8adb02fa31520bdc2810a2600f400c810f01e6066c34c83c3060e1b6c37083bb076e00c417083bd02f6185c0ed829b287a15dc2df81b72c2a4e143e787d10f721ec43ac83428537318c0088c6683b70c1c42f88610f721ec41a18759068905ee1408513007a006408780f303360f0c36d86e107760edc01882e102f602e41de8c231596305c60e8ea105de19742bb95f70b7d066e1de86db0c22)) (q (ReplayFast.packedGroup 6 0xdc018803d01720bc43d4876f0f4649b41dd81e1162236946bf817d253e067c2d784af0aa5078631a862f1b0506d605c83bb022600dc01e80310dc206d48178d670c6235ca0dac53b1b160bc43d4876f0f464d3c936853b161605f494f8ff1193216bc2a94113806e00f41818031003202e41dd86e1050207840f68d6f1b462c3c49d902f02fa3634270811319220bc432387a30f5249b49a7876f0ff23f6c2a88395033e140c25b81b5079e03347db4113877602e400c8da30dc240bc6c684e1007a118c01b8031022636b434a830305e21e8c33385c1264d07b60f08019006e00f401880b90a260a040f6826d02fa03cc54c8ccb028e514c993426d806e00c401e82f10f521fe40f0801901721b8458e8b49205e2cdc27089050a0507b601b8031007a0bc43d1934f24da078418180190dc21b6c1ca8ca917f60f0413681ed163a2b9c5ad902f0d721bf459b8577250109b601b8031007a0bc43d1934f06060e541e08ca903c2006423180b91be6332ca8b8a9919d208060a38373245507b601b8031007a0bc43d1934f06060e541e08bfb1fe21ea43b7926d03c2006437086db033e080481781ed095e3f6c2a98d891ce5080670286b10dfa15dc2a986271c0107b601b8031007a0bc43d1934f06060e541e08bfb24da006437086db205e386462d84e10d6255c20f0c037007a0c0c018801901720eec36d81e11b562d54754817d05e21e8c3d4926d269e1dbc1ca8ca917f6067c1e08cd71d8e1ae437e85770aa612bc71d41e180320eec31a8d7d0c6a00dc01e803100320bc43d58853174a38f401b8031007a0bc43d1934f0c5e006405c8b5703c205f475641e186062fec1ca83c10f6a3b3201ec3b7003200f40e2cd1f0c62354201ec3b7007a14ec68c86311a6500f61db83bb0dc200f429f8cf1205e28aa01ec3b70dc200f429f8af3205e2bd431a8afe807b0bbc3709035076e0ef429f81e1023e006420c84eb0a12015c0de803700621b7c36a803d24ee1f3c3e887a5109649c419183270cc21b042ec81ed18e2071468841eda05e5b44a5a41e1945a40bc039ca2f0c6a28da01ec4eb0dc2142481a83b7006e00c4b68803d0342023409a86b100e606ee9738d16826b047c1de83b70dbe1b54b2d895d160207c415140738dc20edc8178073012f34843188d5480e70edc31a8c42807b1db4931884b24e20c8c1938c710cc240bc36085d9296900de00c83bd076e1b8401b8bf50a762fc429f8bed205e2fbc31a8bf6806f00f400c80b9077a00c40398c4d02fa00dc61c84e1012e1da43f9819f0a0612c46154097877a02e400c83bb007a07840398c09006e313461c84e102fa49b49a78551195215dca418be0806f00f400c80b9077a01cc626817d077630240f080310a261b8436f86d5050213f42759035023e049404b8135037206ec3d787cf10920ff40f68ac917c21a6418383430d820abc01b854305b64bbc3ff41ed88c6403c7d58c57174a31620ddc7b9100a5aa41ca8be10cca4dfc8104135a5064a7a04bc3c32da22f82039c0b9077a1b840398097026a14fc60b4135a05e30a431a8c4e812f02e41de8073003204d2039c1e1007a006405c83bd077600c436d8097037a01cc29d8c0480e71b6c1dd83b7077a00c400c803d03c202e404b85af037a23540dd817d0dc21b7c36a828109d640d408f8509032209b4b688bd707a2303c358965b160225740f685271eae01248af916520be14fc10080732d7109b627581e107760ef401e817d1d42303c3588527026e051c87d8bd6812f05f494f87690ee21dbc9a7881f0fa614ec04b8c050b6215dc2be96c9181e2f5c35887210df9025e2cd83ff07820f0c9d680972d924df45f4409797ba02dc04b41e1807a006405c83bd077600c41db86db13fa282450589ff02fa06f496487710ede207c3e9859b07fe28541e081db8d62066e9d686fc819f189c0c7403d80320ef43708ad30a7e14ec5658acf205e033a01bc6170c2a315c0088c58806300dc00c83bd007a1af48e1819b077a00f401b80311409066e1de8019007a00c450586bd237100c66868030826b313429d8c36812f31041e480971d4100c601b8019077a00f40188be10a762f72086c6311859033e56a8635159900f608586e1206a00641dd803d0062042c35e80cf1916290c7828dae819f0eec01e8019077a541a01ec135021600c43709035022a00f40ed8cbb0c5e32f201ec215026a0454370810b021a40d401e8031003202e41db83bb0db6076c65c88ff196e066c0de817d0f9e05ec60f83c10d62033c37d41db821a04d408a86e1021640d40ed419b8f721dac09a811501720064370810b206a00f41818031076e0eec36d8cb9196e06f40be817b033a147c1cc8da1011a098c35882a309720b542bb819b0805077e1e488e883b7042c78295e1192d04d608586e1206a043401881350a762b8c78289d6826b006408586e1206a04340188ae7166e3c149a541138dbe1b54a8b93c30b8e57ea088cb4b0c5e2d3a086c6e10216044c81a803d00621af400c80b91946051c09a8b270a7a398459b817d021a077c0bd410d826a1b840858113206a0064593853d166e0434088803d00621af465181470d721b6c1e083c9078a559c3e581db03bf06dc1b9816c83b70a0405c80191cc225d44bc8b3702fa1b6c37e857703be0c0c0ce808d03c2) (q (ReplayFast.packedGroup 6 0x15dc0b5861b121a0cf429d88fe867b049c20c41b18362134c19e838710ee115c3a3806708c61444275841928724cf4a298a0f110a15dc438885910d114462888387110626242314387870e134c0d8433d8362134c288833d11060e1e9148dee867b13fc0d841398e1e04e20d8c4570a22255c02d806900ce06c41ac88570782147c19e85392da2253447281b700d20194827810b024e23641ff87cf0f4a0e1c1934539867a14440d880670a72255a19ec33d0a3d14e69748539100d147e03380650a3d14e6b51806700d2215c02d8747141e14c44a641b180ce01940d8851f82e221d20d8c0bb039e016c47d81b700ce01940b785390a22255c22b92290a3e4cf42bb8597036114e6085845700d2019409388d926ce511a28fc51f0a7a14dc4b9451f929a14c44a545118e1a2d4c364926908c6186c48192690176019442244ff8a76134c231445788ae01a4032825f05de13fc45a45038b8617f227fc6391261115e22b837d10e5115e22b8463294a01940b4928b1286122c4988635127e114c29d893488af134ca5242db89da48320e3c12706f6071c032806702dd071e09387850d0a142c36c837b209e0ee422b82db038d12ae704863317250cce1658bc2838f0be4acf81c72c050b6e42a8333089a0b6a22bc30d0f09112e183830317c11126229926b0db24ad2218c70924f9106e34680fb0a0a2572202c6b10a4d100e7fd967907b1100636b865c87f7488c15043cf8e2219721e6c01905510f1e1f7948b07ed0f16042808b219d0ebe34b8b12872b0224042808b21c50e4e2b985108723482c287435da09a59ba1a8c5190a2e472a1a2c5170a3247aa191c063097a4c72176cb010a190b86280804308950ad636682b485b7482c90242cf8e0a5a4a15ac687053f13ec27c802e85371c1483883ab0b7d09b682c909e84430ef49d84001855e034c0008ba683c352a453f41b58a7a14ec5c841a18a6e14f45d5419b87e20c5c922417b8a3223f209fc03501a201b209ad54b14c9044e56193ed11f9033e1109517089d02e628a8517228902de5e8959a808b1b6c7fc403dadc62cba00ccc2f0062006459080378db6045a00cc019006202e461781e1019e0edc01b8d530dc2011473880b7021600f205bceaf02fa066c66d96d1154d0116757817d0db613f408a968b03361e8c3d48cdb24da4d3c3b786b9022500de01b8031185e02e436d8ebb0c5e045c7594037806e05f46178031076e34943188d60806f033c01b811509fa07840de8031017230bc1db86db0f8e1db43b4876f24c61fdc936934f0fa649c41ff83c1026a4a049cb8577008a320c05b8456808b1d140228ff0826b5a2c6a4403783c206f401880b9185e0edc09a8e671a6a05f401b40c98d3615f43764037876e02e40188c2f150e0eec0f08d35006e0dcc0c681470676033c00c8513050205ec8ac912f078e0f140ea813f01920bb43a992ff22dd00de01b8cbe826b078401880b9185e033c1de83b70dc204d40d081b5205e40d40858b4d02fa066ca708ce0837318d471b41b5837a06d40be8cd3206a0f0c0859436836b13ac0de903502162f4c0cd8cef144e3294358811f0322149c39b80490371068609a81e1006202e461780cf0dc25b4454e96d7036904d61db8c2f006228ec1db8c2f0062033c09a83012da2320a09ac6e1206a042c2758509076e30bc018892903c206f406796d10646320c3d49501288e1dbc6b282d503421ac4046813483db1ca41ff41e18db6045c0188c2f077636dc3178dbe83b705f465440cf985e033a0dcd15d08fa416a067c01901720ef401883b707761b8456c8c5d181a314c5fe81bd02fa033c0dc876b100a1ba4940810b206a30fa0dcc031077a00641dd8c0d15b231740de80cf102e16c2067c3bd077600642bb86db006202e46298c5d0afa31b435886fd07822b6460681bd26160ef41db8bfd15b205f43dc8805072a0e5c33280cf0aa906d6932910e833749c49398ca8808b13849408fdb0a0614e42bd86270956177402284488227261c5fd92c907823b3c757955f2ae100f681a8e70806f0f0c3db8ca8806300641dd8113033600c429f8b0e8063044c29f819b022600f401b8031003202e41de83b70776368c0be81b50c2a185c6d680111b5506d637081b50d7a292435884731b5e13ac81a811f0322149c7ab804922e611f482f41b5a53236c20cdc113006e00f41818031003202e436d82f10f4649b49a7819b0a7e06d494c933b0cbe1a44104817d072a3fc42a88555078215dc31386fd1d9906d605c8031006e00f4089819b0a7e0bc43d1934f22721e943e7920f0502144c07980190c2a14f435f81db142e06d44a28fe717f60f249a686eb035206e40be8f2b055a12fc4ca930083b739b466c96d1154506d666e8aa907ea3b220cdc1130032066c29f853d166d066e01b8031007a0a0428980f30032066c57396d113b9066e29f8113806e00f401880b90a261b841408113036a03cc0ed819b03c240bc0f696d113a907b6570863515d1078656f96d113a5066e17887a50f9e1ea440d876f037a49dc2cd910f0782066c65096d114b5066e37086db205e0d7466686b903363ad20edc037006200f40da82f10f521dbc08980b903c2443c0ed41e1822614eca1441db8db614ec17887a50f9e1ea440d8b35037a49dc2cd83c103b639a20dac113036a) (ReplayFast.packedGroup 6 0xdcc40f8873078204941ab881510ce1f541fe82d520aa01dc4374815972a1baa1abd65906ad04961b9823d0d6e207c09248078fde1ca42698104900718bc59d47f38c961822394c23d0d6e0db417c87472d7e415402587f30e5221dc5af95c104491ca61b682f920aa5afc025823d0d6e207c439807d0e520f849f180c68fe7012c1b6823d0d6e5694040880310ee08923f7c23d0c9218221f9c4d7018d04161f981052a951f0e184836710e904161f9810504ee1e5c29a8c190c2e315a3cbcc150c2e311a315cc130c2e30ea1f9c1050c56554c11e86b706120d9c40a83f306b518aead281050d6e08f41b9881f0102415412e82ef0c1a512a1afcd9d0c2e35aa1abcde30c2e39ea082c10506ae2a4c3178a8e86af041429a8cc886070c0c0fb8922820b04149018373010241541778797102d04164398373047a1adc40f86bd100e3754346876d10fa18ac3e1887f020a0d7c928899906ae4bf417687290e3a01dc12e4105963a0c4408292931a1e21e43f987ef22ed21fe317952a90fb14fc30b9520900f21cc1e08373047a020482a825d05aa0bec0fb83fd0f9e1e94193810b100d21de01483132ab121d640a835b2c124e44ae143f387e6193415e487386e61adc78f427786e608f435b881f04ed201e0ea817284ef09dc40348718b0650f2092c76d209e0494437c7292c9521a69cd84cb2141219618883db28ee391a42ed251280921660e4871a90af048401742f785ee09aa0b4c56f02d121162988a80903f0c54b36429b8e0a0a6a210c3e30841206634686cd2a163baa40bd59d170920563c9821704660ed418886b7047a0d7c50888078e525572401c309000e200c07b835e874b0e94aac4277842e09da401c60d137d1ffe29d8e74891f123ca8a45f9839a17e23fcc3012a7512ce1c184b28eff13ac2b9877f206d1fde1dc96de80d3072c03447f382ea05f443c8df28fdf26442be85831bcd12ce38993a48837106c58c41bb8376321c0dd84b319e106ee0dd83c325ce329a3f2c3830e8d1f2e82786772b66052a3e3d52b1c011f0e6fe85351bd11ede40185548f5b0e0c79144218d660dbc21047a989d61c9214dc29b0df11e7e68a8d75078632923cac0bd03a9150e2a186fc859f0fb4167478b8d4e0a6c9f54785aaae30623becdff0a6a37aa3b6c6812c95144628889d2880716842014767852655ca20dcb230a622c6a060c5930181006e00d841a8723006c1c8475f803644c215ac01b05690a7e00d829e8537006c14d435d80360d72176c01b05d91d6e00d895c8eb3006c705474980362c02067c01b019d066e00d819a8757006c1d54421803610823a3c01b0f151d1600d891c8283006c0a045bd803616f2164c01b0591083e00d820e882f006c20b448f8036123a394c01b1f551c9600d95ac880f006c203446b803611aa0a5c01b0295100e00d84028e43006c97c471d80364c1a38dc01b19f11c5e00d96408e1b006c72e46e9803657ba373c01b201d1b0e00d94568ccb006cb534661803633fa32fc01b2bed196e00d95648ca7006caad4647803659e2322c01b2d0118a600d96848c4f006c8cb462580363fea16fc01b05bd188e00d8f0c8c43006caf1461f8036581a30dc01b2551183600d95a6862f006c18b45fd80365542227c01b089d17be00d93c88bdb006c9e345d580364c522d8c01b1ed9163e00d90028b0f006c7e9458580363f822bdc01b1f99157e00d8f2c8aa3006c79b42e980360ba2063c01b018d00be00d802e8a9f006c9054543ab2a1bea29cc3e91ec5147e00d86b12b665712288c115140113fe185837d25950e1e1c38dca89573e3c2b4446384fe5b0416586fa88af473425544198832372c3178dce883318d41c3c6311c110da600d86b30f963cdc37c434586fa1e4a19ec4350ac906c61f48bca82d3006c2c9829b0187164c98240c1a80e19a41d9875f030e0da2034c38304d5019e2c987050b7d019607b814c8037006c3e2801b05f2019c00d806900ca0e0c12f40679106019c06084d30c52106427f887680cf01a4032806704bd030600d806900ca0de412f406780360e0c43a405b8ae248e2013d45d0cee413a012c58f2789006e01281b100b6006c0138463004a006c03380c11106115c8e089888183006c43f405b80b61e6c4a984d30181009e2698874804b009c01281b109a6030400d888281834a2c1bf8168804b009400d8065004e122c27f887d08a621da013c01b10e90096012802681770f0cb1d9208804f009c02d86351291009e032848a804b18442e18ba51092208421f85df0c6a18dc0fb85391171006e0d8837300360304032802512a2009c10a82ef1f09009e00d8955116d008e1a291468037006c0d8837d067a00941c385430a2208941c481f70e8e0194013802309a605a4061941d0e06174428f868d091602ec2838505200257ca28fc97b130223744be8611140d144610a8511117618e44ad451180ca4eba22bc6810cee01a4305433d8a3e06c41be8511070e115c83180bb05aa134c32c865b02160cf4231816901861bec1e083fd0f9e1e94938895f11d914e61779062818705a403380c3286214a205dc0bb00ce019429c454389fa147e05d806700ca008c00d851f026614e67cd816a8a3f0df40d84511871206c21c3c4d3070e118c0d883890a6a24321c3d22908c6019c03289011366)))) (q (q (ReplayFast.packedGroup 6 0x567c26c8e02883724a435e8a1705f2489431d94550432251402d86bf0a62181420d8c151a16327c5d88df0836b440c0da49459252004449494552786016435e868b128a0ecca2492250c96286422e959f202e09145418786928b24a4a2a821905f2251472d863303412516494805b0c09250e2b78b6c8c0b171c35a860528aa4f0c02c868b08ba2a0cb2d82470ec25b2a49fc8ed054124ee29b853d1cb124d6347821109fe0df46ec8bbb066124a649484190a7a535a494c6170831240eb2e95d486d30fc41fb864d24490d8e3259224825314f4540405b8252016c084c5bd0fdd016e02d812910c6240a082c3e92a45016e082812906c61acc365868b2cc20da4b33951b0c3610dc2a7874902861a1cb3881090bc20fa402d818c86c704a4431892883d707ac1b149318af609aa48ed25f04b5240626b862490c71acc2de814a86d30da432785bd06e655a406343698e060da432e485dac662e643188b8690af09841a5825a8fff16842de83f28dd313dc47f45bd87da1944b4f44cd8c7238521c3c63914d50b9e10c8f68845f546c10d802e82530e1c269810505ce0e1c2b9822f0252136404e82ef006e4c5a15ec749209d08be00e8459057a1ffa094c105070e0b9c26881292cce1334b30951b0a9e16f4017904f0e1e1344374946909b21d249cc80f910ae58641f3865d077e08bc1b24857a80a54241df83648dd309e413e82c10cb919263248e4d0c722f3a2dec68b0b8e217437442bdacce1a2c2f186810cf619d415e42e7820a0e1c3878117020a0e1c173821b0e1e240432e885709a21364266868b0d7216f40a381490106031c37388632dc2178c6dd834986923dfa480c4d10e890b9e08283872c9a1c3c2f49663009a0b9c32e825b09a2593a42bce5b0c9318c43198b9885cf0b9c17d8649070d133691284cd05a6215a479c4d909a23d422dec6b912010e1e4948387020a0b7c00e951b0a9e114c2de8143243623cc28645bd92520e1c08285bd08a62472495c08106e60982494c105121a248e99682ef006e085457c82a88303494c0c0491d8bd2122c12985e30bd2122c33a966a923714ec2988e2491bb114c46e4917984a063a0b7c4d7091205cc0b787951ea1181e69485351a5908fe35b864d047e181a489ce730a6a397a487c53b0a6238943188e9080e301c46cd85311b192436a96853b21d92416a5f8b36870f0e1c481c1052a361af4701954b2cce59842a788ff005d04a6a8d83670612086490d85e5066a17240949686920310d429348ff8d7259d247dc9e1037a2a8a238d62924490e1e082951b06e611c447d96672cc21d240178143070d23ee08286bd086a594c6ea48f58c62063a479c0f7025601543ff48efaaee52a2476c051054923ae174842291bb599c2f186810b960bb23ffc5e90bca116437344378d161b9c38e85e2870f05bc0b6807d03a90d4e05f81d4820b23b446e87ff070e0d4c08284d3086e297c30a88ea886f15cc38784eb14b240dc6cc96a108be204409584370b2a283c92896ca91db23741c387ff020a5b4426988eb0c2a1062475ce070a6e3a5a472d08121cd21164228a8e870f1ffc26988e511d618541c348eb820a2394703853d1ce9239630b81050c2218d46e648e38c2e4db245bc6311c891ffe46e88bb11ba14d43ff88b6913318ecb4f47ff91ba1ffcb6888b8912318c453847ff8ffe237445d47ff8ffe185420c88dd112222623ffc8dd020a1ffa46ec611020a236631a862f1c99235693095f8919f18dc3178bce917738ec3188ec2917329c43188aaa916f389c3188e98916b18c46da48b18c72389a451caa1113314ec540456d853e15b2448c37301025b843f7488f8ade1b8a40cc3b307b656a21a9c3531032222e1f08857a44a1314394481986a613361b682f9079e09ac03484c501ce134c06382d12b850d4e91284cd06a60eacae043538d7a489423884cd06a6215caa5435386da1d1c17c83e1111613ac35c84c5018e038cab4825f10320d4c83f95969117215c70144cd88e20db417c8bb504d511c691282f9099a0f841b784c5018e11c4071940e899b0be41b7826b11165b8416884cc911718a4135488590f2131c3f442f789b61ce417b47e989da15c43f446058c961812441c1fd139121fe38882e91cae031a43bc6e116d921d67d28f0290e702fc2d3486f81ba580a42bc3e10fdd201e34686870da6142a3f9c68d0d9a13b4343407980f2115424547ef899e0fca3e1c4611c9513eead88e6a87cf0f9c06344f989f213ec25181890ad104a609488568f2f37a42988dda8c931344063448f8d0218121fac4eb08be14321abd6bb0a15041611e860906ae19342c2810507ea04943cb95d51d9618c429e8a5486af08f43048105024a0fd46ae86490f2e4d9432584eb0d1a08f454186cd06ae48ec4cc861b091e59dc392479789d61adc290476d8db219723adc64b0c9a1ca626c80c68c57296422f8d9886bf09bc12d4357aa1654643a2953e857b1d6c287427780b254fa092c23d057a1fcc32683f2820b1fbc394880706ae041409287970a6e2802092c23d0d6e1f0a082c357100e1fbc394810504ee1e5c29881250c550d5e40387ef0e5204141ab835f0a6e35a40928a3e86af0c7440387ef0e52041435e83570f0e15cc3b68817a09e2056284822d2a390d5e3f78729020a201c35f823d0d6e) (q (ReplayFast.packedGroup 6 0xb7a11bc5311685084e1838398840b14ec2988c4482f30eec17584b282e3130c26283c680f705cc07b8170808b2abc51183cb149500c602d854b008a0394018407788a617a2018c0770a96134c02284d7099e00c43f283bb10fa1862018c077099e135c2a582ef008a01ec346805b0d7a248c11b823b042608142a782730daa1b8401881790a16498407d887d0d7509ce2a58077008a0bbc11b84d7099e24fc43e827c848b0abc5d3423badaa1e3c16882a30482007c78c42378a9601dc022892309ae0bbc03d868d00b61af432e876d2c621b44381821d119e24fc109854f02f21e3c285807924c20e2c07d825f0d7612247bd41798a9e01e4095802f089a0e4203cc2370a1501162a5807709ae09cc03c80452d3a0eec17788b7119e591a03cc3bd0475011602d82730a9601dc26b807b0d7a01e40288179008a19343f74237907e1d220bcc4d705de0914187893e80f30bbc0bc96d5008a08dc3c8809d1f5201e41c5826084e701dc2a584d705de0edc49f82730fdd0cde3178e8084770bbc10882a91bb21a3c5dd914f066d0876b6a878f054105be29d93a880f701dc26b807b099e01da03dc54b124621f403d40e585de0ef40b78dd880f7039403d417987f65b5203dc07709a601ec10e416f8f1e084448e407b80ee152c26982ef0d7a078c01886b5119e24fc0b7866f0cfa1a0427a96490d8601ec58f834e82df52243af823a81cb152c17780e5076e21fc49f40e582de039403b84d302f213ea072c0770a9605bc1b182ef01ca233c49f9647061f488c30440e580ee152c269805b075e020407280450c760c3c0fb8071121e244c303947b122d0c3e2a5804500ee0204177825b046e2c7c3c8424585de0aa415282052c8d05be2a580770102039426986bd06c60bbc02d803102de24fc13192232daa07dc399830f02f24e74a4391f30a7630ea0bcc61111b105be04080e509a60bbc9d18b1f02f252041a782a902de0914330436389a60eec3f283630c31233e00f82052d3522de1dd88ed0e3121fe13980c690df033c1de886e8ad352a42b4487d8e06163c312865c8c331864b4e486f843e0c3408e833690bb0e2c4c2454b8a9601dc1f9c4cf067e0fca3f9d2350bc50f6631283d88f5318949fa44fba7b613ea325d4e31ced0c3e35e8be5061e184429d8d30889f133c3a2430f9a9a18446a7430d8d060c34187844f0bc5087610e8611114517aeb55848a8a9701dc2698ba900ee17ac486805b0d7a394480f82df2a36114c95a810711ba1704341921b0bd25464370810b01f207dca9287a907160fc4325885d2a5a156c1e5909d2a02562c8b8854b13b5192e02d83f103a62174a96864b001247523d4c6e109ae48942678619ac321862399c7250c223142392ce7d0a763b2235fc8cf1da9192e570863115d519260408383079f0be4130825f1eea0b441e746198e22074447546178d6a13ac3a790348c2b361c1e18d268477182411d87ee86c70d8c43f46058c0a2dcc3178b748c0b18cc31b8cde8bd7394403b953d09a62432212c76d084a0eac213450f8aee4052266c383274d0fd635a941880ef0fd4491807708310fd61168077899a01dc387811707e901de03b89230a7e238a266c0770c2a192222fc14528a50fd630a861700ee22dc768407787ea004403b40d981b20a9203bc07708310fd603b822c87631fa491d422d845a2e2c3188b96845b18cc31c8dce836b40dc116862a80ef133403b870f05de1d6c32e4077899a004426680770422133403b83bd036a4ee41d886cf0616004c43e868d0f510ec62668077077a0bbc6ec89350552488c141d40304b501de43e8077099a17ac0da86b50c0a0814109828307620fd4541848708f609141239082876313341098205036a13ac35a82ef142e016c35e838b076200acae543b189d61ad41db86cf0d1a0c5c1d895c32b8e1c344d493652b2d0a0e35a8605042613ac1db82ef142e016c141876d0eb20c5c22f850f01f24912302c3b705de0aa47d482610e661b64437407780ee21f2079c0dd00a101de30b84cd142e016c2f58c4905de0a040da86bd0a2600c403b81f70a7e36ac66b8b551d8e315c6a68c7b01e64cdc0c987a687eb1d241fa46018e9240d203bc2a124460964541825b071601dc0b283f48bd71334b4e864b036a107450b85eb0b4e0814109854f291221f22f5d69d0c964f4406e84da899b3944236870f28aa1d6c3024387870e27ca236c53f2a5910a61228608883714fc4fa4297a8421fca133cce52b7906ee29f8bc4836b24a4008892928aa086420d86bd1252285c0da945503ee016c0dd8d691baa1c3c302863b04ce378c64e82d91825099e29b84cd034106ee35a892928aa4f0c02c868b00b6117492c8df5086a0a0c54181bb0a42470412282470c024dc47ca41b592524e7c49494552786016402d81b50a7a14c422e81bb1cb618cc5c741bba8aa2a0c122951b0d9e51549e180590b8e1a2c35a86c3005613d414b82831506149c123865f1f2906d64949455270e016c50b841b07e24f0c02c85c70d16174c2f5853d0376186441292d70a6206d422e9259224a10d42148ed300ea1c944a1846d237e396c5c7826723d11886319818e8c0b1974121860888372514302841b1bbe18cc5c64605802224a220dc71112521af4345922505f2192c326841b076651243118a190c42) (ReplayFast.packedGroup 6 0xf0c90483ff07fa06f41438ac4843f0264009952e8177087c0ed81a10fc1010634c86c110921e942ae88530faa1ee405d8040843f004c04c81db031e1a6401886c106024cec08588490f4a15740fb952f043e18e414780312a5a5114596421f978e14ec5d6861f040b14fc11641db81323942020c6990d82214c3ea88490f72281c180933b00820f0c9048c6b07f90266102809880cf15bc03340cf89e61ac4b52409980260264491869900621b0442487a5031e53444d189048133026434c80cf00621b0442487a50026063c938810b140e07dc180868d0ae648ec82784dd046e1a6401886c110921ee4a6888410cc2175c6aa81db1d6102664918098843b2cb44d18e1e8133004c0c78699019e00c436088490f4a1f8410f821d0c6a0264139421d8026033c10f80190062063c50381f70d321b0442987d50d7a2cb471f81bd24ee51149db83c105aa14fc72987b5043a373a04cc69900621b0442487a524e2042c90387b90032281c0fb88530faa51bc31a8b5d1d8635540de9277288a4edc1e082d508c20f6415482a11f52259c04c827502d626a429f844d0831087e009821f04cd09ce5ae89a31ced099e71f85351c55087e0098635021b52ac76140cf9246004ca6a40718e06045a009c01300e2033c086821f0d3200c436088530faa211c907870f175209261339490843f237c067c0cf0492004a067c013019e082e269853d08310436387810c819f1f840678071002609cc76540cf8d3200c436088490f4a033c76586310c5e53244d18c2c819f1a6401886c11092004c0388d99043e4864067410d8d62165c28f84b8819f15cc34680190e1e0d943308e2300e9004e03887e10026243423680cf024e394490b822c819f00c4728855b045a281c0fb8076802701c43f0810d019e004c3178631041638ec70c886f0a7a3722105c6310a7e14ec6e2886f1d95004e34c80310d82214c3ea84eb024e004c90386310c5e5324a7a81bd0a7e4edc4c78dcb1c960f0442a844d0d62168450b840704161742086c10d124613c2086c62f0c6204344918e3a821b033c03887e10a7e248c01886990d8221243d284eb0c6218bc34688530faa0064a64810d083251140de8a0724e249dc42a82d5276e07dc08583c107860a8472592070f6a3484358844d04ea174436140cf868a1f8431794ff0a7e18c46bf8d67019e047c08344f1a9ea0df629d8eca868b51ac29d94fe843f1e94487923a80e301c43f0821f068a0df427886330c6243b42988b9a89e3049c80e86330c6208b429b8b9a86fb087c486834500e21f840938631020e13c21a2c21f1ca1004e0938012843f01c4102c7e106fa087a0d0c219068901c60d080710fc208142698631184e14dc6084205840a189c46e87848c4f14fc29b8c448343224401880710c4e134c4918633034208b2448c03100e2189c34c86c110921e94938810b140e07dc11b46278d321b0442487a524e2042c50381f70c4e186431889a30f2f386429a8e148c4f18c4278861f88a6414428644f189e214fc29b8e2489e3371c29a8dc889df14fc29b8e8e846f413c34085e480e300c403882370c5e311c2988c3a840b081461a8535187108de34c86c110921e9431794eb134608da164c93b0f2d01c672882c90ae61a3434c807100621b0442487b90f4a198426984190a6e18bc5a18c471a7649c41e18ca90326263a17ac2f51d1a14fc6f442f58a6e1062164c62f044318c4a868e3a80e31f84a74814129d201c434c80310d8221243d28249044218cc5b28abf13462e0a110c03100e253a434c86c11092088434084ef09e208bc2f242498e1e045a110c7a50c62413c08592711805087e1de822109fe084417792cb02460aa417a809c8417082c16441418c4e08649c940138282087c00982492c6e116430f4071a4061f8444888dd00e122463178dab0a6a367241fc4ed2c1e21e23f0c891144a22443f08a852baa14ec2698aa48fc3181c34c88910062293c3608847241e238c527869900621b0442987d50fc22a944c793b70a7e0f0455c8a6309ae0f62303c89115265764303853514c62a9441f9033155524d6317951091232244494c6330c6227ba48ec6311b8d245e4eb853113b122464918890922729ac29b8a54912318bc448490f821618bc938810c82731b342b78138920b536c73b48ed8b8e2b5a17ac0bd05ea2f0c15048eb8b1e0a82471c8310e1e1dfc2bb87811571237e3198b80916f283493848858e064002161c2c3048121fe3188d7a90fb18bca87483f8c6a29d23f4c6351c551db63188b6e8bcf18e45ba4417ac6a2df2009c3bd2772105c2f386830025123e065876c878b1ad424740938196024a1d1c08707890cce1d1833289cf03d427347e5871205b2361c6cf0d8507be35581ee88d71a3c235476d807e237a24bc039092d12a60d484a88e670354b8242039e1e080a33ec9df2966292a330c70f20011866482853b0a6a2cca306ca310a6228ca303c5371525152e8a782a889eb1fa42518f9311090fee222844314d10f1e9178211077a3764177922312390e6635a84eb2b950da6ae0837d07724e2c1cc8368875f1a1427884ef0c1a0cd21ccd17f07ca15ea1c8c53d15110d8e35e88a30c6e44d2187c54f209d0c3635a84eb0e9e481a183c06b04b90abe2b9861684e7049c81b423b84320c341be8335023a))) (q (ReplayFast.packedGroup 6 0x13e027827e828317cc03b8141040b248c102417fa94e1f1a0a0c5f300ee105c05b8627028205fc3188e2f0a6e374a0bfcea50a6e38420a0c0b7082e17cc03b862713861c3c2b983f500622494424884f108e214c3d287b91046483c3ea86d50bf61bac0a0817f0d4a14dc68346eb9b0605fc69145fb8be601dc05b84170c4e1b540188925109e208c4e185730d16198411685370bf638aa36ac0b7082e0fd401889251092211c90788530faa1ee43d285f300ee189c34585730c7218c40c786eb0cc20ec436a85371a2635cc4388df68dab1b5435046eb845a14dc5db46db9b062cb471f859b1a451b1e2b886c68d4b1a945948041184d1b565a280410d49050631881410d411b1e0c380ba8bf718cc5cd85fb17450bb627582ec8c4f5b4431346a59a3618c469e417fa87a05fcb0a46a190fe367a34ec29f11d517ce491836889eb29f44ed4369921a134c1b441eba58207aa1fac41709ea0fd42f984170d3a135c0e8921c8d3b0be449544f587c640421fac4d30be508f611e83f488b313ac47f81db88b211440ed43b1876248eca8c843309e917e6ae886391225141628285350a7e37c2282c5051c090816102952c8acf3d84a2d85668be70be420b85f9202217cc9cd83e30b6e09aa313d03714b213ac47f812a8c3f0f6cb0f45f986da105a2f9c7112ad2580a2d5c59d273509c60e582708a0b14dc74a44ff816e156a27bc2eb255909f6262827c88d71674ab7445d8e2616ac2df444f8dc216fa20bc0130bd2515480882f9067e546c120835f07060962208c4110a7e555a1e3c4f7078d1046622853718310f1e35895e7296d0e4629d8aa884ff0a9c20580bd04fd0de6387837886ff0e445334369845a14f4876436796e618e465643598ade159a10cc21917650cd60d9841085cf2ddc173430b9f521d940b542e783d23e2214fc6cb03e2118a11dc70707ca5a4a10bc2171c8108e611c8cc70d42339a11cc6a30d4a3a7a119d4bd1cdd086631b88b0842f14b4716420796b22cf42968b46816f02dc10c86cf076a0c2c19a823306ce08f4a6792951ed203dc103821708d60a7c1b44219878e02da029c0532c85084627994b6823b58f470940e5848e0d6205bc0e5016e4a4408e412d9d3639e42968ec4823b039408e856304220ef420b40e5825a0d9c07241819f2211fc81f412d86fe04742b14121a4264b1437d411d8242047411980128243394490d8e51043213fc1b390310242049c11d80572cc50486728821909fe0d9c818805704720c243c9811d0242060409641219ca2086427f83672062015c09086e70bc908e6728921b09fe0c2472882e70daa1a3c3598b7704320d9c81880570472141422e844f00fe1c5a227c44f04c1141634780570242141437386868a57165ca41435b8cb2096211cc6b307da08e41ad43d38b3a1ac429586d909710cd61e983348bcf18dc5cf43d39246047400980b706fe0f4c28fd4ef29a50f4e00983b9a9de3b5a1d7c3d31c650da60069524866b02dc1bf811d08890cbe31a8a78816702cc92241238772279205bc369016e020428f821928aa048a161c52f1679048ea8d82c2816f02dc1de8123066a3942091c0b7075e0da419781232cc6147a1d7c369024e02dc37083ae866b08642f286830669147e57d851e8baf13649a445d18ba2422c23f91e48ba3121423b908c86d3047405b83bd0ba20da228fc11d016e0ef428f43af875e142a2e8c6db244d0f462e883d1079633ca2e8cc7307923222222c0130ac510f633b867508790f561ea8d3e88871a7c37588cb10c10f561ea83d118ee33da220cbf316822aea121c2430cb90a9e15382a08663110c2208e78816f02dc1088416816f02dc7b78e5085870984161825c816f047405b82190a3d02465828d2701222dfa05bc11d0662004c34185e5016d110622084451c91110e22184451c41147e00980b689ff0474009441785de4b1a1dccaa7037a29421bdc70b0d8d0de6366888e86d3004c212435591f629320d0cab70c6229da08ec417023a068427f8e50823b105c1dc837906d24a5408e8f69013e0c2404082f92716147c12f835506f50da620b809f01020de41b483ce882f027c2698416884b27e431c8a76882f027c1dc8379202e135c0e8437b840e027c347871d09150ce63178aac813f0de4ae0809f0772058420b837b0671027e1bc809f0849147e17c87610fed10961bc83b920360be4388842489e340fc23e8f90868b232482b8344823703b408d962088db575c4fc441796be105a11bd21900ea4b7495c8050826b04d4aa58236884f109c2f985f523b9109e8d685f12369105e0b08338880f0734312437b86f61c441dc8251084e107c1d592248513467486e828923410f0e05e81d0868b232484a4287898616fa139c7130bf108de55385331529087e06283f6843b06548b941698d6605a20edc6e70c363de20a0cd670bf6360205dc4ed107e10cc2b540998d661a72020cbfb18d20bc2009c041002632bc2f389230082004ca9a404180261db449189350027076c3f081410026063c18080bb03b6174c34c8031043e281c02086c126762124429810b0f4a1f5404c828f0c7256f410e8e530f9658d204cc013031e0c04018869901324cec0858a0703ee02ec0ed8ac5022a08dc5d640bb8132004c34c8031043e1b0442488530f721f5405d84172a5a) (q (ReplayFast.packedGroup 6 0x224486e84ad14de14d453b48918f8e102a447d5491515222e23991ab085a13f4289914f21ba00fc25684470fb24b5c47e91ac8b4b1694abc91b091071824a8c8d5a8c13220c2448608910b22b42a24609a84e1822441c7c709b61314304d1b315f61824213887f80621e12438c15704dd21be23e86c490c711f428c86c58d8a2af242dc47b2365213e05b812a907f02dc09747f983321fe2099c0b702651fe63fc910c903f06542a48815801a45923fcc1950fef5b748b247e190b645923e5cfef23411f1e07180e904bd1f0e1d391a08dc73d347a586e28f6b085403b45118a22295a3cbc1a70fd91e4e27081151d6d129625286e28f0b393c3188edc82431c442de886908c604840f289bb0b0e4f42351c6a30d3633ba3bec4c3018d1db6618818e8a071a542818ba48ecb0dcc0ef4523816e148a3b0c01f2d6d17c602d81de849717c41258251084e467c8d989ab23c517c684485f1210d1d6e2a485a48e8f065487443e187c223ca391c55f09b216a238bc69f068657ac93f46eb923a37b2373c3850e8d01063ea87ab0f82010230cc135203e078a103c619040d085e10b8e208637079c18d46858bc61724a34448580c6022c25a931e86c31b84a30405380b2014a148c29106c10996aa3826488ef1a1423b848520d51b6e1c192cc8d3b1ad43a744bb8ea64b5c28e84bb28b20d021a8c351227e145489e40b9955228841e58a48804702e40114699948a2a32342d19308fe41a218cc3192131187e0c595248bf327c429789f2894f0db425345e7a6820c9a1d2c6770749177e8d684bb236110361dd840d01b117763408e1d0a9d036606c893e89df0ccc15242db85b6003482744d58d5a0dea266c63d031d129e2de82f907c624c49cd435d8bc6179402c835c88e32d8408a8e7e88af1c44238443fa7f2129a1d2c6810d0a0e921fac587054908ce359823283e307c4153411d823a3b7a1c8c91b0f2d0df602a822486cb13bc3be423387d243aa03cc54f00f105be0b7823285d70e445444267887e177a124c2eb0999082e0c3802e83bf02dc0ef42018d321fe405041df8062148c31a80a103ee18bc5038cae836b0154783812a82eb3c5ca3140a180ee099c08682011c765434086807704ce028472581b5040238ec29d8e1b09d61acc3468e5100321772050c1b500b605e403b8267021a35fc59582011c7606f434981df288a3484188817517420a3c1488a7106e6436c0509182840302dc03b8267021a30b40da810d00ee099c10088631c9508060bc807704ce04346bf8b2b049232b402d892507ea34841008e270a62386c346857308ad080603b8249195a016c49283f51a420c4436788490f4a1a4c1be832704022e8400c83650416386a100c05b051e1c8c1e0820114e1092612483cb021604541be8e1b1c4e48ec71985831216064c80a4249a4e21e8c3d2920f0f9e1c3c124437d8216045481b8e1a821b02dc03b826706fa1354318810c89ab18c41be84d50d9e099c03b8e991ca214c41db83651ced135603b81b509aa218c23044d58d2618c40da84d500b6099c03b86c129be2d741fa8d5489ab099c0bc80771b690fd642488530f4a1ee43ea804086fb02dc1fa84d502f2004c35c837d09d61a3413380770c6239445ae80190bce3b0c2fc87c30bbb1684381858f261a0a8414f85dd2a7117e60de803103be355418881748bcf00c43468831206e15cc76c810b08ae4a646aa44d584ce01dca6f437d89aa099c03b837c89ab099c03b8631041639da1fac17900ee099c45a428380320efa027c04f2c85099e05b81b509aa0c441fa82830d1a18d402d817900ee18bc7288e3f1b062cb41db81751ca62214a9c857104ce17761f487b50d9e23540c54175837a0edc349892511d2511442483c105aa1daca0682a902ea52ea26ac3f505061a3431a81b500ee18bc26a8e511ca61c0c35985dd1c5613ac00c85a10d39177629a8e3e89ab18bc1fa8635036a016c0bc892510a61f5436d44578cc239421fac3f50c6a06d431788631ca50fd614185730d1a18d40da805b02f201dc492884910a61e943dc87d50c5e39440c78d83165a19840208d22850702dc31a82830c5e539c70f4283836a18d414180770c5e394c70f85bd0d6614f47b9841909aa031a141c635036a016c49288490f1a1e94317818f1c3e09ce5968271822a0c9c2ee928883771ebc3d285d90ab906d60098179836a05e403b81bb1c760be403b853f14e213346e541bb80ee06d40dd8747070622e20ddc17900ee06d413986390376115a0dac1b50e8e0e0c31a862f14e906d603b81b50a7e09c4139d5db05f21332138c07708ad06d631a85e702f305e40da82f9111609c20dac4d300ee05e44df8273050617e426981b4850705e41b6805b137e01dc0978283141a447a141c179137e09cc1b6805b050604bc8cf8883223d0a0e0bc8273137e0a0a139c2f906da1c4c38c83bb1e4609cc467861e850718dc31a8b6682f305e41fa875b2d3905e617c83f50e324f4426981790f1e0a0a36ac7132c62136426886470dfe16dc21146a5902a142a28fc5d30a3d02ee2b880ba8bf715c441f45f38d1a5532224c0e10891139e02f84e6882f02dc77543f580ee39421d7c4eb21c10df645d837d187909fe0719602840b2efc1d74077a8aa01da0a0c675103e1b9a03bc5f300ee08140a08863082d) (ReplayFast.packedGroup 6 0x443431d82bf0016437401d80cd033204cc02e91ad00c610bc1918fd504961dcc03291a480bb01747a7963e8017002c57c91aa801702d48d482bf034e01b48d7808b001a4434280801520de03f40058437022712b439d40fd875e02d48d480fd019a035486e91a52366044c3ec92d710f646b2089c06d235e10b4006910d05c2176c14e919c81fb01b48d7808b034e0afc00a906f085a0034886850100864c7c3ee845f088d005602e848301a23d3c00a40b5a3621f1c26185d5234201b48d791ad085e46cc23d855f0aa246d49d991a7084e204c97a4093909a1ccc3cc408d868214743ae87eb1e6901b604690dd00da011c049406d816a46c404690dd091a41bc03680d3234a0a748d6847d01971454006910d15f202848d58501110a24e205ac0b5004255da05ac08d21ba024e3e3809c811b0034886803b012646140668199011a46c426080b522ca158490c91ab0a02236c89b871f0b5a3e7c4b186b1087102d60499185001a44340cc80b50ea2044a05ac77702a9024e006910d016a41bc06591ad08fa2af408d9165032e127c04980fd2355046e05a906f235a11f455e87310fb61cb43bd872b25ae12340bd91b1001a44342b09219093246ac28985010856502c848854505c212f43088502816b00340ab91ad0236049c89b8475016a46ca093c00d221a1f1c0ad8083003a01340a691ab240e4e0208dd1ad001a44342398127235646cc28080b5226e056c7e591b10a2a24e43f187e704d21f6c7e3854522ca016cb1240b5a35a10ac006910d0a02018c01d80850f8e03b428c818323620654a059091016a109cb10811b1e421d7c3aa875d060a46843bd880103ba0b842c48544832b140401d87e30ef612c42234183927a48fc49c408d891a05ec006910d019a06a40cc85af0382049c3bb91ab263602320bdd06f019601b68d7800d221a41bc01a806d0e564b5cb5591ab011b24e48d6403fa3660234837803f04b90236140808d001a1224026817b0512096416081f308b63c5c187417b82f609449a1417b85020d6c1288183234900fe243800d221a00ec01f906f04a246940bd91b505660a420c1c2850f9505ee01f906f04a212240bd8215098a46943e380c7059a2b048d0417b8912106201fc00d221a00ec01f86391079024e006910d032e03bc395872d03ea4cd40c1800d221a065c3e381af035a46c48d484c70baa16c40494095801a4434b4c8755266a12bc04a413f801a04fc8864113801a44340c980ef02263bfc8378157824e46aa0aac7c70e421304006910d0ec61cbc0aa91a50bde0b1439e4155801a443407781a30ec6060c2a487c70e4205548da80d5038216b490c91ab001a443407784c11dfe16bc3a691b125ae168c28991ad097a502a0aac2c705a6469403291a8824f10cc02684891de9044e006910d01a2127c8d59219235a152423e894e81fb152490c406581aa06fa02bc9392afe3bfa006c00d2359012633c837a802b00e4b1f400d802a46ac00685ad08ea012427e85730a1203f402b91370a325ac43fd92d70ea612ec47e81ab23621f848d74057801a01242b980150a1203f4a8c8d99235611d42d687c702aa51d48c29165029a055c837803901a201bc3988779125e0192024c015235611d43e3840b21ba01248d784ad00ae44dc824906f091e2af4437872b0a261f5c0aa8ac3103e461202bc049235e12d43e3840b21ba00548d584ad08ea146479a81130fce152409340498f8e102c86e800d0b5a015c89b85190092177c2db91850fee0adc4974057802a46ac23a800d209241bc55e872b25ae24e48d885b711b646143fc8056809300548d58475001a16b428c8f350fce48f43ed81ab0a8e459405080f902f5005600685ad0f8e46b40318af921ba0214b5591af096a04cc00a906f157a032c437872b0e62144c28a80490ef246c426185b7230a421449791651f26031c1f382ab0f2e46a200ac133235a5aac8d784b515f2437400685ad091221c40b09137230a146406680150dd606547cb88148267216c8d64093a342024c8d24015834a173428c80150ee5015e8b2800d0b5a120c2478abd235e1cc42608779125e46142db873702aa1ae4b698520807f2af40658f5c801b015c01f800d20de020441f406b8102078a006c06b001a04cc2408029003a0c1c05b825f0d0a402a240c03f060e05ee05b9060801b00fc006904902f511a632c91a4801b44dc00685192359003689b91af02f6015c23991ad11fa1f9c91e81ab22ca04cc8d5800d08bf12b421bcfa921b9003602b8473001a044a0bdc1330916015a099c05708e6122483791ad026644dc28c96ab235e1b1409dcaf921b9005696b875308d2005409d400d8a920032099c03f01ee05ea02bc057235612048378483083200fc02b81331c0637547dd85e90bc655aca8d86830cea117c21b4481807e04cc7018dd500ae055c24094530bc5120620c805723560ebe24091b2826749a401f94350f05015e1d78057007e04ca1d7c03f24b105ee05b9480824f48f40d5881480cb102c86e40498a32019489b403f8f8e18248d58883235e10b401f9099236246b427e84750a2a132437583af230900fe30491ab110646bc21684fd0f8e11cc2d281270816437401f84ad088e1f643ef92d70e6a2af48378049235a05ec89b45a58c12220c8d7888b2a3246ac2d28b53111e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f72046c4d3011a166419f8728811b4c64a8d80b7014e1a2c387859512460194049865d09b216cc2af84a501221ba40c5808d1eca0a0a048d45f1246158c38780930cba13642ca80c705a2157c31d8597124642042d9951b00ca02dc7d88577014e1a2c03b80310026086c034826b2892020c9ba837f1eae02444fd8ab914f22a7c89d8a28812716543a240918122024c68b40a98ae6240a053c5b721be02a405383ab21be02a405384d10e1e16c432e40a98d161c3c91080a90e824b3c32e40a789b21c3c37084d309a2032c08680a7039602c405b951b006e01941df9509018e51d4a6c40b1814e03cc0e580fc814f043438784d309a213640589349014e105432e811b0cbe0f3a08dd39b2dc2415432b410d89a21364209810d2642031a089c26d22a211f428b91fa821b104c079837301fb004c01b856281e716ec387926b0d9216dc34586731e7a50d440840b18e1e49f405b80b081df1a6ca1140ed877e4022058c5b70b7602c4929829a816316ec2db84d30162032e3fe80b5a1be0cf2058c0b109a60b6c0c5801d2cc502c6058807728aa032c05a876c819716ec2db84d10ad213e41ac40b58f0a16ec2db84d109a61c3c6ad80b51d7e3b8472a8b63092a171406586a319de1e4c741877f10863a9c08e914d0a2e47da065d4831d4e04748fb91d70a2e05748a640b5839616dc2dd8785036e02d47078dbf1d76032c67594831d46160c233837323b1032e80a946d0b06042c23890351d4502d60e481cb0b6e1e1441a863d036e18c471b80b5298a32c205acdd10d3606dca418c951c5a34948fe865b011902c60588f8705f202c605380b10bd209bc13040b18812104c054c68b06f21c3c26885bb0949029e26c81ce81372c8c68a8c212db637e204ac7e5139a272c4e882d913cd024e04990ef08fa4112049c47b090e410a046c3e72a1101b60f2806584ca09e202ec0630125015e35a8f5f073101461d992b6808f00b40108224807f39bc3188e1880770bcc1dd83e310d21acc2de89bb02420fd200acf7505a2090a006c7852b0e45b48e9400bab0e462a003c03b002a46b4005918500da46bc006910d007e16b42db85bb2362001c023815b20de21bc23e90dd11fa2be43f391ab0fb64c4a023c00b230a01b48d7800d221a1f1c0e781510e2a589481a8f9702024594816854d09e9001e01f80151f723eec02380070016461401f85b70f8e005402381cf07c24eea023c00b230a00fc2db91b1007600548d6806d235e1f1c0ad906f10de11f486e8051019500fe01d800b230a005403691af235a10bc006910d0f8e48b4837803510de11f486e88fd01522be43f3877b23561f6c45385010a8a0144086403b8016461400a91ad00da00343e385130a2a46c401d81d503a2130c24c962d24762d4c1038647007e050c1198421229621da01fc00d221a1f1c0a992f3003a45940cb809d21b900ee8d685152362002c2db9184800f0e94006904f00164614036910d0f8e073c0a8924d1c8e0dc400391651ec2284c48b95df02fa183200ad1ad226e146400a913700da46bc8d6803f0075010e26596e4807f003488680ed00da46bc21784b5001646143e38fb90fc61f9c9ef923d093a04f41a081ab12da0cec8d891652352157c9d9839b25da3f641d3840f0dea0a7a00ac00d221a44dc076806d235e46b425a800b230a00548d584ad21ba3ea49da808d236215ec0798256802b44dc8d6800b230a1f1c57c90dd002a41bc2448043236206cc01f40438b6e426201fc519001a443403691af2c421d743f5803b90b623f200ac06d10c646ba005c04300da46bc01f91ab001612dc0d4808b001a443400a906f00ae4594023854900ba51d401d405d80da46bc01f91ab001600348868501085a11cc26491ac808f01b48d7800b007e46ac04584b70352010c00a906f085a011c254880f27be117c24d405781de064c2a68eff20462382021c043008e002a021c0a7007e015c837804320de46ac00581b7001a44340b985af0a02120c52e839314ad010e006910d007e46ac021800b08e601bc39887db0b5e4c4a02bc065226e0034886805701de459402e8fa480af019489b8095234a015c8d082b90cb246d202bc065226e02548d2803f2356002c006910d235a015c006910d0332312c86e40958f8e0ac415991a91e5e46d2032c0b1055601b48d7803f235610b4006910d0086002c0d4808b01da5a64790806520de025486e809b234a0ab48d0825905324d7204dc1d904a246740ee91a1052a09e2032d23d0e6204fa02ec7c70556031c26291b5057e0ae43e191a8807f46b442d803e808f14548d6403f808e002c0d485af007e070406680d521ba46941779324807f1dd499a8af9001a443400581a9008e16bc02e906f21ba3be4244803f1639017601a963f26b24092023c00d221a066409d400b80da46bc00584b5235900ee006910d0a0206dc03691af226e05b4076940302264372005c133001646d405a91a9034e46c403691af0116003488687c7007641bc01a80d10136017201dc00b236a02d48d491b10f8e011c032803b01371d7c15d406580c646b2023c0d508d100ee8d8800b236a132c05a91a9034e01b48d7808b0f8e1fd43f692ef0ee600ec86e804701360a0406382c705ba469201dc1a7001a44340cc806508d1002e05a91a9034e01b48d7808b001a) (ReplayFast.packedGroup 6 0xc4083810b012a048409380930239049e303811f0fd20b7c74c41218c5e088404a88dd0c0d047629a86970bce026a04ac107021602dc018817f082218bc17a807703ee0c9c3d58853124a141417a8077142e07dc04a8364820f047408394f6823b041c03b82152a59041e29f85350dd6041c08d853529ed046e43e9530822718bc3f4407380b2105a02ec01f00ba28dc51c809d0c6627aa01bc0b70715007e02e8a37006e28f451d8a39003e001c0e24037806e01ca052c5a10b7a031a038c05b0d8100de03889eb0c6628e200fc0a50c5e007c31987b90f4a00c405b802d0226249442987d5006e28dc4ef938d2532166c0fb93dd14961c6420e826329462a6a01bc62f016e007c3d28633014a00dc089c02d13ee27ac9c6810f83ee01da052c6cf0c6218bc00f87a5006224a40508a7103ee083405b802d124a14ec5038321108e29a450d82ff241e177497d8a730c7a5414b67857703c229b200fc6930062519a00ad5b7002a15cc2e9831d0d4a19dca2e40158ba60294373845b2522163426c80150dc20d14a01834f010500562e9845b014a0fec3448661002a00241f891e7003e1742034c47700d10436366823681671b8405940ff818a05c207ec47308d9032e003841881871b4408b40c18832248c1164037aa360854996803715f2590a03ec3cf00fa189205dc05b124902d6598949081630a4c13e865c814f1c4408b409d842a10c204dc18f0c6230aa04ac6950bcd024e0fb80a08057164c8bf802a80cf15bc991402b80ce05a42c9856f0f1602540158095016e024c32782d30c4a21642d880df10b900ae05b80930b2615bc06186770aca513ca5483ef018a00aa04ac0b70b261c142b790710dfe19dc3278565289e00aea5481890056128a049c5930e0a024c0338645039a59f406340938b2603042b784c1095501a68cc919508f241b202ec62f147100b647a8a02804b20640ef401f8cb213642698fa901064d2400f8790802b134c00a859728661e1a00ac4d909a21c3c40886470f51001e26990df000e15bc01285650b26001c01290df1ec215bc2b285911f2e1a2c1bc86cd014e1c3c00a92f300ba00b401580210b92599c5b681772cc6178c1da9001073e07dc830871d0e8a19742c2863b0c9a1aec3f2809d0c7227b431c85f880bb001c2b7802521be15942c88f611f2e1a2c1bc80a70e1e02dca8d80370e8a19742c2872305a201a402e8093003a061c92c9663077e0d14129826a8127546c01e8277005d01a6b30820b07610176345800706f200dc1164015800e005434583790e1e00dc9478562807b17a42f185c9045d00962768434802b00f49e1801500ee1af4345800706f215bc2f186750b9210ec99680b7045e061c07f83bf09a60be49128025016a010c0348786807b01dc2f08015000e0174269803c80bb017403b85e1002a1af4345800706f20ecc009831113c60236269878680bb01dc2f0801500621a2c00383790ade029c38784d324b210d494285670aca06242c883b320020e841ce8013265e0e541b98745231e477c8ed91d3238e12d402e403da4b210d49428942802b001c27692bd000e01dc05d8451002a0ec40034015830e08ba003c09301961794387879b000e4a3c00a400789a6024c0588007007a517c90c809b0f36023404a86eb08fe223c54885f520e5026e04a8093007a1e6c08784d3007a0292046c095019601ec05892190126517c01e800709a6023434587430f36026c0138113021a043c07e811b2401043e233810e823714748a94113a4b2517c0a784d50d5a0d22086ca930c6229aa04ac0b12432024ca2f803d000e134c046870f012a026c8fc802724b203f4447926b0d5a053c089409581261e6c04980cb0bca07dc058945f007a001c269808d014e1c3c04d8027021a4964ab680b70b7e1364a19926b09a21b847e886790d5a14440a780950302064430f846f0b1e197204acdc10ab227a431e87c50129026e01e808d014e1c3c05b809a821b024ca2f84d30162486401e808d004e449c89492592b92053c8798517111d03f652d8a63092a2952079d0d921aa147486040cba4ba024a058c0930e1e4922054ca0514862a2416c8a1c813b290453c8a0305b2286a049c03d034201dc10a809281375acc097409389a61c3c01e80a7011a02a42df409186e6111201ec03d00f60234269870f004251fc05385bf003a15cc00380910bd25a1c7ce4091843600f203dd6270bc900f603d85e30e1e023405385bf0ae6134cab6966303ee136404e86e1000e02dc10a94350dde37d4032816b02e651d466783730cba004c79783ad012213c401e40918f3e026a03dc08d0e1e029c2df857309a6598c37080070b8219d42e485cb0b8e1784935834528fe01ec05b824f09660dcc0098ca51bc237e45918c2104721e4a03dc07b005d001e269808d014e1a2c38780070bca17a433d86830cea0134b598f7e800f0234053870f089e1c3c12884d92a360854032935d0122094c364865d1ab6091c05384b3012605b4a3a80071b7202c40188013237a471c87493530676070a058d47516c22d445978f2f092a0eb48ba91bb23a20e3c581409389a6012c3878251016e024412986c9011a029c2df8573042a12cc9ae82471bea49549e185e30282004c3c2803d000e024c2fa88e5043a4632049d1790e8e463a048c4d30bae)) (q (ReplayFast.packedGroup 6 0x21c0459019101220ac02c808901d901d603a806700b2021c0458085016626844a38fe5037a1da43db926d09c213942a98983132615dca3240b380ce0164043808b00f23f943b4926d2032266c317809d132d01e603a894100ea0362033c0590e1202cc05e8079125a0edc02c8067135a4c344c1852d0c7e264a033c079016624b41db8059014a019a05ed43300b101e60598075071a02f4454802b113e01e444b886b01ba14b41e9889a81bb0ddc02c4079817a02dc03c888c817b0e341d880bc80f3544c03c40bd817a021c04280dd016e00ac04d94b9007d03760598087010a260c06e87bf0ede26e408040dd816644e408040bd817a021c0428fe5135e1da49a791390166016406e8101816e23c206ec0b70e0223448e4802c817b01d40438085112a02dc46b91390f7e1dbc4dc89372a26067a059c28100b201d40438089017a03740598927128248cc3df876f1fca269c003813909a626c40c79435002902ce05e805900ea021c0448101021a041448888d7072e473c1b580b2820b021c04492330209043605e81012272041631889148203016404580890f7a20ac076d3e50f3625a206ec0870116022444988a501ba1ef4415862f27ca22844b494552db207dc9ff888c81bb01d40438089112648cc44a40bd876e016405280dd0e1211942b78571134e25fc29680bc81bb0164318862f013a259206dc94101b318c449940c38ae60e4c8278af9243216fc7d183a2817b18fc4c640b391f20f2447b40b1818e0cec043808914c245ac2c380d701b60d341a58838814b4b0c3ab4079a05644e203ac7c500b1019631988a480b325bc31889c080af0f741e1941a80a700b4178805c80330064005900903dd0036329942d0759002e0298a1700a600bc01086170db218fc1cc80570202003422a962509d61a7491d8837055e113400c85a72482016401b80130246002a02cc00d0042014c41b802f055e13ac34e923b10e63f442d3924126ca185c36c93d108524b32029c05900a6100c05e87ee80b3014c00c82f309ae4894586893e80a75304010800d08a60162005c19b248a002a006c0b7240e13ac017805300aa04ac07b806500423dec36c863f1b320bbc194830d265a453c3f8878f006e074c3a785290d6202cc1f8800d03be19f4624918a80cb3dec177920700a600bc36c8021061a453c26b87f1080602c2029c2ef0032152c903402f805e3dec90395191ab6047c36c84eb240a215402982490db61d64927843d0a4d014e0178f7b0db2441c996804f80420162017c453005e028402787c512e1013e029802f08a613ac42a804f00321a340f880a10d5625c2029c44d09d60af42268601005e113428380c3028a014c1a992ae80a7051400c84eb10aa0c2c06e402f80a6113422984eb10aa008400c868d005e17f4329870d28ea079403291c100f2048436c86ab0f5a01660098970805f013c22684eb10aa1a3402c81e9251a00ba02cc3b100b2051408f818d2cd10166226875880a7014c02c845309d61a34358804f03d20204418844d00421d643a481451d8247040b583830242124202cc05308a6028408e40538042016403a821f00a501d6226805900ea1134275885500321d2413a82a680eb13ac42a802100320a9c7ec833305960fdc13a9581005d0196099802e80b3113402c80650a5205143ac4065a47640dc90a4059889a047c3ac4053a56e4eac7e885d50545013e01086cf0d961b343698f7b243201d41f8804f04921b3490c80750d961b3c9d5810c809f008436586cf0d9a1b4c7bd921900ea0fc410f867309d619fc33d88070d3a586427b402189d61ae4010806500a65b44052805901b219ec027880681b3014c346802100ca5b4405286b909d607a417391c102921c72052cf7b240e1b4c02a8f7901b213ac05291c081cb401c129874281b302dc2da40c3a40e1154017405380ca014c07640a58292213a032c0c3042a01940a481db0bd1019601080c328a63de2029d6d100ca40d42758357009f02dc374812a80431a0c02993390042014c052402180420c4c188801901b204140a38373177a3ea402780e504a213ba082c0d9065203b6050897081b3481c029caf90612189c18983110032590c18a875905de113452982a480430c4418980d90042006402982ed240e0ca402740d98cfe006434680ed257e041400c83110f2a0d4c5e185ed01b10416076831106da5b441e18bc3081a3c8a076c315061203b481b85b92d9204aa076c7112da2074a072c25301c903762c782a8814b3dec032c6d9195500f635987030b42285c3a2865d00ca178c2f4803d0d06052409e967080cb029438185a10e8a0374a8d84a7251e1ffc365868b027e0194076831129ca0d742ce81050bc25b440a040ed8d961164076414180ee1092076c0ed0ffe10d420240ed8d6616843a2870321be050405280dd027e129c365814903b603b20a0c59d10ea128209fc6b30d961a2c00c83cd201208343f885e106ba0c4423140ed8e0602dc365857501d9041638180b70d9649642ba9009020a0efa09ec0430fe504ee0ef88a28267062c92b4127a136108a090c029003a4984361411da86625c204ac095023a001c08d411d8a6e0254065c4d30195041e08e8531020e536c3178107823a14c408394d6823b041c43e9531020f001c04ac09502de18c41c84095816e) (q (ReplayFast.packedGroup 6 0x94413f4019801a001c05e802b0cea179435986a70d5e19dc3819225079e0e0c17c86f3003218a4093400d8056001c05b868b005200f40068c0b017a100c17e80e32a363e1433285e1078d00a6015845108a61c0c003868b01b215c42fd859f2892062417480c300521974b0185e10ca2038c2538f8481b303641ef80d907c600ac00380bd142e114c06d80e324de0f3c1c1813481b703fc06340d98e0600ac229800706321bf2061c451052e17ea015d5192786001ca6380c3007a100c06c85e901c600aa06cd2070187489432794c72786030c1f1864701c617a42f186810a1a00ae937802b079d030ea638703000e150a05ec0c507ca194479c40718a7e00fa00bc095017a030c038805b124a005c00380d9083214f419b40d9816e001c0108d9902ea0282061c071002e001c02d8925083214f473d96d1155d02f6269801680e3005c00380710d2a0254add84d3106214ac20c88d90251005e04a805b124a02f40618021002e14fc5e486391c85005e05e8017018601c434a805b124a036405e823d002d036655a88dd1c19005e061802100b601c434a8925002e14fc20c81250d7d005e00b8ec68187016c0388695124a0bac39281472382520c2799365078902f62de803d017a036401f853d0185036601e85bd0a7e030e3f78418817b02dc010803d0d9601c434880bb89d601cc050404b800e072c1b78bbd0142091c02582312bfe079c11240b38c525a72039c68d03d201cc1be850c801b1c1c35883b3133e0f7c23583eb031653ec00640b18d6a4e8caba94628007000c79040af8006139a056c0030cd502ae00187a0814b000c98040a389961bdc2d440918c663342045ca47037a2a62044c6e52866019a043c7030ca20b8c32e408583be38cc3188eb080f73ab429d8e6480f300c436088490f4a4e346a386311a3901d608a853b064e08249a040679c7218c475e4065863e3d1202ac6d70dbe108c77240498c06090200ec00712e100360c6818b003a003201dcab7000e0ce2015c21500560e0c048402b84a63d6c00380190bc6122ca2981348033001c196876100aa04bc2a78f5b0bc2006433985270c310066196812f0a0e1784003805502561a3419480fb0032114c09a401988a6178434686b50dd217cc01b832b08ad000e00180b30c5e000e00c803b07f2004c0158003138a02ec424876b1362001c4d38fe5114900ae001801900760fe4009802b105e212c05d8071136e1a5402489688057006401d83f90026000c015896901da012600c803b07f2004c35b803101160214044868b0b8e515411f80650d9e0c44024843f238a43c414c8fec80cb0064018808b01124b6486f91c480931b342e3807b27865154345801900760fe400986b70062022c044831125f62ddc15a820f11de07948e2402b803200ec04580890d2a4f9403889b71092001c3b589ad1fca22a2001c003003200ec1fc800f8026001c01e80948007285c4b48003109220b43dc80b7003200ec1fc8013011602244d880650b8a0fa444c862c8007006401d83f9002601c434a809512d200ac83b8003062206c436580190ffe357447694b08007012400c803b07f2004c35992230006124c1f681ea8007488c03a801900760fe400980710d2a25a404a833b00ce09ec2e78003290a183a001c281001e000c0568087011645848b382030469019e00c803b07f2004c038869512d2025434b80a3015e02ac05680870116031432a806722ce0f5c8c04075803200ec1fc801300e21a544b480950d6601240f29223270e4b64b60961f053203140f583a300cf52343074049803200c46de801900760fe400980950d664b047af81908057006401d83f9002601c434a8969012a00ac7b18539059e162c0c680a125b602c201dc019007601d4018804900ce523c4834049803200ec06d81df0c5e02ec4e288bf0091019e00c803b0176016c03a80db136e22fc0334075803200c406d8711022e01d4912808501124cbc7f790e480eb01dc00c40678d821a544b44049974a25a201dc0db0076212405b801900ce01240ef406781da26c2024c7b90c5e206402440659242239a01dc0b700761c4408b80190e220194033806d00ed019e00c8031011602248e24065a7e623ba02cc3db25ca0ecc3b38fed083e0dbc02b403b909220143b580870116021402c80670e22001c0e280b711a601941dd803b125a406448f930d1231019e05b88490f7244e43b58087010a0224446819d072e06dc1e089bb115618cc0244065916618cc49340598f721e940438089016e016489c821311a1016605b801911a623dc087855c8093063c89c8926803301e4033801910da012400c806700ea23147f2876f0fa606f402c838900ca22bc9db8b53119901d6033801900b220a4436406780b250d4319888080cb4a4402c4049803201944444019817a019c02c80870116021403a80d9134222a44d6801913063f6c40687711372067c44388f102160ef41c0804925a5006602c807501b226b438588a900ce26840528087011602142b98019132613942aa87b7101a06dc3b8819f0216030a06cc07501b2258431889a681b30164385806701b220cc40580dd000e18bc076c63112c90376043808b13363f6c2ab855312fe26342bb80210efd036602c808b0112001c07689b1016718d44b5407580ea22a44528067113a) (ReplayFast.packedGroup 6 0x284c021824d06be00d201ec00f001a0004344868d0d1e037c0b3825302c2020ca01804d142600d603986df05521b7434586d70d121b8c79f8f431e8e00142ed828d1799003e01a800d0002003c0b386dd0dbe1b5c01e805509a6230406080650dc5015601a800d0002003c0b386690d121a34337852103c500f634586690d1a19bc2f88521108900d60068001001e094c0b380df00e61b7c3af82a10b6e01b2007c68d001e18ec34780350aee00f402a937513d200e4035405580d600d4006800100e6016c03f855f01020152035c03d0182019629b831e807b003436e86df0dae010c01886e2806b00d4334866f007a148400086890d1a01aa021c0010d1a1a3c0b2812e807b00d4346801d803a030201ac6dd0dae16fa006c00d006a000404080010cd21a24346868f0cde078c2898065026203dc29340398102000201ad005018211ec7ff400d8d161a2434684d30182401422d8ffd00620cc2000c001011a003403986d709ae130c38d865c8003000404686dd0cde00d42f5856a806b01cc04684d30dae19740069365011a135c1ec808d0cd21b5c26b80350072189437d40398172023201ac00d011a134c03986d701461972000c08d001a000401a84d312c500d600680010cd219bc46d852680030004046800d00e61b5c32e84d70ebd000633686690166182c34480011e163bdc01e8f1480031b7c338808d0cda19a4059860b001a01c402183a9099611cc03986dd0d161b5c346868f0072135c269877d0c4a0aac2d4851304b6088c1408f9301322e9c01a8f410dc6021c000409980e6026201cc00d0dbe19c4046866d0cd202cc305807100860ea401c80730d12135c31280bb1fd63fcc01e8fb481770234269800d2c5a144c05980d301763f047df84971f8900e601a80391f263d1a05dc08d08e61a2c12282811ca102e6269962d001902ce03986d7011a197416884d70efa0032046c08d01823c24345868d08b5023605980c0801b0034060808d01671a2c346845b117901c60398400801b19bc33485210d1a134c3458689001a01c2056c52f063d023636e86690dae1a24346866f1e2202cc77485250a2e023418f8ee70172375405685be81730c7c773808d0d161a2434684d300e23c040b18eef0b5e1d9474940b3816601cc77e86df0d121a34347808d0a260c7c77380f72b064cc477182a91de60a3489a80fd01950236344868d011a078a059cf011e220564773831f0a2a3c2a056c1631e0102a634586890d1a25dc73c4099863e3d0a043cf490bea3d02039c68b05de3942038c4fb025901b6345868d06c500f62fa887e806f146c0564021a07a281a00dc0210129003e05b8037002e21243d2878d001e00f400d806d04e2063a036c62f001d006e00d803d001e18bca65403d801e200c005801b006e005c42987d5064a00fc0de83ff0782214440d93ad0131003e00d800f0c963b2c00d800f0a7653da00ec53d00e1003e005800e803700dc2de814b00361acc01b86a7003900de005801280371ac435383f31ba9003631a8391042d002e0058707022e002c003800b001a00dc00580bd003600f43f78d5c8017129c04380a90276002c0bc80b70d960254358806c801701cc0058094810f129c043864900e502a62698072810f08ec3f7807380e60eec179969d010e131405480b31376191c26c80a114a653b2059c073010e02ca054c70707be188a039c707015201cc1d983df01420be4aaa84070da901ce05480b90b3201cc32885848173129c05487070172101c36a935f0dfd02e605c80a90e0e16fa05cc0a9094e02e40ef8573059102e626c84028153129c0ef86bd016e1b2c22082f50d6202ea039c2e90da901b62758072806f00dc2ce8094806f01b49cd81df006e027601880a103ee281c03ec93519bd01b69cd81df006e02dca6f40378d161c1c05b80370b5611ac69c80cf0b3a21d403b93e70636084201bc037020d00f61c18a1700fa489201bc707022e0032019c5790191008ea198023000e5304b16402380461c2493e824f244d008e94887090cba131431d809d000e49f4a1a879b29821f149359227286607dc129821b0cea178c992806d2c32581432b96ab02a2075c1559603016e1f14a19951b0d7a174c239844905be00cc0118386806703ac0198009015202e401b852d0d3255e48cd40338c3a209440e92d70ea61e74019803d109a430c1a8883b208100f607990d511fa435a019c61d103a1e74019803d20ca419c3c4873e807b1e740d3884d019a41f4242907a806f061c2b6402b9c5218c474e4029a3de16bc8c8401b8e064a3c00c8007007a04246ea4019800e006401e801b2a360cfc01582fb01c63e1200dc00d003200a450b8007007a1c0c365833f2cce18fc117802b05f6197431480e3130a00dc00d96108057168406340198056006438189010cb90066014800d0e06030c98684ed0ae202dc365951906ae142c00c801b0255030e0158703000e580c071865d0ca200a418c86fd018617942e588571f09030e003802b0e060c64b0180e30052599c00686cb0d165984a8d854f01861a1c2f083450459030e30d8317097100ae01487030cb203a437d86f9058a1df200dd6670e92172c2f1801b0bc900a6353800d0d66111200cc6c7077d0036381802b08a61144006867500520064a348a7f0de24892014c5e5000e)))) (q (q (ReplayFast.packedGroup 6 0x483c05a404ba52200c2024c0490cb90116390800e80871f14018402f805e57d4554402f8b0600ba019c03300b2016c8464033a116017c8f2402f8afa2a32012c04b00621b649358677004a00c436c926b28661aa457c82ef0b1a09f43f840258a1200bc01280431f520d82017c0310db2489a012c2530085006601180308027008c48486a4801f003c009401186021a7c0f6400ba98200c2003c00b0f36001a005c0250016001c0088018802700840324007800e00bc2298012805f001c01789230031001e003806f00e200cc022805500e6231c011943513a901ce3e28635286a290202ad43519850116a1a8071008e0cba019c071008a115438490c50c7e011c0378007005600cc31a8e2e80671c2431f8033286a2a32019c7090c7e1f1435083cb016e50d452280330042142c09580f90a1e0152038c7c50e1218fc0378007004650d40238a8f155e292c55088c713bd0116384863f0046011c037833b000e02dca1a826f00e201cc5478aaf008a00b45258aa1060215fc38b958b284a089ca0f4073802e00ac00e8aa280df4a440374071870a0f3a037d4350046288ca1a8635143501ae00780210a15001e269806b105201ac38590c5016e15cc003881680d7001c017c02f002e002a034c47300dd007e239801e803711cc00d406788f2030202fc47d0181016e24180c080b311d4060405788ce0302010c5710041012616880488007017c00140518a324522027c0690181012e00c80231ca1011ea1980308087122c02140398f3600c600c89230025002e00583b8805f002c3c240258016147a00fc00b0a81006e00585448033002c2b140178c260302009c9710017028400580b70032001c0238013003618ac060853700b1004e269800b80160064728400b8036007c081800b002e21243d2805b03ee006c35e84530bc2004c19082ff004a03947bc8134804b006c00585e103ee005c42487a500260c8417f805b06e6401c7bc8094803f002c00b88490f4a07dc08583270027006427f400b8016004a00cc01b00161af40508215009d003e27680208017003c00f800b0036001c388881905f2489400c84cf11ba54f402b8656801f007c00d8819004a003c04a4025804a0be400f871100ae007c40c87ef0031009600f881909a6006200fc02f003e00c401280b700a1007e018801710921e9405b80a103ee007c018801b076215cc38980250016072c143804b08b900c600c802f012a006c90b80e105be03dc8aa402f9ca2009600587b5016e02840fb803080370da4491806706d20094017864b0036032a017c53b005e00e2033c36912460094a6b4059804a0862028c0510ab5007e35e801f271a00b2028c711014e005c42487a500ee07dc02c938d16f1010e1a280c08037009423980430a7a006c73b4039804a18c471d403180620094a6f80392346025a012c63500a218bc6c180251886148c0ef80a10606005a028c0670ba61af402883f9009f013c04a406783be02dc00b884929ba18d4317878d0f4a09cc0c740658aca008202ac879004101462e98e50806b0cec1e88614805f14f4065400f808600bc05081df001e0c7405883670c9200d2007c1df001e010c01781df006a071c5b5404d8a5e030200ec5330181000600090008033010c003801d00861ed40098043000e0064026841b018101361c18007244a1c4417c84c50e72580c17b80512b3d010e009804303be0272021c09f03be2dac060809f05f20eec29f802d0966026a01ec30107961e9a01dc28b239d008601e8055004220a401e80210076010c0118a9a808718dc05b802d007a008401d84d3002900f6033803d00ca016c0268043014207dc03a8e630c6a385a033c03d0221019601080070109013601080b7009a02dcad74043816e008402181df002e016c42480a103ee56bc3d2882122560c84085866304ce0e4a021c021016e01340108007004215cc0008085002e21243d28021014207dc9c682050cc2010a026c007189d00860269291009a022403589db00d6287c03580210116019c032804d202a5304abc406d81aa0292035d435009901960268021286a291a026c04d1d5a18c4718404d80d60194026406b969a0196032803d924655042e9863300790196102802100260194317801b00f5019601080130a76006c7314055969a013675d863312462f02021c0071a8500860268043012a02dc010818f0c5e18cc62780a716d10086010804d0086002c0338693012601e2010c0210d720db4432404da5220082021c04d16990086010804300aa077c66680310401015601087c51d661f140dc402180421f14026c0a72a0500860058043014e00c4010809116e1010e05b87c518a6077c62780a70c422da201ec631173a248c719403988c2317c72540358676004a007c0b717c5003606a800583520292000c0710d12003c0d08039001a000436e86df0dae030401a8165000a1b8c23d8f48800b0034000804300e61b7c00282a90542035c01e86dd0dae2acc3af85be8087094c000400580024d74000800d006a05940af803d0182003c344868d008600140268f831e4e0664161831e809b00040068035001e02a40af804301821a24346868f03fa02b461f400580e63cfc7a1828d0009010e06086690d121a343378baf0a5e149c5dc4035801e003400080730d121a3434782532806) (q (ReplayFast.packedGroup 5 0x4201dc0030c7a18d403d40378c6e000e31e800300320202001c3cb00da0c0432086430d3600dc1c6803d0bee08a401d90390166498c413855d24e207ec05a942507fa1f3c3b5851b036603d405796210156000c3b1875509c613a40c2826902320cd40478fe2816b01b401e80b324c654da059c69b0c86190403685f7007640e41e583010fa221841ff83fd0f0206a416b828f064202cc3d1403b879600ea01ec3cb0602496c01dc7af0f621e943e894f0806f0f2c180863b006e496c3d887d107fa019467140378c82190c34d85f700761eec3d88037207100ee34d86430c8201b42fb803d00aa00ec02e403d86020c8401e899d2b163c943d181a905ae02ce33380f50a3602aa01bc3cb06021eec3e087b924c6209c43387cf24e203c43c083ff006e0ff2031c3ff00c60ff2036c63b00d902c680a8063284901b600c8055012e27da016c63b0059018e0d2806c801b1c9c3d888670fa21bb41ff800d07f900462e1830107961a6c00883430e2e06a43d987b110461f442ff83fd00c601b2016c01900ca01fc02a80b7012e00b454789f303fa197416a8f24815b01dc01280a98a16029e33b808880b3230402c40a184aa016203bc05902c6039c03b405b80b2016c3179532808708ac1598442800b170c02181f903fe035405081fd06021a7c002806100c60d1c3d988230bb217fa002c0d5000a010a050c1a906021a7c25f85812922217c43087a510821ec49389039015e1ddc2e640438b860f2c180869f2b161e0438b898b22b640540fc81fd03fe217c11581a501aa1e9493880af2d8900d601a80a1196500fe2c1803e8047008c59c4035808600d2018c04306a9005600a8030814b010c34c40a380860f52050c04307a1027e021867c804f009c018409d889200c204cc63f0061025e2c68030812b010c624400980860022049c043294102468628030811b010c922408b8f9200c2044d28b0061021e9358030810b1ab401840838d5600c2040c0431b6901fe02186a080f7010c6c1407980860fc203bc043039d01d60218a4080e7010c525407180862922037c02313ad01a60188059071200b200dc0692666006a032c7090061016657d8030808b02fc06284c3008900fe005803f00ab50d4018403f952e00745544013802600c2011c0550096008c02c803100860c9401f88c7286a287202cc047006250d45444023806220a426980310046016454086370029016605b802c80ab015401880231cb21d2c54040558062015401f945f00b1016e1ba803080b3015401f8031105229ea02ac0550016011c72f4055a9f200c402a800b252232d202ac04300620c940de93b70f9a) (ReplayFast.packedGroup 4 0x40438085014e142c04e8761036a1d14024825a801f0094053850b01f24f04004c009001e0044245844d28d10046004800f0042029c05485090032547a004c0450016011c2d44003808e000a002c75b009e029401f91fb23ea019c84f40038096015400180050b5a2ed2002c0090022002404e8055000a01cc31a8074800b000c002800b0b5a1d6c035801d00aa042c02e80b700a61e8c3d2920f0f9e0b9404983fe803b0024005809d023500160018079000a00940328087005219dc0038508803700940328489003d00260328087004a19dc28480030b5a01e4005962d000e00a400e80a28007000c002c0550011000e00c80390016006c01980790056000c013802d00b2001c847805f23d9000e05b807f038a331474a809b08963a34ac7800301de4d8464a947b0086219c0208004803f0244284401b806601e40128065001613f404386770a1614247988077000e12248a4908f2322007c06881a50ff6006c3a988c2806701e4032800b004a021c33b85090a16001c8f68f3100a100b602c80328023027401a86350129003631d80970032012c3028003800602dc26640038076004403080370006170c18086410c861a6c1e5800d207204dc05880630aee1f3c42084dd0a3600b40418524802300dc00183010c82190c01d925b0376))) (q (ReplayFast.packedGroup 3 0x1c2e18069000a015400184df0a5a003c00684d300e1003e023805509a62aa2001c0550005003600695a12b71002603280990225001e0008069000a011c00c8055155e01cc006949110be1e9445b400580b6012c00c807c800701bc000c0650116000402a8003016e15cc009400389a6000600280030002038c26d40058006000403280bf0142580a001c01b000301540058009008e1d6c05680030002001c017919a8003002c00480470eb6006400080a50062027c01f8057002e47ea001c0470032000400480ad001600140278031002e027a000c4cf001e019400180870cf20214023808d076a01540328003004a) (q (ReplayFast.packedGroup 1 0x2c002802a800f01545514005816e0012000c0b70072000400280230112020c026802a800b001c00280690c6e015400a800100161e0a002c0070012) (ReplayFast.packedGroup 0 0xe4002800109a6001c001852d0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36882 : (runProg 6 (evenMask 217) (s36882,get4 s36882 0) p36882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h69 h78 h79 h84 h99 h102 h104 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s36882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3732,(R Z6548 u28 28),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R Z4787 u12 12),(R Z7840 u116 116),(R Z885 u20 20)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5340,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2652,(R Z5689 u117 117),Z2652,Z2652⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4035 u12 12) u117 117),(R Z6840 u28 28),(R u84 Z187 84)⟩,⟨Z1076,(R Z4862 u12 12),Z1076,Z1076⟩,⟨(R u44 Z1832 44),(R Z5427 u117 117),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2961 121),(R Z5785 u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4334,Z7062,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z4975 u78 78) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2151 44),(R Z5517 u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3291 126),(R Z5990 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z620,Z4582,(R Z7377 u99 99),Z620⟩,⟨Z1436,(R Z5236 u102 102),Z1436,Z1436⟩,⟨Z2409,(R Z5603 u102 102),Z2409,Z2409⟩,⟨Z3498,Z6292,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,(R Z6632 u99 99),(R u65 Z23 65)⟩,⟨Z909,(R Z4806 u12 12),Z909,Z909⟩,⟨Z1655,Z5361,Z1655,Z1655⟩,⟨(R u54 Z2722 54),(R Z5715 u102 102),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),(R Z4099 u78 78),(R Z6883 u116 116),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R Z1124 u118 118),(R Z4883 u12 12),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1919 u69 69) u102 102),Z5446,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u57 Z3032 57),Z5810,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,Z4399,(R Z7136 u28 28),Z476⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4998 u78 78) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5536 u102 102),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3326,Z6040,Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4647,(R Z7568 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1481,(R Z5262 u102 102),Z1481,Z1481⟩,⟨Z2444,Z5624,Z2444,Z2444⟩,⟨Z3550,Z6352,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,Z6720,(R u1 Z43 1)⟩,⟨Z969,(R (R Z4827 u12 12) u102 102),Z969,Z969⟩,⟨Z1723,Z5381,Z1723,Z1723⟩,⟨Z2842,(R Z5736 u102 102),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z328 71),Z4222,Z6902,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z4925 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5472,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z5838,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4455 u117 117),(R (R Z7250 u28 28) u99 99),Z519⟩,⟨Z1361,(R Z5022 u78 78),Z1361,Z1361⟩,⟨(R u44 Z2263 44),Z5559,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3382,Z6118,Z3382,Z3382⟩⟩,⟨⟨(R Z780 u12 12),(R Z4715 u117 117),Z7654,(R Z780 u12 12)⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨Z2507,(R Z5649 u117 117),Z2507,Z2507⟩,⟨Z3596,(R Z6422 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R Z6772 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4844 u12 12),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1762,Z5406,Z1762,Z1762⟩,⟨(R u57 Z2941 57),Z5761,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4286,(R Z6975 u99 99),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R (R Z4955 u78 78) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),Z5497,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),(R Z5871 u117 117),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z583,(R Z4527 u102 102),Z7314,Z583⟩,⟨Z1392,(R (R Z5052 u78 78) u117 117),Z1392,Z1392⟩,⟨Z2336,(R Z5582 u117 117),Z2336,Z2336⟩,⟨Z3443,(R Z6226 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4746 u12 12) u78 78),(R (R Z7766 u28 28) u116 116),(R u1 Z827 1)⟩,⟨Z1584,Z5320,Z1584,Z1584⟩,⟨Z2596,Z5670,Z2596,Z2596⟩,⟨Z3642,Z6492,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R Z6568 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z4791 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1638,Z5345,Z1638,Z1638⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5694 u117 117),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4055 u78 78),(R Z6847 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z4867 u12 12),Z1082,Z1082⟩,⟨(R u104 Z1857 104),(R Z5432 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5792 u117 117),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z436,Z4350,(R Z7075 u99 99),Z436⟩,⟨(R u121 Z1265 121),(R (R Z4980 u78 78) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u108 108),Z5522,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z5998,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z4598,(R Z7434 u28 28),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R u84 Z1440 84),Z5245,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2418,Z5608,Z2418,Z2418⟩,⟨Z3505,Z6304,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R (R Z6648 u99 99) u116 116),(R u65 Z31 65)⟩,⟨Z932,(R Z4812 u12 12),Z932,Z932⟩,⟨Z1659,(R Z5365 u102 102),Z1659,Z1659⟩,⟨Z2731,(R Z5720 u102 102),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z306 7),(R Z4119 u78 78),Z6887,(R u7 Z306 7)⟩,⟨(R Z1128 u118 118),(R Z4888 u12 12),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5454 u102 102),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z3046 121),Z5817,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z486,Z4414,(R Z7155 u99 99),Z486⟩,⟨Z1322,(R (R Z5003 u78 78) u102 102),Z1322,Z1322⟩,⟨(R (R Z2240 u99 99) u108 108),Z5542,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3341,Z6048,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4666,(R Z7588 u28 28),(R u7 Z714 7)⟩,⟨Z1495,(R Z5267 u102 102),Z1495,Z1495⟩,⟨(R Z2452 u79 79),Z5631,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3569,Z6368,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,Z6733,(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),(R Z4831 u12 12),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1735,(R Z5386 u117 117),Z1735,Z1735⟩,⟨(R u120 Z2856 120),(R Z5741 u102 102),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z334,Z4234,(R Z6922 u28 28),Z334⟩,⟨(R u71 Z1167 71),(R Z4939 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z5480,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u108 108) u116 116),Z5846,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z535,(R Z4470 u102 102),(R Z7263 u116 116),Z535⟩,⟨Z1370,(R Z5029 u78 78),Z1370,Z1370⟩,⟨Z2295,Z5564,Z2295,Z2295⟩,⟨Z3388,(R Z6142 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z802,(R (R Z4734 u12 12) u78 78),(R Z7705 u99 99),Z802⟩,⟨Z1557,Z5297,Z1557,Z1557⟩,⟨(R u121 Z2541 121),(R Z5656 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z6440,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3974 u12 12) u78 78),Z6785,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R (R Z4849 u12 12) u102 102),Z1038,Z1038⟩,⟨Z1787,(R Z5413 u117 117),Z1787,Z1787⟩,⟨(R u121 Z2949 121),Z5767,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4298 u117 117),(R (R Z6999 u28 28) u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1217 120),(R Z4960 u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2100 57),Z5502,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z5962,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z593,(R Z4535 u102 102),Z7332,Z593⟩,⟨Z1423,Z5200,Z1423,Z1423⟩,⟨Z2345,Z5588,Z2345,Z2345⟩,⟨Z3451,Z6240,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z847 65),(R Z4768 u12 12),(R Z7776 u99 99),(R u65 Z847 65)⟩,⟨Z1592,Z5326,Z1592,Z1592⟩,⟨(R (R Z2612 u116 116) u118 118),Z5674,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3649,Z6504,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,Z6580,(R u1 Z14 1)⟩,⟨(R u84 Z901 84),(R (R Z4795 u12 12) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1643,(R Z5352 u102 102),Z1643,Z1643⟩,⟨Z2668,(R Z5704 u117 117),Z2668,Z2668⟩⟩,⟨⟨Z267,(R Z4063 u78 78),(R Z6856 u99 99),Z267⟩,⟨(R u54 Z1092 54),(R Z4871 u12 12),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1874,Z5436,Z1874,Z1874⟩,⟨Z3018,(R Z5798 u117 117),Z3018,Z3018⟩⟩,⟨⟨Z457,Z4371,Z7106,Z457⟩,⟨(R u121 Z1274 121),(R Z4985 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2188 u108 108),Z5526,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6018,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4618,(R Z7459 u116 116),(R (R Z651 u69 69) u79 79)⟩,⟨Z1464,Z5251,Z1464,Z1464⟩,⟨Z2429,Z5612,Z2429,Z2429⟩,⟨Z3521,Z6318,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z6668 u116 116),Z35⟩,⟨(R Z941 u20 20),(R Z4816 u12 12),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1678 1),(R Z5371 u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5725 u102 102),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4197,(R Z6891 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R (R Z4894 u12 12) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z1943 54),(R Z5462 u102 102),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z3056 121),(R Z5824 u117 117),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z490,(R Z4426 u102 102),(R Z7181 u99 99),Z490⟩,⟨Z1336,(R (R Z5011 u78 78) u102 102),Z1336,Z1336⟩,⟨(R u44 Z2245 44),Z5546,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3355,Z6068,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R Z4679 u117 117),(R Z7594 u28 28),(R u7 Z722 7)⟩,⟨Z1499,Z5277,Z1499,Z1499⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5637,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3575,Z6400,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R Z6746 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z4836 u12 12),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1746,(R Z5393 u117 117),Z1746,Z1746⟩,⟨(R u120 Z2860 120),(R (R Z5748 u102 102) u117 117),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4255,(R Z6936 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z4944 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5484 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 Z3195 126),(R Z5853 u117 117),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z544 u79 79),Z4490,(R (R Z7276 u99 99) u116 116),(R Z544 u79 79)⟩,⟨Z1379,(R Z5034 u78 78),Z1379,Z1379⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5568 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,Z6172,Z3415,Z3415⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4738 u12 12) u78 78),(R Z7735 u28 28),(R (R Z806 u78 78) u79 79)⟩,⟨Z1566,(R Z5308 u117 117),Z1566,Z1566⟩,⟨(R Z2556 u117 117),(R Z5661 u102 102),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,Z6452,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3990 u12 12),(R Z6811 u99 99),(R Z164 u20 20)⟩,⟨Z1049,(R (R Z4853 u12 12) u102 102),Z1049,Z1049⟩,⟨Z1791,Z5419,Z1791,Z1791⟩,⟨(R u121 Z2953 121),Z5772,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4311,(R Z7025 u116 116),(R u1 Z396 1)⟩,⟨Z1222,(R Z4966 u78 78),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z5509,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3254,Z5972,Z3254,Z3254⟩⟩,⟨⟨(R Z597 u108 108),(R Z4550 u102 102),(R Z7353 u28 28),(R Z597 u108 108)⟩,⟨Z1427,Z5214,Z1427,Z1427⟩,⟨(R u126 Z2380 126),Z5592,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,(R Z6256 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),(R Z4774 u12 12),(R Z7800 u99 99),(R u65 Z854 65)⟩,⟨(R Z1602 u79 79),Z5330,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2619,Z5679,Z2619,Z2619⟩,⟨Z3665,Z6524,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z6600,(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R Z4800 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1650,Z5356,Z1650,Z1650⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5710 u102 102),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z285,(R Z4086 u78 78),(R (R Z6867 u99 99) u116 116),Z285⟩,⟨Z1108,(R Z4876 u12 12),Z1108,Z1108⟩,⟨Z1888,Z5441,Z1888,Z1888⟩,⟨(R u57 Z3022 57),(R Z5803 u117 117),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4383,(R Z7128 u28 28),(R Z462 u12 12)⟩,⟨(R u121 Z1280 121),(R Z4992 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2198 44),(R Z5532 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3321,Z6028,Z3321,Z3321⟩⟩,⟨⟨Z663,Z4630,(R (R Z7472 u99 99) u116 116),Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5258 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2435,Z5617,Z2435,Z2435⟩,⟨Z3545,Z6340,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R Z6712 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R (R Z4822 u12 12) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1703 65),Z5375,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5731 u102 102),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4210 u102 102),Z6895,(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z4900 u12 12) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5466,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),Z5831,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4434,Z7224,(R Z514 u12 12)⟩,⟨Z1340,(R Z5016 u78 78),Z1340,Z1340⟩,⟨(R u44 Z2253 44),Z5551,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3373,Z6092,Z3373,Z3373⟩⟩,⟨⟨Z772,(R Z4695 u117 117),(R (R Z7616 u99 99) u116 116),Z772⟩,⟨(R u126 Z1539 126),Z5283,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2490,Z5642,Z2490,Z2490⟩,⟨Z3591,(R Z6410 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z6762 u116 116),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4840 u12 12),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1758,Z5398,Z1758,Z1758⟩,⟨(R u120 (R u104 Z2914 104) 120),Z5755,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4266,Z6943,(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),(R Z4950 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5489,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3202 126),(R Z5859 u117 117),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z575,Z4510,(R Z7297 u28 28),Z575⟩,⟨Z1388,(R Z5040 u78 78),Z1388,Z1388⟩,⟨Z2325,Z5576,Z2325,Z2325⟩,⟨Z3427,(R Z6206 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z811,(R (R Z4742 u12 12) u78 78),(R (R Z7751 u28 28) u99 99),Z811⟩,⟨Z1579,Z5315,Z1579,Z1579⟩,⟨(R u54 Z2573 54),Z5665,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3632,Z6472,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z182,(R Z4014 u12 12),(R Z6827 u116 116),Z182⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z4858 u12 12) u102 102),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1822,Z5423,Z1822,Z1822⟩,⟨(R u121 Z2957 121),Z5777,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4319,(R Z7058 u28 28),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z4970 u78 78),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2126 121),Z5513,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3258,Z5980,Z3258,Z3258⟩⟩,⟨⟨Z603,Z4563,(R (R Z7360 u28 28) u116 116),Z603⟩,⟨(R u84 Z1431 84),(R Z5224 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,(R Z5598 u102 102),Z2402,Z2402⟩,⟨Z3472,Z6272,Z3472,Z3472⟩⟩,⟨⟨Z873,(R Z4782 u12 12),(R (R Z7821 u99 99) u116 116),Z873⟩,⟨Z1606,Z5335,Z1606,Z1606⟩,⟨Z2632,Z5685,Z2632,Z2632⟩,⟨Z3713,(R Z6534 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z6560 u28 28),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R (R Z4788 u12 12) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5341 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z5691,Z2657,Z2657⟩⟩,⟨⟨Z189,(R Z4042 u12 12),(R (R Z6841 u28 28) u99 99),Z189⟩,⟨Z1077,(R Z4863 u12 12),Z1077,Z1077⟩,⟨(R u44 Z1833 44),Z5429,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2962 121),Z5788,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,Z7069,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z4977 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5519,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z5992 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z621,Z4587,(R Z7401 u28 28),Z621⟩,⟨(R u84 Z1437 84),Z5237,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2413,(R (R Z5604 u102 102) u117 117),Z2413,Z2413⟩,⟨Z3500,Z6294,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R Z6642 u99 99),(R u65 Z25 65)⟩,⟨Z910,(R Z4807 u12 12),Z910,Z910⟩,⟨Z1656,Z5362,Z1656,Z1656⟩,⟨(R u54 Z2723 54),(R Z5716 u102 102),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4102 u78 78),Z6884,(R u7 Z302 7)⟩,⟨(R Z1125 u118 118),(R Z4884 u12 12),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z5447,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u57 Z3033 57),(R Z5812 u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z480,(R Z4405 u117 117),(R Z7138 u99 99),Z480⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5000 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5538 u102 102) u117 117),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3333,Z6042,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4650,Z7572,(R u7 Z707 7)⟩,⟨Z1484,(R Z5263 u102 102),Z1484,Z1484⟩,⟨(R Z2449 u79 79),Z5625,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3563,Z6356,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R Z6724 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),(R Z4828 u12 12),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1724,Z5382,Z1724,Z1724⟩,⟨Z2843,(R Z5737 u102 102),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z329 71),Z4226,Z6906,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z4929 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5473,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z5839 u117 117),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z522,Z4462,(R Z7254 u28 28),Z522⟩,⟨(R Z1363 u28 28),(R Z5023 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5560,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3384,Z6126,Z3384,Z3384⟩⟩,⟨⟨Z782,(R Z4718 u117 117),(R (R Z7671 u99 99) u116 116),Z782⟩,⟨Z1554,Z5291,Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z5652,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,(R Z6424 u99 99),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R Z6777 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z4845 u12 12) u117 117),Z1023,Z1023⟩,⟨(R Z1763 u102 102),Z5407,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2946 57),Z5762,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4287,Z6976,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u120 Z1212 120),(R Z4956 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2091 57),Z5498,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z5954,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z584,(R Z4530 u102 102),Z7320,Z584⟩,⟨Z1393,(R Z5056 u78 78),Z1393,Z1393⟩,⟨Z2339,(R Z5583 u117 117),Z2339,Z2339⟩,⟨Z3445,Z6232,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4747 u12 12) u78 78) u117 117),(R (R Z7768 u28 28) u116 116),(R u65 Z840 65)⟩,⟨Z1586,Z5321,Z1586,Z1586⟩,⟨(R (R Z2607 u116 116) u118 118),Z5671,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3644,(R Z6496 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z6570,(R u1 Z9 1)⟩,⟨Z895,(R Z4792 u12 12),Z895,Z895⟩,⟨Z1639,(R Z5348 u117 117),Z1639,Z1639⟩,⟨(R (R Z2663 u99 99) u116 116),Z5696,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4058 u78 78),Z6848,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1083 54),(R Z4868 u12 12),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5433,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5795,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R Z4354 u117 117),(R Z7085 u28 28),Z440⟩,⟨(R u121 Z1268 121),(R Z4981 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u108 108),Z5523,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3302 126),(R Z6002 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z4602,(R Z7444 u28 28),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1443,(R Z5247 u102 102),Z1443,Z1443⟩,⟨Z2423,Z5609,Z2423,Z2423⟩,⟨Z3506,Z6308,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R Z6652 u99 99),(R u65 Z32 65)⟩,⟨Z935,(R Z4813 u12 12),Z935,Z935⟩,⟨(R u1 Z1663 1),(R Z5366 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R (R Z5721 u102 102) u117 117),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z308 7),Z4191,Z6888,(R u7 Z308 7)⟩,⟨Z1129,(R (R Z4890 u12 12) u117 117),Z1129,Z1129⟩,⟨(R u54 Z1930 54),(R Z5457 u102 102),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z3047 121),Z5818,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4418,(R (R Z7156 u99 99) u116 116),(R Z487 u78 78)⟩,⟨Z1326,(R (R Z5006 u78 78) u102 102),Z1326,Z1326⟩,⟨(R Z2241 u99 99),Z5543,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3351,Z6052,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4670,(R Z7589 u28 28),(R u7 Z716 7)⟩,⟨Z1496,Z5268,Z1496,Z1496⟩,⟨(R Z2453 u79 79),Z5632,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3570,(R Z6376 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R Z6738 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),(R Z4832 u12 12),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1736,Z5388,Z1736,Z1736⟩,⟨(R u120 Z2857 120),(R Z5742 u102 102),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4249,Z6923,(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z4940 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z5481,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z5848 u117 117),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4474,(R Z7265 u99 99),(R Z540 u79 79)⟩,⟨Z1372,(R Z5030 u78 78),Z1372,Z1372⟩,⟨Z2308,Z5565,Z2308,Z2308⟩,⟨Z3390,(R Z6162 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z803,(R (R Z4735 u12 12) u78 78),(R Z7715 u99 99),Z803⟩,⟨Z1560,(R Z5299 u117 117),Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R Z5657 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z6442 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3975 u12 12) u78 78),(R Z6786 u99 99),Z141⟩,⟨Z1044,(R (R Z4850 u12 12) u102 102),Z1044,Z1044⟩,⟨Z1788,(R Z5414 u117 117),Z1788,Z1788⟩,⟨(R u121 Z2950 121),Z5768,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z387,Z4305,(R Z7002 u99 99),Z387⟩,⟨(R u84 Z1219 84),(R (R Z4962 u78 78) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2112 121),(R Z5504 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5964,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4539 u102 102) u117 117),(R Z7333 u28 28),(R Z594 u108 108)⟩,⟨Z1424,Z5202,Z1424,Z1424⟩,⟨Z2346,Z5589,Z2346,Z2346⟩,⟨Z3452,Z6244,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z849 65),(R Z4770 u12 12),(R Z7779 u99 99),(R u65 Z849 65)⟩,⟨Z1594,Z5327,Z1594,Z1594⟩,⟨Z2613,Z5675,Z2613,Z2613⟩,⟨Z3651,(R Z6506 u99 99),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z6592,(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R Z4797 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1644,Z5353,Z1644,Z1644⟩,⟨Z2669,Z5707,Z2669,Z2669⟩⟩,⟨⟨Z268,(R Z4067 u78 78),Z6860,Z268⟩,⟨Z1103,(R (R Z4872 u12 12) u117 117),Z1103,Z1103⟩,⟨Z1876,Z5437,Z1876,Z1876⟩,⟨(R u57 Z3019 57),Z5800,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z458,Z4374,(R Z7108 u28 28),Z458⟩,⟨(R u121 Z1276 121),(R (R Z4987 u78 78) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5528 u117 117),Z2189,Z2189⟩,⟨(R u126 Z3306 126),Z6020,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,Z4619,(R Z7461 u99 99),Z653⟩,⟨(R (R Z1469 u30 30) u61 61),Z5252,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2430,(R Z5613 u117 117),Z2430,Z2430⟩,⟨Z3522,Z6320,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,Z6672,(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R Z4817 u12 12),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5372 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5726 u102 102),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4199,Z6892,(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z4896 u12 12),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z5463 u102 102),Z1977,Z1977⟩,⟨(R u121 Z3057 121),Z5826,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4427 u102 102),(R Z7195 u99 99),(R Z491 u78 78)⟩,⟨Z1337,(R Z5012 u78 78),Z1337,Z1337⟩,⟨(R u44 Z2247 44),(R Z5547 u117 117),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3357,(R Z6074 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4686,(R (R Z7595 u28 28) u116 116),(R u7 Z723 7)⟩,⟨(R u126 Z1530 126),Z5279,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u104 Z2482 104),Z5638,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3577,Z6404,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R Z6754 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z4837 u12 12),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1752,Z5395,Z1752,Z1752⟩,⟨Z2868,(R (R Z5749 u102 102) u117 117),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z340 7),Z4259,Z6937,(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z4945 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5486,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3198 126),Z5855,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4494,(R Z7281 u116 116),(R Z545 u79 79)⟩,⟨Z1384,(R Z5035 u78 78),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z5570,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z6176,Z3422,Z3422⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R (R Z4739 u12 12) u78 78),(R (R Z7739 u28 28) u116 116),(R (R Z807 u78 78) u79 79)⟩,⟨Z1574,(R Z5309 u117 117),Z1574,Z1574⟩,⟨Z2560,(R Z5662 u102 102),Z2560,Z2560⟩,⟨Z3618,(R Z6456 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z3998 u12 12),Z6812,(R (R Z165 u12 12) u20 20)⟩,⟨Z1051,(R (R Z4854 u12 12) u102 102),Z1051,Z1051⟩,⟨Z1818,(R Z5420 u102 102),Z1818,Z1818⟩,⟨(R u121 Z2954 121),Z5773,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4313,(R Z7046 u99 99),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),(R Z4967 u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2121 121),(R Z5510 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3255,Z5974,Z3255,Z3255⟩⟩,⟨⟨(R Z598 u108 108),Z4554,(R (R Z7355 u28 28) u99 99),(R Z598 u108 108)⟩,⟨(R u84 Z1428 84),Z5216,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2386 126),(R Z5594 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z6260,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z856 65),(R Z4775 u12 12),(R (R Z7801 u99 99) u116 116),(R u65 Z856 65)⟩,⟨(R Z1603 u79 79),Z5331,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2620,Z5680,Z2620,Z2620⟩,⟨Z3707,(R Z6526 u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z6602 u99 99),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R (R Z4802 u12 12) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1651,Z5357,Z1651,Z1651⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z5711 u102 102),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4087 u78 78),(R Z6868 u99 99),(R (R Z294 u69 69) u78 78)⟩,⟨Z1110,(R Z4877 u12 12),Z1110,Z1110⟩,⟨Z1893,Z5442,Z1893,Z1893⟩,⟨(R u57 Z3029 57),Z5805,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4386,(R Z7129 u28 28),(R Z464 u12 12)⟩,⟨Z1282,(R Z4993 u78 78),Z1282,Z1282⟩,⟨Z2202,(R Z5533 u102 102),Z2202,Z2202⟩,⟨Z3322,Z6030,Z3322,Z3322⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4635 u117 117),(R Z7486 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨Z1475,(R Z5259 u102 102),Z1475,Z1475⟩,⟨Z2438,Z5618,Z2438,Z2438⟩,⟨Z3546,(R Z6342 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,Z6713,(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R Z4824 u12 12),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1704 65),Z5376,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R Z5732 u102 102),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),Z4214,Z6898,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z4903 u12 12),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z5467,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3069,(R Z5833 u117 117),Z3069,Z3069⟩⟩,⟨⟨(R Z515 u12 12),Z4441,Z7232,(R Z515 u12 12)⟩,⟨Z1341,(R (R Z5017 u78 78) u117 117),Z1341,Z1341⟩,⟨(R u44 Z2254 44),Z5553,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3375,(R Z6096 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z773,Z4702,(R Z7646 u28 28),Z773⟩,⟨(R u126 Z1541 126),Z5286,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u104 Z2495 104),Z5645,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3593,(R Z6412 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z6764,Z88⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4841 u12 12),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1759 u102 102),(R Z5399 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z5757 u117 117),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4270 u102 102),(R Z6949 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4951 u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5492,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 Z3203 126),Z5862,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z577,(R Z4514 u102 102),Z7298,Z577⟩,⟨Z1389,(R Z5041 u78 78),Z1389,Z1389⟩,⟨Z2326,(R Z5577 u117 117),Z2326,Z2326⟩,⟨Z3428,(R Z6208 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4743 u12 12) u78 78),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u1 Z814 1)⟩,⟨Z1580,(R Z5316 u102 102),Z1580,Z1580⟩,⟨Z2576,Z5666,Z2576,Z2576⟩,⟨Z3633,Z6484,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4022 u12 12),(R Z6832 u99 99),(R u84 Z183 84)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z4859 u12 12),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u44 Z1826 44),Z5424,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 Z2958 121),Z5778,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,Z7059,(R u65 Z421 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4971 u78 78),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2128 121),Z5514,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3259,Z5984,Z3259,Z3259⟩⟩,⟨⟨Z606,Z4566,Z7362,Z606⟩,⟨Z1432,Z5227,Z1432,Z1432⟩,⟨Z2403,(R Z5599 u102 102),Z2403,Z2403⟩,⟨Z3489,Z6284,Z3489,Z3489⟩⟩,⟨⟨Z881,(R Z4783 u12 12),(R (R Z7830 u99 99) u116 116),Z881⟩,⟨Z1614,(R Z5336 u117 117),Z1614,Z1614⟩,⟨Z2634,Z5686,Z2634,Z2634⟩,⟨Z3725,(R Z6536 u28 28),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R (R Z6562 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R Z4789 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1633,Z5342,Z1633,Z1633⟩,⟨(R (R Z2660 u99 99) u116 116),Z5692,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4046 u12 12),(R Z6845 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R Z4864 u12 12) u117 117),Z1079,Z1079⟩,⟨Z1834,Z5430,Z1834,Z1834⟩,⟨(R u121 Z2963 121),Z5790,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4346,(R Z7072 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z4978 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,Z5520,Z2171,Z2171⟩,⟨(R u126 Z3293 126),Z5994,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z625,Z4590,(R Z7413 u28 28),Z625⟩,⟨(R u84 Z1438 84),Z5241,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2415,(R Z5606 u102 102),Z2415,Z2415⟩,⟨Z3501,Z6296,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3793,(R Z6644 u99 99),(R u65 Z26 65)⟩,⟨Z915,(R (R Z4809 u12 12) u117 117),Z915,Z915⟩,⟨Z1657,(R Z5363 u102 102),Z1657,Z1657⟩,⟨(R u54 Z2726 54),(R Z5718 u102 102),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4107 u78 78) u117 117),Z6885,(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),(R (R Z4885 u12 12) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z5452,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u57 Z3034 57),(R Z5813 u117 117),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z481,(R Z4406 u117 117),(R Z7145 u99 99),Z481⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5001 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2238 u108 108),(R Z5540 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3337,Z6044,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),(R Z4658 u117 117),(R Z7578 u28 28),(R u7 Z710 7)⟩,⟨Z1485,(R (R Z5264 u102 102) u117 117),Z1485,Z1485⟩,⟨(R Z2450 u79 79),Z5626,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3564,Z6360,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R Z6729 u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R Z4829 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1726,Z5383,Z1726,Z1726⟩,⟨(R Z2848 u56 56),(R Z5738 u102 102),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4227,(R Z6910 u99 99),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z4933 u78 78) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5474,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z3119 u116 116),Z5841,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z523,Z4466,(R Z7258 u99 99),Z523⟩,⟨(R Z1364 u28 28),(R (R Z5025 u78 78) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5561,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3385,(R Z6130 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z783 u12 12),(R Z4719 u117 117),(R Z7676 u116 116),(R Z783 u12 12)⟩,⟨Z1555,Z5292,Z1555,Z1555⟩,⟨(R u57 Z2518 57),(R Z5653 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,Z6426,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,Z6781,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R Z4847 u12 12),Z1025,Z1025⟩,⟨(R Z1764 u102 102),(R Z5408 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2947 57),(R Z5764 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4290,(R Z6980 u116 116),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),(R Z4958 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2095 57),(R Z5499 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,Z5956,Z3211,Z3211⟩⟩,⟨⟨Z586,(R Z4531 u102 102),(R Z7322 u28 28),Z586⟩,⟨Z1421,Z5195,Z1421,Z1421⟩,⟨Z2342,Z5586,Z2342,Z2342⟩,⟨Z3446,Z6234,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4749 u12 12) u78 78),(R Z7769 u99 99),(R u65 Z843 65)⟩,⟨Z1588,(R Z5323 u117 117),Z1588,Z1588⟩,⟨(R (R Z2608 u116 116) u118 118),Z5672,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3645,Z6500,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z6572,(R u1 Z12 1)⟩,⟨Z897,(R Z4793 u12 12),Z897,Z897⟩,⟨Z1640,Z5350,Z1640,Z1640⟩,⟨(R (R Z2664 u99 99) u116 116),Z5701,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨Z247,(R Z4059 u78 78),(R Z6849 u99 99),Z247⟩,⟨Z1088,(R Z4869 u12 12),Z1088,Z1088⟩,⟨Z1871,Z5434,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5796,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z446,Z4362,(R Z7097 u28 28),Z446⟩,⟨(R u121 Z1270 121),(R Z4983 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u108 108),Z5524,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3303 126),(R Z6004 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z4607 u117 117),(R (R Z7446 u28 28) u99 99),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1447,Z5248,Z1447,Z1447⟩,⟨Z2427,Z5610,Z2427,Z2427⟩,⟨Z3517,(R Z6312 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z6664,(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z4814 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5367 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2745 u61 61),(R Z5723 u102 102),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4194,Z6889,(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z4892 u12 12),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R Z5458 u102 102),Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z5819 u117 117),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4419,Z7176,(R Z488 u78 78)⟩,⟨Z1328,(R (R (R Z5008 u78 78) u102 102) u117 117),Z1328,Z1328⟩,⟨(R u44 Z2243 44),Z5544,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3352,Z6056,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4671,(R (R Z7590 u28 28) u99 99),(R u7 Z719 7)⟩,⟨Z1497,(R Z5273 u117 117),Z1497,Z1497⟩,⟨Z2454,Z5633,Z2454,Z2454⟩,⟨Z3572,Z6380,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z6740,(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),(R Z4833 u12 12),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1740,Z5390,Z1740,Z1740⟩,⟨(R u120 Z2858 120),(R (R Z5743 u102 102) u117 117),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4251,(R Z6925 u99 99),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z4941 u78 78) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2061 104),Z5482,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z5849 u117 117),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z541 u79 79),Z4478,(R Z7272 u99 99),(R Z541 u79 79)⟩,⟨Z1373,(R Z5031 u78 78),Z1373,Z1373⟩,⟨Z2310,Z5566,Z2310,Z2310⟩,⟨Z3412,(R Z6164 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z804,(R (R Z4736 u12 12) u78 78),(R (R Z7716 u99 99) u116 116),Z804⟩,⟨Z1562,Z5301,Z1562,Z1562⟩,⟨(R u121 Z2547 121),(R Z5658 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z6444 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z3983 u12 12),(R Z6791 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨Z1046,(R (R Z4851 u12 12) u102 102),Z1046,Z1046⟩,⟨Z1789,Z5417,Z1789,Z1789⟩,⟨(R u121 Z2951 121),Z5769,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4306,(R Z7019 u99 99),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z4964 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),(R Z5505 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z5968,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4546 u102 102),(R Z7341 u116 116),(R Z595 u108 108)⟩,⟨(R u84 Z1425 84),(R Z5204 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2347,Z5590,Z2347,Z2347⟩,⟨Z3454,Z6248,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),(R Z4772 u12 12),(R (R Z7780 u99 99) u116 116),(R u65 Z851 65)⟩,⟨Z1597,Z5328,Z1597,Z1597⟩,⟨Z2614,(R Z5676 u117 117),Z2614,Z2614⟩,⟨Z3661,(R Z6508 u99 99),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R Z6594 u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R Z4798 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1646,Z5354,Z1646,Z1646⟩,⟨Z2674,(R Z5708 u102 102),Z2674,Z2674⟩⟩,⟨⟨Z269,(R Z4071 u78 78),(R Z6861 u116 116),Z269⟩,⟨Z1105,(R Z4874 u12 12),Z1105,Z1105⟩,⟨Z1879,Z5438,Z1879,Z1879⟩,⟨(R u57 Z3020 57),Z5801,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R Z4379 u102 102),(R Z7118 u28 28),Z459⟩,⟨(R u121 Z1277 121),(R Z4989 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2194 44),Z5530,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3318,(R Z6022 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z654,Z4621,(R Z7466 u116 116),Z654⟩,⟨(R (R Z1470 u30 30) u61 61),Z5253,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2432,Z5615,Z2432,Z2432⟩,⟨Z3524,(R Z6324 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3809,(R Z6704 u116 116),(R u1 Z37 1)⟩,⟨Z943,(R Z4818 u12 12),Z943,Z943⟩,⟨(R u65 Z1694 65),Z5373,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z5728 u102 102) u117 117),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4202,Z6893,(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z4897 u12 12),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z5464,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),Z5827,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4430,Z7199,(R Z492 u78 78)⟩,⟨Z1338,(R Z5013 u78 78),Z1338,Z1338⟩,⟨(R u44 Z2248 44),Z5549,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3359,(R Z6076 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4690,(R Z7596 u28 28),(R u7 Z725 7)⟩,⟨(R u126 Z1533 126),Z5280,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u104 Z2488 104),(R Z5639 u117 117),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3579,Z6406,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z6757 u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),(R (R Z4838 u12 12) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1753,Z5396,Z1753,Z1753⟩,⟨Z2869,(R Z5752 u102 102),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z342 7),Z4262,(R Z6939 u99 99),(R u7 Z342 7)⟩,⟨Z1182,(R Z4946 u78 78),Z1182,Z1182⟩,⟨(R u104 Z2074 104),Z5487,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3199 126),Z5856,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z573,(R Z4498 u117 117),(R Z7290 u116 116),Z573⟩,⟨Z1385,(R Z5036 u78 78),Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5573 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z6188,Z3424,Z3424⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R (R Z4740 u12 12) u78 78) u102 102),(R (R Z7741 u28 28) u99 99),(R (R Z808 u78 78) u79 79)⟩,⟨Z1577,Z5313,Z1577,Z1577⟩,⟨(R u54 Z2561 54),Z5663,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3619,Z6460,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4002 u12 12),(R Z6816 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨Z1054,(R (R (R Z4855 u12 12) u102 102) u117 117),Z1054,Z1054⟩,⟨(R u44 Z1820 44),Z5421,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u121 Z2955 121),Z5774,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4314,Z7053,(R u1 Z402 1)⟩,⟨(R u120 Z1224 120),(R (R Z4968 u78 78) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2123 121),Z5511,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3256,Z5976,Z3256,Z3256⟩⟩,⟨⟨Z599,Z4561,(R Z7356 u28 28),Z599⟩,⟨(R u84 Z1429 84),(R Z5218 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2396 u78 78) u102 102),Z5596,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3470,Z6264,Z3470,Z3470⟩⟩,⟨⟨Z859,(R Z4777 u12 12),(R Z7815 u116 116),Z859⟩,⟨(R Z1604 u79 79),Z5333,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2623,Z5682,Z2623,Z2623⟩,⟨Z3708,(R Z6528 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z6622 u116 116),(R u65 Z21 65)⟩,⟨Z907,(R Z4803 u12 12),Z907,Z907⟩,⟨Z1653,Z5358,Z1653,Z1653⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5712 u102 102),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R Z4091 u78 78),(R Z6872 u116 116),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨Z1114,(R Z4881 u12 12),Z1114,Z1114⟩,⟨Z1894,Z5444,Z1894,Z1894⟩,⟨(R u57 Z3030 57),(R Z5807 u117 117),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z469,Z4390,(R Z7131 u28 28),Z469⟩,⟨Z1288,(R Z4995 u78 78),Z1288,Z1288⟩,⟨Z2207,(R Z5534 u102 102),Z2207,Z2207⟩,⟨Z3323,Z6032,Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4642,(R Z7491 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1476,(R Z5260 u102 102),Z1476,Z1476⟩,⟨Z2439,Z5619,Z2439,Z2439⟩,⟨Z3547,(R Z6344 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z6715,(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z4825 u12 12),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1706 u99 99),(R Z5378 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2836,(R Z5733 u102 102),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),Z4218,(R Z6899 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4923 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z5469 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z5834 u117 117),Z3071,Z3071⟩⟩,⟨⟨(R Z517 u12 12),Z4442,(R Z7241 u99 99),(R Z517 u12 12)⟩,⟨Z1355,(R Z5019 u78 78),Z1355,Z1355⟩,⟨(R u44 Z2256 44),(R Z5555 u117 117),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3376,Z6100,Z3376,Z3376⟩⟩,⟨⟨Z774,Z4706,(R (R Z7650 u28 28) u116 116),Z774⟩,⟨(R u126 Z1544 126),Z5287,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u104 Z2500 104),Z5646,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3594,Z6416,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,Z6767,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4842 u12 12),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1760 u102 102),Z5401,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z5759,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4274,(R Z6961 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1206 u56 56),(R Z4952 u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2083,Z5493,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z5864 u117 117),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z578,(R Z4518 u102 102),(R Z7300 u99 99),Z578⟩,⟨Z1390,(R (R Z5043 u78 78) u117 117),Z1390,Z1390⟩,⟨Z2330,Z5579,Z2330,Z2330⟩,⟨Z3430,Z6212,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4744 u12 12) u78 78),(R (R Z7753 u28 28) u99 99),(R u1 Z817 1)⟩,⟨Z1581,Z5317,Z1581,Z1581⟩,⟨(R u54 Z2579 54),Z5667,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3635,(R Z6486 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4026 u12 12),Z6833,(R u84 Z184 84)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z4860 u12 12),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u44 Z1827 44),Z5425,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2959 121),Z5782,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4326 u102 102),Z7060,(R u65 Z422 65)⟩,⟨(R u120 Z1228 120),(R Z4972 u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2136,Z5515,Z2136,Z2136⟩,⟨Z3260,Z5986,Z3260,Z3260⟩⟩,⟨⟨Z609,Z4570,Z7364,Z609⟩,⟨(R u84 Z1434 84),(R Z5231 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,(R Z5601 u102 102),Z2404,Z2404⟩,⟨Z3491,(R Z6286 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z4785 u12 12),(R Z7831 u99 99),Z882⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5338,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z5687,Z2635,Z2635⟩,⟨Z3729,(R Z6538 u28 28),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R (R Z6564 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R Z4790 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1637,Z5344,Z1637,Z1637⟩,⟨(R Z2661 u116 116),Z5693,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4047 u12 12),(R (R Z6846 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1080 54),(R Z4866 u12 12),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u44 Z1838 44),Z5431,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2964 121),Z5791,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4347,Z7073,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z4979 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R Z5521 u102 102),Z2180,Z2180⟩,⟨(R u126 Z3294 126),Z5996,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z644,Z4594,(R Z7424 u28 28),Z644⟩,⟨Z1439,(R Z5243 u117 117),Z1439,Z1439⟩,⟨Z2417,(R Z5607 u102 102),Z2417,Z2417⟩,⟨Z3503,Z6300,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,(R (R Z6646 u99 99) u116 116),(R u65 Z27 65)⟩,⟨Z917,(R Z4811 u12 12),Z917,Z917⟩,⟨Z1658,(R Z5364 u102 102),Z1658,Z1658⟩,⟨(R u54 Z2729 54),(R Z5719 u102 102),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4114 u78 78),Z6886,(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),(R Z4887 u12 12),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5453,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z3045 121),Z5816,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z482,(R Z4407 u117 117),(R Z7152 u99 99),Z482⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5002 u78 78) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5541 u102 102),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3339,Z6046,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R Z4659 u117 117),Z7587,(R u7 Z713 7)⟩,⟨Z1487,(R Z5266 u102 102),Z1487,Z1487⟩,⟨(R Z2451 u79 79),Z5630,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3566,(R Z6364 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z6732,(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R Z4830 u12 12),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1734,Z5384,Z1734,Z1734⟩,⟨(R Z2850 u56 56),(R (R Z5739 u102 102) u117 117),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4230,Z6920,(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u71 Z1165 71),(R Z4937 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z5479,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3120 u108 108),Z5842,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z529,Z4467,Z7262,Z529⟩,⟨(R Z1365 u28 28),(R Z5027 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5562 u117 117),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3386,Z6138,Z3386,Z3386⟩⟩,⟨⟨Z801,Z4730,(R (R Z7695 u28 28) u116 116),Z801⟩,⟨Z1556,(R Z5294 u117 117),Z1556,Z1556⟩,⟨(R u121 Z2535 121),(R Z5654 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z6428,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,Z6782,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4848 u12 12),Z1032,Z1032⟩,⟨Z1773,Z5411,Z1773,Z1773⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5766,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4291,(R (R Z6994 u28 28) u99 99),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4959 u78 78),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2097 57),Z5501,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3231,Z5958,Z3231,Z3231⟩⟩,⟨⟨Z589,(R Z4534 u102 102),Z7326,Z589⟩,⟨(R u84 Z1422 84),(R Z5197 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2344,(R Z5587 u102 102),Z2344,Z2344⟩,⟨Z3447,Z6236,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4750 u12 12) u78 78),(R Z7774 u116 116),(R u65 Z845 65)⟩,⟨Z1590,Z5325,Z1590,Z1590⟩,⟨(R Z2611 u118 118),Z5673,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3647,Z6502,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3752,(R Z6576 u99 99),(R u1 Z13 1)⟩,⟨Z899,(R Z4794 u12 12),Z899,Z899⟩,⟨Z1642,Z5351,Z1642,Z1642⟩,⟨(R Z2665 u99 99),(R Z5703 u117 117),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z261,(R Z4061 u78 78),(R Z6854 u116 116),Z261⟩,⟨(R u54 Z1089 54),(R Z4870 u12 12),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1873,Z5435,Z1873,Z1873⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5797,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z450,Z4366,Z7098,Z450⟩,⟨(R u121 Z1271 121),(R Z4984 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z5525,Z2187,Z2187⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6008,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4614,(R (R Z7451 u28 28) u116 116),(R (R Z650 u69 69) u78 78)⟩,⟨Z1461,Z5249,Z1461,Z1461⟩,⟨Z2428,Z5611,Z2428,Z2428⟩,⟨Z3519,Z6316,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3805,(R Z6666 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z940 u20 20),(R (R Z4815 u12 12) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1672 1),(R (R Z5369 u102 102) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5724 u102 102),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4195,Z6890,(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z4893 u12 12),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u54 Z1934 54),(R (R Z5460 u102 102) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z3055 121),Z5821,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z489 u78 78),Z4422,(R Z7178 u28 28),(R Z489 u78 78)⟩,⟨Z1331,(R (R Z5010 u78 78) u102 102),Z1331,Z1331⟩,⟨(R u44 Z2244 44),Z5545,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3353,Z6060,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4674,(R Z7591 u28 28),(R u7 Z720 7)⟩,⟨Z1498,Z5275,Z1498,Z1498⟩,⟨(R u44 Z2461 44),Z5636,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3574,Z6392,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R Z6741 u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R (R Z4834 u12 12) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1741,Z5391,Z1741,Z1741⟩,⟨(R u120 Z2859 120),(R Z5745 u102 102),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4254,Z6926,(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z4942 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5483,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z5852,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z543,Z4486,(R Z7275 u99 99),Z543⟩,⟨Z1375,(R (R Z5032 u78 78) u117 117),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),Z5567,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,Z6168,Z3413,Z3413⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R (R Z4737 u12 12) u78 78),(R (R Z7734 u28 28) u99 99),(R (R Z805 u78 78) u79 79)⟩,⟨Z1564,(R Z5303 u117 117),Z1564,Z1564⟩,⟨(R u121 Z2548 121),(R (R Z5659 u102 102) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z6448,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3986 u12 12),(R Z6808 u28 28),(R Z163 u12 12)⟩,⟨Z1047,(R (R Z4852 u12 12) u102 102),Z1047,Z1047⟩,⟨Z1790,Z5418,Z1790,Z1790⟩,⟨(R u121 Z2952 121),(R Z5770 u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4310,(R (R Z7020 u99 99) u116 116),(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4965 u78 78),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2117 121),Z5508,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z5970,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4547 u102 102),(R Z7343 u28 28),(R Z596 u108 108)⟩,⟨Z1426,(R Z5211 u102 102),Z1426,Z1426⟩,⟨(R u126 Z2377 126),Z5591,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,Z6252,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4773 u12 12) u102 102),(R Z7794 u116 116),(R u65 Z853 65)⟩,⟨(R Z1600 u79 79),(R Z5329 u102 102),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2617,Z5678,Z2617,Z2617⟩,⟨Z3663,Z6512,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R Z6596 u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z4799 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1649,Z5355,Z1649,Z1649⟩,⟨Z2680,(R Z5709 u102 102),Z2680,Z2680⟩⟩,⟨⟨Z270,(R Z4083 u78 78),(R Z6866 u99 99),Z270⟩,⟨Z1107,(R Z4875 u12 12),Z1107,Z1107⟩,⟨Z1885,(R Z5439 u117 117),Z1885,Z1885⟩,⟨(R u57 Z3021 57),Z5802,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z460,Z4382,Z7119,Z460⟩,⟨(R u121 Z1279 121),(R Z4990 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2196 44),Z5531,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3319,(R Z6024 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z657,Z4627,(R Z7471 u99 99),Z657⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5254 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2433,Z5616,Z2433,Z2433⟩,⟨Z3525,Z6328,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z6708,(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R Z4820 u12 12),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1695 65),Z5374,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z5730 u102 102),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4206,(R Z6894 u99 99),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R Z4899 u12 12) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z5465,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z5828 u117 117),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4431,(R Z7217 u28 28),Z493⟩,⟨Z1339,(R Z5014 u78 78),Z1339,Z1339⟩,⟨(R u44 Z2250 44),Z5550,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3372,Z6080,Z3372,Z3372⟩⟩,⟨⟨Z758,Z4691,(R Z7605 u99 99),Z758⟩,⟨(R u126 Z1535 126),(R Z5281 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u104 Z2489 104),Z5641,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3589,Z6408,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z6761,(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),(R Z4839 u12 12),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1754,Z5397,Z1754,Z1754⟩,⟨(R Z2877 u117 117),Z5754,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4263,Z6940,(R u71 Z361 71)⟩,⟨Z1196,(R (R Z4948 u78 78) u117 117),Z1196,Z1196⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5488,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z3200 126),(R Z5858 u117 117),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z574,Z4506,Z7295,Z574⟩,⟨Z1386,(R (R Z5038 u78 78) u117 117),Z1386,Z1386⟩,⟨(R Z2321 u61 61),Z5575,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,Z6200,Z3425,Z3425⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z4741 u12 12) u78 78),(R (R Z7748 u28 28) u99 99),(R Z809 u79 79)⟩,⟨Z1578,Z5314,Z1578,Z1578⟩,⟨(R u54 Z2567 54),Z5664,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3620,(R Z6468 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4010 u12 12),(R Z6822 u99 99),(R u84 Z181 84)⟩,⟨(R Z1070 u69 69),(R (R Z4857 u12 12) u102 102),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1821,Z5422,Z1821,Z1821⟩,⟨(R u121 Z2956 121),(R Z5775 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4315,Z7055,(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),(R Z4969 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2125 121),Z5512,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3257,Z5978,Z3257,Z3257⟩⟩,⟨⟨Z602,Z4562,(R Z7359 u28 28),Z602⟩,⟨Z1430,Z5222,Z1430,Z1430⟩,⟨Z2401,Z5597,Z2401,Z2401⟩,⟨Z3471,(R Z6268 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z864,(R Z4778 u12 12),(R Z7820 u99 99),Z864⟩,⟨(R Z1605 u79 79),Z5334,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2626,(R Z5683 u117 117),Z2626,Z2626⟩,⟨Z3710,Z6532,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R Z6624 u116 116),(R u65 Z22 65)⟩,⟨Z908,(R Z4805 u12 12),Z908,Z908⟩,⟨Z1654,(R Z5359 u117 117),Z1654,Z1654⟩,⟨(R u54 Z2720 54),(R (R Z5713 u102 102) u117 117),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4095 u78 78),(R Z6881 u116 116),(R (R Z296 u69 69) u102 102)⟩,⟨Z1119,(R Z4882 u12 12),Z1119,Z1119⟩,⟨Z1897,Z5445,Z1897,Z1897⟩,⟨(R u57 Z3031 57),Z5809,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z470,Z4391,(R (R Z7135 u28 28) u116 116),Z470⟩,⟨Z1296,(R Z4996 u78 78),Z1296,Z1296⟩,⟨Z2228,(R Z5535 u102 102),Z2228,Z2228⟩,⟨Z3324,Z6038,Z3324,Z3324⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4646,(R (R Z7529 u28 28) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1479,(R Z5261 u102 102),Z1479,Z1479⟩,⟨Z2441,(R Z5621 u117 117),Z2441,Z2441⟩,⟨Z3548,Z6348,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,Z6716,(R u1 Z42 1)⟩,⟨Z961,(R Z4826 u12 12),Z961,Z961⟩,⟨Z1712,Z5380,Z1712,Z1712⟩,⟨Z2840,(R (R Z5734 u102 102) u117 117),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z322 71),Z4221,Z6900,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z4924 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z5471,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u44 Z3079 44),Z5837,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z518 u12 12),Z4446,Z7245,(R Z518 u12 12)⟩,⟨Z1358,(R Z5020 u78 78),Z1358,Z1358⟩,⟨(R u44 Z2259 44),Z5558,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3378,Z6114,Z3378,Z3378⟩⟩,⟨⟨(R Z779 u12 12),(R Z4714 u117 117),(R Z7653 u99 99),(R Z779 u12 12)⟩,⟨(R Z1547 u78 78),(R Z5288 u117 117),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2503 u108 108),(R Z5648 u117 117),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3595,Z6418,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R Z6769 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4843 u12 12),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1761 u102 102),(R Z5404 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2940 57),Z5760,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4278,(R Z6964 u99 99),(R u71 Z365 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4954 u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),(R Z5495 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),Z5868,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z580,(R Z4526 u102 102),(R Z7310 u28 28),Z580⟩,⟨Z1391,(R Z5045 u78 78),Z1391,Z1391⟩,⟨Z2334,Z5580,Z2334,Z2334⟩,⟨Z3441,Z6224,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4745 u12 12) u78 78),(R (R Z7757 u28 28) u116 116),(R u1 Z823 1)⟩,⟨Z1583,Z5319,Z1583,Z1583⟩,⟨(R Z2584 u58 58),(R Z5668 u117 117),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3641,(R Z6488 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4030 u12 12),(R Z6837 u116 116),(R u84 Z186 84)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z4861 u12 12),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1828,Z5426,Z1828,Z1828⟩,⟨(R u121 Z2960 121),(R Z5784 u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4330,(R Z7061 u99 99),(R u65 Z424 65)⟩,⟨Z1235,(R Z4973 u78 78),Z1235,Z1235⟩,⟨(R u44 Z2140 44),Z5516,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3261,Z5988,Z3261,Z3261⟩⟩,⟨⟨Z615,(R Z4575 u117 117),(R Z7370 u99 99),Z615⟩,⟨(R u84 Z1435 84),Z5234,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2407,(R Z5602 u102 102),Z2407,Z2407⟩,⟨Z3495,(R Z6288 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z884,(R Z4786 u12 12),(R (R Z7832 u99 99) u116 116),Z884⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5339,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2637,Z5688,Z2637,Z2637⟩,⟨Z3730,(R (R Z6542 u28 28) u99 99),Z3730,Z3730⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36882 ok36882)
