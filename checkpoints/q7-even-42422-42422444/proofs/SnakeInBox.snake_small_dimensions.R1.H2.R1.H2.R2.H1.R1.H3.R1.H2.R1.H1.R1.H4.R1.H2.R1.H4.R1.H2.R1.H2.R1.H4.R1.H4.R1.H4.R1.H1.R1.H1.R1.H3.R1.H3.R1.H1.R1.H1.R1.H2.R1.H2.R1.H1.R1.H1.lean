import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567329153068) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 8855419039062914973748) (lf 15369412773) (lf 15369412773)) (node (lf 126458200129730) (lf 8855473103149164445786) (lf 126458200129730) (lf 126458200129730)) (node (lf 202317723713616) (lf 7674755343157132083220) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 9887797105876965343236) (lf 1026943867054456843) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 981890277923356730) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 138001058529300) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056427) (lf 130852890460196) (lf 2056427) (lf 2056427))) (node (node (lf 1243006692703223812) (lf 9150611964845915668504) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12282388627) (lf 117660629778496) (lf 12282388627) (lf 12282388627)) (node (lf 745549) (lf 1103478677137915946) (lf 745549) (lf 745549)) (node (lf 3178785) (lf 8191291228506517274698) (lf 3178785) (lf 3178785))) (node (node (lf 12684894349) (lf 8855419034664868462636) (lf 12684894349) (lf 12684894349)) (node (lf 105565935550638) (lf 1026943867054456908) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099004218327990436) (lf 87970057289736) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375461))) (node (node (node (lf 873787397950750852) (lf 128649974464519) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503581351) (lf 100064014319670) (lf 15503581351) (lf 15503581351)) (node (lf 58829040083011) (lf 1053968765098475622) (lf 58829040083011) (lf 58829040083011)) (node (lf 679987) (lf 104463671689238) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 8855211858086892765208) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 123151745384506) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 134700241453078) (lf 14698602707) (lf 14698602707)) (node (lf 17249018097) (lf 7453277332776530870314) (lf 17249018097) (lf 17249018097))) (node (node (lf 84023517546404981246148614) (lf 819749694074175532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 8486511185782886891584) (lf 1499191) (lf 1499191)) (node (lf 123710025195735) (lf 16845766704) (lf 123710025195735) (lf 123710025195735)) (lf 3260715)) (node (node (lf 53330676293657) (lf 100067638165556) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 14362329174) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030076604459) (lf 8191264170624869285896) (lf 61030076604459) (lf 61030076604459)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 1138764) (lf 10000375941) (lf 10000375941)) (node (lf 101166211170440) (lf 100064014467126) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436448781) (lf 138001058430984) (lf 5436448781) (lf 5436448781)) (node (lf 1728691) (lf 909831588668850202) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 1053925882802421784) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 1008926169741606970) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568553951382) (lf 16845586458) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326211) (lf 12752126000) (lf 3326211) (lf 3326211))) (node (node (lf 18143619751945) (lf 8043645201829859950636) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 109959619117128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223393) (lf 2007230) (lf 6510223393) (lf 6510223393)) (lf 3473719)) (node (node (lf 2617548835) (lf 864790089602433076) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 131956697071716) (lf 15235326147) (lf 15235326147)) (node (lf 15906676909) (lf 855777397084340236) (lf 15906676909) (lf 15906676909)) (lf 3187075))) (node (node (node (lf 10268778629) (lf 15704612970) (lf 10268778629) (lf 10268778629)) (node (lf 783720904639398026) (lf 8634058111277509328950) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1827023) (lf 1130493675819008012) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 7453250307880231714852) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 123155503644696) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 1117024657037197370) (lf 12953460881) (lf 12953460881)) (node (lf 6376087635) (lf 1103478676735262756) (lf 6376087635) (lf 6376087635)) (node (lf 3244303) (lf 13557497930) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635278484) (lf 125355869110316) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 1035937873914544200) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 1130534362313244752) (lf 15504023779) (lf 15504023779)) (lf 3539273)) (node (node (lf 29140078338053) (lf 1008905279020564532) (lf 29140078338053) (lf 29140078338053)) (node (lf 109964384813188) (lf 8634085150467459645526) (lf 109964384813188) (lf 109964384813188)) (node (lf 110620845065368920025317422) (lf 9395961868) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1053925885017407512)))) (node (node (node (node (lf 286739) (lf 12214255623) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 8855491096656953032756) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 1117012562812010586) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192107217) (lf 8781559987581718446100) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11611021453) (lf 1080989262411497479) (lf 11611021453) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 1053947873035026490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080987069898670280) (lf 16442884116) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056381) (lf 12349390886) (lf 2056381) (lf 2056381))) (node (node (lf 10268876933) (lf 8855491081263790243864) (lf 10268876933) (lf 10268876933)) (node (lf 169328347856932) (lf 126456722931776) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034767) (lf 1130514568553513002) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 13959364688) (lf 3195173) (lf 3195173))) (node (node (lf 103364831690892) (lf 1026915281496997932) (lf 103364831690892) (lf 103364831690892)) (node (lf 12819284142) (lf 125352782102604) (lf 12819284142) (lf 12819284142)) (node (lf 61029808365607) (lf 855780695350837256) (lf 61029808365607) (lf 61029808365607)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 105562445021248) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 8265006136212335362102) (lf 11879637157) (lf 11879637157)) (node (lf 129207314768067) (lf 9150666053121420951658) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 909809594007109654) (lf 2007267) (lf 2007267))) (node (node (lf 113261375783050) (lf 100065759117336) (lf 113261375783050) (lf 113261375783050)) (node (lf 16040468655) (lf 14362001466) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 16845553686) (lf 14698569875) (lf 14698569875)) (node (lf 17248952513) (lf 12349423658) (lf 17248952513) (lf 17248952513))) (node (node (lf 100065759912082) (lf 8633895976193365557292) (lf 100065759912082) (lf 100065759912082)) (node (lf 11437512780695877238806) (lf 8855464081656258527296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708973774) (lf 134703731900490) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440941)) (node (node (lf 10805780625) (lf 8633895980591412068404) (lf 10805780625) (lf 10805780625)) (node (lf 9445602264933595545776) (lf 128657491050586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407411962027) (lf 9127526408) (lf 131407411962027) (lf 131407411962027)) (lf 3359091))) (node (node (node (lf 13221666949) (lf 14362001419) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 125356540198966) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 1130511267736879112) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 7453232291282698944544) (lf 2007221) (lf 2007221))) (node (node (lf 10805715081) (lf 105563317338136) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 1026943867054456890) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 1130500274231050272) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 111062486171696) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929301) (lf 900814488574951468) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 125357748158536) (lf 12416639157) (lf 12416639157)) (node (lf 140752589668560) (lf 1103496271069052996) (lf 140752589668560) (lf 140752589668560)) (lf 3440955)) (node (node (lf 6644097059) (lf 8486367063997741006900) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 131956831289446) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574827) (lf 855780695619272716) (lf 69826572574827) (lf 69826572574827)) (lf 3383707))) (node (node (node (lf 13490135177) (lf 16643981319) (lf 13490135177) (lf 13490135177)) (node (lf 1053937981793255562) (lf 1008906380545622070) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750412365) (lf 1130500272888872972) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 7453277329477995986980) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 109964048269376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586587) (lf 1130525563267301412) (lf 6107586587) (lf 6107586587)) (node (lf 3195157) (lf 1507416) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1080973870188331080) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772475619) (lf 16443621486) (lf 15772475619) (lf 15772475619)) (lf 3342673)) (node (node (lf 10773132750418740527108) (lf 123157382692916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125357748953220) (lf 8855491115348650704982) (lf 125357748953220) (lf 125357748953220)) (node (lf 132507192090799) (lf 7453178241490100633620) (lf 132507192090799) (lf 132507192090799)) (lf 819749693805658119)))) (node (node (node (node (lf 1335429) (lf 1035927976698888199) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 864791188308705334) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477229061658451976) (lf 1080987064327864416) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1153054011731837104) (lf 87970996813846) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 253969) (lf 136348771008632) (lf 253969) (lf 253969)) (node (lf 8707709974640019669132) (lf 109956263641146) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8855446076609906933904) (lf 1130491477466808342) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007277) (lf 7674755353052736733222) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 6715425585324827770924) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 12885934144) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701855) (lf 16845717546) (lf 69825498701855) (lf 69825498701855)) (lf 3162407)) (node (node (lf 2214846487) (lf 1035922480751755308) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 136347898544204) (lf 175926222913568) (lf 175926222913568)) (node (lf 1612353544697692198) (lf 12349145096) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3457383))) (node (node (node (lf 4630618117) (lf 1026926277485690944) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 864791192469504054) (lf 12416508041) (lf 12416508041)) (node (lf 1053962173196812426) (lf 1130485978969063432) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023651) (lf 1071939182068957206) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 8855256894083166552088) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 15435874362) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 1130496975293464602) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 882798991359115306) (lf 3187075) (lf 3187075))) (node (node (lf 117659959222418) (lf 11543199788) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107859607) (lf 9150639008433912496192) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610177982670) (lf 138003608961118) (lf 122610177982670) (lf 122610177982670)) (lf 3375413)) (node (node (lf 15100813457) (lf 900818886352912436) (lf 15100813457) (lf 15100813457)) (node (lf 9445602263833815416992) (lf 125359358771296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9224444023324234301610) (lf 7453178237092054122508) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539315))) (node (node (node (lf 188423) (lf 15033171979) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 136351656640566) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 1130517864806744072) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 909831589071503392) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 8633941001194523066392) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 1053967664244621370) (lf 12953460911) (lf 12953460911)) (node (lf 53332287234073) (lf 1130517866417356832) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 12752191576) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349911) (lf 900814491930394668) (lf 101715631349911) (lf 101715631349911)) (node (lf 136902151184567) (lf 136352864600136) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589553824) (lf 1130525565817438282) (lf 140752589553824) (lf 140752589553824)) (lf 3375425)) (node (node (lf 11476983971) (lf 900818886621462580) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 136355146301546) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826572574767) (lf 909828289194442764) (lf 69826572574767) (lf 69826572574767)) (lf 3506559))) (node (node (node (lf 352267) (lf 1138814) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1035927978309894198) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 1130517865075179532) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161176) (lf 909831589339938852) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 8412679151501408124952) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 900825487046672448) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066955) (lf 1130500274633703462) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 13154893892) (lf 3227927) (lf 3227927))) (node (node (lf 14698111123) (lf 8634040091381441675308) (lf 14698111123) (lf 14698111123)) (node (lf 1414162721943142426) (lf 15301640268) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442787) (lf 7453151213295266594824) (lf 15772442787) (lf 15772442787)) (lf 3424599)) (node (node (lf 12148056227) (lf 131953475846196) (lf 12148056227) (lf 12148056227)) (node (lf 14430101705) (lf 8412724223781565628506) (lf 14430101705) (lf 14430101705)) (node (lf 1080995317913796814) (lf 7453232284685629177876) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1008900880973791239)))) (node (node (node (node (lf 1597579) (lf 475147) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1008906378532044854) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 1053967665586847844) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011597390000) (lf 855780696290361366) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 647215) (lf 94568200896536) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1117002666804314170) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 138001058545686) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640414) (lf 8781559997477323096102) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832447000599) (lf 98967589650476) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 8265123235300205346880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364451359) (lf 1103496269726875696) (lf 69825364451359) (lf 69825364451359)) (lf 3309863)) (node (node (lf 6375596055) (lf 1080958477025542188) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 126458199326806) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911015) (lf 7453367386077380771848) (lf 16040911015) (lf 16040911015)) (lf 3244399))) (node (node (node (lf 9463472261) (lf 13422362635) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 12214435894) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 1103472077786349576) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 7453232287984164061210) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 10201022488) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 1032250) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038163) (lf 1130514567479771162) (lf 14967038163) (lf 14967038163)) (node (lf 3252619) (lf 11409227818) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 1080958476085575724) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 1116998269160849472) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690018337) (lf 138002266832970) (lf 53332690018337) (lf 53332690018337)) (lf 3522869)) (node (node (lf 123708011454617) (lf 1053941275965210676) (lf 123708011454617) (lf 123708011454617)) (node (lf 5570650179) (lf 136354475212896) (lf 5570650179) (lf 5570650179)) (node (lf 15906726117) (lf 738667310608580620) (lf 15906726117) (lf 15906726117)) (lf 3424633))) (node (node (node (lf 79791760533807327459983364) (lf 15301959780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218878664867) (lf 9150548930943806783542) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040730831) (lf 16442785800) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 111061412429856) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 8265042148516679974936) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 126452293746746) (lf 11879686289) (lf 11879686289)) (node (lf 12691792317210438467608) (lf 16442982432) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 13154844740) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 94566456328236) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 9150593976835685220424) (lf 106115288703129) (lf 106115288703129)) (node (lf 6778806339) (lf 134704133767248) (lf 6778806339) (lf 6778806339)) (lf 3522881)) (node (node (lf 8338730055520019054755) (lf 8486403092794760036404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 16644030584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826438324303) (lf 12751831052) (lf 69826438324303) (lf 69826438324303)) (lf 10200743947))) (node (node (node (lf 1400971) (lf 1053962168901124186) (lf 1400971) (lf 1400971)) (node (lf 1351106279510409228) (lf 1116992771602710582) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298454544) (lf 1103464382010146836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140754200477940) (lf 909817290588504100) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1220629) (lf 8486511163792654336024) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 1008911876090331200) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967331868826) (lf 1130517866820010022) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195163) (lf 1556568) (lf 3195163) (lf 3195163))) (node (node (lf 12684894363) (lf 8265123224305089069100) (lf 12684894363) (lf 12684894363)) (node (lf 12685058221) (lf 16643981388) (lf 12685058221) (lf 12685058221)) (node (lf 195719848542244) (lf 82472499068936) (lf 195719848542244) (lf 195719848542244)) (lf 3211615)) (node (node (lf 12148121765) (lf 963869284760207412) (lf 12148121765) (lf 12148121765)) (node (lf 15503909059) (lf 8634103167064992415834) (lf 15503909059) (lf 15503909059)) (node (lf 1080995317645164718) (lf 909828289731313684) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1053936877918584843))))) (node (node (node (node (node (lf 155653) (lf 12080021511) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 8634112153373526245428) (lf 15369281669) (lf 15369281669)) (node (lf 126458200178888) (lf 8855491117547673960538) (lf 126458200178888) (lf 126458200178888)) (node (lf 202317723713584) (lf 909808494495481876) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 81000834017446539126980612) (lf 1117015860944044039) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 1008911876090232890) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 138001461182484) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056411) (lf 7453250308979743342630) (lf 2056411) (lf 2056411))) (node (node (lf 10182836929063844724740) (lf 1026904286380720152) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 819754100241744018) (lf 119859653066816) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794701) (lf 1130500274902138922) (lf 794701) (lf 794701)) (node (lf 3211553) (lf 114362765934666) (lf 3211553) (lf 3211553))) (node (node (lf 12684796045) (lf 8412724198492798189612) (lf 12684796045) (lf 12684796045)) (node (lf 12886466742) (lf 1053965465221333068) (lf 12886466742) (lf 12886466742)) (node (lf 9003074083391570215076) (lf 7453223270889304653832) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391845))) (node (node (node (lf 1089541) (lf 128649974464523) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 7379562420672666271798) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 9150666050922397696102) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 12751912982) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433739) (lf 9150359763266782461976) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 131948912148538) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 137998776336406) (lf 14430134467) (lf 14430134467)) (node (lf 17249018081) (lf 792726998811541546) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615582834835) (lf 7379517379178834346028) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 9150593972437638709312) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 16443228344) (lf 123710025195727) (lf 123710025195727)) (lf 3309867)) (node (node (lf 10625612834976808763408) (lf 7896026217641687826484) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115288670369) (lf 123159932829786) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545429098570) (lf 111059801817096) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441009))) (node (node (node (lf 11074117765) (lf 131948912148487) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275464) (lf 117659958689846) (lf 101166882275464) (lf 101166882275464)) (node (lf 12248998395249496195084) (lf 134702926200840) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224480056518695862450) (lf 7674755346455666966554) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 1080947480969297944) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 1026940568519524410) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287348809) (lf 1130534358689366042) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 7453367408067613327408) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233365) (lf 8412580083304722071596) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651826838) (lf 117661166649416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287299617) (lf 2056382) (lf 53332287299617) (lf 53332287299617)) (lf 3522871)) (node (node (lf 2885984291) (lf 105565196386356) (lf 2885984291) (lf 2885984291)) (node (lf 1663171) (lf 136354743648356) (lf 1663171) (lf 1663171)) (node (lf 1080994218402152620) (lf 7453250294686092181516) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3219847))) (node (node (node (lf 13490004101) (lf 16107044871) (lf 13490004101) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 8855419040162426601526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1958095) (lf 1103475376589717516) (lf 1958095) (lf 1958095)) (node (lf 16712130775) (lf 765702102512386084) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 125354526933016) (lf 3422773267) (lf 3422773267)) (node (lf 16174817457) (lf 131949851967546) (lf 16174817457) (lf 16174817457)) (node (lf 6376087627) (lf 138001058660388) (lf 6376087627) (lf 6376087627)) (node (lf 3260687) (lf 1071967774337515594) (lf 3260687) (lf 3260687))) (node (node (lf 828746454143238280) (lf 126455380754476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 8855491107652069310536) (lf 16711688377) (lf 16711688377)) (node (lf 15772459235) (lf 2007128) (lf 15772459235) (lf 15772459235)) (lf 3195211)) (node (node (lf 55528894341157) (lf 98964502839348) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 8855446079352376918102) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110621361574202983892762670) (lf 855766402504769556) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1116976278524854279)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1053941277307781172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 1026943868799320160) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192107185) (lf 7453178242589612261398) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11610988677) (lf 1080992560946429959) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 1080969471201902650) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 16845537300) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105589) (lf 909831589474156582) (lf 2105589) (lf 2105589))) (node (node (lf 12147957909) (lf 9150638986443679940632) (lf 12147957909) (lf 12147957909)) (node (lf 169328347856916) (lf 128655746220096) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701915) (lf 1130517867088445482) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 14898937944) (lf 3227941) (lf 3227941))) (node (node (lf 103364428988556) (lf 8634112148975479734316) (lf 103364428988556) (lf 103364428988556)) (node (lf 1581121) (lf 1117021358502264908) (lf 1581121) (lf 1581121)) (node (lf 65428391780391) (lf 7453277314084833198088) (lf 65428391780391) (lf 65428391780391)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 4630585349) (lf 4630585349)) (node (lf 12416508069) (lf 8412580088802280210486) (lf 12416508069) (lf 12416508069)) (node (lf 981897982089117834) (lf 1117021358905032810) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 111060741341206) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 7896026202248525037592) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 14630469690) (lf 11745452199) (lf 11745452199)) (node (lf 981902380672499858) (lf 1130491477735243802) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248821441) (lf 909831589742592042) (lf 17248821441) (lf 17248821441))) (node (node (lf 117657945956498) (lf 9150404810258172526636) (lf 117657945956498) (lf 117657945956498)) (node (lf 105015777091763) (lf 1026926276613275712) (lf 105015777091763) (lf 105015777091763)) (node (lf 123160269373654) (lf 138002266783818) (lf 123160269373654) (lf 123160269373654)) (lf 3178801)) (node (node (lf 12953329817) (lf 9150404814656219037748) (lf 12953329817) (lf 12953329817)) (node (lf 9445602264933595545760) (lf 131956025983066) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411765419) (lf 7453151215494289850380) (lf 131407411765419) (lf 131407411765419)) (lf 3391859))) (node (node (node (lf 13221798021) (lf 14362435670) (lf 13221798021) (lf 13221798021)) (node (lf 58827026571307) (lf 126456051843126) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 1103492968507588616) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 7453277327278972731424) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 8265006119719660945432) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 1053965465221333050) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106505241) (lf 138001058627616) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 11811881008) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 109962706092076) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 126457259802696) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709957996704) (lf 134703328460868) (lf 123709957996704) (lf 123709957996704)) (lf 3473723)) (node (node (lf 3422904355) (lf 8633941016587685855284) (lf 3422904355) (lf 3422904355)) (node (lf 15235375299) (lf 136354877866086) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574823) (lf 7453277316283856453644) (lf 69826572574823) (lf 69826572574823)) (lf 3408255))) (node (node (node (lf 900803498022609028) (lf 16643981323) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1417261) (lf 8634103147273783115830) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 138001058463756) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577650871) (lf 792723700276658212) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 7896107289032050409536) (lf 1466419) (lf 1466419)) (node (lf 6107521051) (lf 16443015204) (lf 6107521051) (lf 6107521051)) (node (lf 3227925) (lf 130854232637528) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 11543756844) (lf 50031738740763) (lf 50031738740763)) (node (lf 172627285393450) (lf 14362001484) (lf 172627285393450) (lf 172627285393450)) (node (lf 15504007363) (lf 16846274670) (lf 15504007363) (lf 15504007363)) (lf 3277139)) (node (node (lf 10773348923200854310916) (lf 125356405981236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893181635) (lf 9150666042126304673878) (lf 13893181635) (lf 13893181635)) (node (lf 132507192058031) (lf 7453205263087864905748) (lf 132507192058031) (lf 132507192058031)) (lf 94567328596012)))) (node (node (node (node (lf 1597573) (lf 1080963973643681799) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 900819985864540214) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399365) (lf 1117015861346893920) (lf 14027399365) (lf 14027399365)) (node (lf 1085498367919390896) (lf 7453223278585886048278) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385041) (lf 6715389545532692463640) (lf 385041) (lf 385041)) (node (lf 8707709976289488437388) (lf 13422362682) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080987069898621072) (lf 1130496975025029142) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007229) (lf 909818390100131878) (lf 2007229) (lf 2007229))) (node (node (lf 30238247673875) (lf 810742494819418156) (lf 30238247673875) (lf 30238247673875)) (node (lf 99517816152213) (lf 8265105220901695832128) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909938767) (lf 138001058758704) (lf 52232909938767) (lf 52232909938767)) (lf 3211559)) (node (node (lf 6375612447) (lf 8855491092258906521644) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 119861129461846) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911075) (lf 909831587460890632) (lf 16040911075) (lf 16040911075)) (lf 3391851))) (node (node (node (lf 2483200005) (lf 105562445430848) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 900819986133090358) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478159274122) (lf 1130488177992351752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 130851950936086) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 9150404799263056248856) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 15704342586) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470487) (lf 1130500273828397082) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 7674755355251759988778) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 981879282807029804) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 1053947874377547840) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 2007224) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 15101075617) (lf 98961147248692) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (node (lf 9224435015574619766954) (lf 7453205258689818394636) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3252619))) (node (node (node (lf 319495) (lf 15033524320) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 12214845494) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 134699301928968) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 7674755349754201849888) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 864774699795087384) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 1080989262411497530) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769369) (lf 134700912541728) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 122058542874718) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462601) (lf 11543347244) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 13422805064) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 16443326538) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 12013854883) (lf 109963242962996) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 15704506474) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 12349177868) (lf 69826438324327) (lf 69826438324327)) (lf 3539327))) (node (node (node (lf 614411) (lf 117657073336406) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1053942376819408950) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1130525561656688652) (lf 62128917192781) (lf 62128917192781)) (node (lf 25233924214) (lf 104464611213348) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 8634040080386325397528) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 12885524544) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 138001058676774) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 111063425810506) (lf 3277079) (lf 3277079))) (node (node (lf 119857170497674) (lf 8855401020266358947884) (lf 119857170497674) (lf 119857170497674)) (node (lf 12953559221) (lf 15435874380) (lf 12953559221) (lf 12953559221)) (node (lf 8634112179769926238370) (lf 81372987424776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490135)) (node (node (lf 15369281699) (lf 136351522422836) (lf 15369281699) (lf 15369281699)) (node (lf 15503843529) (lf 8634085152666482901082) (lf 15503843529) (lf 15503843529)) (node (lf 1080995317913796782) (lf 7453250299084138692628) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1008900880973791243)))) (node (node (node (node (lf 1335443) (lf 1138746) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 1026920777309962294) (lf 12282290339) (lf 12282290339)) (node (lf 114362699776136) (lf 1080989263351119972) (lf 114362699776136) (lf 114362699776136)) (node (lf 974947) (lf 7453277321781414592534) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 7895981166252251250712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 109959619084346) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 138001461198870) (lf 5839151123) (lf 5839151123)) (node (lf 210015244697710) (lf 11140792358) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 47832447049751) (lf 7896017206044386557996) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 8412697187890150195264) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418639) (lf 1130517867491098672) (lf 69825364418639) (lf 69825364418639)) (lf 3162411)) (node (node (lf 1318945) (lf 1116987274044571692) (lf 1318945) (lf 1318945)) (node (lf 141300197744825) (lf 128657222615126) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 1026930675532202056) (lf 10000343173) (lf 10000343173)) (node (lf 828759099600830600) (lf 981884780365316150) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996997) (lf 1130496974085505032) (lf 5167996997) (lf 5167996997)) (node (lf 2056371) (lf 7453250302382673575962) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 963853888912834584) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 981902372551442490) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134423) (lf 1130517866014703642) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 909828291610361904) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768329) (lf 94566456180780) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 13422395464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332689952801) (lf 138002669486160) (lf 53332689952801) (lf 53332689952801)) (lf 3359031)) (node (node (lf 123708011454609) (lf 1080962874132086836) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 15033417824) (lf 1614019) (lf 1614019)) (node (lf 15906726061) (lf 90169349013516) (lf 15906726061) (lf 15906726061)) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 15435874311) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 963870384271835190) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695947) (lf 1130484879725854732) (lf 1695947) (lf 1695947)) (node (lf 7986798679) (lf 7453232293481722200100) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 10201169944) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 1080992560946430010) (lf 16174686381) (lf 16174686381)) (node (lf 12691900403601495359512) (lf 16845635616) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293453) (lf 936859785516154954) (lf 3293453) (lf 3293453))) (node (node (lf 101715631349897) (lf 117659287601196) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184565) (lf 1026930674659786824) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181492323) (lf 1130525566220091472) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 1351717) (lf 900818889976905780) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 8412697199984778100822) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324271) (lf 7674755338759085572108) (lf 69826438324271) (lf 69826438324271)) (lf 10201686040))) (node (node (node (lf 1663115) (lf 1080983764853276679) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 900825483422728250) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 1130485979774369812) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410315284664) (lf 111061680865316) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29138736029715) (lf 9150593950447406153752) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170915) (lf 1035933474257207360) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331803290) (lf 1130525563401519142) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244315) (lf 15973466222) (lf 3244315) (lf 3244315))) (node (node (lf 10403094669) (lf 8412697176895033917484) (lf 10403094669) (lf 10403094669)) (node (lf 1548469) (lf 1032268) (lf 1548469) (lf 1548469)) (node (lf 195719848296484) (lf 7453178234893030866952) (lf 195719848296484) (lf 195719848296484)) (lf 3277151)) (node (node (lf 11611185285) (lf 8265123228703135580212) (lf 11611185285) (lf 11611185285)) (node (lf 15503909071) (lf 8855464095949909688410) (lf 15503909071) (lf 15503909071)) (node (lf 1076488969238724782) (lf 909831588266197012) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1053936880133685292))))) (node (node (node (node (node (lf 286725) (lf 12080021515) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 8855473082258443518004) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200178882) (lf 1053962168028708954) (lf 126458200178882) (lf 126458200178882)) (node (lf 1657386792661942320) (lf 8191264177221939052564) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 9887797121270329483274) (lf 1117015860944044043) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103915460010125) (lf 1026926274868150330) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178546321) (lf 1103492969312894996) (lf 132505178546321) (lf 132505178546321)) (node (lf 2105595) (lf 7453277330577507614758) (lf 2105595) (lf 2105595))) (node (node (lf 10268876947) (lf 9150620972045170425880) (lf 10268876947) (lf 10268876947)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 138001058709546) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 13556711498) (lf 3244321) (lf 3244321))) (node (node (lf 87971266199692) (lf 1008900882987483180) (lf 87971266199692) (lf 87971266199692)) (node (lf 12886466734) (lf 1117015860944044108) (lf 12886466734) (lf 12886466734)) (node (lf 1099008066820014244) (lf 7453232278088559411208) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424613))) (node (node (node (lf 872488965) (lf 136348770959418) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 864791189114060854) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 1080990362862747750) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023669) (lf 1071961174986047510) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 774702707247513624) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 136347495530554) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1130525562327777302) (lf 14430134419) (lf 14430134419)) (node (lf 17249018049) (lf 96768432144426) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782161559) (lf 100067101294636) (lf 118209782161559) (lf 118209782161559)) (node (lf 1396180759362289702) (lf 1008911878103760960) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123710025162959) (lf 16845881528) (lf 123710025162959) (lf 123710025162959)) (lf 3375405)) (node (node (lf 10625756950164884619280) (lf 8043600170231632674868) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 141300197630113) (lf 125358956118106) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630363545429098538) (lf 8781559980984648679432) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 136348770959436) (lf 13221601413) (lf 13221601413)) (node (lf 101166882259080) (lf 119858981978166) (lf 101166882259080) (lf 101166882259080)) (node (lf 1695823) (lf 138001461084168) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 111061009776666) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1116976278525132824) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 1053962166686400570) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769431) (lf 1130494776672829472) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 7674755358550294872112) (lf 3482023) (lf 3482023))) (node (node (lf 48929945329673) (lf 8855301941074556616748) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 119860189937736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025113761) (lf 134706147868782) (lf 123710025113761) (lf 123710025113761)) (lf 3359035)) (node (node (lf 2886000675) (lf 8043645206227906461748) (lf 2886000675) (lf 2886000675)) (node (lf 1728707) (lf 15301853284) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 765688908372852748) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 10268844169) (lf 16107044875) (lf 10268844169) (lf 10268844169)) (node (lf 1053937981860438154) (lf 8412724203990356328502) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040845519) (lf 1130496974353940492) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 93469494558756) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 126454038577176) (lf 5570256915) (lf 5570256915)) (node (lf 16174686353) (lf 136347898544186) (lf 16174686353) (lf 16174686353)) (node (lf 6376087579) (lf 138001461313572) (lf 6376087579) (lf 6376087579)) (node (lf 3293455) (lf 114361558040656) (lf 3293455) (lf 3293455))) (node (node (lf 828750302635278472) (lf 128654404042796) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 1053952272424058952) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 2056280) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 55528357404677) (lf 117659824472116) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026930679425286276) (lf 8855464093750886432854) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192090855) (lf 7453160227091591118868) (lf 132507192090855) (lf 132507192090855)) (lf 1116976278524854283)))) (node (node (node (node (lf 1138821) (lf 12214951990) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1080962875072053300) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1035951068054077536) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507191877809) (lf 828750302432985110) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 774698310208405636) (lf 1117021359777448042) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 1116998268757737530) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080978823360086160) (lf 1130488178931875862) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2105581) (lf 104464745431078) (lf 2105581) (lf 2105581))) (node (node (lf 12147925125) (lf 9150666008041444212760) (lf 12147925125) (lf 12147925125)) (node (lf 169328347742228) (lf 131954281152576) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701911) (lf 1130525563669954602) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260709) (lf 15972810840) (lf 3260709) (lf 3260709))) (node (node (lf 103364831641740) (lf 8855473077860397006892) (lf 103364831641740) (lf 103364831641740)) (node (lf 21475369008) (lf 1117024657037197388) (lf 21475369008) (lf 21475369008)) (node (lf 1612353545167495266) (lf 909828288926007304) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3408231))) (node (node (node (lf 1409392645) (lf 12886040640) (lf 1409392645) (lf 1409392645)) (node (lf 11208532105) (lf 8633941017687197483062) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576127045770) (lf 1117024657439916144) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007219) (lf 936831191771381782) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 8264961083723387158552) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 15033172026) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 1130493676758532122) (lf 1761367) (lf 1761367)) (node (lf 1157561459784024256) (lf 104465013866538) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 963870386017198226) (lf 819749698637578284) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015777091751) (lf 1035933475868033088) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160269373646) (lf 138002669437008) (lf 123160269373646) (lf 123160269373646)) (lf 3211569)) (node (node (lf 15100813465) (lf 819754096684089396) (lf 15100813465) (lf 15100813465)) (node (lf 9445602264933595480224) (lf 136354072559706) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9224444023324234498250) (lf 7453160222693544607756) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424627))) (node (node (node (lf 7231862348606289805445) (lf 14630871130) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 128655075131446) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1130514566271811592) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 909828290536620064) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940553) (lf 8412580072309605793816) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 1117015860944044090) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882073) (lf 138001461280800) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 107764891713604) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 8043681230626878980140) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 128656283091016) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668512) (lf 16443277380) (lf 140752589668512) (lf 140752589668512)) (lf 3522875)) (node (node (lf 11208532131) (lf 8855301945472603127860) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 15436071014) (lf 1613893) (lf 1613893)) (node (lf 62129856897103) (lf 792710506137124876) (lf 62129856897103) (lf 62129856897103)) (lf 3441023))) (node (node (node (lf 106507) (lf 16644137080) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1026920779055136822) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 138001461116940) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117028512710705334) (lf 96768029491236) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161191059) (lf 10201579544) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8043681241621995257920) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905947) (lf 16845668388) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 15973417070) (lf 3277077) (lf 3277077))) (node (node (lf 10404224882845061103626) (lf 8043744281021662281772) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 172627285393434) (lf 14630469708) (lf 172627285393434) (lf 172627285393434)) (node (lf 15504007331) (lf 7453115184498247565320) (lf 15504007331) (lf 15504007331)) (lf 3342675)) (node (node (lf 88255274414894044026257412) (lf 126455917625396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430052547) (lf 1080981566769725526) (lf 14430052547) (lf 14430052547)) (node (lf 131407411994831) (lf 87970862596116) (lf 131407411994831) (lf 131407411994831)) (lf 900814488306286599)))) (node (node (node (node (lf 1204363) (lf 1080963973643681803) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 12214288438) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 8634112179761805312100) (lf 13490495625) (lf 13490495625)) (node (lf 9445818464107209818288) (lf 7453232285785140805654) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 385055) (lf 774702702684110872) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 1008916274136809530) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130500273559961622) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 8191264187117543702566) (lf 1941693) (lf 1941693))) (node (node (lf 47830433718291) (lf 7379508371979579588652) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973625493) (lf 8634040102376557953088) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 138001461411888) (lf 69825364451415) (lf 69825364451415)) (lf 3227943)) (node (node (lf 2080595991) (lf 1053936879261270060) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 123159664394326) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007335) (lf 104462732165128) (lf 15504007335) (lf 15504007335)) (lf 3441003))) (node (node (node (lf 4630683653) (lf 109956263641095) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 109963377180726) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 1103469878763061256) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 7453205266386399789082) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 819738703521300504) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 16107044922) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 138001058578458) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 909820589123387434) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768341) (lf 1035922479140782124) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 9150666030031676768320) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338137) (lf 2056376) (lf 6510338137) (lf 6510338137)) (lf 3424565)) (node (node (lf 106113677861009) (lf 12080070708) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033730115) (lf 128657893703776) (lf 5033730115) (lf 5033730115)) (node (lf 9224444022773874507946) (lf 855774098549407756) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3375481))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8043744286519220420662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712335) (lf 137997836812296) (lf 1712335) (lf 1712335)) (node (lf 8523800679) (lf 909815091565248544) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252833928) (lf 109961363914776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607919) (lf 1053968763756265530) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426767385) (lf 137999447425056) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 1556664) (lf 3326217) (lf 3326217))) (node (node (lf 88520954912905) (lf 1008900880974053420) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622839) (lf 8265105225299742343240) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 16845979722) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 12013887651) (lf 8043681235024925491252) (lf 12013887651) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 136355548954736) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030076833871) (lf 909831587729326092) (lf 61030076833871) (lf 61030076833871)) (lf 864774700667502616))) (node (node (node (lf 1155211) (lf 1008926172627337306) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458404) (lf 9150666024534118629430) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192777) (lf 16442818572) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307161176) (lf 12752027684) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013756563) (lf 963853891597418520) (lf 12013756563) (lf 12013756563)) (node (lf 3959840803) (lf 963875879145537600) (lf 3959840803) (lf 3959840803)) (node (lf 122610245001371) (lf 138001461329958) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 13557547082) (lf 3293463) (lf 3293463))) (node (node (lf 10805797013) (lf 9150548925446248644652) (lf 10805797013) (lf 10805797013)) (node (lf 12953559213) (lf 15704342604) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 828744803935240200) (lf 1876069) (lf 1876069)) (lf 3211609)) (node (node (lf 125905692565667) (lf 12080627764) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503909065) (lf 8855446081551400173658) (lf 15503909065) (lf 15503909065)) (node (lf 8855513644349823500462) (lf 855780696156143636) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1026915279751708679)))) (node (node (node (node (lf 1597587) (lf 123151745236999) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 1053942375476838454) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1117018060370149476) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 909828289865531414) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 8412490000317058220056) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 622650) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 1130514567211335702) (lf 6107586627) (lf 6107586627)) (node (lf 210015244697694) (lf 828759099868315690) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 84022336846697872777953286) (lf 8043591158634331406380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 8634058116775067467840) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364418591) (lf 1130525564072607792) (lf 69825364418591) (lf 69825364418591)) (lf 3195179)) (node (node (lf 35736342749209) (lf 7084369478396991160372) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 131955757547606) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 7674755336560062316552) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 1053952273296474184) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275492) (lf 1080963973643862070) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 1130500272620437512) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 7453277323980437848090) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 981868287690752024) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 1026938369496236090) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716439) (lf 1130525562596212762) (lf 16577716439) (lf 16577716439)) (node (lf 3293443) (lf 12349472816) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233367) (lf 7379562415175108132908) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925158) (lf 1053952271081635912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288977) (lf 16845881432) (lf 6510288977) (lf 6510288977)) (lf 3408183)) (node (node (lf 1008911880453030032) (lf 1116991671687921716) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 16175177957) (lf 7453232280287582666764) (lf 16175177957) (lf 16175177957)) (lf 3473785))) (node (node (node (lf 9740205143286557491204) (lf 15435874315) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129204227498147) (lf 8412697182392592056374) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 1130491476795719692) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 828755800930730020) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 117657945423896) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 1117021358502264890) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900407449987383320) (lf 1103475378200330276) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162383) (lf 111063023157322) (lf 3162383) (lf 3162383))) (node (node (lf 6789122479188201341064) (lf 119858310889516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 8634112164368642523208) (lf 12416622745) (lf 12416622745)) (node (lf 6913024067) (lf 16443375696) (lf 6913024067) (lf 6913024067)) (lf 3178821)) (node (node (lf 55528357404707) (lf 12080218164) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571875973) (lf 8634058128869695373398) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291535) (lf 909804096448970764) (lf 69826438291535) (lf 69826438291535)) (lf 1026904284635267079))) (node (node (node (lf 1155085) (lf 119856096591962) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 105558217064506) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595529) (lf 1103469879568367636) (lf 132505178595529) (lf 132505178595529)) (node (lf 136905708437688) (lf 8781559996377811468324) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 29138736029701) (lf 1008889887871205400) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170899) (lf 1080969471202000960) (lf 12148170899) (lf 12148170899)) (node (lf 1126020317460381850) (lf 16443031590) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277083) (lf 114362363281476) (lf 3277083) (lf 3277083))) (node (node (lf 10805747853) (lf 8486484153190006341676) (lf 10805747853) (lf 10805747853)) (node (lf 1548461) (lf 1026940568519524428) (lf 1548461) (lf 1548461)) (node (lf 1099008066820260036) (lf 828750301493461000) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3318163)) (node (node (lf 15369347237) (lf 8412697181293080428596) (lf 15369347237) (lf 15369347237)) (node (lf 117661570236610) (lf 9150612001129799385178) (lf 117661570236610) (lf 117661570236610)) (node (lf 1974385) (lf 104463537471508) (lf 1974385) (lf 1974385)) (lf 1080958476085460999))))) (node (node (node (node (node (lf 286727) (lf 12080734260) (lf 286727) (lf 286727)) (node (lf 125905692565637) (lf 1035926878798266420) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1080983765792981082) (lf 1646665) (lf 1646665)) (node (lf 202317723467824) (lf 111060607123476) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 9887797121270128132100) (lf 123154631475296) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130303739076749) (lf 1035933474257109050) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 1130514567077117972) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056429) (lf 909828290939273254) (lf 2056429) (lf 2056429))) (node (node (lf 12147925139) (lf 1035911485635477528) (lf 12147925139) (lf 12147925139)) (node (lf 29140480991253) (lf 125357211287616) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034775) (lf 138001461362730) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 1071967769371279434) (lf 3277089) (lf 3277089))) (node (node (lf 103364831690900) (lf 8634103141776224976940) (lf 103364831690900) (lf 103364831690900)) (node (lf 105565935550638) (lf 1117018059967332428) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 7453250292487068925960) (lf 1892455) (lf 1892455)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 9329164346) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652258) (lf 105565330604086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 1117019159881777254) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056437) (lf 7674755344256643710998) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 98966247473176) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 8456339514) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 16442900502) (lf 14698569923) (lf 14698569923)) (node (lf 17248952545) (lf 909828291207708714) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782145171) (lf 8043600165833586163756) (lf 118209782145171) (lf 118209782145171)) (node (lf 1396180759362289686) (lf 8634103152771341254720) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610245099727) (lf 138001864130628) (lf 122610245099727) (lf 122610245099727)) (lf 3391789)) (node (node (lf 87046201075363972919787536) (lf 8486322028001467220020) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7121298999747529801888) (lf 126458467762266) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1630361895557480490) (lf 114358336749576) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 14362001415) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1103489669972656136) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 7453223284083444187168) (lf 2007269) (lf 2007269))) (node (node (lf 14026940557) (lf 83571339903000) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333678124) (lf 1080983764853276730) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332287348761) (lf 1130496975696117792) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 909823887658270768) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233353) (lf 9150449846254446313516) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288719541) (lf 123158724870216) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345375905) (lf 138004682752110) (lf 141302345375905) (lf 141302345375905)) (lf 3391803)) (node (node (lf 3422871587) (lf 8265006135112823734324) (lf 3422871587) (lf 3422871587)) (node (lf 1859779) (lf 128658296356966) (lf 1859779) (lf 1859779)) (node (lf 62129856929895) (lf 93467883945996) (lf 62129856929895) (lf 62129856929895)) (lf 3359103))) (node (node (node (lf 13490069641) (lf 16107266160) (lf 13490069641) (lf 13490069641)) (node (lf 1053936882281627786) (lf 9150593966940080570422) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 1103478675124649996) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 855780697229885476) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 128653061865496) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 900825483691229248) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107586635) (lf 1103489671851704356) (lf 6107586635) (lf 6107586635)) (node (lf 3178773) (lf 13960151120) (lf 3178773) (lf 3178773))) (node (node (lf 828750302635262088) (lf 131952938975276) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9150449853405433594008) (lf 9150666034429723279432) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369789603) (lf 16443490398) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 55528894275589) (lf 119858847760436) (lf 55528894275589) (lf 55528894275589)) (node (lf 125357547602052) (lf 1035945570495938646) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192090831) (lf 82473304375316) (lf 132507192090831) (lf 132507192090831)) (lf 83572212875288)))) (node (node (node (node (lf 1204357) (lf 1008906378532012039) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 1116991672091082804) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852041) (lf 9150666047623862812768) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153054011731837136) (lf 7453205264187376533526) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 139271) (lf 1117024658312331376) (lf 139271) (lf 139271)) (node (lf 8707709976289488486540) (lf 105561572507706) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898670224) (lf 1103469879702585366) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2105533) (lf 12752044070) (lf 2105533) (lf 2105533))) (node (node (lf 810731505810817156) (lf 1116976278928293912) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 136352327729216) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825498701903) (lf 16443064362) (lf 69825498701903) (lf 69825498701903)) (lf 3309861)) (node (node (lf 2214846491) (lf 9150620983040286703660) (lf 2214846491) (lf 2214846491)) (node (lf 21475368992) (lf 131949851967564) (lf 21475368992) (lf 21475368992)) (node (lf 13208400242012121219110) (lf 101164197281800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 963875882702389312) (lf 2483134469) (lf 2483134469)) (node (lf 12416589991) (lf 9150449851752004452406) (lf 12416589991) (lf 12416589991)) (node (lf 1053962173398212746) (lf 1103464381204840456) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2056439) (lf 10067050518) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 8412535036313332006936) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 15301640250) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721043) (lf 1130494776270176282) (lf 52232775721043) (lf 52232775721043)) (node (lf 3162371) (lf 1071961176328224810) (lf 3162371) (lf 3162371))) (node (node (lf 117659959230615) (lf 900814488306401324) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015777091735) (lf 8855491103254022799424) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269340878) (lf 16845832280) (lf 123160269340878) (lf 123160269340878)) (lf 3244337)) (node (node (lf 12953329809) (lf 864790088797077556) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933327044768) (lf 14630764634) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9224444023324234498218) (lf 675616915825278988) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473779))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 131953610063926) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1103496267042521096) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 101165807894560) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 8486367048604578218008) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 123153758814266) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 1130514567882424352) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 111063426596938) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929289) (lf 8486403088396713525292) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288719513) (lf 131954818023496) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214564843680) (lf 1130517869235929162) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3350935)) (node (node (lf 11476967587) (lf 864790092957876276) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 131957099724906) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826572574799) (lf 96766418878476) (lf 69826572574799) (lf 69826572574799)) (lf 3473791))) (node (node (node (lf 221195) (lf 1032203) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 9150620988537844842550) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 1130514566540247052) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 909828290805055524) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 8265105198911463276568) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8265042170506912530496) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 1130496976098770982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 107764890927172) (lf 3162391) (lf 3162391))) (node (node (lf 10404368998033136959498) (lf 8412679162496524402732) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 172627285327898) (lf 15033172044) (lf 172627285327898) (lf 172627285327898)) (node (lf 15772442819) (lf 855765302187819016) (lf 15772442819) (lf 15772442819)) (lf 3359063)) (node (node (lf 11611185315) (lf 128654940913716) (lf 11611185315) (lf 11611185315)) (node (lf 15503794371) (lf 1117010363788755030) (lf 15503794371) (lf 15503794371)) (node (lf 131407411994799) (lf 7453223277486374420500) (lf 131407411994799) (lf 131407411994799)) (lf 981879282806915079)))) (node (node (node (node (lf 1335435) (lf 100064887291958) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 981884780365168694) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399305) (lf 8855491123045232099428) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011731607728) (lf 7453250300183650320406) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 647199) (lf 7084324427007554584600) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 1035937872303685690) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 134702523662358) (lf 6107619411) (lf 6107619411)) (node (lf 1153058959936815292) (lf 111061815083046) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 30238650343447) (lf 810742496027377708) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 963875881829974080) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364451407) (lf 1130514568956166192) (lf 69825364451407) (lf 69825364451407)) (lf 3260711)) (node (node (lf 6375596059) (lf 9150666019036560490540) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 125358687682646) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 12751798280) (lf 16577847527) (lf 16577847527)) (lf 3457387))) (node (node (node (lf 4630814725) (lf 13422362631) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 9150485880549023481910) (lf 12416491657) (lf 12416491657)) (node (lf 5436448843) (lf 1130491476527284232) (lf 5436448843) (lf 5436448843)) (node (lf 2056419) (lf 7453223280784909303834) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 83567984459800) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 16643981370) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788950) (lf 138001461231642) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227907) (lf 111062083518506) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 1053936877918699564) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 1080969472141819968) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338081) (lf 138001864179780) (lf 6510338081) (lf 6510338081)) (lf 3473717)) (node (node (lf 123705863905425) (lf 981883680853540916) (lf 123705863905425) (lf 123705863905425)) (node (lf 5570601027) (lf 131956428636256) (lf 5570601027) (lf 5570601027)) (node (lf 16175177963) (lf 7453223273088327909388) (lf 16175177963) (lf 16175177963)) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 15301640203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 8486466144289054965814) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 1130525561388253192) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 8191264183819008819232) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 7896107267041817853976) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 1080990361923141690) (lf 12953460909) (lf 12953460909)) (node (lf 12691900407449987498056) (lf 1130525562998865952) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195149) (lf 909834889216999492) (lf 3195149) (lf 3195149))) (node (node (lf 101715631349909) (lf 1116987273641558060) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 8634085142770878251080) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 1130534361910591562) (lf 7181475939) (lf 7181475939)) (lf 3473729)) (node (node (lf 15235113123) (lf 8265042163909842763828) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 16107159664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076833839) (lf 104463000600588) (lf 61030076833839) (lf 61030076833839)) (lf 10200743943))) (node (node (node (lf 1269899) (lf 1053962166686400519) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 1080963974583681078) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 16845471756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924184) (lf 7674755351953225105444) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161240211) (lf 8412724187497681911832) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 981890277923455040) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331868874) (lf 1130514568285077542) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162395) (lf 114361960693840) (lf 3162395) (lf 3162395))) (node (node (lf 10805797005) (lf 963864886713696300) (lf 10805797005) (lf 10805797005)) (node (lf 1581245) (lf 16107044940) (lf 1581245) (lf 1581245)) (node (lf 195719848542276) (lf 7453160220494521352200) (lf 195719848542276) (lf 195719848542276)) (lf 3277145)) (node (node (lf 125906229436579) (lf 8855401024664405458996) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503843523) (lf 1008926171754922074) (lf 15503843523) (lf 15503843523)) (node (lf 1080995317913600174) (lf 7453277320681902964756) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1035922481624170540)))) (node (node (node (node (lf 1597603) (lf 123151745237003) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 1116992771199549494) (lf 12282355879) (lf 12282355879)) (node (lf 58829174317131) (lf 9150639029324633423974) (lf 58829174317131) (lf 58829174317131)) (node (lf 811059) (lf 101165136805910) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 8633850929201975492632) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 119852807847994) (lf 7449468971) (lf 7449468971)) (node (lf 12470404365078690807826) (lf 1130517865746268182) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 210015244632158) (lf 855780697632538666) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 84023517438318590189256710) (lf 8855247897879028072492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 8412724209487914467392) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 105784551419033653416149022) (lf 16443113520) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331)) (node (node (lf 35736342700049) (lf 7379517383576880857140) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744817) (lf 136353804124246) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 909801897425715208) (lf 1925227) (lf 1925227)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 109960491941960) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 1116992771199696950) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436448837) (lf 134702523547656) (lf 5436448837) (lf 5436448837)) (node (lf 1859763) (lf 909828290133966874) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1008889885857628184) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 117656200593466) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038103) (lf 16442933274) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 104465416519728) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 105564659515436) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 1117002666804346952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288929) (lf 138003609010270) (lf 6510288929) (lf 6510288929)) (lf 3424567)) (node (node (lf 1335331) (lf 7379562419573154644020) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 128658162139236) (lf 14161584323) (lf 14161584323)) (node (lf 16175177901) (lf 828755799320117260) (lf 16175177901) (lf 16175177901)) (lf 3539321))) (node (node (node (lf 9740205143287027277830) (lf 15436177510) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129204361715875) (lf 8486484158687564480566) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 1103472078054785036) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 855777398694952996) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 128651317035066) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1130496975964553252) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 999910180299456586) (lf 3211535) (lf 3211535))) (node (node (lf 720660063086346376) (lf 123156845821996) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622837) (lf 8855473093253559795784) (lf 16711622837) (lf 16711622837)) (node (lf 6913024035) (lf 16846028880) (lf 6913024035) (lf 6913024035)) (lf 3195205)) (node (node (lf 55528894275619) (lf 981883680853688372) (lf 55528894275619) (lf 55528894275619)) (node (lf 125357748953282) (lf 8855419057754612645974) (lf 125357748953282) (lf 125357748953282)) (node (lf 69826438291503) (lf 111060070252556) (lf 69826438291503) (lf 69826438291503)) (lf 1026904287253135384))) (node (node (node (lf 9887652990688889487364) (lf 1026943867054456839) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 12885426234) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 1130491477332590612) (lf 132506252353743) (lf 132506252353743)) (node (lf 140754200461496) (lf 11006574628) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10182836929063844724740) (lf 8855464059666025971736) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 105561572606016) (lf 12282388643) (lf 12282388643)) (node (lf 794715) (lf 16845684774) (lf 794715) (lf 794715)) (node (lf 3293467) (lf 13154058308) (lf 3293467) (lf 3293467))) (node (node (lf 12684894357) (lf 8634058105779951190060) (lf 12684894357) (lf 12684894357)) (node (lf 106115691372719) (lf 1053962166686400588) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820260004) (lf 7453205256490795139080) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3514795)) (node (node (lf 12148056197) (lf 8486484157588052852788) (lf 12148056197) (lf 12148056197)) (node (lf 126457663258818) (lf 8634112174264247173210) (lf 126457663258818) (lf 126457663258818)) (node (lf 62129856716849) (lf 7453367392674450538516) (lf 62129856716849) (lf 62129856716849)) (lf 1116987274916986924))))))
set_option maxRecDepth 524288 in
private def p29890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c52288c6830d021684639851100a6321c43b4511889e168463980710a221ae438a902919fd14660d983b08a231a0c34086e10f32026c2f181970a22064c28c8bf3195606cc58e4c7398e633a46ad903580ea010c046c0c7011920064c68c410536200422785a10bc21e6435c8715206a33ec81bc053205140d634386850c221a0c340888b180640a4643c4ef195d20061378071131a1a043418f5f18820a6c6378cb919ee3544029902908a2065c38987150d6a1ae437c86e10f32026c2f080bf049a353c34086831ebe310465c829b08aa20046a88451032e026c0b680bb01b6333c0be8c86a067010c046442f80f610ba818c689206201ac0a7814b030d40c6344902f807200ec0c5502588a64092816c6e1013540ae197823ca053071410a502784d60232812c0750d061a0421750238d121a1431d862f06820ec41c15021803609a27d9c17719913e9e0d9852c9abf00ec20b8f54988301dc7d9498d88c2200634187fb897e14c23fbcd6b056231047f890230ff60e141c4834d066e088c68986850d120ec41c58091053e01c43418c6b04de1fdc162872b0e5a1ac435a871b0dae200479a80d1203202a40ba845300fe001401682550b42321a400c6870d0a185440085ff1abd2006340898d2042264a3fdcd6b204631047f88fc905623e9c7ef838507120cdc1118d1318d60e2c341826f1f62111422584510fee02a406881bb0a5a356a3fbc68110021fec2e987f6a043174c4cc4fa785621a243428fa7056240827d8c07104de02c47d8502398823fc47e482b11a0a40861968388a03f015c001811ca03b1f0c3964c5180f6114c0544c41988208ac628501b8f661bc2806c6f120171ecc3704c51856240346208075201635ac3448685070a0e24054838b07620cdc0bb8fc304d631442309019a03232f40cc8c8ca03306540cb8ca498a3344c80b84451f6211541168c509f630a6c3418681058a3ec4395800700a21ac4649871b1ebe09542d08c9ca02f01bc0388cb098a302fc05b8c509f87010c671c075011931061588075201635ac34486870d0a0a2c1c2838907160cb419b900d076202a40bb8ce31a0a32646898cb5053e0654037844500ea01447d880b71f863102671cd1319c609b468250158f821bba7eec0511fb9404e0288029016a04ec808c0571f57026c7d586caa01f1e6c37e500d8d121a140618fa6a0171a040e8826887c7104c1f15009872e0cb41c1500786420e2c7fb500585ae0e12801c4450151400614c805301363ec4370838b0d720e0c38a832104253ffe7da838b1ffb0c841c14fd39fa61c427fdc19502393fe615883409fef0b147ad82129feb1f043884ff38f861be27f8c6890d0e1a04147829300f20ab40e782689fdf05bc04d86f91fdb1f0c36f4feb854e0e741c24fe98d623f9e38081a49fcb0e14054838b088a3f8e0d1809b1f561c027f0c6b10d96015a7efc39907093f7606f809b0dba1b7c37086b10d6a1ae438086f90de206940b78507023d3f6e07381289fb31bcc3cd87169faf047402b8fd58dde3f4e3e086ca8e071c0c7e8c7c30dd13f3e01c814f1f9b105c0354fcb88aa02a27e4c6811f7b01e47de4fc780ea01dc0c44fc580ea3f0e01c808c8d7f1afc38c4d578d061a046ab4fc18f961e4e3e287929f7f1c6404d86bf0dc93ece3418fb29f7b0ab41324fbb865e3ee61cc83829f6f01dc7d94fb5838a084a7d9c0ef02e53ec61628faf81363eb63958fab8f821b727d4c6830d0211346abcf5f1aad1e9604f83888d8b1b143d24fa787620e127d2c64d0d921a6a7d1c2011eb93e863418f9f80ee05ca78ec64d1e393e7615a83848e871a1c342868106fe0b8c308861908b217ea363c6c70e853df67be87449f373e1c364c6c90f8d3e6609283409f2f193434e4f779eee1d127cac30b1f271edc399c7c50e653e3e3248f8e9f23121405446c38f721b0c3aa838c8d931b243da86749f1f0be418c43518cca191435283510cf53e3632286a10cf13e2e32686749f131b243a84f878cb21a727c2c6c90ea20e3a7c1c38f064e3e063a8873b8f921cea39ac735071e1b0c3aa4f7f8f8e3df63e487309ef70bb41854f7982320c9a3d6c7ad0c453dde3e487b49eeb191433c4f73836615427b8c6c30e7e0c9a3b7c7c90edd3dbe3dd873485ab0b9c16a80a89edb0ab41304f6b8586067c1c94f698556098a7b3c3d500161d743e086ae9ecb1a6430084938f8e1f243cf4489891202842494f638cb20c927b0c00f003a0f8279ec3c31e793d7e03d845b078610ca7aec64906ae0dcc18b467f8d4619fa7adc7111eb31f043954f5786ea1a5a7aac0c902aa01aa7a9c0a500413d4622d83fc9e9f183c30c82a91e9b11940544f4b8c6218f42604f4988ae14a27a3c6a50cfd3d16330867c9e87191433f4adf8d022b7a7a0c0cf05d13cfe15485f89e7b01ec22d842a9e771a142a845478a8e1a5a797c07b077a3cba79cc45508263cde1dd83fe9e6b151422b852c9e670334798c41900d53cbe229842a9e5b115420b83fc83ef08240fb80209e57194c26986749e530ddc34b4f27855e0992792c1d104c13c8e33985791e431edc3c1c7c50f053c7e23d848301513c76339869b1e371ed478cc7c90f8d3c5e32884cd0ce93c5632986749e270afc3034f1185e60daa787c1d10556089a5c2c2bf04e911d623884751709) (ReplayFast.packedGroup 6 0x404c67a8d25208308ac1178ce504da3452809c32119da09ac5358d0700e23494820826d04e234546368239188a03146208c9b00ee1a0c340817302ee007466681912026111405484330552413669c844f1a8d29ae03b868114d54106692807704d61a046728309046e08cc6228d15208231b41378d07039e099a820c0b72096310464d817b1906036409b8c6f20824132827c321196e33b6504838894d7099c00d8fa0939706fc13349a98c4e18dc34386810afe272c5168a6b03c626a24e5c34d0692272c0f18b269843078c6764a738c4e18ec31b862f0d0e1a04539833f068a0d541a4822b044630ac505857f1842193c60c81e3209315547914d218d12189c31d868106da0dbc17b82f305de09243738a7314160d2418c8ff1196e282469046e7a0921b9c5018c33196a32b611c8237196609b465646e7996e31146208c9b209e31b40bd81771906333409a8c41193605dc666819102f6320c028811d0dde1bcc3e0879b0dce1c5c8268fb5006633d41168ce4a09f09c41378ce5046a3452824c683209232dc03b8c4119364144666817302ee03a46368c83015a04dc82750519882326c05a813b209f412c02780570d961b343e087c30e221ba47da8cf5209a31b4138826f19ca08a468a504d82f603fc641504b804a009c636817b190541265048a031a430e143408cb513530d341ab89a8940728248008a030709282615a82a702d5280e6208ff10d12189c31d862f0d02348417182d1072e0e2418c8341044628242f98a03208f172c6b550458a220ec2800cc410c7618bc34082b702d60ad42888389070a40041a0504385e60db262dc13b026e31fc0bb8c5a8f8f1f243e38f96a0831ba43e186cca07f0bbc1b6903d8e8a1f243da8672a07732c42d08cb8a07311cc2118d4ea0631a0c34286870d023cd4232901d8c3217da7d8c2b702d60ad41c48fb1203a0adc0b582b50d1218ec31786850d0e1a041a083850762118c2fb8243047a1864064814f007a3f32815c4590151408e14b829919dd407615b816b056a1a047ce83892003088c3a1c7430be52f762268bdc9fff0cbc1c44ff181d23e827d8cfa7056a14427d3c2b702d532766678191193934be19781288d6b0bbc35a4c6b98d632340c78c9099bf331c0c7819119623104649421980a61b8c38b809b0bba086238ec25501363fb438e4c658f821c6a630ccdf18c23192688c079055a1a04132826904d606fc8004cff8f661c5266fc27304de337a67bc70519b71ecc3674c778d061a047af8c4c98df014c8154bdd9ebe33da35ac3091efa0db2358c7c90e8905ae0b58c6e8a2314441c2458b855a0e12288c34d071110be3418681085d05ae690816b0b1602ec288839919b514462c58cff0a2207146b585a100a601cc690829b0d0e1a14340838306423ed438986b50e3a095415e82c10c222cba2c5cd6b0a2216845ee816b19fe113c0398d210536162c0c881950d6209bc66d8c7702ee3302358c1c500a6095438d871d0d621ad439587131ffe0b1235cc36106a60e0a2c5c1c500a60a6c3409001013609b436e86e10d621ae4395871520523ed42c5832106460e0c1c5836306ae0b2c2e58a0b18560c24654cf930ce514462888fc91a2114466888ff100ea09ac5ee8cff1ad6113c03985111a421fdc34082ad04d2200400d81bf1f4231ac80080bb19b531ae0c8819519552f762888ca889df1c7480e82c882d7144464c87f70a22408c40080a70c5e18ec1a0838302d606643418fa71a6105ae3fb851120462004156862f0c760d041c1838b1ad6113c69086830d0218e468285a11f6231ac0bb8cb502d63cd469884ef1a5e13042588bdc82d735ac3fb8511204620041568d050b4233fc22780731a420a6c34386850c2a34b405f85ff02d531861368c609eab00ec7aa502b804e015a7cacf950ce533fe3fb8cfe900318ec3178fdf06820e22288c7f71002144280bc7c30dad3ebe7d782c89aab1a043418f5e8a231444637c6830d023d7c6aa416b838a014c341868118062b6c80b816b0d62026c39586e105961ae41c5871507061be61908fb48a2331042888cc0811b01d404645119ad61be42d0851109d631ba80bc6dd0e36026c0b5825698df1a1c34286830d0231ba805cf190f013f3e4c68d5a98df30142e5861118051be662090170a2235ac690829b0fee1a0c3408cef1962014c7af898d1f9e3424686844f032e13bc04d86dd0dbe1b8435886b50d721cac37c871518de084c190838307160b2c2e585c7180914466208d6b1a420a6c3fb86830d023d7c4c68511100233bc6868cb11a1211446744fcf815602ec05f80b70162331c6858c3b1f9e3192674c98d1a1a13bc0cb807300a63104674809b015602fc05b8d0b1876105c8184ce980e6014c36f86e10d6a1ae437c8715042a31be004816e90031a0403c82ad04ca09a41c481ef205514464c68c411ad6348414d87f70a2220042d08c87195e31bc67d4c8780e2014c0e2902904aa1c4c639c7c30e3931be6b587f71a42144440085a10d061a0431b862f09de21de2ce8bfe900301c44c686810d063d7c6208cb919ee35440cb81c508a2400405580bb017e02dc0588ccf1a9e31347e78c6e8f3300e47e6451180e2263434086831ebe310414d826b04da09bc40085ff057e0b042888cb919ee35440cb8053205211447df45e3a016)) (q (ReplayFast.packedGroup 6 0x18346ad844d1a9d31760a381a488931a0c3408449088e3e82619c0cf015110962d08437084926a66368c331a0d13ae27589a9015602d405b80ad017241846648c5d054e3fac03a8cd11a43115c05449a989d61a243428f591a4226a415887f7070a0e241969031076134867ac8d210d0613ac82c852d02d21a2482d8f3b01a6419467b4f59a03a41347ac904d1a4213ac82c81690d12416c83482a720d7034c054906580ea0622826d01d0b8a1a0c340906b208b3d7c826501d9a421a0c27590590a5a35ac80e89a91fd3419c69ecd6b056a0e1434186890d0a3cd482249a989d6416434185310a5a348429984ad00aa34ec69e9061131a3cd44d4818f1936037c7f08fe90ddd407634286810552416c2fb860d0aa1348682c8d2120aa35ac22590650fee345414d901ca0cb416427586830a5a34842338685054a419482c8d2120aa35ac2258d472039348623384eb20b234846b5844b20d641a40b5506b9f524072834c6830a5a1a14832cfeb0aa14076275868320b214c4256806f009e263464d8d3d01be065409f900d8136403408f4d2188ce416427586850d0e1a048328d21052a4072690c4eb20b2419423386830d02419c6908f5f088e34e2833c6850d0e1a0415a901c9a4313ac037804f131a326c69e8195027e103c690506588ce1a0c29686850aa2418e7f58d42a0c31a0c69d8f351999417e0b4818f18d6333482ec3370711416e3418f351fd634ea219c07b0865416623084ea99ef0a940544c5d8d0631c479a8c5c99931a0c6648f351a35069e159901c80bf017c67b81a69fff013c7ff50578d061a14230852d0152034c0678550a0ab0acc65150538d0a1a1c34082af0bee404430c44eb8d061a047af84ea98670a8c6194d31854e34c41c2504f86420e22823c07b08a6034c0545013804a020a667c0b5016e404c667504199b61c7a81dc45f085d13ae27284eb1aa13d6e1658f5b1f6934c61cb8d3098d302dc0568c68a03f1a143438618a0273fac68b50118d121a1c340807904ca09a405481cf200b031c1494fff8b0e3e226a3cfff053e328c6a34fff982e341a7f6cd07053e351a7f0c04f0276047a661c2792076330a651c68119453f7e09d8a6a9faf04ec56f4fbf8dba026a656ccad1a0d3eb604d8fad05953ec63418681089a3eae7af8d389f53351c1508cf49f433d7c6a84f899f7e08527c2c5a11a0d3d662e2816a8f571f143d5862299ab013c66a4f2b99b61cba690cfab00bd344e1dd83fc99db013c02f4cd58052015a002c13b016a0a640024cc1809e4042656c2971a2932360278c8c994716642fd4bdd8d061a045ee4005809e328c3be8719042600240028fd69947013c36986f5203d178e2288fa8842f178c10b4c8d9fc21b72640c2a7071131ee005809b1fda1aca391c77d0e45318615485fa98b7039c6974c3380ea1a0413e826498431b7c04d4c198552183a60bc0791371264e4d48992982b04dc6404be199b61b6256fc0df02392b76153838484a701c412949b98d0226e256dcc411fe2057256ac1991f2e0db4565c7cb0e8f1f143a34a6b809e02d40c881a3023a406c38248218f361c8203ec6891f4203a40c6807d1882316c63d8141192118e631786850d0218e44104a1d84aa01fc391877d0db5282e7f58cb294071ee43aa49b983a20aac13449a9935232440a38c30935304fc09e8c369327328c66a813b18a9262e30685f69183193433948218a7212c428284c10a9a2f823a2cf850e891ee63dd87b88fa31b9404d477f996e310464d477399321c6e6208cb48dcf1dcc3bf87d08d7304d4185451185de0c2a13cc2791a850b1638d8f59058909e613c86e71f6232ca13cc2790c7618bc3408d4314121ae46608c4119da14441c2834105ae0b8c11189930be6411c4c54743872e32d2392ca0907091ae66a18a090d0240144ca4627871a3e243a2432388c617da13cc63b0c5e1a0413c8adf0e860c8c5048627188233b4288838506820b8c1118adb15aa17cc823462786461d0c13c8cb51fd632ac50486810d7208e47ff872511810c8e3a18279196e349462082b70c4e18ec31b862f0d0e1a041178233068a15fc50e8ad106462a241ab8c2113710c8e1358a6b18820e3464d8d0719ea1d4c14e83230e66404a3a1c2790e8626a468a8d2504d629ac34086890d0a2084544834d06c60d5c1b083ad143a2b744dc88c105da05dc0d98c611596076c79588239f260c22410cd25057a0ae41358a6b18821a0441188211936341c820826d04de33d46728c6d038a08dc0bd8257188a320c38f904b026e1ecc3678056935309e465b874384d61a047e48a090dce32c465a86b91fbe3ffc65688c119561c96646813b18651b9e50490010a22344a13cc6890c4e18ec31786811a421d143e487250e621b9c50489a9209e31046768ff106820c641c2822304f21d0c0b5427999da088c504838520023fc434486270c6e1a1c3408feb04520b8c0c6857f0be601f46b58279140641440f18c150b96305a13cc681141630640f18278a09f26a465a4a738cae143434e49a98dce282428846e7a09e34843a287c90ea21b9c68a8d25046633941c689a88dcf413c65b8c41193609ac5358d07049229cc69087450f921cc4136826f18da05ec64180d90dce41461778308a09f34843a287c90e6209ac19082f3209e33b45358d070492) (ReplayFast.packedGroup 6 0x14c469f4877890218623fdc68901a21d8e063818c8bc702d405b8fb318d10b2e04b82790d061a042f18d6b059616847d542cb85960a8c68342d985b202a2372c6890d061b9238cc09719851c5e6498fdf198d178e04b86890d060aa465b807702e603a423185e28dcb01dc0b980e90bc7178c05446df812e02d405680b919a231c40bb8cba8bc70314067818c89d711644c542cb812e1a0c3408cb71a0e01dc1654425812e1a0c3408cb91a120b2e8108172812f025c05580b701720b2c2128c691a3601d40b58449856a40aa212c2cb012e02d481842cb812e02dc68a84eb012e02e41658d3b084a0a9422a86de884b10942758097015a02e41658d3b01561a0c31b862f0d0231b46b58075204a34e42d08c0508aa02a41698c030b9621da212c097016e345404b80ad13510b2e04b80b7059611644c58d148597025c05c80ad016e02ac68d8c71055201d410bc4630151025e212809702d6025c10b84450892109434085c5056a0e141c485fb0bee0e2c19085fd0596178c81d8223013234f437286f317ba33ea379c04f1eb51b9668b844d1a39178e2128217012e1a0422282b5203e17da165c5c5088a178c37282cb207634242268d3d1a19025e10b80970d061a048224097842e111482a89cb0e32085c04b8099088a112402780550d063ec467a8d3f0a62418479a84bf095a326c4c980df1fc21bbc37987c10f361b2c38b8057205200ac2c38a6a8e33085c3418681131a4112388c35306791b9622290528bc7346c68182af2021085e2128d43042e05aa165cd0b055a26e210bcd430892109434082b507120b2c37284590bf6088c3408d43056a109422485e3042e0a5c16586e508b217dc2fe838507161714037804f1a7a33ec0cb8fac8dcb300467c42cb8bc6085c14b8d43056a0e24190838507161124037804f0d023ed438c87110efa1f04372872b01360b2c0cb85fd0ff617da10bcd43056a178c22489b908b2328c2f184250892350c15a89b908b21d8c34085fb0b0e40ec6848389064217140378169009e33bc69e9023042e33a480c49b987120c841c2838b009e1a04685807913723f241348cf904d606fc14c8ff694d73ce469b49cb889234ea4c6c463084a414c68345e3884a29ac2f1816a8ec70ab480845e394d611242128d1b00de013c34085c508b20ad480883890bf6340c1908587194633c469e829d1a3a065c10b4449884a1a0c34084670892111422584471aae419c7d54449884a2fdc0b58467084a1a143438bf70c2a13ac5358c9f0bc61a0c3b18bf71f5229ac23384250d0a1a1c30a84eb00de013c3408d6b19ea26342ff844900f2161c7d78f8904d6272a2f1ca6b08ce1094342868717ee185427585e3193f305c4c6c6830d0235ac68385ff1ebe26322f1c4610bc61a0434184eb17ee119c21286850d0e18545358f5f1f52029c052806f009e35ac69c85ff18063ebc2d0826b04ca341a5fbc46717ee109464cc46320cd2fde233842517ee300623181a697ef1a0c2318bf70ec706543b14bf794d6118c212806f009e1a0467a90530532341c0e28fff0bf617c4051809f0bfa3ebc135826f04da31b48198ce495bf16343d5878c94d7109468a44498bfe11220d3c6850d0e1a040d3498d9a72168460144498d061a046038c030ba63002217d023053a33c2212c4eb0d061a0422482a5084a11144c68ca31ad6113c21780d3015221f42ec8878885f10bc6a7498d888a112c22390551aad109622482a5084a263482f8feb20b6178a4c6c42508920a9460b806f02d2013c3448bf71fd60e141c4838b06420cdc4c68ca31ad629ac14f809b0dc21ecc378906b193129ae6638c930276037c535498d80de013c4c68adf053e026c37087b30de2115464cc04f19a23f5c64f4bf7884a112415284eb1e76328c36fcd3b1ad6034c82386df01512b7e23184551ac1263622a8d0a8ff7119422c8d5a884b11241528683131a10940ca905f1fd61d8e2f187fb193510962128449054a0e2419b832120123fac4c68c1715be41546b546df9eb234e2212c06f009e263422482a51a8e026c36f87c30ec6305c27586830d0210944c690550891263622482a5182e26347f583892012417c190833708c635ac56fc06f009e341414f809b0dc21ecc3788c9915be04ec665498d931a11842f1498d8892305c2318fed09d601bc02786830d02026c36f87c30ec610966838d6b1ebe109469c45e3832e34fa224c63b0c5e350c153838507120e5c1a08bf70892178c4c68cc88bc70a9c6b585e3089e3f3c823898d1aa11126222846720d211225fbcd4309d633cc5fb8cc51ad60a9c1c283970d061a046968f5f01a634ac054807910f216846824cc5854e0e141cb898b1a592fde6798d43054e0e147f584eb0d061a14340846720d2153c6988cc519f614ec5fb8bf310ea0b542fb8bf50b9235aa698cfeb1f420a9c1c286811a6235ac17185f699e733cc6a182a7070a0e5c22a8d2c99e702946a182a71fd633cc82b8fa099e7350c2318d6b014a0a9c1c2839719e60a9c82b8d31a062119c153838906423fac342854f203a34c2818c2a7070a0e5c7f58ccaa03b01bc02782a109d61a0c340853b17ee2fcc2e98217842e026a7d0c197031e335a7c2c29d1f693d66341868100f23e1443c498b8d020aa44c54f3b88aa34ea664c4450d061a0415485f71ebe))) (q (q (ReplayFast.packedGroup 6 0x1e3a3b8c7bb0ee11cfe3dd873e8f0b1eec3c247658f8a1d92393c7c50e4d1ade3d986b68e171ecc38546eb8f661baa3adc7c11f7d1abe3e086ae8eb31d6c3ac474d8eb61d3239cc75b0e711e463d387968f171e9c3c847878f4e1e1a3b5c7c90ed51d3e3e4878a893f1d3c24f47698e9e1da23bec77d0f391c3e3be870e8d831e6c360477b8f361dea3bbc79b0eed1c1e3cd87068d671f0c359475f8f861d7a384c7c30e11188e3d886228edb1ebc311476b8f52188a24fc76d093d1b063b5849e80171b0400546bd8d7a002a35dc6bb00151ade35b800a8d671acc00546af8d5e002a535c0531f09282e06f80511ff50a560c78294941301e47b449cb80f23db233fc6450cfd26e63228f44935319147a3442b80f610aa2bfc6470afd0c6e324831a863b192418e442d80f610b22d7c6810b5d09a603c826884c301e4130426380f2098a132c07904c9264e03c8f2484cf01e413344f98d0613e22d9c6810b6513ee34184fa89fb1a0c27e44f78d0613da2bec6470af9161632385848b03191c2c045838c8e160a2d8c6810b6116d634085b48b5b1a042d643198c920c6218fc649063d0c5e32483168cfb191433e467b8c8a19ea4c6c07d18ed262e0a68c5a918719847c648bf87863d4245ec07d18ad22de03e8c54912b01f4626482180fa3122400c07d18791fee03e8c3a8fef01f461b47eb80fa30c2162c2c504a91dfe0a38ef28e2b02ec06d8141004e1c523b9c1451de51d0e01380b701b61c5238dc1491fb50a56037829480bf150c207805e8e3315bc0104717828a3ad238acc6f0dd31b343e186e902011c0605b8c6e8dfb0dd414546f9828a3a4a37bc1bd06ce1a8c33cc6630cf11bce11b8db68de309bc1368db68a7714ec74a46ef8a8a3d22367c195016e1b3c3d987050ddb13fc0d246e580ea409a371c13f1d251b861d984ad0b0e111420246df827e3ad236ec52d0a5e128427e46d790421bf21d7c0d109190e9e1d7868f074d178e3e086f689d701b40588273005e01fa08ec0d9026a0472226c077049510c603c8f26885f00440354425807e3cca191c2af0bf50856029821481371b8c04d42cb80720304671429581b605b2127c0d31f95092e0698d20834f00741f3417785a202a20b9c2d30151025e622807d82ee01f412782b1070a0e241c58321066e025c0d38feb18d605cc22e86e4834f025c127824b02ed025e0bb81a72002093c0bb80970fee069c03b82b1070a1a143448389065a0ec40d780a908ca0cdc03e8c950332347204bc1a702ee093c1588389066e0c841c2838b182e3fac372809702e611946b541a782ee093c1588389066e305c03e868318d6406438c8feb034d093e6aa824f059605dc14a816a84f31e6c376409780fa025c13c8cdf0b42327214ac17718820b2c2e282b5070a0e24400838b064205cc2328fe882e71a0c03b817301ae310403e82951fbe066466b42959922064c652424f859601f4048809502ee025c0278681195e32cc12780791f920ab4134826b070a0e240df9006849f025c03e8091012a05dc340871919620ad41c2838907160c8437985fd0645092e81d87f680fb35540bb809704f21a0c14a8c1705620e141c4838b06420cdc03e86df199e10bc03b81730bc6035c7f584eb0e2e16846b5407d82ee0a541588389066e0cb41c28c170d121a14212843100ee01f43fb83b1035e112464c817680fb1a0c218807702e6035c0bb838906420e141c5809704f201543428feb0dca01f456d8717053e093c1258d6b117a2254275846505be153c45b88c3207222fa218c177070a025c13c86810e3232c414b824f049632cc23185f705aa0b7c3f5442582ee0a541588389065a0e1402786890d061a14218807702e63fc406b844d076206bc05484450dae026c038807308491b5e0bb82b107120cb4190804f0dc21ecc37886d7182a047236bc17705620e2419680970ee51136341807702e6035c0bb8ff105620e2419b8321070a0e2c60b804f1fd61b9403e8717014211140388fe5013631fc0138c8c886305dc14a82b107120cb404b8cb4852b05dc31d862f052a10bc62085e315ba32041cb8340885f02dc05a8177012e282c655429582ee1a0c31d862f0d0210c414a838507120e2c190844d00ee31040b988010682006c06b839704d210bc38b444d82ee0a541c28097195e0a643a18cb288630b2c0bb816b089a1114218807702ee3fc416582b501521fec833444d82ee10c4504868300ee05cc06b801b188205dc0278681070a0e24400826907160c8403e871700e2026c36e86e10f821ecc38086f1034604746484431859605dc04b8cb3197232bc218844d089e111c65e8d3d197510c604b8cb900e605dc027809b1a221b8438c8cb10f660ad438a86f907110b2e0bb80970c7618bc153838507120e5c38d834082ef025c3418681196e01dc0b9801d02ee10c469c4177812e1dfc65b868300ee05cc0748c83026e0b2c2f1904b04f201cc0bb8cf5182e341c65685a11ad61b5c6608199032234fc66681a788ca3cd40d346d7888a41520bbc073012e1dfc65b868300ee05cc0748c83026e0b2c2f1904b18de1b343e186d70dde06640c88d3f199a41840bb8c6d08720202377c2cb1a2a025c3bf8cb70d0601dc0b980e9190604dc2f18c6f0d961f0437786dd053201cc06b804f0136047c222844d095a) (ReplayFast.packedGroup 6 0x24405b807d0da6144c6d947b3816e09bc3d94ca580ae00946e84ca3838a3fd464fc21319330c841c046d380fa024474b8ef50da6071450e8c991ba2262c6d68c9b827e377264cc1c5143a37441cc898b1b5a324e7fe8c6c8da73bd403e80911d2e071450e8dab19260c8453586bf0da61c046e88137065e36b2649ce97038a024477a8a1d00fa3ee46e84a1d816e0a5c289c07104de009450e407d80fa393403e8ef50122144c3a18deb131632467078c69827e39523a1c1451ca9144e03e80911d2e3bd43a18e4d15aa391c02180b700a60a5c038898b1c1e065406f8e5518d209ac67180c71ca6037c0ca840f19da1b2c80a85e30eb6047c0b784450a2531a60e2805300e21e6c12a85870e3e31cc66d901b184233b408f8445080e12b420145138a2612b426f85311cad1d0e03e80911d2e1d0c6f5407d81223a5c77a807d18d205f4642cdf9028a3b72641cfd314d531a61cc817d0dd61bbe3778137028a38a2600cc010d2d312666d805a8ddf379409f8e02851b118c79b407d82fa01f4624828d0086030c0e282970732055c0a886ef18b71c4c6398c4b8dca0952377c0b7038a014c14b8071042640dc190858718961b2c3668fd107020ad437780db004e0402377c5e3202a3794704819501be1d6c08f816f0896114425684df1c021bbc7024c4b816e1c046768c5b1c06103c79c8e00851b2b547378157051901f603e8c4a98b702dc3808057005637fa625c17d18931d0c6fc4ad5816e0a5c1368c4880fb071414b839902fa0a3403e86cb1fea3ff410941818c9219141b3407d818605f405b807d0e0233b464281811c02103c701428d851a09b43a18dee851b02dc0e28297189209546f7871f19b61c02048ce97052e3bd4048828d1b6635fc13780b119310a3614680b11bbd0a360e28053052e01c46498d6d04de1e6c12a84ef0b0e1c7c63987230bfa33fc36d8213051a0c8438d8d77032a308422285cd1b4a225e15a85f8817f08dc64640919cb2024405f8da28def14cc0de46eb865e0e0a05fcef51d2e324411e80c30266071414b839918d205f412a8e070e3e39ec019870b19fe07a41098d53060a0c8437b812f1e0a04e471540919d2e3bd437580b1012236cc6b680bf046e374205fc0b1017e376c0e2829705121bc412a871f19fe084c1908dd101560e640ad81bd112e320c1618f5509022282048c6eb017e02440558e9715aa35fc7298c5b038a0a5c038826d04aa1c7c726901b00a61e640ac81531bd6383c06d8033023e1adc25683b31e592b560558c9b047e010c3728ef51d2e326c11f80bf1b3a024405581c5052e1e6c12a85870e3e406c6c68c4b112a0e640be8d7101b606040a88d771b3e047c25684b11b42115c3778ad5080906060c08c010a8e06f264ec4550809326e0be803901561b9477a8e971922071414b82550e3e406c3cd8587017e024402980711936053c0ad8df91c3a3b6c7378edd01b600cc08f84b10d6e12b476f83b308ae101264dc039015608f464d81810586338c14585bb0b7e242264dc39911a2225c0c08c958b760a2a375ce97052e1bac64a8db31afe09bc64ccc3718b532560e28053052e01c46498d6d04de1e6c12a85870e3e1c8c80d8cff0db6084c190828d0e3635dc0ca80df023e1f442568445080a0ecc1dd86bd00623662146cd6d051a35c2649cc8d192308dc7704c8d8de20a5c643ce7b186e377a641c89f03161a545ee85b0851b00b403f4289851a1a5414446eb8dd605f472c4c7f82b23932375ce970dd631fc6bf44ef852e13bc12a4c7f9bd6036c63f4c5b98b6391a63fcc5b1882391a62dc2371c9931060e2829704da3102375ce971dea316c6c68d7101861bac135826d0e5b3f0c6c146eb8732036c0e28053052e01c43cd82550e3e31cc3918cff0e5a084c16483210dd605446bb81950fa217345ee8da48dd7071414b82550e3e33fc109832118e61cb41648c4b112a030c0de81810dd6360c600854717ba36742ff8da498b731a462d4c778186338a638c619121131be00d80f10632082a636ca6b1fb2282a635c2b5015131a601c80c30dc9316e74b81c5052e095477082371c0e036c73d86eb8e3e1bac01981008c471b1c3114c57881e3a4a62ac3bb07c91b3e06f813b031e1b2c2f186cf02dd3136063848c8ddb015c36586d10bc61c1c376816e87370e6c1c14c49838600a412a904100ad31163748056988300cc12a871f0dd60402162c07104da070c1624c3d86420cbc70a8137141530ee820805a986f00bc0e18c3184aa1c8c36d807e982b1d641c743c187820efc3214c05832e1d6a600c043050e338a5fbc0571faa282a5eec2b5070d2b6e39d873095ab129c27e47c98e161c7a3e2c0d109150d0e1a1812a8f870c543e0c047021d1eee0588299005e070413982130e26405c03f43438cd60cf219dc33b0c6a0d0a3d9c02500fd1ec60cb8fdc80bf013c02f42c5852e0b123d7c0531f111eb6329903e84330a8410c47a98076043a3d3c19515a904760c8811c800b0644002479d80da404a3cdc29d190d016e027805a80af013c02b405d809e017202cc04f00b105b6037816c8427014c109408380da020a043c06d010d0956038825482df01bc0b7407f80da01fa08fc051023d04860288120810301b4040408580da021212bc07104ad19e632286788f2f1eec3d6478f8f76)) (q (ReplayFast.packedGroup 6 0x1b4466d8707034a02a4222902d053e3a6422480850a763a42234c4691d0d1b9606280430b9b0a04671446980ea01546c2800302fa37c401384690d96015c05c8e911d1611ae153824e88d338e41d190151d160a9c61e8380884b0df42df829080ab0154743424b854e092a14ac1c304aa1f240f5425784ae17e2143c5690b6502fe2f380a880ab08e4001c00300aa3aea059c6c50ed9015600180551d4d021e2328896810b0ad47a6407d8ac616ca02ac0031c7e021c0998e97038a0a6402a826f04aa1c8c36d80b100e2014c001807d031e1cb43e880bf010a00c46c68ed7084a3b6c23584ee810f000c71f8e97038a0a6402a826f04aa1c8c36d87210e0e02c40388053000601f40c7872d034a1f4405f8085006214cc22284691dae363476d80cd0832122a02ac0031c7e000c6e8807d1d2e000c77a80871b1a015402fc1471db901560c780b301760a6402f804100a9017e04f80c71db6017c76e40b38e2a37e2043c07d1d2e000c77a80390182063c02ac0bb0dca0714038829900a60954277879b18e617f42c38c21088a173444b8ee280073bd402a80031d0a38f47508dcb00de021c725818f015e1c5c6c58295004a02cc6fb898b050e386a059c29501651c5e6e58e85053a392c0578399046e39a21ccc271186d021e7508e3d1b96021c6c580ad004a1c5c6fb898b1c3606541cc813f1d8d1c5e05981451d8d02fe01280ad186102ce06d8025015a3112043cea1038a0a740298dcb046e056c7348289005e09c412a8c370e3e1c8c05986db1d8a021c2128d5f1d8638f40378df70316036c34a86b712ca16cc1e8856312c1000e02a8ef51d2e1c5c7228003017e370c3cc8141027637cc4c58e168f3300940c780bb0de7015c36686d1202e1c1c378c0810a06069207fc2ef06d502fe14c81c51bbe009439640039d6e063c05d8299038a02fc37980030f3203fc37847998de604f46cf8003038a063c05d829901ff03fc13782550e421c8c80786db02de140404246f3838a0a643968d6d0532071439680ff8de602ec0ed8c8c817f02ec07f8799017e1bc66b68d77005a262c6b840ff838a0a6437880bb1ada09bc07f82548de302ec14c82370de2321a3ccc1c50532377c396c0bb04de30c238bce970532015438b8e3b1b62071413780b10e5a28746bd472d846e30dc71b471780fa3ada380c7171be5015602a8ec88dd711541fe46e18612188e39985438ea60e321ccc06f050f037c1434295828204ec6fb898b1c350a1e14e81c500a6015c36590151fea1d6c357811f0dc240da142c4550915015602a8eb684af17dc2c985b28347027c1c24183850e0a1434b40ff8e3e068c80d8321141501560c180c71d2e015477a8399052a35ec07f8de90082262c705813b0322095a14ac18307323a5c77a82950a86262c3678041031e031c12bc6e50176031c0e28053052e01c412a84ef0e3e31cc2fe8cdb184233b422284070919060e72281830186188c74b8ef504ae0a5202fc05f081e0e2c67686d399461b2a12bc5431316095c367c147027638a212bc5431316095c71546b587760f82311c07d1c690e6e36887070349095e05d8f030c46103c78241838306391207fc1c5052e0504013870115aa1b2c3668ff518ca3f44109903704ae197435a82f306da1d2407f873f01b20c9a0c1c3991d2e015444a8ef5052a150c4c58d531c5604ec0028ad5064239ec0c1839a8c471b3c67645438e2a381a294c1471c050e6674b81c5052e015477a807d1af638d41cc817d1bd21bac0138e0b026e036456a87010d961b346328fd104ae1ad407f40559d92015475b45138eb63f9a02ace4500aa0a52225c10703e20082162c1431db90a5603e8e971dea0a54162809f0182262c6bb83890a120da2162cef51d2e01f414a898b058a35dc2258509827a367a225cef51d2e01f414a82c5008202ec0e2829706d2150a1cdc39b18010b164c5804102b208dc22581c5058a0a5c62d42c58176071414b821306420b14709813d1cf10b1628982c4889708dc03584170a5201d40c781c500a6112c284452981be38aa284c0bb052e01c43e887231895112e0e28297088a142412a826d1cee112c6358e7c8a1302ec0c7871f0e42406c80787070a110a5614a81330a5203043694529852a04cc05d81c5052e14a46b8836901b631046c180430a87068c6254529826601d40e282970072054c62580bb031e014c14b80710e3e1c84639901b19fe403c3838c21206e11142c385290c46036c2c385431c55188e6f280df0a87047c2568417080514a60c7862301b614260d2816f09be1424299844501520ad4294844b0a863c1a294ce271e02047c25685288c471114700844b18d6382214ac295018235c431186d3813e0e241b4c321065e31b46bb4295838a0a5c369829504aa09b4396823706d10a5614a872d9ae2188e0a18d9e852b08dc14a83699bde050c73c4295852e1c7c67f9037038a084c32e8721201e1c2c0c7805300e209b470380db026a0a54019816f06d207ac35b83270aaa127431146d3838a0a5c369825504d609b463887990e5932b60808cab84f21aea638c26b03363f146c18043030e1a54347837706f632ac46882bf18e132ae2d985630ae2082a369c1c5052e1c7c67f8213064202ec0d1c18f0e421c1c0d1851387160e0a048c3bb080901f674b81c5052e) (ReplayFast.packedGroup 6 0xc72396c359063d1c86335833e8e331aa417186108e2f0dcc100831e8e2b1aac2a447018d4e1a5a37cc06902cd1bd635384810aa11bce1768326877f18f42bf857d00960efc1f0431b85f20c6a377c5051f2d1b8e0d6854a8dbf1d247b785108da719ac092833e8d9f141427c45938ac616b229dc1b3075514a633581250981149e34a868f0c1d142635482e3076111ae3db867488d3159c2b28020889f0f042a7444994060e3a1e0c1b101510e9631485ae8743158c2bf439f85de0dc2039c07300e20b121cac7b90f290da63dc8674866b115c24380a8858b155c2d34249855a0e22065c073089e1d6a041c5690b5900c6058843d0062020a05ec5270157128427b40958142027c44b85690bed01f6250852109ed01562dc807c804709b40e184ee8007000c01180551d4e02540558e1713163aaa055c0cb0dbe361a04ac0cb0e02361a02fc04519c50156011805500be02d405680951c9a02ac6348e0f13163942055c7431bd5025604a80ab02fa3742055cc85012b02540be8c9b1b5a262c6ea40958dde3eec124405f812a008c001805f017a0b146c680550156008c099803b1f990b1611c8d7f058a35dc4c58d92858b08e428440bd866a08e4162405f812a015400186f500be08e405e8d9c812b000c7f58ef480bf08e46bf40558046025402a805e823b15c438c405f872a04741b4898b00be39321ccc5930b2e190a1cac77f1ca10da63678c90823b04740a08742823b14a46f540558006008c02a809506d23fac767829d02fa04721b4cfeb1d9e092437986ee823b08cc08e42498ee637ea04ac0230006092404a8d7f066a36346c9898b0a1235da19acd7f1ae204d41b48d92858b37e41628e4c812b02540014283854e0ba2124c00300aa0a74124828302fa35b41cc8d8304663632141c003047208d402a829d02fa37441cc8e6e8493000c01182491fd63b3a124c2391ae2364c3798d770272367a08ecdd5073239c2049c3c7078a190a02ace87004601546c286f91be23a2c4c586e31c2901fe1bd83168047000c011807f0126361c05c80ad1d66370c03a846b1d55024e00180cb00ff008c0018093017202b403f8e431b6201d42358e4080ff008c04980ad1bbe008c049807f00063bd405c80b5023a0924729411d817204741248eda823b0474124c2a700ea093a0bfc04502ab0f041f0411d9f760e7415384691c4d02be1d283a10d2d026622a83fe8127000c224802300fe000c04c811d012605546b680af1afe36344c5871482ab08e4369823900760a9c1ce8155046a05fc29d8e2b01ce0e0419a8317021d024e08e82490082071404980ab0506039c0a581290642316c5354283815608e40208283072a324c70e4395872a0e7c6958d290d2d0a0e1418ce2823b04743908d6d015e1c5c6bf472184723fac369cdd1015e393208ec6d31ae2363438b8d7f054e0e5c3798d771932047238bcd8d1f761c5629d8d768deb393405e8eda8da702ac04982a7038a3f1413582550e3e33fc535832105ae0e020b6cf4f0a91008e001802302da1b4c7538e3b0e2a37cc4c58e17072e0a9c1198e6100521bd238ac397054e38ec3798e17004e1bd664c8bf68da7008c75545e385f20c5a0b6c0230006361c065c2391d4d008e03f800301963bd40118e3f072e08cc71b82a7053a1b4c66a40238046063c153816d0bc636cc01280570d963fd48278a6a8de3118420245e38bc605b60b680230e2a063c153829d19aa1b2c651839d1c9905b6153829d072e328c3658cd50e2d008e01186f502da329436887070d9a405c6e88e4d004a1bc237ac0230bc705b4153829d073a328c3658ca482db0a9c1cb8233053a1b4c66a8057004a36da011c5e3053a008c36581c518ca095413586f51c9a1c840b68df88e4303142e646f580461b2c7fa8a6b06420a9c37a45cd8082338a011ccd500ae008c38b80c50b9a39ba38bc2331cf51c563728e6e8bc70e740628075054e400c2f146f78a8a06f236acbe1010111e636a876908f11bb67c0838c82db036c01386ec819701fc0018099089205b406582a7070a0e5c6c646f5872e0e020b6c16d04910da66bb86f31b1909266c68397054e0da41c0416d849205b235fc5630af905b67f5816d0d7d1bce1538397065e0e020b6cfeb02da0a9c03a80a90de6063c0cb84611cad1bce15380750152111414e807100a640b42f18cff072a1bcc5358321030e039c63f81288d7f05b411c80750d7e0a9c72686f3853a01c402980a9088a178c1c58fe28d7f063c0ca8e0e8bc70a740e2807100a640b467f8c9e8a770e74153846987020c846364449889235ea08ec053023a1bd435f8a6a889308e471f4249853a0e6411a82391cdd02666c98099000505b611c8dd0813308e4767409584723b8203fce3900aa36142248dbd00fe39240c780ad004a1bca03fc0031c723a0c02a8d85089236f474582a7015a0094067839d0a7611a404a8099053e3a6402b86cb0d9a1b542f190170ed201fc135824905d205b42fe860d01be3a4470a8c5702921bdc23c446980063a0c02a844908d236f229dce391b0a02b40128df101b611a404a853b00ad11a62348d848a771b2c36685e3202e05b4124807e88d302b41cc8e5b04663a1a224c003018a01d402a8d851c723a0c2348e491d160a9c22480230052173472d4449816a063c027806f00ae)))) (q (q (q (ReplayFast.packedGroup 6 0xda2759c34d06753abe1ba88949d570074009810e9d4f191435186969d43128c0104e998d4e152274bc2db05253a5632c869a9d27194c3394e919efa03fa745c8c11eee03fa743c5111f262302742c3cb077a15f2741c1d7039e15fa73ece771c9339243e64e7b8b963e9273cc7930f42180273bc6550b961a62737ce6f179d39c611b8239052539be2e58bc696bf17242e98b5e9cd317242e98bc89ccf142c2868b929cc317242e98a049cb713142678b429cb3129432147738c8a1dca72bc6a70a9d395616e8292912b191444a4e53873e3df48284e518b8e2f323e3c7c70ce9385e16b829296c7385c5b14e4d8b923e92725c7910f9e1a6a724c7b91181391e3a38f109c8b07f42c24e4383fa15fa155c06902bd07460e882ab04d1390626288dc9c7f105411f4e3da08638ee565869a9b570abc2fb4477817211da036c06d1b5536862698da09c0719647cd444b83fe112a637c0e718dd345632a8e029a1b34546864c5d816a317231cc1110c71385603a8e149c0f014c70348778d4e21da535c37b14d537763548ddc99330acc64c471786ae1c5a2c9c5b90b2508161bc8204999f1a8c6674d77821635da4c9c2ab132538e611c86129c6f01bc038839e9c6b1a342a44e2d88ca38ae15780a89c531ee43394e2786ca3d0a70ec5630b7215fa32dc65b0ca2195c6134e1b9c2e2d842e38b649c2f172c2e48b5c89e703dc2794e15818202126fcc56d00411b2632686c894130eec375452d83a2282227ac45d09ea14b2697c0ef1a5d17ce1be86a71bf107360e682268be317c405385f28f1f172c34d87cd0e7e1e3c192861f0b1d384e03780df032a31ea263c4c7099a2ee26c9c64f0aaa364c339443389f210ca364c6c90d31383e38982149c17064405d8c7e9c130afc1c94e0780e207143594e05849a3c42701c5cb0b190e6e2e58cc480af02d409d81910736015a700c1c50f5d346e68d857a9bff0a7481b4dfb8f8e23026fcc5bf0d2d37de3298cd599523dea0e4c39b19a9071e0e481c70ed537ce3548f289be315842bf4def8c9a1a626f5c1c11b7937a639983089bcb15542bb4ddf83c615ea1ebc3d70ebe1b326eec37505be0ec26edc5c10d2d1b8617686e09bab1da46184dd19e560b226c7c6550b963d926bacd8f027a35d26e5c377037937267c38dc3871a36fe3ac87d29b7b0a643d74c49832a3e0a3b3c0f501d6061a23bc47718921d9a01cc039018201aa6dbcf5307fd36d623183fe9b6715a42da4db1856241726d7c0a1013e17ea6d6c3bd085536ae017829f038609c435b871f04a913ce2798f9e9b4b128c6d1c3cb0c8505260a4812a8c2f13d479e46138c261a3430b4da18342112433b4d9f9e3e15226cecbab0a022dda6ccc12b002a02a26c9c7b70f0615da6c6c4cd023236bc71684391c51362e32786709b0f19ac3214d858d563d5a64ecc9d0835360e33283550cf535fe2ab85769af719ac2604d77869631126b8c3d30aed35b63408d6b056a17ca2e6c695031217340c34d618ac215f23b6c57f0afa012c3b6477f8aae1dfc2d14d5f8b8e156c2d14d5b87b60f7401041a7801e069a143c07b00f20a1a6abc2b70c0535563308cc88f13155c2bc87698ed21e22102c07500f2170410282909aa307e41444d4f83f20c7a43acd0910e9351e1b983169a7f09cc6df487590a621d467484ff109921d643a884a90fb11c4300487590fa141443a888780f601dc27d487d895a341405280a3071214bc7694875910e21d4286887c910f141c28a88869a7b06e41d84d3b80d2059269ccf190d3534de2de86969a63078c8284d2d80ea01dc6724d2b8b6616d42db85f89a53171434d4d218bca184268ec5791a371e1c39b4d1780ea01dc0c54d0986ee01d403b8d089a2b09c41368dc89a231edc39990509a1b36d41378e669a17155c2bc4d0983660622683c65f1ef134161bb8075002a003403b836106ae043c0c544238aae093421185a69a071b143004cfb8b7e0a3a67cc7910e9533b61938ced0ce533be3298cee99eb1d1c39e4cf39ee21f32678cced064d33be193867519db1b1c3df4ce980f601dc5f0c4a109f91e76012805917c21e72672c3770356062266fc1ab0755336e03a8077035a062266bc65305e63e0a668c73b064d333e331867a999b1e5c3e64bf786ea2fda665c66319931a9433d41d583aa075c3214cc786fa0232662c6550d35330e2318402998311542464cbd854609ec65dc1cf04c132e601e806a8f8f1f1c3da4cb78af632d67908672897b128c25e83c70c8532ce1f68020996314045ba4caf872a1692652c60319471b143de4c9f88923c5264dc5ff0b42008a64cc599044d324e01a8100992301e415680a88dd310343748058991b0a9c1c34c8781ea3e7a642c09f070d31fe028900c98e7198c638c6a31ee931b62b586690c8531a6050809f0bed316e14b81c304da095262bc0ef0261312e23084028f0b116c3c24c4585f20dec18c4381855a0e02620c0c519c530f67b78754986f09342e48eae84970ec41258550986315542bc4c018e9e1e02059c0b30c052fde16b83b095ab0d8c4d44a6b82160c6250ec1f9062d225635286968f93128427c47998b921a6a3cac5b70d2d1e161e183fe8eff15dc3c287948ee71a8434b43e98b7a18621efc3df00260fa23b6c3bd07c11da639c83088eb7066c2a64743840a) (ReplayFast.packedGroup 6 0x159c18e90e9820e0082873c2fb05fa0082870c2ff21c14396091815ea1c7116424550e18602008286fc6a70e0218447ce8d42a1a323542698b469ccf399c86844d191d613445dc50dd95ba350a860d0c1161d129633584a50602190a86dcf9f03153f867f08bd88a5314a425183fea1b319ac7cc50d7957241444fa50d5824a0cea869c10b063d3f6e7ed8b0ea19f433c71050d1972a14545d150cf826e3652866c73f0f9903ae07580ed0c8529663268a58835306a405450cb9d224142721c5630b76390a688cd111181432625484f89c93193c5f34def9c9237ba863c5bb0d023612862c1ad0de934ee09283531a75430e26688e8a1832c0426688c89727237c2668b92a17f1e0c6bf50bd914e13544e950bb9296135444c50b9969a135447350b789aa2372844c015211142d64ad84cd113142ce5cd84cd11cd42c64ad84c9129542be5a684c9173542b657484c9160142ae333859ca153315c0af4d1b973e23ac2658b50929b346c184492b823224aa4a4c9490a0225324eac9d50a022742853c5571ae14296326865314ed3bb62e58eeca1471a8c6c145a7883a169a850c1ad0aa1427e1dd8400a13b155c2d1509b848632e411e509994e219c284bc3570a11425608c8e1ea12725742808952a12319a42ce508fa0de0c5a846c5c9194a3e2a845c09f19c54226006810f1a2d421e3e68e94a10b171c2c650838cb24202658ccb1175142062e4907f857e3eea52cc6570cb2296283ecdbf0d3541ee75d8e949ed319846384bad9ed22eb277ac5051de941e626988e2a0ef13145cb50758d520b541d850738a0628e23b4c7690af13d1633386431bf315ac6fc46e780d2090225ac6e709691f1e32687c694e71aa47a2436994e60da43e65071898a256a837c1f103fe0082836c50316f541ae17686590f2d41a61b08508a00719ac8014c6d894631b25c3c501170d3d663298f589e4319c47908d0a9a73140c46d479f9a721e7a833c5c91e85419604d877b0a3d370e15f8dc2a0c31724725504d83c6413282fc169030d35561b18d54a0bb402c685469fa0a63f0434f505b86be19f27fbc2bf1fed41661b2867c92070684481450d8a1614345ef505789fe257282acf871efe3c924d1c6570cb2268a725ce4b20a7155c2d24fd79fae13f23c4c1e30f11410615f8f1320820e3261ecc3d0615413e174823e96e3140c5b8504d85da3752825c0930809170e2e18696a08f061c0c490458082043a72dc6511cb513462688b50a0831b143ab4a6b86ba29aa81fc35914d516061008580a077128c32150398b923ee281bc10d04120c72819cc77206301140c550299ab615f2813c5c91d2940961aa867ca0470afc301502187ba160280fc2bd0572026a80ec50313b940665dc90138a062de2808c45d085940362508fb2a013140c5ba50078b920afc7dc500386a63e627e7c1cf1f9d40062b085809fff16f46f84ffd8b7a16127fdc36102cd3fde0d0839298ef061c63b818a9fdb17243004feb8022007c1f04fe9807e08fa7f3cb3b0a062d1a7f2c2030b093f8e15f86c2995f32bc3394fe19776133c5a94fdf9776134c476478f8cb21e3a7eec2ed0ca60c927edcb05099e2ba27ebc45d0a5d396e2ad85c71ea1130e7eb8e5b09853f660d5818718ae05827ebcb95177213245a344c3973e130c5a84a718c9a194c3278a709fab159c0f9858293c3156c2e385a493bf277c4f046c98b921b224efc50309fe277a46bc4d3098a133c46b4b55813a06f47e348d991b2133426a8b5491b3236426488ee8187061c0c580c303793f4e15f838c9f9f0a8c131470382021c0c0d24fcd877a10b27e4c5c91bdd3f16346867a9f8719a411185610b393efe2de87729f77370c34d4d038f7a11c46814fb9994a23027dac5cb0c013ece2ce846307f925e64bc850112a9377e0f1864d1bbd37a615f81e30dc1377e4608bf39e461edc30f8de89707078c65b8ddf0ed318743b44b7f9706140c27f8b7e97072fcc2808b8296fb140c59e49fb8a0613fc5be49e193c214044fd4b198a06290257bcaf715f2140458c4af789fe140c57b4bf1970214045f84fb19e4219c27d6c56703e615fa7d5c5bd1ac13ea633386429f4308742b681d89f273e4c29f85351f370e3c6df8f869f273c5464f87b50a6e3e3678c8f869713302c2818b889f13291427f8a469f0b28e42808a448d871b0c3394f8396063df62808af29ee32e9c2808b72975f2ebc2808b7a9edb2e942808b70996b32d46bf4f698a022de25b6cb6d0a0213fc5b74f5f96e6140c5d94b6d96da140c5d14f5b93ce14044ee46998ba6195434c4f5985da1eac2354f578902184a771c68d1dc53d4626486751e9f1ef43c5858c9e9b15543278f229e930b9430c4f478ab6174c2c64f4585c60ea260ccc190c313d0e6e18e9498c3318430c4f3b8cd20d0279bc6631f193cd60f1882390463c52799c6a11b0505ce17281729e5b193c3394f2b856e184a793c1e31e4b0bb41844da38792368a783c55b0ba6168a781c4810c1d3c0638581e89deb066c72b4ee38902152276fc4511f5d3b7616d828a9db70adc1454ed788a61522769c2db1d6d3b3e3288b168ae70f2c2b94ec982d21f22763c45308be1852762c45308593b0e1e1845b08593aee60a87d29d6f07f4145482385da208a75ac2d7047a08fc1b0806a9c2f0dd470b43698c9a)) (q (ReplayFast.packedGroup 6 0x465e34a8188a32b1a0c34b44b58cae12d434e470381b2064438151938c9a32d2735c5691cd5178e1a485e2a3231794041518f80f20abc89143d78d26061a1a1c03d0296039c116823702520d0c189810e876b00ac1da843d07ae4636056805aa3170abc134518988aa100a313c6271e21461e111823c8ee31cfc3b883270c4212da651c54901a21532387cca30c0d1b6e38786daa30b0dcc18a83b09c3f0ad42fb4d759aea051c09d8e1e823f037c08f518381be05ba8c0c377031145fe0ea8260a2fb034c2464a09882628227e6c4531f99381e20e84f686630cdc19883a692eb0a74703492b914624ac4ba517b8b8215f2812c665204945e61be85bb1d4d03be077812aa2ef116c1e18404a28b044c3bc510d8b7a1c62707c5b922890ca602880530651381e7038e0e8dfb16fc37e501ba0361adc24c910ca2eb039c0964ed78a463b5c27b4bf3824a05923b4cbf30c361da25f9cbf30ce545ce0cd86f49ba302dc6e8805a9f2311f47c8517183660d9a8b7c1ab06ee41a28b6c48122d721dc60c860f05ca085a8b4c68d0afd0da62628368a2cf0eec1f35165882e090a808c5051b910f2e31e84f909fa0f2c8084ccd999a1a728b1c6410c6a13028b0c89909a6257a8afd0b512d11de628f816f1fe61de28aec5cb1e39456e3e587cf0f261b146af84370c0945662e48cb5213a10d430051578446455633491538ad21672763cec70bce16b28a8c78b0f9d452e1b9914aa29f0dcc100914aa29b10a427b4f3185c61aa47ff86190c2215fc2c284590ac617ec6d782b3047a08fc1b0803f1e61402e1cd900b18613e3e1a781ab074d0d1e1a38f8ea2970d1c2f1512f8aae1e1c3c8912f0af145262e48f1c9cf339e42d14cf380960ef256dc65915b5099632c8cf31f0d075e132826103ae16b262ec53903263172374c0270dd1451e2d58daaa28b158c2d75143816e016a8a0cf7f0a2144fe108858ea27b0bbc1b6513b82d2410a89cc39d048544de1b081649947328c3395135826a0e3a6c0c137026a3602899c2ef0ed544c61798324a25f414c0ed82470515434e2df86a905be184231cc19b0c7139ae2db8e6aa12f0dec869503786e6425a624c37b206d1ec62e08e4483eb17040fa414981ce052216ec18f1891072603787b0816b02d40e442cf85ba0b3c054512d807601aa50ec379143944ae110859ca25315f47d68d5aa24f01241f0512585fa0c62891c0d12055446e2248672a1ff0aa46194c3d987a0e3a630cc610c1d43e603490ef824a058a72acb4d099e2ed218bc0891ca9026632385bd01320dec10083170afe0d5c1ae86370c7e1c0481b8b5521d5437603b807b09f940ee093910509810cfe19f822b06893ce687090ee9caf01dc03d86dd110d1a262728f968a4f0b4c2f5861282ff0b4c2f48612813316f4323809906fa07f416d85850afe0a4c31b863f0c6205fa23fc5850afe15941f0444d8c7e18c419f41558436076204cc5bd02aa3eac2be8565013243fa1dfc21f070902662de81550afa18dc32383bf07423f547f28fab0aca113438082d30802026435385270a9214942fd444d96da43f487c8e9d1ea614ba0aad03b0b7a0554353861922463ce219ac377036606320b6c5050a99055681d8f6105c60b9402f847f066a1a2474f82d305ca1a9c2de8647089a446c2bf863f0c620554006816c866b0b4c1728f611cae0f8400c83349caf06b40068049030a395c7cf447f8d4e16f432390dd0d2d05b61e0847f02d911362a8854d089a061219ac6a7035a154419a854c9caf02a423f85231cad448e2de9121a23637c281dd03b2237080c35a506d817a02a281dc5bd077e37c42bf856516da1e1488284f683eb159c0fa857e9d073a0c1344ea38bca17ac13447c1831a062407487c09d3f01240874e9d99d243f40104e498ace370232dc66b2075082632d8e4883ef08240fb4e6386f606340c481071cc52b06126836e82f3148455081790a992a8629087c8953f09b41c644ff89fe2b042808aa089ff13fc2818a9e9cd717942d74e598cce3962731c0770041397e4c9911a9cbb1a3c0c64dc18b7a15fa084c109009934fe74e8d3f1cb934366868e9f1b8209cc72f4dcda0da2eea1dec07b0779371634191209b7336e47518dcd04e239aa6dccdb904da09cc6e24db99b7209bc7315121a1c2361a88fc50315e544761bd810702e2062a806c6332019446e85588bea19305c486442a3854609926c3c4a11b0d444615182a90b5d1db63b68592874344441d05119849a0daa88bc04b0af944560e78266a22703bc09451118b7a158c3b69100877b0ef401050f5a1ea2ab2887c5051bf50e862de83a0a21b036408f442b855a09a21e4c3c90855442e09583408e6b1cd418451098e8e1eac276836c83ef0dec0fb5107856a17ea882c46107fd43c6878899aa207196437951018ac616f42c985b3039e43b21a1c343067543fe04c8db50c2543f6254817121f2404427e50f989ee13e421681711ea52b6e7928adb0de5438e30c90e30c2133c63268cf11f15433e8678dfc83ef07dc87390f8a1f719a48708642854b0a942ce50f9820e0c6287bc3bb21cd23662de826721da164a46bc8d711b143d62678a929ce73afc739826d1d5943ce1a080f381e6190a878cc2b049a2b92877c66b1cb10c5e2bf863f062d43b62d985e904c143ae2bf863f0aca) (ReplayFast.packedGroup 6 0x560cd867d014a028c03d8019002a01dc4438ce909fa141409586330c8221a40d98545070a1f541a2822308091f563ea8833104e205c3f388730232335a3eac015025601ec03a880d1f3620bc3ea8d8d1051325e03a8019002a003400b8e63021d21b616d820a8cfb19f443648698d06029472b467d803221a405284050cf2325c35286630cfa33ee3478b548cfb3dd433e868f19f6345a434cd5510d2198482d48698cc241644344cfb80ea01dc0ab818890d3325c04e8075002a003403b81bd10d1325e052801910da31cc7b4840498870b6c3084c3f8b760a1a61ec07b00f236ca5dcc24d0c4d2ece03a807919f5095e12b85b090d3043c0c2485b85de30f242bc5bd1e6121460518384909f0294051807b00f234aa3ddc01f003a0c0a217c22305b616fc11e823f06a600e414982890d1e186430880cd085e3a8a3c6c1f9212d1dce2df87728a7b3ec46bf45358a6a14f47b247758d062b123aec07900f601523a7c37903f20a2a357d07d071d157e34585508abb032465c449f8d161a4430c4453817202dc68c43d999ee16721e8c65319523c9207ec61f061100d6229848c801700d48dc86470c8a192400588a713ca27cc4f584d309aa27a44e9916d07ea27d44f883d913d9002e00580351a72002c26986452026002e0058035172a19145dc88e109aa43441fa8bb301fa03ec79687b70c8e2ec45b785550c8a2ee4327884f10a2364c79183d1060e077c35d87ab0a021b02005c0350016127c46a864711c6236c1ef83d31a99127e01a80f90272050c0a2855d007230fc617849f065e310a2aec6930c8a192419a818b0abe0c842ae455f9a66316411c82370462347c6758c750f7633f22aec3672226325a24fc6450c9230fc8b88c34801700d48dc86470c8a45b400588dd11c623ac47483f511ca23b41ecc55519822302005c0350c8e18a431286930c8a1a4409c8143028a03ec07e83d9173e2e5c8cf90b500162e646998ca719b231640d88239046208dc145859d07e60abc6cc400b806a19145cf8647172e467c85a8f2d0f7e1d6400582b705ae0e4c860400b8c8e2e5c3228b9f1e5a1edc3a38f4d03be0c1c0ed8d930aaa193c01a919f216a212442386930d220a2c1238b6b07a2002c554839f0f5613a424f43d9a37245b4323864507ea0f645eb8bc5179a06d45ec8f4d233e076c2ae896a836b46fc0d881b48abb193c3498691059a0a2c123825b195e2f4a26bc2b5224511de0d9854c87b346e48b6864507ea03f407d84070c8e0f644358bc317aa135c5e588690b961dd432a855508ee1acc2ae85770f021d3c2c6455d8aaa19541db8d150f1a1e0c3d58307186111de322864717860bc423b43d987ea03f407d91b922da101c323868b11821ed478c885b177a2f0442b88551cee3304282855f0aba152435781210eba0f6242dd1b922da0fd407e80fb080e18a434986911bbe359c42e896310b6367c2ab8bc70ed2076c6ea85af051616cc22f8f3e9bab091c7458ab09b3f23043db87830f6a19342bb8f23060e077c3b583b70d5e002c3ae849f0a020f526b3c8c10f7a1e2c32686290d221554660896707e216342e28e69179e16bc12d83c1237d33063de84db8f16345226ccd7111b506d63458d9f0151040e1ef8d4c806b00d402ec3611a6500d601a810300c2470c01a8065020606d402e8d4d081233046ae405d806a040c32386450c922d0c5a889d316921da48cf81db129634cc03286250d261a44315823902a60a2c26084611922350201ac103026600d462c8c1909b6352402e86d10eee357429e84d89a9310342078d4889b7040c62c8c1909b631762068d4c89b711540818c59036a00d409986470d261914348864900ba1b443bb8b5113a62d2426c85330ed2467c24881db1296034c80244bf8382054614c8214806b191c01380352381040e081815088ef077c6ea4447888e11da0a8c133080e01a462c802700ba1b4438380f902be054425f80f9236105466b38c5d19b104862098d4c820743bc01390ef01f23f2c1fa90f9036a066c20381330c8e192402e86cd0da23f44384877709b629c433987b70f7e1e0c3ac812113da27c44e1810313d630c4704800903d1048607c8fcb02a212fc1fa90f9080e04cc877805d0da21ddc26d8a710ce61ed439d86cd1fa21b2c80a8ca701b20484176832701b20402877c06918b105467e586250c5613040a88d329f973f2c5805069819e0a4a7e5c645173e066c6998353090a290a642c1b920d1306632383de890b194c88d41b5836a03e48db82171f961a2c34882d30c220ad46a041b5983212140da4c198d16121c8d541b58c8a03e403284c318321a4c0da8c851a8106d60da906898330d4c87742178d161a443078c19042d470e3238c54a3830f7c6234d9f8a4a367a8dfc68b237b3c7c2a85079a0f22ec28ddcbb309a623927fdc1ab1ff543e61a990f89e932dc45d844858d161a442428f48a37303e48dbc6931a2d46d6349818ca3670b4c10f8242a3630f5c0b3815f06a6315a8b6c68b0d2245b287fd0ff0c1d46be2428618a35b1a2c24191ab836e15421b8c2ef049a0dc282ed05d0f3146a62dd91a78ad216ba657c55b0b8e32ba8d2cf11071a3b6e1238edaa3470adc89751a18f7a19ca8cfc1e30ed146760fe919b8b8215fa79ccf39004143fe23290fea33308f411f806906cd))) (q (q (ReplayFast.packedGroup 6 0xd12806cf0f044e0acc7074ed7a2823e5a611c5211dae308a763c29705291e7631f86350c7619040ea81d12316167221cc4390f39296e329864d14b536ee0d091b09b6316dc7634c17803643f218bc377062d263631e900c917b18a48db44778d5611da3fdc6811b7503ce2cc80f28c1b034c306478d86ba1e323fbc68122f11bf616f86fc804b00948c647eb88be451a104c66f04111dd634087748d7f16e435f46398b6e4642317c68108c6387c6a1452b8c6e18bc34386850c1e105c2ce86831a8636c424083f50a5622f430890630fee26346b58c170ff6168445b86390fd543ae1bd90eaa1e70c0487950ed8b6e43b27a8c6511ea1384e0288e12a1fb003c87e500d894e40320bcc68f02f131be0078c6e9b0f1a0c6c342098c9a082268dd0591a353b4e2e08ed29c5716b42d984631c55047e0ca811e819b056406651b78c6218fc31b840087c70eec1f151b1871e280c30451af8b8a3f0a8d5c73f06490b9e35482e70b7a46ba8cbc07106d534de3238d3693730d944dc40918122106a8b8c37d0ee5337e1bb8cdea2c308940ec51538d4619ea8a8c2f31a0d36fe32b838d1b7e1a72125c6ab06ee092c29d4ca5994a19ca82fc0f920bd44a63e08292a247172c32a879ea1ff0d9433f4ddb8c8e376a84ac4cd212943e62df8d84a1df44c43cd8f10a1b315542c64d758b820dd416b8eb699470dd43548d749847328c2468548983f307c61185d31851307e2e485cb183d43466138c2d0b8e30aa85bc713202e13aa836d06d084e02a283ec5690ada09a2191c5bf03fa3ffc70e83231da541d62aa8e771a2b454468a505b8b6616b415785f88f3f1e7c3005059a0b2132485b505991aa13345a1471da1fe1862038c0710e3940ae06781bca043172c1cd91510b1d404e158822692eb07144ba4ff19f020c9237cc10b0df134ae2dc8d2a9fcb0bcc3d54dc58d8a1cda07ec1e30f061ccc07e85789af7154c30d8d290b5d30567c587c70f7e14dc60a460989a63e2a2d3c61f0b4d0cae16a86a91b65021e043868b1fca3e741bb82b507120d3404a4087856a021c1c440d5969e0f4c5bb40879fca0ad46bd8f9d06ee06340748ff100ee119427980870a5e1aac30486970cd20354321832b012b0b841d84087856a35ec7ce8377031a03a47cf8fe51fe201dc2329013010e02546c3833306560fe46e2803b008e0902809c2b50d5241d43ca8697065617ec06a8d868c13119404382a7220d03566fc80950076182430580d4a00b06440d24fe5856a021403b8d7ba3020e12621c6a118852536177894c996735ec0938cb287cb012475583e49faf04340838df89fa317248294cdf869e337a7e5ca95034229ea020c1890082061a7ccc0470086062a7bfc21b21b13dde12689e09d4303b47504f6586a6087c1bf90d49d5f149422a854a99f3169467c836a9b7716ec757440181261002153c6a70f29018633382231f32435409286410c7618b431f84c1034611841fc80a921f60a9c0308dbb04753cc62df85cc9e570d7484b4e978b7e07ec74b47958d021e5278bd1291f5a11a46ad8fe49d4b3c947bf8e949d471aa42df82df0c3102fe2f480be9cdb0de4873831c8e5b0dcc39646d38ac240821a3c3732296011c1a3434b85f20d2c3694dcf848e0daa6e3c37d030d36ee023803d02c52fb617c834b21b12e561bc81f90bc5131e2638bed09a62e526cfcd9f1b9e36ec1368dc6980f1a3434a83a897db131c5cf45078a0e2fb25facbf50a1a301a720c8eb1c82238229dc6ab06ee14ea6bac2df07512f8614e8be0909b35d4426474386f20bf408387429ccb17042c14e578b8a383a706ce0d1b9a199c72b873d0f6e1f2c7328b949ccf02ec7d74e658c9619d431a8f1711c229ac4f482ed09630c9c2588f869caf38346e686671cad1b5e788904304aa1b5c0b74e579cae399c6fd4e57972a1d1c3198aad1c9e238472b89e9227a05a4731cfd709f1395e31a8a6a9c9f0bcc08c84cd19e11b3e82181690d9e1f1a713cf8b0f7e3e943ac85c51e560e326abc5bb23520a2c2e28d569c1b19a45234e09801e041c63b4e018c7e18c419e4dd58b8207f46f84db386ee0eb26cfcd9f1d4a09c47364d9f84e609bc732460d855218341744d99811a004c7624d8d86e60d1a6bec0450779359e2f885f908be16ca64bc015015111e623c8c969a57158c2c14d198b760a4a2cdc0d31a3116562ca859b0c853466154902a8beb15a42d5859c81e70acc23185f481e303c40794c978172016a5f0c0711c0121ce136879a90e30ad41c446df8dbe44f2436c37d01120632268c4d110c3434426a84cf11c1214e2df82db0e9d21367278d7d027e3832420cf1514d920ce8b089688e1b438439040238176008a13cc2790e191e76056879c8fcf1f9c148482f8bca454a40dc6b9071d0336066912c900f1a84713467d882615f21fec223048500561fe801506f6042c68b43fd80f601d403b882f01f221048cb87d5110e141427e863d07fa01ec03c85b30cfa201c40d85110e623c64419886687fb01dc03d8be1110e1a0c052801907fa1bd436e482f905e210642688530a062102425c84b098a214a426c1ad002920ce4308fc910e120be03a8077030920a615f8626904f3c547bb8f10802b005440bc07500ee325c0c2442580ea01e421247e7801a005c4364015802a1f5642685011081) (ReplayFast.packedGroup 6 0x328a882c565220948c60338090a1bf0b6c2df837d21bd3cc67988b96a45f2e6426688e499c7003c671522d83560ec2915c04119c64602914c6a9180e18420ebc1d70b61489e1978340a0ef41dc5d8432f85f20cbc09580e7063148966fc90910041488e3ad838ea44314dc3e34fe980963fa28f6c2230cd247b290fc6511741390616d8e40a43b2e8426688eca3db0be41a491eca437140c57f51ef9a7223828f6c33d03462b7484d51478e5e0b228a2c3f3015101861a98060a2172edc2818b769f53148c0544f358b8a3e92798c4cd11c53b7631e859c8c47188c8284ed7869e092a764c34d0495380e6fc84a89a4b0be46c68cd701ce0d02677d0f32215335e837914a96fb3a847d441bb89463d1204ac1bb01292d5e5be8b56968f0d841254aef86c234f2576c5c51e392bae7bd89ee8e0704d4381483983b63a9241bc1c916a11f1617187c50c251f262f287188f5b14848a3450b8d4e153216ac20d0b8a42aa0e4cfe703921eb443a8a3516a62a4c8b7865303661aa42858d1b08ee15442828525090e1a7419582d50f960214308874722763cc2285d1ef1c05112621485ac839328d43298b53152611240e48fdb15de380c33a83690a0a142c3db8aeb15da1d1c89d87c883932d1c6dd836903922d0c41b853f1f3520de28285390a161d147648b448f4f091c2df837d1db9112654987ad070628d45a98b4915d21e9c353853305e6274c2248133035a153428282651b923e6c76b90550176079c381444993a60d9c46a8d231a4a17cc4a581e31e6a2b6c09e873483930bcc78a8e0313c2112467787b70f7e11443a387591e220db41c6829703911e9e353879524362ba429982f3107220dc5a688d50aae47b43d38265027a3e6a3d3ce4f0d4e14cc17986530a0a15340cd8b3b0d5e335c3a2850108a21e9c8a251ed9c9e0bcc3298f151c06278422491ed0f6e11442ed819f2212419290dc37b035a042c0c3816920861d343e9816d1f2d485e1268e4aa42b046428a8264839302ec0e4518b849a3f426d9c6ab036636ca6a7c3571a9d1eb63d68b509a7b1aac69e47ad9526462c5a98b49146a2d3c4e988c10f5a1da46ef8e871e3a37ec3db819709ca077c06d85d10b921d1c36b520d8f363f728fbc52108ed462e8c58b5097c30bcc32689e11e2a327c3db87b50f7e380c0c987470e761d642288f11064a0e3405d8be0a3170dec8fb918b241a485490b84d10356042c1ac818d0596059a906d18b152647dc26f8b530c9a28d457482f3090a3c744608dfb0a7e064c22887b70f6a1d1c78c873b208612c49068326a317462c5a992111fcd462e5498b4f16a63e2c7268fa51cf61edc3df85c50e8e1d6451a920b169a2d2c8c58f10a4333c441c69131057e1e6a8d1c5c92345485e90a878d09a14856125847706b2148468d52138f961e628fcc3570f1a353c0fc82d723f20434122868d062e01aa125c1b31a12092c23b5211a3de37ea907c5c51c59483606f8778a4172d3c5748fd3129517b62f685ef0151116e2f6845b010507560ea8266a413093416242d9859a0b62903c11d0b692a567cf918095232a4454a49d793ae140c4e841638262058a902c2bf19491d8e7a689d8889f113c1e08763015105de1708176a407076c6184285850a184a3cac64906f61e52900c1db1a1547fe1268cf892473ccc4914a139e66284a8fec2470b5d47e61ab837305ae07e48fc51fb83b63caa8d1c6c52346180a621c5bf188547e66a782451eaa0ec28fbcb3b0a022d128fac7a120454536253914d004147ce0f8906f0ade12a272bc2471cad47c62dd8696a1d304348744f038d4e3c0a848c2252121340e68186709ee7039c09540f181e204aa1d5c6ab1ee506e61ac83730d5606e41d545198d560ddc28c51ef8a0a11da8f6c11719dd47ae2dd85aea3d3171c81151e79fea1b2c8a151e585da196474a87cb0f9a41ec399873f0d720c9a8f1c2011c391dfe21b877ea3c32a7c78851df86fa0a2a8eec64f0b8e32928edc5c1234947661be85c11d4d475e100823aa3ab171c30051d3848e214a818c0492061474660f8efaa2ff16b42d982af22fd2a462818a9081ef03dc63b51cf8b8e362e6c58600a0e341c44af4f3983a20a2a278c68b0a911176345869307610f26278845d0791296e3288a5a9c8316fc43b465b8cb63ce2263c4c71c814736346855089531a0c32184a78952129a8e5c1ad1b8d129e2538020a393158c2c2c58520b5471e3c187931afe10ec6af4caf8c9e32ba2b8c5bb0ae209742d74d4f86f2353a78dc63d1d8613da716cf4b2155301603c8e2c80df01bc6024d8b886a168a4f0cf151e363a521cacd8b072a2782882d1051e9547162db8610a37f109c8df51c39152290c2668a50a37f148c27d50d181a6124260fcc1f21a1081e2e0820703ea356a622c34918893aee75d839aa37318d431f859ca36f076c82851b18aaa35c20aac25d0ae205528c8c25d03b13fc67f8838e8e8b1d14821518d80d22fca6f1c68f0ea61f2c1c791791f2d35be6b7813f1bc5280e1c78a031181081e103857ca317091c8d445858bde020a103c469040e1612386c0a321c21c327fcc1ef03f60082386c66b1ff21c328bcc19b02d9451e25084c09c233c646624ded9bda360470850298c7e0c04814444988923e2a8a0c5c521fb0adc3084acba0862b2c7c350638462)) (q (ReplayFast.packedGroup 6 0xbe41118349067a0d040d18373065e219c18d41a388660be4334834904460cf41a088d107ea068a219c003214a19cc3db8747250e293a0eaca4f24d22f3a0dcc4d511d1000e0dc8d770005058e4558b52800706e417c86690692088c19e834102c6192447981d506e6452c1a3832f18de44542198e4d0f8e23c47cf831b00f621e427180028867452c0ed82f90cd20d24111833d06820dcc197864d063610cc26a87e120ba1f7a219c83d20ba20ea18dc6690692088c1fc8d2483ab23cc17c86690692088c19e83410c921c940d180f101de04ac31e85530ad6039c0ea83850636416405381db1f1639343e387b70a0a1e0c27c84330af2000c2718bf883470be4334834904460cf43928add03460e142e180a3113523ce17c86690692088c19e83410c9247b41b9914b068e0cbc6378baf11e31a0c67484a11e8922ee26a88ec91370be4334834904460d04324812718da41ba2e1c349063644b411d41b982c619bc41b85c3113606e41b9835d02163f620dcc96514b622ec1b988ab0ce21edc3c181b917122f4c46bd2011e5522ee4ca88ab89922e8244dc5c302c6161c46b866f106e22ac9338a5b113619c43df87591c9a24a444d8e4d252d22ae44d92671329226e26484d511ea22ec455889b11e223cc179824d0b92155c67c48d78b86058c46b8a5b0ce21ed439d87b70f2624ec4bb8a4d149242347e88f2104da24924bbce4d251e239a49dc99506e60d5c5c48bd314a6296c7908ba111da076c84a9175063d170e2e1893b12ee28b44b2c64d22922c2c7f18964945b2ae45e9896b14a609344148b1112ef0dcc0dccaef190206e249dc5c302c619bc41b858712ee24ec1ab8519190214ea49dc9951f161efc3ac8a2d146224a649d892894634a4c4924a2d932a3e2c3db9295252d265652986530ce21edc3df92950eb226547e98b3292ef135485d9253217222a445c88ed049a194c83045c38b860dec535810b1e560bf468b83f920dd170e2e1835710ea0fe493845c386f6058c33784d10c921ab42e1897694572f845424a1196aa49c24bcc1ff00920c7a4bbcf8912f2194c33887b70f7e1d1c3ac8b7f1c0a29fc45c8ff71559058e0b183f51aee25c617c86690692088c19e834111a30dec197489f8aa2131a0b1c16306ae21d41f7927082c7227c034810b06ba29ac17e83f502c5227e33783f5113e470c46889291c9a24b2468ca5b0cde470c33887bf0eb2234449dcfd31459234652d866f238619c43db879311a228c4508918b1455234652d86710f7e1d647e9489f94b6234485a86710f6a1cec49d8e4d12e224dc727889e927724ec452915112ed234652d9081216619c43df87591fa62a244688b151c9e2cca94bcbd315662f84585508194b6420433887b7252b1d1c4f08b16a10319bc860908124394a4e513900714a5170e34185c2a52324c44ad915111314a3e5599151173538fe10e8e3f03b146060d9833501d2460207bc6870c8603ac07b4e3f854638fa946c2ed1a0d2fc68668798959323dc8a88ac893f727ec5f8500993c22f125dad00917694a2e46d84cd16d527862e489e0a5131efc3ac8b091fa6258a943cbcf12ce381455a52858ba62782941c45120c94a0631f82fb05fa356c2c04c418232440a140c281188128761ab83730c9207e416b8a1d0f3a0a2a92fc86324be2f5a93fc2030da5430e8618b9ca4fb291c26988a8a3330dd416b8aee82cf059c07381649da70a646e84e4585b616fc6ea81fd1c8a3b4c8cc8f0f1d46106411f4a1ba0a23c9450d5199a3323c3c1454e9786fa022c74b527b88360fbc1f34f399e7208fa93cca49177e38144b04a578c9e295a914c0152451119624084651e0548a610090ea839b0b8c1228243039a0acc15892289be716f43238df2a03b40744f452778f6e1d1c5298b1792d62f4c7028ab891a728c458b8a8f22a2234a839d073148d49c693981ff03e249c276ecec31db949d60d986f4a4e70dec03f831f021a439a938c37b21d2439c18c526f87de43a28b2c2e314e60e2411091650a4d3b7627b86331db90cae04f80a1035e0e2419547f3a4de24fa3f8c7f30fe23eba937ca7f1c0a2c2a936c3790b7e214c0fc82db1e1e0a4c11f823d06ba00e252bc6510ca6295a6ddc08b08fd031606283891b6526ee1008f2a923f27bc48f8e0513752a164a18b271c0a2a12532ca2b14ca29b46dd88aea4d7193434d526992ce321455a526786ae092a932c4670dc5498e398873b1ec5497e4f0925f0f8d49862648b96a4bf176c92ecf150f7e1d644f08451193e0e340c98e66a4b73dec8818135193d49661c49257813e088484d4c85849a209a2f5c38306e640dc6428389014e17ac3e252558cde0722929c4d511c5271e927808d031927064e38503138149461be8ddaa0af0b2c0c64979a0ae25e2927c043008e0632926c56107763eca196c245065a08fa794c6ab1e51492e25384f6a49308042f1524785ae1462922c5c11b09490e761807c976f2edc26988e8a483080c0f98020a47f37c47d682030041381e2828e06a47b0dfc19d40ed81da3a7a630c4cf176d1196353846518c148ee1bd870088cb11942a4523980d20d4c12252379e2e48d600e8c1716d948ce32386810ac612922f3c5e71b59439655484c5155940ee08290e497772eec2628ba09bbb19ac81d4ca39bba00548698ea309ae) (ReplayFast.packedGroup 6 0x285433b824d0f6e1e4c82985d314a5169632485f3058f0e0c6a141a3a0e604560d18115176a490c65841a3858e194c33887bd0d8a169443080030b86068c4f086ba83470b1c0d185a510c2000c2e186c1250a2f8456b46c195c632144cc45c7979a2d4c2e3887d16f51af635c91028d7725ac8f48bcc8d672f5c9428bc88b4b194c0d186710f6e1d1c16388610006170c35985a50f7a1e2c3298a2c8d6725147028a8a8baf24fc5868b091eee29fa2d2ce4d165915662f88eea83470b1c2de88610402370431b863f132a068c51842c790c2000c1638f150f6e1d1c2ac9285162d15664b18e05156113a63db87470fe5139e57490a715e50b1e4308003058e139c2748bbd250a2f12274cf150f7a1e2c3db878306f2194c8538b7312762ddc16d85bf225e174c5bd44e796964a145a942c790c2000c16384e711c636845d88e4120122f02273cf150f7a1b143db879304d6000c329855700e614f4273925f13c22dec8e78bcc89cf1ef40fc837905b6214c2df8f0f225e08f411f85c5082e38e2163c653160e2c242ab86710f6e1ef43c187930f161b146bf896515e60b1c8e78b0c896f0fb48734251a26a440a0eecf2703b907962ac891683bb00dc03985570ca60bb47bd81df1eb20ca41db80dd0d7a1aec39186c109ce13a484e82c520860a7c129411583ba045452641dd822a2e6c08a88610006295c33887b50e76239c8a88ab2822b09442d288610006045404c8a2a822b218400185a504a228ac936925514ae19c43da876f0f7a1e2c3db8783115220244058a431492292c4928f210aae0f3c7a881e503ba175c2c882130e261acc24d8115096d28ae51a8a431496396c5274987934229242ead19f1249170e1008205840a1704535857e8b4b261c78a87bd0d8a1edc3c9878310c2000c2d28a89145617522d2c2510132169478a87b70e8e09442e18adda4f22aba2e1c6530b8614f22d2c861000609440fc82db10a6091c1bc85bf052600e445b8f150f6e1e4c4ca8f5f0ab616942e98dcc8b873c543da873b0f6e1d1c3378837252238142e14251930e218400182511496156c52b86710f7a1b143db879315ba293c8f489250e86292451c91cf0a792b7652b837b0ce21edc3c98a3915ba24942809073148a1a9c3418d37149214f421d920914292b767208503148d1f6e2e48a5284a3261c78a87b70f061e4c3de86c504a2218400187db15132e745cc855b23d232bc8ee895b048e0adc3a78b6b0b82473c6bf8b968fb721841288aa9190a209c8e9895a84a3261c78a87bd0d8a1edc3c9878310c2000c51582510bab2394474855b23d232bc8ee8899048e0adc3a788db0b82473c6bf88e284a323943ed82510b7a08049408a3084a3194c78a87bd0f1617544b2855b0f6e238c1288fe511712a167c8861884a3194c29e8f21006e3c543df87590f6a1cec3db87470c42126445c9043193e209c128838d064e02ec7094a6b8c7e28c24c3c987144d28c662490ea945b156c8424a2b823228760978e2e932b192491d4743840a1d0c1034987960204bc717811911910b1e18285fd04d607e416d88531cfe3b2c7878037058e3a6c397820f1e0125de2e38d5f086e1802433c867130d17562ad85d50b1925962ad85d7227d24ee2e390d892531584882479d8c5a1e7237bc56d2121034606886f6803b007460b48f58b8e456a258c657096123ce070901a86470df419147718cbe1dc23bcc1970ef123461bd8e08915748bc5e546e9828a1ba241ec83d12d107de0fb927290f3429c4ee4867a3c22b422acce0513650f3e1e785590aed218633783671dd120f64a584cf12bd133646484d515d1072645c84cd1551000e001878d0391205e1e98a3911b604645b5426985260a4416682688393000c0fc83790c92072450e83571a9e3d7416b868d0f3a35440be83b0839307241fa88169077031c05448178392000c5ca866f0706205c72084c71df1205e0018b9514b619cc3da8f191df2296c861921d0f3242ca3f0c3ef1cd917ae1e0818688670f4c46d41c9800637541ef8b950cde0724219832e8b0336ac2ce4003800626ec00182011be21a5492485610b0217ac38b8fa310ea012487b45eb800608046f8869524920e0c33785610b0217ac3ef8df10d2a0eec7b0912707c2011486d92430706218477c45eb800608046f8869524920fd452d867324ee17ac03b807b0faa443c27d45eb8ac216041ed82011be21a54940831d1c7e43a2293cd1b1dd10c6e86e87d48007000c18d866905f2088c1a483410a4e3634171903707fa05241fa8f548a4f0c6c0018d7705f219a41a48223067a0e1456e85272366105c92b431b80060c6c3f0835d06e629cc8b285ea8fc30c6c1ae84e387063b5218dc00306360dcc1ab84d994e60b8c8b29258872342e492984d50aae136218dc0030636138c1c1866f072212043efcd1b1df10e4652d86a70fbe19c43db87bf0e8e1d6493b8fa50b8a1f843e386130a0a0adc2a7819b0722289a3f0ce270fe51f7e90e910f0a91138e2c383f50cde07241ef843309c6294c5248f8b0f6e1e0c51c83d31afe2932271c3830ca619c43db8747162e138c3f98be11de2170e1e98a9c89c728ac55744338706494c26a88db07a63bc218dc66f0636131c197c3831df10c6e1c18ef90cde0fd426841a3813a06f440b4003886635dc00184330cd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77413cc27900e6292213cc07304aa13a412a80731472290c3288cb507a628d426a8a5283bb04540ee855723f63c8a12ac07320e507760018a5680e7095403989ef03ba15d45858ab30ca619cc3db87331e4a1efc3ac874723c20e520eec1dd04ab045413c839102be20220eec115026601cc1c881dd13de0f4432986730f7e1d643db874710ce194c33987b70e8e1ed439d82ed1f2a0f440198329233e077c3fc893720863c4489886c3064e0b7414b82550f361c7c2aa88f322650e5632986730f7e1d643db874707a20bb47ca80331e223b1c1c643918ca619cc3db811504f201cc39983912396194c33987b70e8e05a4821807315650e4607c810b15d509e60398bb483bb01cc585418580f201d4148415f835a042c1bd818d030e0b2c0af8fb700fa14846cc86e280e709e40ee818500e6045409986530ce61efc3ac87b51e321edc3a3853307222ebc74a8f87204e0e3450185db0bb2064c43288630edd0e46550913b0d8109e6039818504f204520f2c5bf00f201d40f242798d4e194c33987b51e3206b42a685050a423e1c5d741e58fce0a3a0eec073030a490c7c141a387a62ba2080c50524ca1802039c0730ca619cc3db87470202257c7028aac8203194c33987b70e8e140c4a98e05153901ce08a878d022a061403981330b4a04040d185c10ca619cc3df87590f6e1d1c1be89e916de0f4428081db1746469429e90f4834704540998073030a04042678503167614f45b64101820240741c88bb0820340741c88b7080e7077408a80731376068a039c11503ba3c543db8747026601cc2ba810103ca0f440ed8b6d122e392413c80988203407428181011559077608a878d203a0df40ee847f07a2076c2e0839488ff19bc23f837d1c8901ce80e80731e9114f6674801d040d061629e8115030a202429e893b0b8520260d6810b06f6063440481868d832ad48138ab88b871b042e181848d83061408a853d0347068c3604809859642a229ec1150f1a06120eac9d3099227920c2c18503aa202408a44e795261324554418590c2194c27386730f6e1ccc7bd80f907a2076c0ea853d022a21e40c288d712ca1acc8584965973a13245a748d7830a06b42e0837d1b76063243cc6530ce61edc3a388d70cde1704261884b246d218632986730f6e1ccc7bd80f903aa14f408a886110f224ee32986730f6e1d1c46bd0711c0a4392430c0f906fa218443cc185013121863378e4509851dbe05d851283ab045429e886103aa1dbc2e3d0c50131075643081150a7a15d432984e70ce61edc39981331ef603e40c280990b8e075443c86b38ca63f8a2e3c6530ce61edc3998f7b01f206143de86c51baa1acc4f085c6872b37548858f5f11ae3b6c1ca486190c2245e88589e11b99235e7af91dd221521e6080893090c3218480e447f83fa16f474b847e90c314f41e881db1c9202645b68279803a09e23f9c503153909e66e08ffd0c7a43746ad410187a2194c33987b70e663dec01982ed0f6a1cec3a38c852086209c19380df038607ac13c81008a7b045429e87f31013194c33987b51e32279426489d3098a43144f8902713e913164f284c513d11fce32986730f6e1ccc09983911ef641dc07c81850e4749845a4453d8a7a27ac29e81dd022a1c8c862876f93e227844fa47238ca619cc3db87830e2721e44e9453d822a077432986730f6e1ccc7bd80f9026601cc08a86530ce61edc3a3853d239644ec557453d8ca619cc3db874715b907767a4811502664074039c6531e4214f401b86730f6e1e4c03985570f6a1cec3a3873305da3dec0ef8f590652077424c849b1959046e08d83268d832abc64289608a57027405182e889cf169408a84e71376194c295809915e642b45748b0d16221724681452b8ca6061429589c289cf04542d286530d8206148568fb109ce2c1a0c2c1ad0556315c0c381850d1e1544663800f02611b0632980f9021633544e145c3937604522d2d11f1609068e32986710f6e1e0c46b4115834629340d188e7022a068c58585c3156514ae07c8cd4834704540d1866f238649f4274d2431f0913564608a490c9a32d43de86c5130e28e4720843f1fda293a0d1c4d50346194c33987b70e8e226470288b889ab045426a81a30ca619cc3df87590a5613a404c920a89d313a408a86530ce61ed478c84d30b862ab43df875915720e3c3cc9173156914ae08a81a309d2170c49886530ce61efc3ac87b70f261e0c5578cb51a162a7421d8a9f058913a60d1865309d219ca1c8c6530ce61edc3998f7b07a21ed439d82ed06521b020d1c6530b4a19cc3da8f1903460e4429587228723194c33987b70f060454389839124a91c4e38981a30ca619cc3da8f191c821c8e476879911d11c4e8f781a38ca619cc3da8f19022a169426a81a30a561d0c5a7879916a514ae3a180988347194c2d281a3022a170c38984d50ce61ed478c866f0c9220dc55c8e950f3217142e98ab5156214ac2f94713822a134c55641a383462322360c0330ce61edc3c9855700e632d40ef87ab01ba0edc6558c928b87194c33987b50e760bcc193813d09091696337836709c5068e08a84d3099a2c147208b0d22922c4208ac115149a068c4308003022a42643da8f19149e292c1cd8a528347068c430837b0d4e16946b28d368b4b045443081a30b4a000c4928a4b1492) (ReplayFast.packedGroup 6 0x209611f860d21552026274835f06311ffe16c823e8f8b25a45ea9041161d1c7e485890d0b92243a38bc4e906ba0d7c09483830e2d15662ac871f1ae51eb666191890c1d075e3c281d7003e06ba243ccb9046a121c30c478d80e6266c0398c2b15ca381453c476fa2220ba238dc5f100e60e0c8e8458d80e6028c052858c8e2f134477c45798af22a9237cc0931ea6412a25ec4bd0a951b760c885128cdb105c2a8465b92162314480890f242e228a2c6c5f70b19035606a8bc08b1b01e41c1888d0ffe20944488c37111d15e651f89571c0a2e2a29ec5550b1a30042bc450997a214f455b416582ca39a473744e98252138a26ccbbd178a135e2e58bc089ab01ec1e19270896f027c05085f8835f15bc0d7449185520ba21adc35b23751226039901884cf16ac13341b78cb21a6c8d587cc82cb2f5c7288bd280cb01940db816488eb2f542e48bd88873375c77b8ef3087236521f5c3eb178511ce2db81cd0897179478143ed80e6307c6138e9514dd0fae1e98b78875311d42394373a082430a1add04920f10d5e298854c8633157441b41f7891a029c130880883af0ffc6da8785014e075a0e6ce6b0ad218e42f28e5e835f16dc87685ac825304a400c835703561be2098c2610ff104a61ab824b06e600641ab81f71b1a21d409482e30a1229cc0d784cf09b231ac0e684170c2504a600c835706e607dc18c8635199204c46c6887503fe439c32081f102520d6c26784d507de404c44b84c702ee090c20b83c30a0e13dc2748f0a86b70d5c0fb812906e60c6431a8cc9098e3b42094c37306ae07dc18c81311b1a21d40ff812883ef07dc1ad8351098e1eb21adc107003207dc00a83ed19ad0c4e427865a844f307c6b641f7875204c443a81f121d207dc113831303fe0d5c3248b6d0d06129c7318175074e0d6c26a866d1b4613da1d4c13110ea07c487483ed00310d1e5c38bfc83ef04c443a81f708950c7e83c8f4d237502f621380bc850330946188c1a844f21d4098844b00320b8416883eb015107de1f7801882630d5c6a38635199204c40b0c4c71dd104c61ab914b06e6006418f8d4710ea043425b4129896e0066094863b0d0a00641b983571eba0c6411a8f55230904a61ab801902620dcc324812922960d1c17c866b045a2fb41a0806b024e0274049908e825300641b981290356042c3c69056825321d4938801300320dcc0b0806b013e0b841c483a680873b9c2048ed880330d5c12580431aee00641a887c480330d5c0218d8d0252041c098866b068e07dc00b801910ca36da0fbc04306ae0be4098866b0c9204a46c69271206e128c6d2817509fa2db2094c043229e010c1a38129013a029424884891fcd04a602182f9026219ac1ab8649012649c2021c357049604c41ab80430c7640fc66587c4808747e443a8357008607dc00f83730262089c0d5812907f20a041008fa30e2e08ec8b18175201a118476186dc850304c41ab804310ea0dcc0d58129035e0b447d180a908c2458a113c87506ae010c0fb8131044e0e9c00f83f92026475a113c87506ae010c0fb835702620fe41688201044d010e43a835706e60a0402186a90752135c1d8448998aa1572021c28106ae0dcc24481ab0216425c1d383b11cba010c845838889130d5c0988ccb09a21222140c2e305020d5c81f813119961344774428190ea1dbc189863506ae0dcc0ff8cc90e3606ac140818c8edf0b8c3b7486387a6254a3b7c35700fe18d41b98875212e332438dc83709a21dbc38d886290cb0be481b822322720cf2113cd4704820bec113471b92f243da094c71b224a04a2400cdb3100221c47d347c589a222da22bc45709191b6e18e9243190d15666f681410276379a0ddc6810ad206ea244c48907be15622e1c5b70c3106ee72c81bb00411576431855d081a10246d3455d9b36103c77e455990c620da0b0c55d0f8904c62ac83570b860dcc6c6831f063208d417e86db07623974098816100711b6e0d5855c8ab30d5c2e1810b021a3d5403580a105c20e9c36d855908051b6e2e187a500d5170e2e1886483db00bc13984eb0db607b2432c8651a361eb2432c10b1ff5218e77f8f09081636a2239cb67167e11cc5ac471f9b0235e22acc2230e3d0e562ac839490c316ec70b4809891a116462880a5240d1fe66b385ae8fcf0abc13045b18b5e16c403d811c86b70dcc1ad86a507611f167aa831e89af135c438861289af135c26787c48fb742bc5e847ad86ae3ba23cfc27b1f9d1dbe22a90d08e3f0dcc17c8669067a0be433492268ab3386c2ac46c188ae153204ac6ab01291a662e4879e82a3070485b81508a0f3c3476585ff1e1113a627485068b8f2e7c08c8a508b870d6c4d4455996be2da229ec24d12d11456127854e88df11bc5c6450d89123b92283cbe3182214545fa44e98a1a141c5fa44d58a5e133e053838888ff307c2ac439596c62d921c8c66b024a1eb213ccc61169d09563418dda83bb193c3268bcc82bf3c1c7038698822b23242698b0480e704540398a4c822b01cc12a811503ba057c7c281ad0a4201f478d86e30a9a3f34346857c83bb057c12a81150b8e0454039825502be289c0ee8a43149e249432882bf0fb632920eecf850d06191c2f98a5b14a619cc3de87b50d8a3c6452781018b9204047e4415f822a095413c81dd0f1a057a0eec0731492)) (q (ReplayFast.packedGroup 6 0x38c614890d166a29d46168ae1025a307c74a87cb0fa61d1c3ac8e0506f6476c4cb412d95c229d432c85611baa265c70287490e9a1cfc3e9915122621a6c16a8bea81c704a4049803f09d20d7c0c5819f0e86038c096419f8252024c03984e906be00fc0c58dd5025a067c1fa81bb14b241fc4b4418b825213a41af8093007e08040c582050259062e094803f040213a41af809303820814071c073033e038c1cd87d30eb2062c1c641c1807e04a4274835f012601cc6ea812d033e06ec5e88969057e0e343a987570ea21d1c3628f190af218148138471146d06ee2e48bd0833f01cc5988a2f0382172432c8e3a81c701cc1f68dc3131d024e8f1803f807e04a4049807309d20d7c60f83830be23bea04bc5cb0736124c8114093807e04a4274835f012e07e40498bcb17b216ec1bc8bd507361f2c3e987470eb22c3c55b91a514a1024e04b85bb06f207e401f812914e2024c33987b70f7e1d1c3ac8b11157246945294093807e29c404b84e9033e457409484e9007e025c0fc83790b7629c40cf885d0ce637ec78e87b70f7e173c2e887470eb22c24501838d0176064c15b8093048e2ac48d2836f06d6204427280e31fdd067e0948bc9161a19cc3db87bf0e8e1d642dd837903f209ac1ae8f1d0bba177c55a91a5071a0e3c40988151162067c0ce8fae812f13a41af803f0252025c5ec8bcb17aa0e6c2e587cf0d8a180c587818b857e25a204bc03f025229c404b86730f6e1efc3c187470eb2062c0dd828113322b8c59b91e114ed06ee3a381bb1e9a2ae44b58a5323c22c420ddcb2b1fa626220c5cb2d13223f4c612409794e219cc3da8f191e3a025c1cd84d91e9a1efc3ac87b70e8e2ad45868a4f23c2259a04bcbc9251219ca022c4e906be2eb201fc12909d20d7c022807317b2011401f8015012e062c17d82fd0f3a0fbc1f9802101160b646a8418b825200fc274835f008a005404b81f906f20c747eb81f700e607b41f783f31d8643a410e81d9048e09640dd83c1031613f48de82d902f61a3414941f789d20d7c0948045091106ee31e863303a216020c5c34714b22f4472585c917a9025e094804500e600fc274835f06ba025c1c181ed037604a41af835d080e161c18a8237046608ac88a818a838301cc5988a2f128e3814546418b831607020f6c3f5007d062e8af90c101060afc0f68df4825b01cc4cd8ae5185a2ce453c90f11051025e1bd812909d20d7c02280730b1a0e0c01f835d0316087411782310a5a49bc18e82fd07ea04b40dd809722be43040418d6f057e07b60a28d88831704a4274835d06be0dec02280730b1a0e0c01f818b063a041c1fa812d037607b477c915f2182020c15f85c71c3107b61bd831d1fae0a8c0ec926e83771c7c32d8a59121d062e09491b918d20fbc24890e700c608fa04bce7312563882022c4e906ba0dec0c5804503f20c7417e803f07ea04b468b812907061f841bd8d1703f20c740dd85ef0b7618d422d826b080e0d741af808b00c6013404b8291045e17d450481ed098e0f040c641bb85fa0bec31a81f90ad216741f7822f0042022c04b4045808a07fc01f84e9046e49ec81a84670c9207c4187818b06f6345c0dd835d02520d7c1f7906f223a0cbc8af90c106e62eb2022c37b0316345c1bd818b063a00fc022806303ed011601f837b03160c7402281f787de439a022c4e906ba0dec18e83f505fa0bec1af812903ee17bc11080450b3208fa022c0451e820632110c41b1932183411f41f78c6a15a42ce822f0442264c1f985af0b6a1a340fb90311afa104c30b844f098e36e4283896683ef106c41d804c83db433c21c41c19d1a37f475f8d951d5a009c8f38dfe831700fc0c58c3f09d20c4418a831924dd062e2748311062a00fc0c5806704620fbc1f980150ad243a40ec825f0151062e086927b031608741f78c99187a43a20c5c129047e183406983ef187a43a42b4821d03b2097c8274083a1862f5201fc4e906be04a4041871b0e2e0dec274835f01060d740948305031600e411c82370462025c0fb8837031a06c41c1806b007e39d47788ec11d1e376413981c110c607b20fbc6810c920c440868f55019a01ac05083ff097a100a0c5c4e906be20dc1ef81290706365c778840d1df1024e2dd874e81071c5c274835d06be04a40498039047208dc118837b010601cc0fb818d03160c740d886350c7e01ac00986db1f6507de01d80cd00d602746348fd72156346c2838bd481070dec01c8083031a0c7468b81b10bda46e2041c37b007219247aa8311019a041c0c4854b0aa21a34340861701060e641e2898d097212aa04bc3791a31024e1ef871709d20d7c09481f703f2024c1c18837012e01cc1f58ef0812f0dec18e863b0c9216ec22d855d0a8e21b4246409383ee07e4274835d06be04a43248311021a024c1c18837002a025c7eb87df0aba11545be821d03b236ac8554093862207e432486810ad216ec61f831921d2024c1e185970b590c662b4821d232107de09481f700e613a41af831908ce1f120fbc37b09d20d741af81290c9220dc0fb8d17070615741d781f103fe0c3c0dd87de875f11541bd83f7011a0ebc0c643f7989a01320fbc4e90d02192418a8311101207dc37583c507ee16548be823e83ef041c0868311062a15a434081290c92199c32184a3104a0874874809d03ed) (ReplayFast.packedGroup 6 0x13a40f68c450bc619ac0868107025a2eb2095c37b008a000c324812b09d20be462285e3021a041c0f886812032199437c412b86f6011400181290c920a9c2748d77188a178c086810703e204ac938811d034e2eb4253914d08523dcc2918c4b09fa416c0ba868d0cda14142a8884d08ce243c4828d8f1219069e3329152833f0fac5a8419d8436087c098400380062e5401f411580423a8407384c08007000c10081bb0006080409480b19c3a01ca001c045022a02c400184e9024f19a4111882e8163192401f82f9016207040ed81f103fe049c0ce815f039906765b68d87078e3a720afcd870ae601f2093c1c103fe07c40ed80b1007e04543378d77024e1a9c0af8d1b090219bc8af88ab039242cc90e8f310a92174c12685050d3d057e104819d1eda082433887b70f6a1e4c78c819d177a2f1442c815f177d067633887b70f063c846188bc6824f082433784c71e923c845da40b1808a00fc0e0819f016207fc0f8868105f204a4324866b06260d0419e856f024e214483740b1822a07040f881ff034e067c0ce859f007e17f4022866f040a07640588d1b0486426c165809f03f102c60f885b70b3e17f443b81af098e0b2c05889cb06860cea0ecc527046a076464e4205988a00fa0fcc2610161067e1bd8649038207fc01f82f90d0207c40fc83130452067408a85b7008a04a4102819f023a1c0404e8cfb21c5067e32482f90d020c4c2b78129033d081632481c103fe00fc17c868103e207e4189856f0452067408a85b7008a04a443b8a1083f304540e081f103fe069c116819d008a19bc29381af993a13540d741f7817e16ba0f6c12906960efc5f641d9a2ee06ba058ce9b1bc23ae476580b1038a09bc27741a7834e0f9c67981ae80ff0be403f418b8b6201e408e8449004104ae428884f0256113208ac03f05f2011432481150cd2088c79d80030d0215a43218d77097633ba08ac03f0252011408a819d012e062c17c807f03b60c7c92181cd9eda3d347b8418b8d02045401f82f9008a04a4324819d012e07040f881ff062615bc0c581c103fe00fc0948115033a025c3358c45020e04b20e0c03f03770be4022807e833f003c09387210e1a0e1204bc66f243a43048af90c3012e22aa0cecd77007d062e3ea927082bf129c0af412d85f204a432491f310a233a4095833e822b0114774411397ae038e0b28fa48127175c585406f82ca408c4b1839b12d501161a4803f807e01141008dc10c7e16f46249228808b01bc0948383007e01142df812c808b024c01f806f0d4e04a4274835d06be0114572890f183a29e44cd879521e21e346158b910e921d2c39f879122a20b142118bef083a01f4604404589d2024c022835f14a1011601f84e900de0d7c049811501c614cc0c582f30226066c022850b0a0a14841328119173d044e1798659071e1d147cd86af0eaa1394228873f22a20c9c0898778831713a41af8093156d04b66a18994822b038c049806f0a6600fc274835d06be192446288a30fca22cc3f182f30cb20dec153890b0cb6381412685db0bb21d243a386270e7e1d4c15e83270dba0e3a071c4e906be04a4587809380de00fc09480730d0216dc4ca406f825213a41af8489007e024c429824704d613a41af81290bfa0d74071806f18262b345338883164623ec44286591e220bcc31387490e9a1d1c39f87d30ea644c41938f871d2a0e3c150811708a2399a037c0e3007e024c429824709d204a41ae811500de2b3c47e8a690ca6062c413406f825213a41ae803f0126214c12380e3022a09ac2fe864d00de2ab4096927d03173c4417987490e8e1cfc3a98327027a0e3a096c64d115a3c4417987490e9a1ee439f87d31e5a44c41938f971d2a12c447c820d022214142e28e2d11dd01be3e38fa51f1611443db87bf0e8e1d641c7838d01760a6c164872b025a209c1b7880f00dd04b650c881d103e497208acb25150628a4465864d1c9e0bcc7888b130e921d343dc873f0fa63cb419383251f2e1a6c0968111041a141490740e389d20d7c80c8093007e214c12e824706f213a4094835d01c6134c08a88ed1f2649f208ac4e906ba04a408a40e385b62ecc0718c151632327c41381a1118d038e90d87c70a0a2bdc74b90c92299024e274835f203213a41af812906ba038c26884c7106649f408a83f52376024c79684850f6e1efc29f818a81c713a4094835d037629c433a87b70f6a1efc3a3873b0eb206740cf81c1039a3034567898501c629a20e6c4e906ba04a453886750f6e1ed439d819f03821efc3ac838f071a02ec01f87470bfa1f1c7d2845103260a6c3f88f5f155a3d348f09072838329c433a87bf0eb20e3c3db87470342488445288c7116a038c483419f8e8e067c57c8b251506232c51485010f8e3e9472782f32086114467880df81be1de20cfc747033e486c57b8503094228943678a7c833b29c433a87bf0eb21ed439d8a65160e0e3c1c680bb03822b244c188f710fe22046058b81057206743e38fa50a024a0a0e0cf93120506ee1bd84e9025200fc1ae8e6b0c7217940e689930bea0fd43258e0d0cea1ed43df873b0eb2067c1c7838d03360adc3098417047e0c544e3419f91a60da42818af483171d1c3ac91e1155904b659088cf0c122cb2071d1e11e99024e538835a807f13a41ae835f025200fc100809300e6))) (q (q (ReplayFast.packedGroup 6 0x31a41f084911fd1024e1de924a80df024c062837d00ee19bc03786ad016101be049806f1c3a03142129235040d031604980c51ffa34ac2f881ed03ba19cc8858bb502ca3d7c6e687b70f7a14d43c986c502be3a02062c093018a38740b28f1d1b990316049806f07ba370470e8e490c7e18c45b68647003a21a4086406f80ee19bc04980990d5a3874037837d016309545b6409781160422037c06f0cde20f413c8fdb02ca0774902409381e2387402f800301ee02c4049837d012e422406287b10b820f748cd81f50c7a32cc292841505b23ce204bc0930f6203c470e805f01ee024c1be8cdb035a0f7404b8469003a40ec20c86e30a0a06ba04bd19b012702c403b80f11c3a024c04b9243175e3dc48ae8d9c812701dc70e80f101ee017c0d681bb041219cc3da8f1901261414371854d0d1a044c2c1863d0aca3b1427b8baf1ee20e6c6ce41138dc606b41ee8167083240ec0894093841219cc3de86c5012605946f74167835a059a0ddc1ad248604940d785050dc615347a5868d0cf906be5d78f711cfa36720b3d1690a9902c60b387b102ce0df407880f71c3a000c1ee80b12112466c234801d039902c6058805e82cf387403b80f100dd044e31e831b08d103de08980f702ce22f4732416781ee427a089c07701e203dc10486730f7a1b1470e806f12ca42b40b29023216103de03b80f11c3a017c0dd8165248603dc2e0837d02ce42e408981291f720adc14581af1ee103de921816501ee06b475785290a0a37bc5d741bb80be03c470e8077000601bc2e0837d0376399431e85670aca070413490890116377401041bba4860df47b081671d3e436c04586b482cf07048cd40f7a17213340898129200e42ea078ce1d0b7a119404c40ed8d821542071c5630b7216cc2f38e0e81630d4c774407780be000c70e80b106ee038c2b090010da637c4334919b01da3ef40ff80f100ee01d4672908881e30f6c32390e101ee356a076c68d0d0e0f6c334856106ee191c66f908921f6438407680f720663e7c6ad88f101e208941a240e39c3a017c1a680e303f235d2071c0b101c60ddc70e805f03760dfc42b81f1056e0e741708fc702ce02a41108f1f0e2a148c0e441f180be06ec42b8e1d1f7a0d34071866f048a14641658d9f106607668858dcd1cf63d7a0ddce1d00be0d3429d80030162038c0dd82b706ee29cc0b3c167043506ee1a68377048a301c031857f21123c5c226801d01ce3edc63b416783ba2edc0b28ca481c702c470e805f1dae0d3c0d5916f00d2463491c82b70436212c071816719be1a3478b40e3873a0e5c0349137066e0902058c0e3016202640dd8e1d0cde09e472a91491fc106ee1d5820508ed02c60718e1d00be19bc05885c106ea0a2c0dd84d103e23e3a058c0e31c3a017c33781bb1caa134441e90f501620d3c7c7824d05963ef469f41bb86ee11dc0dd85051bf604a20e4cf9f19c60722071c09903b2387402f80e30cd2088c80082012499038e04c8e1d03b20adc17082d10436342405480e30a4a115438a40e38132082433887bd0d8a038c10e422183660ddc915421d975e148c38a84670c0e2f5a10dd10b176a42346e6420581a6115a100cfc305a20fec2fb41ff85fe45820fcc1d1233607d42158e0083e30dfc74141d99c3a02640ec81eda2162ed47268dcc83b3017c1a68518839b36745d78e7b1ee107260d9918115290706092892883770d3c69e415d869a08ec198815c829f0d3c1d3814f1d6502c626884c303560d3c5f9405f80be02c483941af848e32ba058c05f1c3a02c45278a5322922932096cfeb1fa9017e02f812c82bf4774657897702bd05ae78c879880bf017c70e80730d0637cc32986730f6a3c64329910b176a1e646e6412d96da017e70e805f00e648445d7405f80be02c470e807308ee14845a380c5a16604b4861405f8c8e017c2e08e1d00e636146a1887105ae05aa02fc0030162194c3388e1d00e60ddc0d987b7035e031402f87470e663dec07c818702d244f43de86c50f6e1e4c8008ab322922a9c4bb8ad8835f1d1c48f87470e663dec07c818702d2410c55a405f80e6194c33887b70e66017c19a80f91ef603160dd89ee80bf017c04f80c4816306bc1bb80b0817b0c5c1be80bd20da0b3c12d828a837727c48a489f4837345244ed41af8b7a191c38086371b8105d67888a9c82bf09b44aa41498112022c2f6818a822706e45a7409397a62c4435d8bd680df19dc3da8f190f7a1b143db8793012601bc089412da2924872095c6a7232904a645d8b52823b16dc225410b9f3e042a086c4690951042e7cc8c76820f05c4468407f8a06254a022c37b021606ac1ac872d07621b940c6403f8ca60bcc6764003807e0d2417c800304460114333833d0252214400182f90252199c1a48223067a1c9444d807e808b00fc6bb800312e200fa001c04509d240940838003021a40649218bac821b000c80c86490252000c083804509d22e5417c837b249235dc62285e303e24454086811d0d4e120437a854902920244116823506763e74309409188c2024208ecb0f08fe457c5ea88ab057e2de45e88bd911ea0e6a086c10d175a057c80c410d87be067c68d85091d61027604e806a820f0dec02281290c921a04095812d09d207b417c8c450bc6043408381f106262d5408e412d82560dec0228003199e) (ReplayFast.packedGroup 6 0xb6212cc5051e92442c6e68f5f1b1e39dc3e587d30f061d646f2843f16de2bcc2a0838e84ab01fc8b8868316d908ee15f86e081c7038c35f421f8d1a0df4044906910d9076615b824702b9070632382b4833b0d345fb415d8b7e477a0a7c00313a5021e70a8086826311846968176825b0a1c2f64123802a05da082c06f1d92041400181d920e241dc2628ddf177504160d5834d0d02055416b85bb1c2e0c5c7c7845d0116048c034823b02ba0ce419981050df1048e1a682d708ba3ad419c8333080101be72185b90ac61d74764834d00de0ab470e8f1702c20a740f98301024609640ce406f825a0584919806e825b04c42dc812c826307041a6875d029e0a8c2dc856302620dfc8888f8e838316e42b1875d069a087c7b28255054604c2037c75d0b723c5c1a88ec9069a058410f82a300de49040e0816080df01bc268825e838319ac25185b90ac6191c742919d03810cae1da8dd2807b00f46e0431f9d22144218ec1191a0e099439f85050eaa488a18dc6610cf50c6632c8325219a3e1a18ac5d304010c4e0ed83d0862309841e8430f83fa01da17fca031d16467c78e8dfb0d8602ec0c9829f0b963b7a17ecdcf0df90bee1b18ca285f303f48fa42e78c0a10dc2d1426183b601da10dc65917e20c9204ec00d0139073e4ed9051153505fe33988c10c9e2d82085c42d08be3b72083c1f3095103460c6818901d21ea205fc4151ac102ae01f8072808f11f405f403d85f21a8406881cf04c21a9c053817f03b600f429783f50436406201ec2f901a20b9c023800f0d1e042c7cc817f0026012c01e911501561a840b486a703b6091c0838e5304cf000c80e41079326406408383f504373d247a68f5e820f45dc2fa87f31c1902ae31c80ab19390346133903502fe01e40e791150d7e356c02582f922021a3c3548f2f02ce041c10d80d10f81099e0e78cbd04ce184a0bfc17f0d4e0be20bfc1cf222a098404f80a7091605fa17cc1cf04c232f488a85e923890b9e0e7800304150b8e30f8dcf1af50b860cd838e82bf01540af8cba85bf2d6c0628b40856311642fc429d869a0ac212fc25f0a1905861a6824b069a0d440b041c5838a0a7403842d586fa44a2167c65520410ad634085b91e510ac62de82e705c60ac453983a71b961aa4171806923662a12158c6a905c60dfc54242ad8d7e387491983db248106760ce923d0261053e156814e843f16f47d68e1d2466440467986be829f0b8c354910d07d211641d085fb1b5e441c10f91b3029e426a156c6691f56088c9264267886216a413388d885473f0c23181770446158433486471f8618bc8798463230e49041dd86bf0afa387c60342918cca19ec3468d611be21a142b08645044643cc1dd9240817f16dc05f860e82ab0bfc0aa428f83c614f2142d01d03c601fa140c4b7092107260e48b7284f31a542d7425f8752303c2378b6682ab07bc0aa425984463cea12ac2ff1efd090e3268ece846b39844f7422984ba059a03ac07900ea0a3a112c68123e107962dd8dc70bda05c40f24061844643544288060843b0f4c579421b801e05c40828c76840f1ccc3a38174807f000c01f4167a192059a102c0e7208d07962b8818a835f0ddc1b0922c82eb144482f913c821b120c058403f835e373410281e505ae04340d78377007e0d840d583b1074e1a3408683771e3a171446087b51e321ef488591a307362ed47af8249235100fe0ba927d007e134c69c403f91821edc3998f7b11c22ab409c803e82eb23043da873b0f6e1d1c1358207221641cc28181751c9a4574906420791821ed439d87b70e8e291c8858aad1c9a45749068f10840b06bc80e41e5840e06be0f29199021a081416b8db303660ddc26784770a0a37ec1c489f5055a0ad410d821d0a620fd40d7421d8a0a37ec00e8521208e296c90e81690ce21edc3da87470e7644f451088c7251a2afa10dc5bb074a431a102c1e505ae08146d94209931634bc0c34205821a133c1c4809f03db12341d541e5a42203c2086c1e506ee04342df82df21a617145768a530ca62f4c89791a083cb15d41bb810d03ca0b7c35481ed0412170c10290d284130cac35482df0b7e438a0f6d16f0d0216fc16f86a906ee06cc6d985f30c5236c40f6831701121f020f6c1ed015104360869275040f40748cf807f80fe257a0eed19f12610436171810d10ea0cac0788f1d0b8a0a12086c57507be07748b782e31a1236cc908812924aa0cac2678221222602c405482b50562043476e85211dfe205c717410d94e204320eec5b70d520b8c0ee87190c3208162f4820481e303c44fa420590ea3e420eed16f05c60774538810d040a1aa443a832b0b6e438a102caed04090436086812908d508161bb85b70d021c043148db3049216ba100cc311c221e020ffc5c5235107e64e181f7a33e24fa0fac0bb0e0507c62db8d2083db16dc15681f683bb16dc3e441cd84461b9a0e4c3d31695057e2dc815e83831a048bf41bb80a223ca0b3c8872299057e05391c882270bfc814410d8f06044c07e810c8227278c50391b113b504364c8895123622562084c65314a503de2e48d8a81e3467c4b540df88a2037a062c3d316a502c60e4822080ef01bc6ea805f80be01bc7ff80771c3a02c480082231f8631a420a8491047d02c670e805f00de19a47ff8077044640047e1924d07f2)) (q (ReplayFast.packedGroup 6 0x7340b28bc70aaa0d0a0b1c349068e003c5e28163174202ac862865117ae2f4c5bd86730aae1edc79191c703b607345e64349868e26ec03b81db06922e843288ca921ad0d2603b81db001e0d1c4dd81ef11821edc399834b069227c48288ab4869727bc8288ab28693003c46087b51e321ef43628101068f003c859928b243a0d1c79881ef2292430a1a3c00f243a23043de86c50f6e1e4c326866f1a3642cc2ab8cb5079a10ec21f80f7213a020c2e284811eae106c11c8ee6868719447a788c0868307345e4433f80563b4a19ec00313d908961be822486773904007433990ee120433f8f690472024474c433780060d9a199c61d0ce50cc63298e28865f14cc007429d853a0e6a191c8990b7e19142f9837d0aea235421983df1a4e208401c8e70862f172481382ed0cb21f2c39987930f563dec2d183b901ba32b218ac6530de507361a981cc860b06548c141498b760522181c6551e8d0c0635384868127221c04941d78b6e075a08dc65f02350bf63e3824d1582141488c81690b4e13ea167c38f1f024542154c4a10d46308a0e7c6530d8503d651a8b49204a003c5a88099169e0c1418780f505523f0c03b85c503b6073c4608d110f7a1b1416741cf95e225440e78dc520450aa604c8b4f05fa05fa07ac30f0382342415480f5072a3c7217ec7b70f7a1ccc36282b5059f2a6c53d892f057e408c12f85c51f862a5a15ac26120a10ab61308d1085532d3c41f8a9b12a22d9407a824d195e2d82151cea321a6116419141c58176071214ec5551a290a4632e85cb20fd0a1e33987b70f7a1c9c3628285970a395c8114281869a328a134cde50f02099e78c839a84bf172c7dc425da48201da12cc57102cd09561e888a6847b31cc007420d98e2003a105c1ef001d07ee88b857e83df026437a85bd0d4e07bc2a280150e3900961908ee71b223ba46e98ea91d12103c01241ef8d4e1524240809883cb15a48fe41d3807203420e8c647248906262e68189018e153a0decf69001d005e10387b6801b005c03c800d00f6082c2dd85b2803f007c009820a835702dc62d8029187506a68908d6082e3454467a8e048297131c6b140259906009204fc09f05520f62087c069098d017e073803b0296017a082c2ed24c63dea031cbb717a9017e001810e8043322c6448696801f018c2d2800f0006407402f9073020a442c15f86e10042000c0d44021801e018c2d2810522160afc02f9073176a2ee401041058006407403185a500be41cc176800f02e201cc5da81052032008412687890e921a843138f491ede0adc2de8f250c22076c2e28dc10aa647fa0b8c05f20e6000c80e80630b4a16dc0b890190d4237340d486e122823a920d4c00f04d6076c1428e1d1e9105c6001901d00be41cc007919f07a23d24085c1db1c3904160078bb51c0a0082059c65d0b963eea02fc003203a018c2d2800f00be4064799910b057e02cc7a480fd0a8502ce00780630b4a000c80e805f20323ccc88582bf06aa2db41358ebd10d237341488f5f05023bb202fc00f04d619bc02f4063801e09ac031866f0006407402fc0b30042467c3db8f490e6646dc02f40f5869a0a8a031c2670042018c80c82ef16da1a0c6f98377001e22542dc910b1b9a2ed405ec24d00fd018e0318f4880ff17241b58cf90e9a186c3e9879880c7406400781e300c61cdc3c38c311aaa3d7a031c0211a62003e007807f1b9a2db4341806322e2442c3fd8bb506ee1a946ed8f490aae35541b182d71ebe0c5416781db041a08f2031c00301661edc3a3873300424074177905103b60bf480c806301661edc3998021203a41440ed851101f22db44348dcd0f6a3c6488580c3176a16ec05e8861062e0584045810503560792061c64d0f31018e01f8062801f003c03f80b30f6e169480c837d00423734501819b040e099a059d0191182373204bc00313d5018e1878f48801f003c03f404d8f96066c103404180c60132007cb6d04aa003a010c7f31559003e885800f176a00847af855b204a41cc6e684db0cb21f3c3cc40218cc2003c001802103a2010431e856d0ad641f404f80a7059a025c29789b91eea06f434682d501163a7204bc10b09ed01062ce84631b55008600790250006008486480410c821eec18184f703a6042a020d025001e008486488690cc21914020809703f6380a04bc041204a003c01088691baa198400186830c8a2ed47a4910b20e640746e685570cb20bb404b8643092a1eac3e59026812f4324330837d0c7a15ac6fc84f70116042c1348289045e3f12010c0b3004201060f78fa0804321a43308645008215ac1e5817100423fe4045828908c20b62020c37d0d06190c25484f3011607ec818902f00820a2404b902a816721a400180b3003a0c0a059c63f0cc200440f781d30b3a118463482d90a5e08fc1fa89b900d5003e812800306fa1a0c32285bb1c8621a405986610ad2116c12c800f0b5e16cc2f784f50792190c061801b03de325461989b9208d003e2dd800306fa1a0c12d825d018612a40fd800e81870c0c07a876701d606a4061400f86fa003c04583030526190c61984f303110966434825f05b208a2059c259016608a412fc1fb03de059a114c5bb06fa0a4c64a808b045102ce4348003056e097c24a8f49221641cc80e8dcd1ebe196417685cb0aaa02ca12fc4f7084e) (ReplayFast.packedGroup 6 0x341c1fa8b00824f024c5868a270ca619cc13387b4817f02fc0de8b08817f2c4405f823d160102fe513800313860bb40498b0d0b962c1c2aa865d095a09c4464811920ea2b7c2578a1c8127003c05f8e4115d2049c58781ef160e024c584821d1b25049e32290df017f07bc583893f0006270c05f8b0f01262c247998a2718e643fc1768f270cba2c0446487310232334205fc00303f22c1a049c00311862c3c00781ef160e270c049811d00e6049c3db80fd1c8224fa049c8c3161e003c0f78b0715d2270c0fb88c3161e003c0f78b070d4e0b6c0f88b11161608748c94027a3c23c92006c00d012607743db8733004e0ad42734027804e024c0ee87b70e6601dc0ed90511539009e04981dd0f6e1ccc03b81db20a20034007830903de2a4c55a861d235e340a006cdd50ac2057c2dc81fb0cd202fc0ee87b70e6601dc0ed809306120bac22d86bf0eba0c340068647001e14cc109850103e60d4c2548b93004d084e0af800f0a6615842dc81fb0cd202fc22d86bf0eba07743db873300ee076c049830905d60c34006864703e60d4c254928b004f0d2c013415f812607743db873300ee076c186800d0aea0114761927f046e003c2998027080e3c146d48eff08360ed40468de0804f101c5048f051b523c240138437088d041e32682bf050e40e44f74093801e000c4fa81ef1baa01dc2b086470cd23d6c04985b90eba057c21481fb21c2041a049c1dd03de01dc7ad89f10f7a1b1402289ef1fda1b2423385051c6a00742b0857d03f607cc04941dd9182077490f8672840700b403b41dd8ce6193c4608bcd1182077433b88c10cde0fd47f041dd975e19dc460839107ea04a2030c35300c1049e33b86730c9e194446081dd008a049c5f341dd83ba062c00786771182047409483911e7a18e20eec8c1001e490c5d7418b8ce6193c4608bcc81030204557405580aa24ba040c1dd136901560018a9916922a6c6ef89b0805b076c18b87290f460a143ae85fd04d60154123827504ee0aec160818b005a49041ba815e805b01bc0ed83170f9a48cc12186730f6e1ccc184830d0c3e0bc40168080831701bc10181f30b72076c18b87a30c0217147e1821303163e0a109c3170f4648cc12186730f6e1ccc8288a871f6a2a3a040c06f2466090c33987bd0f1607cc19085ff0882020436c8cff0426163c3f38fc324d62cb202ac1db062e1ca43d1828500aa383c2e2833306eb16e4742433380de1d740ed83170f9a490491982430ce61edc399905124d62a3a18bcf6f0f720ccc184425784ae0c5a17fc25705fd0dce12b8f6686d3095c92e436784ae144a19fc25720c906ee12b81ba8657095c63d431b84ae407a180c2571bd50bf612b8e0a8563095c6de424184ae31fa04dc257013508b612b8c208433095c81641c984ae1f420bfc2570d6d057612b87ae8227095c10c402584ae3eba006cfc31a6a1584323866907de1664879800d0b721d7491f400d9a6a19a42b086471f86166487983ef001a3b0c77081131dce057420a824107fa1b943cf802482bb15842be90011db21a34920843506362112089c4070ac215d420b84131b2240048bd8ed9206a0caa006c00d07ea044a006c56100ee34d4323866907de0fd42cc90f300064904774800d0089044e2b080770cd2167437b822d02ba3ba43238045083616e43ae859307ba044c2548f3c82bb104c77486bf0089053e18082b10d4e0724340812702fe1edc3998747029e078c4a582db0be60df4212815d0c52091c12d8db1152614441cf80f902d217aa0e4c2b10266072419f800313b623043db87930e8e27bc2178915217a275417e89b0867f072418082b103c610bc4a541c98aea05fc3db8783169a35fc16f87831afe07242e98f1c8603000c4e98b531a222a4a158c1db06ce0c0415887b702fd0c061b381db026615d400183011296467c3b143018b6e1a0413585f305b60f7c2fe8d4d1a3e34cc180822b18b20cfc67e436783b6049c09982b10f6e2304094867685631e0c6858b4c806b12dc2f882b108b200d42c2435fa34e2f2a1aed111183d0d6e4e9835987a627721a8c1e31a3a3c921a7c00313bd01060458040869736b435f434980ee2eb21a3c0031eb509c687f800e84df09bc13882731a0109be66e826f19c10d0e3458693075a06021a0c62109690c0e32c8e3c809b0134357425784ae0c0c33982570c9a21ba181c7b700061d1c40c8e3710090a26764800e84af21ac0078003100a43fc63986a30fb2212440c8e370e921cfc8a88d831015092600189c283ab000c4ee41678b8a14140cd82b70ae201ee1be8229249e059a03cc07900f6028c0528256801b1d7400641cd8a223dec490416384920a22080c00313e10116007816311821ed478c87bd0d8a1edc3c18349068e06b402281db039a2e6c5cb8b6b0202429c5ce86f516850116007816311821ed478c87bd0d8a1edc399878306920d1c0228d770696342c0808723218a2f02022c07301562924355804507a227aa0e6c347001e07345a38072839b003c0b188c10f6a3c643de86c5068e35dc0e681d513de431408089f0839b1324007816311821ef43c583470cde07341a18303069e0d045a7434f8692003c1a381ad0dea1c8c5a5919f085e42c21a1c7db218a2f3a0e6c00f02c623043da8f190f7a1b141a483470cde17f40808bbf0fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x191440382fb1886235453d85c520f6437c7e540f580aa03d45a78a1302e203d45a781d700aa195479982fb1886288c2e286af198a066c3e581f786fa081a0ebc92300a903d614e80f4837317c46b5404d8b961954026417183ae06e45a7817101ea078c80541d7800605c4037c06f133d06e60b880551e66000c40388d504d6082c5a481f7133d05c60eb81b91692000c02a904d02e1080621f837283af000c0dc8b4905222d3c2aa826b06a208042e989ef0b0e075a100c1b9169215541a880030caa3a547dd82010f9609b43a38f11136106e632a820b169e172c83f820b169e06e436387d3073506e602a81a703722354946823d168506e61388054834f0154001817195aa26fa037c05506aa069c4eb406d80de01b434a868700aa05c43b985bb0b822d3c5a48003137e26c44ed89ef13a2084c0dc899f20ce0b0c2e4865905e6409c1818e4b04361f2c16e81c30f26471c158841f2139084e0b885c100de000c4ed869500aa1a1c3b98b49169e402c4ec8f6913ad05c6109806f00aa000c4d8891513b608742db8f3313de267c63990ff168605c446a421d80da01bc00189bf00aa2d3c15f838d0ea23c641cd8f6913b1084e00189d700df01bc5a4806d04261a5434686871bb607c2109c6950d0e01bc5a4868d1bb6252c5a986950d0e01bc5a480551f7e2d3c2dc82bf01ea02cc8338b571ed22d72037c06f16a506e634681b8809b01341cd41b99b060152037c06f00aa06e45a78f33100e23540fbc0551296003c51a81e318e62b6c08c8b42837306e434680551b0607da106c5cb05f107de037894b057e078c3708a34837301b4574406f80de003a0d7c119029d01be03790a300a901be34a80550d0e1dcc5a785bb00da01bc5198b41167a20d457382ed0b92155c8138ea5029e1f2c3e981e703be1ccc3ac881b04ad053e81390cd220501be037814f16a61a5402a86870ee62d3c51a81ad03462a4a0a7cb5311aa1a5402a86870ee628d4036805503ee0bb402a814f0a022d0c1548b44829f1a3418e406f8b762d32036cad500ab2d4402a800300da2d2405581dd0f6e1e0c037871313dd01be5a8805500da2d240378769233e252c32681db169202ac0ee87bd0d8a1edc3c98783169a35fc59d915908762d3c3d382c480df2d2405581dd0f6e1e0c5b282df1afd01b65a88055001e01b42ba831101e901b600189ef03de06e45a74055801e2d4403792551d922d44037814f24aa07743df8759169e000c02a89db137e3c746fd8fd314060e342e28505122a066c15b857100f6275202acb5316a201bc5a4925503ba1edc8cf87470e6601b402a893d035e3a2c78e82030ad2091c2e2827880db4954036837d03ba1edc3a387331526080e501819b02e907ce45f8e2b0ad222f20a7c06f029e20da0d7c00316922d443f6891512a2253c02a893d0c9a0bfa0a7cb5100de003c0d781dd0f6a3c643db80030b6e2d240a788d5035a252c1be8b5316922a4c3a387330f0605d41ad82e30aed06be0ee87b700062d2407e89d280df2d4400181af03e601bc04c8b4e80df07743de86c50f6e1c9c101807703b60a1403741f3835e0c842ba80f516a2000c187891480df01bc4df41af813206bc5a781f316a21acc51a41fb8736024a0f9cb51000628d403b81db03fa0f4448a41af96a2000c51a81af0f6e1ccc0f9807703b63c944eb41f3946a01dc0ed8f25038226fa0d7cb511d2628d20d1c659040e484a098ccdb211103ee7ad8f6d01fa424a071c1db045102fe09881ae807b00f407140939d2a3e1c22882ed0eb21ce4363838d071e3c947b180bb03260c0203ec1f3161207c46ea806d801e2c1c57980bf03ee2c3c0ee87bd0d8a1edc3c98093161a01b45808651000601f45859159162101f658889c303e20df40498b0d017e07dc58781dd0f7a1b143db87470e6607cc584882d1efa2c0c53f8d110a22076c07c8d57048e096c1cf8169237e17aa036cb070006024c5868af3017e07dc58781dd0f7a1b143db87650e8e1ccc3c181f3161220ac4e18f8307222a8403e83f5162229fc46484cd02d2107457481a31a22144407d8e4d073e21f423883cf00da110a0f8c0bf204a07c4583893f161e467c12441f1817e07dc58781dd0f6e1ccc53f800303e201da0fbd025017d07ce05f81f703e507e61238eb683ef29fc58881f7160e000c15689c283ef2c4405f8093161a057c0f9d025161d057e2aa8cc103b902fe579815f161202fc5748093161a2c44238912283e346dc4e14127817e2ba40af8b09144e197433987b70f062bcc8d88127160d057e05f8ae9037a2c3c0af8b07043a07c449f8b83049107c60498b0d02be2c1c05f8ae9037a2c3c513865315e611c438782b7043a32dc0ed8b110ce61ed478c80731f2e14141148f8282bf09240de8b0f0622289a05fcb11017e057c58781f1233a18c410641f1800624fc0f88b0b01262c3451389c305da02f453f41f181262c3400189c3017e057c5878a271c3a076c7928731001e3c647b4839b1611057e05f8a27024f01dc0ed800307a2270a05fc003017e2c3c5888a270ca619cc3da8f1913863e5c58380bf161e02ac0498b0d233e24fc2dd8b11024e2c2451386530ce61ef436287b70e8e057c30085c5234e091c07f8a7e82bf141405f8b0f144e0bb458881271612194c33987b50e76003c23386e31192) (ReplayFast.packedGroup 6 0x37440f18bc08063005468f4013802a09bc6338c5f04da318a002c005008e11ec00740059ac6004c62c8047080e350400280150826347c6758031016e016c36586cd1fea405c25f8cfd0092343c0d5859f01e63b0c6b485a11aa5012667580151a3e324406384eb18e9004e62c8047080e350400280150d261a442c384130242347c01880b700b61b343af804922ee10146a9801307660f5421e8c75018e0234648828a8093011c2038005082600c462c80151a3e02dc02d86cd0e121b2c80a8c650b0e350425686930d161a44005802119d6005468f832d048a08fc78790131316343c0df8ca704da0a5c129813f023e1b7c0f4404798b200bc6b1404588ea2f42017c4550d261a2c348805518ba344c01784ad009200de00580208063011c62380371871001602e80048057101c1ef401f8d161534007400580ae101c69981db002a1a4c34586450d2219240908c591a3e358c015801f0042450c36586cd202a405c00287c301ce03a46538cbf027e282c12a88ea800b0d8480a8031002a347c0a68ca7045633f40ab8cd9000a0c8405b81331a82064414c804f008a047c65f817b070231d43d98d0e808b12b48bb8d5317ba032c6b44031802a347c0a68ca7045633f40ab8cd9000a0c846a086290c4a16741b08bdc803f015c62c80151a3e02dc090802b1ac6101c69986470c9205140058059095a1b2c7fa8031003e08ac64e8cfd0b0e0a6410a80090dd100c602b840718b2048401580151a3e02dc6b1814500b21b443bb86cd202e002c25684550c521a44135807522ee354c0188c75018e09fc24785b30a66011426e4075802a358c0908c591a3e02dc1f786e90d260054348807501ae3fe202bc05500ae316202ec04b005f191c1f14015805e3164323801507be015402bcc5d1ac5011e015802919cd00be11c8d32802b005402e80471a6608e402b802f014a30d404f80ef014d027e6998239014a011c61a805d00ae00bc1eb809f014f30bc09e8c52814b01740238d3300ae00bc05280a7013e323c09f8cd2814f1a4c63e8187026e03bc64740a580ba011c6998057005e1a4c09d8141014a061c0778c78814b01740238d3300ae051c09d802f1942027e349864901de081202bc239005e05c466c8c59013e14cc0148057016a329c0c780ef197d011e699805d0c521a2c34883a3205602948888046814b029405483f30781029605285330472101c0b88c59015a00a42fe817305a63e442228d5d017211e2052c02f008a18a43489111005e01741d1809f0d16011e1e0804708b61fe42c58d40813f19140a540478142011a02ec02f00d2017404f800e808b01146b1409f8142029c23d9145012213c202ec05d0c5218943168691001e46b48b6809f05b20a0c3b78cf70e2201ca04fc00f22da46b402e82d90c521894322869105d20a0c248876f013e05fa017c0a5005e0fec09140a5805e029416982e507f6325a052c0a5005e14ac0548f41019e062a054c6290c4a02a2067c52b0c521894069859b054a0ba2052c0cf014a0b341c340cf9a4600bc11980f507f60b62052c02f0c52189405280a30153029c04f40a5814a00bc31686930c92088c1fd9003211205ca052c02f0c5a1a4c32480a5019e088c801908907f602a2052c02f07ea02940c5c55f001d0296069824f014a12320bfcc1f1a8900be0178d33072e3502056c6450be2307c6b4402f9a6600bc1a98c8d1a8100be699823918b208cc117802f02fe005431486450d2223ac0568d6307e2051c79f87ff19b235a41ae8f40815b00bc25686930d161a440568021030b002c6b140ad8c8e191432483e5033e3532017c17f032a00bc0c587b70e8e18a434891110ff2091c32489ed01fe2ac2017c02f0c5205fc0ca869122221fe405687eb1ad2191c26b8647178902b60bf86290d22065482d84630b5900be314817f032a1a44888802f1ad2118c2fc402f8aaa18a40bf81950d2244443fc80150b8a16b479687b70f0602b401785cb16f500be79687b71a6619244f880fd005e259a056cd71030900be13e827b18ea33ac017823918b202b43c284070daa016a0cac17f0be205946b44185801e06d402a417f802a0b94169824f042d05c667582331a65046e6ae8c5900aa0a342058d4c81eb1a4c34881850a5501b632b8f7880ab01b40de805480db01b45a540db8ea6036c1c740e5a2f20e3a06dc73d0ea61f2c7b18d0702360e347c38e95054202ec28d836680df12cc17e406d96a601b406d800300dd01b606d806d000626c2036c0db02e201b4072820b169e0e6c3e587d300061d1c3ac8915034e07f41be91a481cb0bcc06d81710caa01545a480e501ea2d0c0018807122a235462181190b8a0c9c8668cc481cb155432a8b4f0b960e6c805878f22460c0c3e58053041e3f9413483b701ca00dc10040f5847a015206dc17100aa03d40eb80db04161a845a4880711aa05fc33c8b4282ff1554176865522a2485408c873d0d8e099439987471fca1f4c28e8f2501fe126c66281df053e174c36b40db81ea075c17681710caa161c5a785cb07360c0c3e587cd0e661d1c3c9873f1e4a144407f8329064a0c9c01980db038608440ca800f0372137c18286d70df6156c6af817f07723f920dcc1b91291075e0b8894b01ea075c5a785cb0b0e2a440dcc37d00da015432286a3044a06e475341d780aa)) (q (ReplayFast.packedGroup 6 0x7743df87590f6a3c643de878b0f6e1d1c190864d003e17f400b804900b225043f7893314060e3478e8f9703260a6c05d8451009608b40388ff30012072c0b7836c80b32eb40ee8049003e016401780570b6e1a040078ddf132a3d6a02cc049175a07743df87590f6a3c643de878b0f6e1d1c39983210c9a007c2fe8017163a2b144bf8a03071a3c747cb819305720af42288003009627bc136905080af1edc399801f0bfa005c58d8003158627f4027d05105de008a024c005003e01243ba85f3001d0126024800313cd012e1b5836f0c3e0bdc17a816f0dfe403c3be81130b221782024c37d00772eb40ee87b70e8e1ccc00b82031f0500de1878bac805b000c4fe401f9b3a007c5d48bad003e2ebc326801700e607740b587b4803f367400b8f83175a007c016919f175e167c01b81df00761fbc49988c10f7e1d643da8f190f6e1d1c89e8e8b14063e5c1c68f1d032e0a7c05d845100e100ee5d68baf005a23043db87470e660df41018aaa805b2eb45d788c10f7e1d643db8747005a000c00b89c500760df42dd8049134a46944db4049803e2ebc0018bad02be27fc023cf1d007b088c2e291548077005c00189c5175a23043df87591fa6247200fcbaf003e000c4fe80171636167c5d68ac3002300447454037975a007c1e8876914ba07743db873320a22b0a016c1db003e000c5d689e70ed23db200fc0171f062eac1a481db175a007c01b8baf00760afc0168623142d00ee5d6830f1a2224ca01bc30f0006269448e81dd0f6e1ef439386c504c20a1200fcbaf175a0c3c001801f10f628044c08331039e1d543e682bd071e3a547c3819308a20c6c383826115b6208c09e85392009007e5d681cf175a0c3c00182bf0622247200bc01f006e27ec00f80371586000c4fe8bad175e0ddc0d980171181006e46087b70e8e3c7400d8f10806f2eb41bb803f069a003c92380950161007e00f81c1001d007e01d8bad061e15d40018baf06ee00dc0f781b314022604601801f11821edc3a38e8720be0dc201dcbad175e000c8a489ef055a2b1201bcbad175e01dc0ed834f1a2213fa018c6591f0e01b4821869b01be0c9a017c563007900ae2e285cb06bd00a639887331e321d4c0728f8680471efc3ac87b70e8e0e3c1c6802306d5008605d8024803f2b1c0f78ac2803717140f240158d4e003a009c5b710ed00463268f1d1d0e344436185d1006609b414a400b8176064c0124005800a002c20b800b000a01a46b186930d161914324908900220fd41f9801b113e0f042634011802235a400580050022005434586910c2a01a46b186450026007c03140138c4a0014009805f0c5600842608011002a1a2c34886150c52148479e85ad02c900866b1800b000a004c03486491d56191426386f109e1004e002800b00d2004400a86450d161a4430a8d63002612b40418d69003f347c2ff8d5c8027358c349868b0d2200da005cd33000a004c0668d63002218a431286930d161a44010800b095a4624118859c8037004431486252255004e60c8011002a1a2c34886150c8e35a468f8d5d1a9a17fc06a4011800a34cc11b80130022007c00280150c8e1a4c32286910c92358c00584ad082e33ac4f98bc303c6043c4b48067008e13c2009cd630022001400a86930c8a1a44324802900560a4c01780d100ce006c263915f0026463c60284f08037004400286930c92019c69982310f52039c00d90891d5600ec3488015052618943168645022a02146028345002606046d98832805f1a44349868b004100ae322801f005223ac00286930d161a44010817d00be336409e8ca6805300a4008cd33000a1a4c3458691005e05640108d33000a012434880150d2600c4149828b018200443458d63005630142a64049846e0012018c00505960014699802f02b200448da402f8096004600f8d33000a005431486930c8a1a44064815b046e01ac04e803900220a4c4b48013055e098c2d58e2a803f34cc00280150d261a4400f815b046e00c40178039052631d468f8ceb04e625aa017c0051a66007c0ad8031005e01246b1868b0a923f7a024c417000900c679a802f1a660014349868b0d22003c2788031019a015402780208063001420b84f0805f17142828def002a1a4c3488d33000a007c11b80c9180a0a2c018896a803f1a4c00f804901f2015c0c3802f01de12b40c240578052012402a8d63009f132400540499a660014349868b0d22012402581590041012e00286930c92074a024cd33000a01240a981590555012600f80050d261a2c348802f00be0082017cd33000a0054312862d010e418c1a1402980d20016002802f0052012a017cd6318b20014017804880970014024c015093d00ae32284c3095a002a014c481001d001600a8029047e001401580550c8e106c0259166808f3014145402b8c8e101c01591c1000a00ac627840918a500ae0028047005635246ac4047881e102c2038c191a9500ae323802a805300140148d5c8063005468f8ceb04da343a014c049002a00c40148f0f065a3502014c049002a001462c84530062347c6758d0f0052101c08d87851ad2326c6a940298062012462c80150c521a4468f8ceb005235a41598d66806300c40028c590b3235746b4804719d601261158d32808f191c01484070816040a014c0290c9217fc4f8829b0c8e) (ReplayFast.packedGroup 6 0x13e431e859f00e21714043915d00ea3e5c28282f3001e194c7f18082810f194c81e8f108107167c123879b0b5e3fc4346875a80eb194c3e587cd0fa61d1c39f8759243101c6179915d0ca61a6c83f81b70f961e6c72340678076194c33987b50f7e3c640fd8065800626d2021c653207a410a01dc6531572000c7f18673223625ac3db819b06fa081c4fa4031800600ec01887b70ce623043298a6d135a467c49640318076000c018800f01f62a840bc81690e8e1ccc04081752086268201dc00f0062049475783531a7601947748055091a0f7c0214031835a003a014c03103a20a8c2e0802915aa00ec6f88077044e350a01dc1fd0063491c1bb919903660b5c6d983630d560674001838b00e200c41ef81d3033e2084033803b02c602240f681b30d5603b2038c4770a0a06cc355819d00e237ec01f8bc480e306cc355819d06ee466400182d700e2200401d8db302c600a4923820906c623ac03a801d208a156203ad24706c62eb2038c417075501b63768d0680d717241c68fbb0ea61d5c30d87930d8a0b9a01dc37d00761f02034c7930f06155c07b8d7e800b00141124067800a43e2031c0050255017e00290de80bb00142f9405b800a43ea02cc0050949012e00280ea807700140c14037800a02ba00bc8c1021219ca008c00300aa004402588c10f6a3c643db87470f06005c0398037007628e42dd8d7105c6285201bc66f00aa004401b804b11821ed439d87b70e660f7c00b83370062003c299805706b20e0c76640578c9a3c947bd81e722061b0c0fa911a8097004401b8017006201cc09486770f6e1efc3a3875914a627d48cf876912d6076c2dd837d234a2ae201bc03100aa004400b8133006e03e402b8059009600ea02cc00f0a6623043da87bf1e321d6401d838d1bee37ec74a829b1232200c1c78451057a064c1b34057802e01cc0088055006200dc13580f90b3e015c32688c10f6e1ed43c187330e8e1cec02c8f7b06b2364c87789b480b3268451c830b0c3e35c202bca530097194c33987b70e663dec4fa4037800a003c0d68073006e08946e38e5d02d2022c02586530ce61edc3a39043000a003c03986810be62ae432986730f6a3c643df8dfb1d2a015c28285c504b1015e7ad81fb1b39012e1be89a114a623043db87330e8e05d450a4037806e00ee2ea89a0806f01cc2cf86530ce61edc3da87bf0f061d1c39d8759006e0f4c6c98d710af6187c040838d064a21cc78840378ca619cc3db89dd01fa254a018c01700f9006617687b70f6a1efc3998f190e761d640498e951f0e0c541c6838f0bba177c35c8199057a0d9a008c0170032000c58389eb000a0044039800f14922f144b08aaf035a00c43a98de31fa60a9c5e040318e661d1c1038a1b1e221a3c13690110a9900be2288366802301cc340859f000a003c5e28aaf0be600445e04019802e01549298097005e1ed439d87b70e662f1400c826b0062292492d807c806300bc3df87590f6a1cec78c88af0fba23347c381fb1fba0e3414c836880332f14471802f0f7e1d643da873b0f6e1ccc0f88a4922060e3c09a8f7a802f015400b8019007e2f1401f88e3007e494c018803f1ed900c601f802f0f6e1ed439d8f190e8e137c007853314920bb40188aae805f3e2c4204029800a431a00ccb47001d005e01f801913d500260048ad5002e3e0a00fc2f30179005e0018f5b002e09c400440178052005c1058ba4802f005c01d800e802f007c00b8baf17562e9c1488a448053005c5d78009001e1a8c01b803b00524094017403b9ed2002201bcbaf002e002435180291e663e12017c017175e298c1068a5e80470bb439a4017801e2ebc0118017124e0bb400486a311be19e418e896c804700bc00b8037001239043518679007631c43258f69004611ec2308548807700243518baf11be298c01d8bde80470024351802303360d5a011c00500121a8c112837d00962ebc02680230d5d012e00486a3175e237c50b8abb00770bb418e4037800a00dc00486a3044a0df41c5803b058e1dca01dc055175e00ec0258a631476298452a84710cae1a62025c0090d462ebc46f82ed00960c745ef404b85da2ebc46f8009053a1a8c18e80499ed22e6201dcc73001100de00280090d4608945d788df17f2297401b85bf17f606bc6398bda806f00241be838b058e3a9a017c009001e1a8c4ae92510c6e4672016c0bb067d008e2e48bfe803f40940044017a14600265d7801f002e2eb400480730b3e008c016826b005e015c4604013856e004a016c023005a2b0c01b8048805b0124011804b007600dc016404b80462eb400b830f163501260118bad002e0024039801f005e25ea01dcbad0c9a007c6888e8b0d86076c0ec4023800a007c5d68017001201cc2db86810c9a003c2f98995004625043f78933123a0bfc239897c8047001401d801f175a005c00480730d0216dc00789950092269417989c50be6167c2fe847313fe3cb40118f4c8093467c5d6403b975a005c0048073003e003c34085b7132a1a9c50b8a81136e00a60148f2680132eb401d80091bbe0d1a004c01f041600ec0048049049a2eb40018e8b13f9012600f84ff03de3db201dc00300920df4555803b13cd012600b8941175a280c0ee87bf0eb20e3405d87ef0f6a3c647cb8193003e17f478e829b001217640124009975a))) (q (q (ReplayFast.packedGroup 6 0xb2c2ac40898ee21f32043c0031391015620880548107132c02a400988520022040c521001101ee250800880ef1a0c00440758052088202fc02900bd01ce83f861d0179011617782ed005d0036006804480e300345e1402b801a00aa034c00d11d5019e0068bca80cb00340cf4063801a142202cc00d173d015e0068b0e809f00345bc404b801a26f2023c00d1355010600689f2807f00345e8403d801a294201dc00d12d100de0068ae4806300345ec402f801a287a00ec00d156d006e0068a0e803300345ea401789f20022006c017061e003200bc019001a007400d807d06fa2abc01781dd002d00be3db87bf040e1d641704019801e00a4006401181760a6c017400d801e0044001800d003207743db873304c2435a00cc00d003a004403b831314a500366fd8505001a11dc03e400d802207bc00c800d0ac200c2006c38b00e60044018800d1f860fe431783fb00b217dc051825c8063059478e4019802207bc008807703b600743268d1112620a1c55a4011803a006c4b08bc510aa19340088b07006229240078533003219ca018c00f03ba1ed478c87b70e8e1ccc00d8011160e00745e2800300ce0202008c00f1d92003c00d8aaf178a00740088f8b0f6e0ddc0d982068023004400d800f168e3cc41d591f70219007600189f5001e000c00e89f1006245244f74031800600744f88031061e24642dc81c103e20afc12f833d1be2076c08340318006006c4f5401d8036003c0f78096803700ec00e80310156003c340805d0b3e00fc135801b214a28f45c7884315fa19cc3db87b50f7e3c746fd87470e761d642288aa3208644c41c78f11071a063c0e2401b8076007401f8037144a2bfc01880ab0b7629f48ae801b15f500de01d801d006202ac2dd837d0b3e09ac01b8a410ca619cc3db87b50f7e1e0c3a3873b0eb22a9c8779203234900de46087bf0eb21ed439d8f190f6e1d1c00e8031015649ac6fd85c50a0a15c401b838f071a066c15b807b1f0900de00e803b22ba193401880ab0b3e09ac0fd90ef006d00ee01e801d007e049c01880ab001e1a0402e80170f6e1ed43df87471e321d64280838d00120adc0208a5300762f5a020c031015616ec32682e31f2e3c8c28280e2807b00740078533007e049c50a8ab90ca619cc3db87b50e661cec02b8064806f000c4d9401d808e07743da8f19003a2ddc5bd864d006e1e645ba4037807a171401b403d803a011c5bb8b7b02be2dcc0188a9d03ba1edc3a391a9048e03fc0ea4037803a3c745bd401d80620df402381dd0f6a3c643de86c50f6e1d1c399800300e219a42808009001e1a0c014813100fa01a43b481db009e007455c80c3156615a40aa803700c634640258148806f07743de86c5056e00f4301401d83ba1edc39987470f6a3c643df8759008e000c018800f005201f40348769009e076c1be81310a02002434180710f7a1b14288820301f200742dd8d5700c600dc13e818c803b07743de86c50f6e1e0c018801d17a635fc1e6843f018a010430083ef0b8a4892031c37d000a355c114821f00c501a601881dd0f6e011c007802900fa140400480030f7e1d643da8f190f7a1b144f889f500d20e3478e8f97071e059c4f74071806201c4014800e80e300c41be81dd0f6e1d1c399807d00e22ac45e68203067901c6001803106fa07743db8047001e04c428080090f6a3c643de86c50e8e1ccc3c18d93186210fc0ed804f02be47543038bd3056e16ec1498c9504520224031c25b1f51013e4f88ab500ce2f5a023c04703ba1edc027800900fa000c018837d0e8e1ccc28089dd16f6080c54e404f80620df42df8063001d011e1408030806f066c15b8037072601f2021c4f7001100c60188289007d00c6021804f0062003a021d19f127e013c0078031000603c4027800f008607743db87330e8e1ed478c80671272030c49b815f008e24d2033ca0304063e5c0cd868f02d9010e033800f009e00c4055859f0ed2077c339911b0d861edc3da87bf01761ccc3a38f19039a0c1c4b58dfb1e3a064c228829b008624843f49196808707ec021893880cf1934329892c809f01d44988075001e01f4027806712d5013e041808703ba01d4001807d0f06120402a807110c635fc02740758106003c07e8074809f1ccc2fe804e810f020c2ba80110156003c24086810b6e0474353899500e203f404387b51e3225ac3778548810f1a9c2408f2d10be45aa041c5750f6e1f2c0ee80110156003c240811d0d4e29c42a48f2d0a0a1a745e64075800601c64ee89f500fa01c43aa87b903ba26d402189a080e301d4038891880eb15d400880ab00260e32038c5fd03ba1edc3da87831e32200c7cb838d1e3a280c0338451057a0ae40c98481039201543be91b1214e1782018c03103ba1efc3ac800313e201f47e98918806319bc018833709c500c600180ab0aea27c401880171232296c3de87b50f7e01c43628f190eb201d434680831fa645744d7899d003627b2041c9cf007626b203ac1ad2142153423385051e2626747c389ce80e319cc3db8575000603ea033ca031dea37ea021c04300120cc43a487cd0d12410a021c6531c520c841c580730e921d543e690431e220e3c7cb926b02d2091c0cd85050b8a13e4007863d23d616bc3468695031100ee19080730b3e00ec8ae8067008605a403a8f970a0a) (ReplayFast.packedGroup 6 0xe3c0cd8064804b000400180230ba627bc2c380150b6e1eb2011c0010ba6000c4f785cb0b8a27c4010c5b71e06003a005c01d1c410006026802500a6008c000855505da17742e585df0caa002c88180a700421d4c3d584b30066027a012c00105da177c0268f63006e1cf439f87330eaa3c94012838c80474134000401788aa1e141ff83c70b59000600b80010b8a172c02485d300ae16dc0258023004e013c019c01f001d009e2c384ad0125008e02485b71e060cbc02340178002172c2e9820b008217147078247002e1cc43588f110065005e0858f248003161c00b802305da1cc47b7873b00023d8a011c20b1e4a076c70e8164800319542ef85dd0002014c2c4820f0046440c3aa87cd071e0e347c382bd03260bb429b80271ef61cc43b584b309c20cfa013c13506cd008e176873d0d8e1cfc39987ab0fa61d547928f7b01ba3e1c1c7838d03c2064c15e831b06561dec24c849d0a6e147a00bc00105da174c2e585c5002e3d8c39f80070eaa2b4c568838d002a16dc87e401785da17742ef86550b12005c3a487471ede1cfc3a99103071e1ae401340178caa177c2ee800100a61624011802b007622e4788801704da372201dc6550bbe177400080530b12008c17685d30b96171404e8f87002e2b4c568803b002a16dc87e806c802f1414176904323c205a43a987ab2212125400b403b95a6019c55e402385da0c240118adb20aa1b843988193057a1ac43b580e1096609040d0833f09da410c557402785da1d243a687471ede1e5c3e987531ef603747c3838f00de0e32003c73d0e7e1ccc3a38755004d00062e985cb0b8a0004003804900ea00f2003c20b0082390c01d400185da172c2ef865500b601440008007011e0ca456d873f03d61d5438591470719016e2e285cb0ba6028c050805b05da17742ef865500163d8c88185890222029c28280210ea61eac24a84c080430e3c010838c81470bb42e985dd0b96177c32a85c501460292053cf9b00423722051c20b005601d444e87f50145029601580a5014e390c45087fd0145029e0158889014623fa052c02b1212222c051c00b1a0d02860508be912e6390c5f240a1841601d44b7409fa09a172c2e28b9d00ea256a010c1910041002e363873f0fa61d5434e838f00160e3204ec2ed0f961f343e987330e7e1d64128830a80c738e4031409b8462018a04cc23900c5025e11b8062812b3a3c6ec8e7502a23b02015c02b00c500962aa809503be079c05d809703c60bb432c802500a60ca43a0878b0b21009605d809503260bb4012809b07361c1c29b87cb0f9a0694399873f0d79025e0c982ed0cb211442878e950f961f3439987ab0e7e3dec881813503761c1480240958aaa0bb432c90551f0e0c641328ccd1f36077c0f181e70f96014c108819101761ccc7bd86b903761c143978219034a0b242368d8e8023008c82a8adb1d4a1b840c980510021024e20180a103e5022e267840280cb01842a6406380ca003a02cc05900c6021e030800e801b0034043400986720022040c323001101fe00689c080fb45c4004407ba3b2002203cc679001101d6621800880e31fdc004406b98e20022034cf690011019e79b800880cb19fc00440639eea0022030c6a300110176332800880b7198c00440598cc2002202bc00d164d013e0068b00809b003403e404b801a20c2024c00d1651011e0068b1e808b00344e44043801a2732020c00d165d00fe006899c807b00344a1403b801a2512019c00d151500c60048679012100be0048c73009100ae1b28008803f31cc004401d801a0e0a00dc0091ed20284241923080334094004401386b627aa004c009001b006c00740098062000c00f803b003a004c015803f000a1ab42dd807900820df4027805700320034280804d00ce00cc00487cb00c200ba004c04100661d4c3e58008806716ec1be8747040e03fc0d88247025a46a2004c5690b761a041c6838f056e066c01782d5010201ec04580430012016a017c05922ae195c694402b805601c400c85c90096013a015c057003e0064020801d009e00ec177837d0b8201ac15b81f900fd007e02b8019057e011c00e82ef0c4602f40ed81e3007e3874038401980260062006c0470026011400e8019006201f401e8659001e14cc00f837d00ba00bc15b82c30066091c015803f001a068c0cd86ae80670dac86587490e8e00cc39f875322061c0c1c7402b8b7632540158838805f419c31380b31e8600fc12381ff00cd007e01d823b003e0afc6f4802e80bb19641be826b0a22216c398819b1e321cec35881a3073643ba017c07103b602cc01f85b9005d004e007801300ba00ea009c003008207bc038801303c6253400e401380ae000c020805d0076004c04c806480bb013c007850100ee0172009c01d04d6082c03881e32196188c007801300c5012e2ab804b0c0239e43d0843b217d012e21f877e808f000c020403785da19647f8402f9be2019a014c5c90f323f0484e401b88ee2b5400180690a0a092c1a680291b661e9403a8169005e006c0238acb009500be04986df0e6200dc7c6802e81270114185406988ee024c168853b00d20e22049c3a31a0a0b44355817708c21452046c34104c900a623b802900d31aac05f8d09069a14640bb852502c100a635580bf01f206cc1bb818700520cd48898ad500d2)) (q (ReplayFast.packedGroup 5 0x1d54529804d003a2ae41c78e23000e066c0778dc712d5008e0068a530066008c5d0400d801a293c005804d013a3a540008059179100360058021009a0034007802d033604d40a08143004e027474a910303f61cfc3b08755071a17fc02a4027803e01345218657142a009c3cc85c900e61f2c0fb8924804f007c5218061009a29340388925057e36fc311850503c6009c2a7402d80160134007801f071e3aec3aa873f00b200b2013ca4d004e2922016ca4b18822e62006c00f001600840268061003e01a400d800d05da02741cd831d173100360268133101a292c0008ebb025e066c09a814300ca38840428e308017008401a800b033600cc007806b0c9600344fa804d005a1714357402d93ea04e40998321025e01644f68001003a3892006c035064200740078133001600d41908033025e066c7108119006227e44fb8ebb005d002e019800f006a0c8401080f9026600b400580610cd9002e006800f003e04cc01a8321025e0464012832100150036007801f004a003409980350642008407c89f913ee00dc09781330ab2026404b809b0072007404a4037809e0c84099829112360df40e9802d825e1562012c08313c90036099800f003e00d4190812f00b200344fc81190116388a006c035001e007c02c8037004a000411a800d00e200b2012c0590336009483d800c804b04cc190812f0336009475d804e804b04640124037941a28144fb800102320224662403580322682010c0210032000c4d0800f003e000c00c8021006a27bc4fa89a313e227943cc87cd0e7e45444da4035801e01c401081010006008400789f512320134035803500ba0a444d0403580d601a402e8a07008a00b44d340318006006401f8119009d00b601682bf123100b605989ec804f16e42b181a9006a1db2012c5870002330c7194021809a00cc01280210032293c5218657142a0c7c28882470e621ccc78c87530d361e641cd8fd30b8a293452591a912490096010801914a50086010804c8047454455c40219ef61cc439d800f003e4a3400785331ef61ccc3a987310e763c645d08b9d108e440c08286591f0e3a547b5839b0042045c28b84e10542071c0ae40219ef61ccc3a987310e763c6488181051f0e3a5408b845105420e34016838e802f005478184811dc6018c01840018002174c00c8a4d0b8a005c01080190002172c5274017800200642e58a4f003200042e980171499000600180230002174c2e585c513de010c2db80251e0601fa012c0230002172c02185d313de005e2db80150b0e171400b860e804700cc00080030056229c01185cb004a27dc0078119010602343b885050eaa) (q (ReplayFast.packedGroup 4 0x16026800114962ef40048bc902ca37a44b18087000900060048013002e002c2aa8007005600041a8896b00be003a005c017002a15540098007005600241a8800b009a00440198ba0801702040074001809a155400080110015005600b85550026001c015800900360054476800100173a9400e81e3092e002c44c401d800241ac8434015802a01e401588dc8037001c00a8079002e002400982ed009a00445d08d070e7a1ccc793833b12d5005e009800d00560024471804d00222f12009c019001a292400380190012294c32a8001001e017c1478924802300048f24009801e001c105800900260f7c01588a7003e009400c801d1ddd0026007800700ce00ac4538019009a006c03484811c82005c0048e9910e2182c8e68091180a066c04b82cb1a1a244448982cf123500361058006801701dc03e40078056001c476800b001e14cc02680070006229c0108019001a076c0088893057e188c45c400d8032001c006804d0016008470e88e71132420c4544021801a003c8ce863700f5003600580070006229c00c804d001e007c47688e311b614cc45487d711ba0bb432c801101b637a40f387330f2622647bd807111ce053c8e3821b00523f4421080d912e9002e474800780060064005800d0066008c0108a531742046407c81330e7e) (ReplayFast.packedGroup 1 0x3001a0164000800500562392002c001179a2ef402680090032292c8f285c5000a01d44b181e315b6003c08c801f1731)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29890 : (runProg 6 (evenMask 217) (s29890,get4 s29890 0) p29890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h52 h64 h78 h79 h84 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s29890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4252 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z905 84),Z5394,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5829,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7158,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z4651,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1114,(R Z5513 u93 93),Z1114,Z1114⟩,⟨Z2073,(R Z6132 u28 28),Z2073,Z2073⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7566 u52 52) u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4892,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1277 121),(R (R Z5608 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6450,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3469,Z7834,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z692 78),Z5289,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5732 u102 102),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2610 u116 116),(R (R Z6791 u52 52) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4405 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z950 84),(R (R Z5430 u93 93) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1877,(R Z5865 u127 127),Z1877,Z1877⟩,⟨(R u57 Z2947 57),(R (R Z7261 u31 31) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4781,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z5535 u93 93) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),(R Z6218 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3301 126),Z7637,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z517,(R Z5208 u93 93),Z517,Z517⟩,⟨Z1341,Z5633,Z1341,Z1341⟩,⟨Z2428,(R (R Z6528 u52 52) u116 116),Z2428,Z2428⟩,Z3522⟩,⟨⟨Z777,(R (R Z5317 u42 42) u106 106),Z777,Z777⟩,⟨Z1646,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1646,Z1646⟩,⟨Z2735,Z6871,Z2735,Z2735⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4516 u42 42) u102 102) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5463 u102 102) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u46 Z1939 46),(R Z5992 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2963 121),(R Z7364 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4822 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,(R Z5559 u93 93),Z1198,Z1198⟩,⟨(R Z2238 u108 108),(R (R Z6288 u52 52) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3327,(R (R (R Z7703 u31 31) u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z557,Z5239,Z557,Z557⟩,⟨Z1391,(R (R Z5662 u102 102) u127 127),Z1391,Z1391⟩,⟨(R u46 Z2469 46),(R (R (R Z6594 u31 31) u52 52) u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3577⟩,⟨⟨(R u1 Z814 1),(R Z5341 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R (R Z5776 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2816 126),(R Z6973 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4576 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1070 u93 93),Z5484,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6048,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3046 121),Z7506,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4861 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),(R Z5584 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2296 46),Z6358,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3385,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5271 u42 42) u106 106),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1437 84),(R Z5701 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2535 121),Z6688,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3660⟩,⟨⟨Z881,(R Z5366 u102 102),Z881,Z881⟩,⟨(R (R Z1760 u102 102) u106 106),Z5798,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2848,(R (R (R Z7032 u52 52) u108 108) u116 116),Z2848,Z2848⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4329 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,Z5412,Z910,Z910⟩,⟨Z1829,(R Z5837 u127 127),Z1829,Z1829⟩,⟨Z2907,Z7162,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z287 78),Z4681,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1123,(R Z5517 u93 93),Z1123,Z1123⟩,⟨(R Z2077 u102 102),(R (R Z6162 u52 52) u116 116),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3199 126),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4898,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5612 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2403,Z6472,Z2403,Z2403⟩,⟨Z3489,(R (R (R Z7844 u52 52) u108 108) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5302 u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5742 u102 102) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2626,(R Z6830 u31 31),Z2626,Z2626⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4428 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),Z5436,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1914,Z5869,Z1914,Z1914⟩,⟨(R u121 Z2951 121),(R Z7279 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4803 u42 42) u106 106),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1165 71),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R (R Z6228 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3305 126),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5218,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1365 u28 28),Z5640,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2449 u79 79),(R Z6546 u28 28),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3530⟩,⟨⟨(R u78 Z795 78),Z5323,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1654,(R (R Z5764 u42 42) u106 106),Z1654,Z1654⟩,⟨Z2758,(R (R (R Z6879 u52 52) u108 108) u116 116),Z2758,Z2758⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4555 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5467 u42 42) u106 106),Z1025,Z1025⟩,⟨(R u7 Z1986 7),Z6000,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7417,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4828 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z5566 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,Z6308,Z2250,Z2250⟩,⟨Z3341,(R (R Z7721 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z573,(R Z5247 u102 102),Z573,Z573⟩,⟨(R u84 Z1422 84),(R (R Z5666 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6610,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3593⟩,⟨⟨(R u1 Z827 1),Z5347,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R (R Z5780 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2827,(R Z6983 u31 31),Z2827,Z2827⟩,Z3881⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4581 u42 42) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1075 u93 93),(R Z5493 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2032,Z6060,Z2032,Z2032⟩,⟨(R u121 Z3059 121),Z7516,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4865 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,(R (R Z5588 u42 42) u106 106),Z1232,Z1232⟩,⟨(R u46 Z2302 46),Z6392,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3413,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R Z5275 u42 42) u106 106),Z599,Z599⟩,⟨Z1464,(R Z5706 u127 127),Z1464,Z1464⟩,⟨(R u121 Z2544 121),(R (R Z6710 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩,⟨⟨(R Z885 u20 20),(R (R Z5375 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5811,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2855,Z7062,Z2855,Z2855⟩,Z4193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4349,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z5418 u93 93),Z935,Z935⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z5851 u127 127),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R Z2926 u116 116),(R (R Z7200 u52 52) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4732 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1127,(R (R Z5521 u93 93) u102 102),Z1127,Z1127⟩,⟨Z2081,Z6176,Z2081,Z2081⟩,⟨(R u126 Z3204 126),Z7618,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,Z5193,Z493,Z493⟩,⟨Z1317,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1317,Z1317⟩,⟨Z2411,(R (R Z6488 u52 52) u116 116),Z2411,Z2411⟩,Z3498⟩,⟨⟨(R u7 Z710 7),(R Z5306 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z5752 u102 102) u127 127),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R Z2637 u35 35) u52 52),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4448,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),(R Z5442 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u102 102),Z5964,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2955 121),(R Z7289 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4810,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z6248,Z2196,Z2196⟩,⟨Z3318,(R Z7663 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R Z5225 u42 42) u93 93) u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1375,Z5648,Z1375,Z1375⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6560 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3563⟩,⟨⟨(R u78 Z799 78),(R Z5328 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1658,(R (R Z5768 u42 42) u106 106),Z1658,Z1658⟩,⟨Z2769,Z6926,Z2769,Z2769⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4563 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R (R Z5471 u42 42) u106 106),Z1041,Z1041⟩,⟨(R u7 Z1997 7),Z6012,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R Z7455 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4834,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1213 84),(R Z5573 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2260,Z6332,Z2260,Z2260⟩,⟨Z3355,(R (R (R Z7737 u28 28) u31 31) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z578,(R Z5257 u127 127),Z578,Z578⟩,⟨Z1427,(R (R Z5670 u42 42) u106 106),Z1427,Z1427⟩,⟨(R (R Z2506 u108 108) u110 110),Z6664,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3614⟩,⟨⟨(R u65 Z849 65),(R Z5352 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R (R Z5784 u42 42) u106 106),Z1718,Z1718⟩,⟨Z2834,(R Z6995 u28 28),Z2834,Z2834⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4588 u42 42) u106 106) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5502 u127 127),Z1082,Z1082⟩,⟨Z2042,Z6084,Z2042,Z2042⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7533 u31 31),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4870,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5597 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2332,Z6408,Z2332,Z2332⟩,⟨Z3425,(R (R (R Z7774 u31 31) u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z632 78),Z5281,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5711 u42 42) u102 102) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z6742,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3719⟩,⟨⟨(R u84 Z892 84),(R (R Z5379 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1796 99),Z5817,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2872 u127 127),Z7101,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5424 u93 93),Z943,Z943⟩,⟨Z1857,(R Z5859 u127 127),Z1857,Z1857⟩,⟨(R Z2930 u116 116),(R Z7239 u31 31),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4774 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5530 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),(R Z6196 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7622,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R (R Z5198 u42 42) u106 106),Z503,Z503⟩,⟨Z1337,Z5625,Z1337,Z1337⟩,⟨Z2417,Z6514,Z2417,Z2417⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R Z5311 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R (R Z5756 u42 42) u106 106),Z1638,Z1638⟩,⟨(R u99 Z2658 99),Z6857,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4475 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z5974,Z1928,Z1928⟩,⟨(R u121 Z2959 121),Z7326,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4816 u42 42) u93 93) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),Z1184,Z1184⟩,⟨(R u99 Z2226 99),Z6272,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3322,(R (R (R Z7683 u52 52) u108 108) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z550,(R Z5232 u93 93),Z550,Z550⟩,⟨Z1385,(R Z5652 u127 127),Z1385,Z1385⟩,⟨Z2461,(R Z6580 u31 31),Z2461,Z2461⟩,Z3570⟩,⟨⟨Z803,(R Z5336 u93 93),Z803,Z803⟩,⟨(R u1 Z1677 1),(R (R Z5772 u42 42) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2803 126),(R Z6955 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3860⟩⟩,⟨⟨⟨Z163,(R (R Z4568 u42 42) u106 106),Z163,Z163⟩,⟨Z1050,Z5479,Z1050,Z1050⟩,⟨(R u71 Z2013 71),(R (R Z6022 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R (R Z7477 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4842,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2264 u42 42),(R (R Z6342 u52 52) u116 116),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3375,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z586,(R (R Z5267 u102 102) u127 127),Z586,Z586⟩,⟨Z1432,Z5691,Z1432,Z1432⟩,⟨(R u57 Z2515 57),(R Z6674 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3619⟩,⟨⟨Z859,Z5358,Z859,Z859⟩,⟨(R Z1736 u42 42),(R (R (R Z5788 u42 42) u106 106) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2839,(R (R (R Z7007 u31 31) u52 52) u116 116),Z2839,Z2839⟩,(R (R Z4011 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4636,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5508 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2055,Z6102,Z2055,Z2055⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7553 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z440,Z4884,Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5601 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2344 u110 110),Z6432,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3443,(R (R (R (R Z7792 u31 31) u52 52) u108 108) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z681 78),Z5285,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1544 126),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6762 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3752⟩,⟨⟨(R u84 Z901 84),(R Z5389 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1805 99),Z5824,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2876 u127 127),(R Z7131 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4273 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),Z5408,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5832,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7159 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z270,Z4665,Z270,Z270⟩,⟨Z1118,(R Z5514 u93 93),Z1118,Z1118⟩,⟨Z2074,(R Z6136 u31 31),Z2074,Z2074⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7572,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4893 u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1282 u93 93),(R (R Z5609 u42 42) u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6452,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3470,(R (R Z7835 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z695 78),Z5292,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5734 u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2611,Z6800,Z2611,Z2611⟩,Z3776⟩⟩,⟨⟨⟨Z35,(R Z4407 u93 93),Z35,Z35⟩,⟨(R u84 Z952 84),Z5431,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,Z5866,Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7263 u31 31) u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4782,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5539 u93 93) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z6220 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3302 126),(R Z7639 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z522,Z5210,Z522,Z522⟩,⟨Z1355,Z5636,Z1355,Z1355⟩,⟨Z2429,(R (R Z6534 u28 28) u31 31),Z2429,Z2429⟩,Z3524⟩,⟨⟨(R Z779 u14 14),Z5318,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1649,(R (R Z5761 u42 42) u106 106),Z1649,Z1649⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6872 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4541 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5464 u42 42) u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1947 u54 54),(R Z5994 u31 31),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2964 121),Z7383,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4823 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,(R Z5560 u93 93),Z1202,Z1202⟩,⟨Z2247,Z6292,Z2247,Z2247⟩,⟨Z3333,Z7706,Z3333,Z3333⟩⟩,⟨⟨Z559,Z5241,Z559,Z559⟩,⟨Z1392,(R (R Z5663 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2472,(R (R (R Z6596 u31 31) u52 52) u116 116),Z2472,Z2472⟩,Z3579⟩,⟨⟨(R u1 Z817 1),(R (R Z5342 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5777 u42 42) u106 106),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2821 u102 102),Z6976,(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3868⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4577 u42 42) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1072,Z5485,Z1072,Z1072⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6054,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3047 121),(R Z7508 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4862 u42 42) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1226 84),(R (R Z5585 u93 93) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2297 46),(R Z6364 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3386,(R Z7758 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5272 u42 42) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1438 84),Z5702,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2538 121),(R (R (R Z6694 u52 52) u108 108) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩,⟨⟨Z882,(R (R Z5372 u102 102) u127 127),Z882,Z882⟩,⟨(R Z1761 u102 102),Z5799,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2851,(R Z7044 u31 31),Z2851,Z2851⟩,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4331 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R Z5414 u127 127),Z915,Z915⟩,⟨Z1831,(R Z5842 u127 127),Z1831,Z1831⟩,⟨Z2908,Z7182,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z290 78),Z4709,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1124,(R Z5518 u93 93),Z1124,Z1124⟩,⟨(R Z2078 u102 102),(R (R Z6164 u52 52) u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3200 126),(R Z7599 u31 31),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4899,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5613 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2404,Z6476,Z2404,Z2404⟩,⟨Z3491,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5303,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1606,(R Z5748 u102 102),Z1606,Z1606⟩,⟨Z2631,Z6833,Z2631,Z2631⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4429 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),Z5437,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1919 u102 102),(R Z5871 u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2952 121),(R (R Z7281 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,Z4804,Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u106 106),Z6236,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3306 126),(R Z7654 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5220,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1368,(R Z5642 u127 127),Z1368,Z1368⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6548 u28 28),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3545⟩,⟨⟨(R u78 Z796 78),Z5325,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1655,(R (R Z5765 u42 42) u106 106),Z1655,Z1655⟩,⟨Z2761,Z6895,Z2761,Z2761⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4556 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,(R (R Z5468 u42 42) u106 106),Z1027,Z1027⟩,⟨(R u7 Z1987 7),Z6006,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z7438,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4831,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),(R Z5568 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2251,(R Z6312 u28 28),Z2251,Z2251⟩,⟨Z3351,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z574,(R (R Z5248 u42 42) u106 106),Z574,Z574⟩,⟨Z1423,(R (R Z5667 u42 42) u106 106),Z1423,Z1423⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6614 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3594⟩,⟨⟨(R u1 Z828 1),Z5348,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),(R (R Z5781 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2830,Z6986,Z2830,Z2830⟩,Z3882⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4583 u42 42) u106 106),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1076,Z5495,Z1076,Z1076⟩,⟨Z2033,(R Z6064 u28 28),Z2033,Z2033⟩,⟨(R u121 Z3060 121),(R Z7518 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4866 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5589,Z1235,Z1235⟩,⟨(R u46 Z2304 46),(R (R Z6394 u52 52) u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3415,(R (R Z7765 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z615,(R (R (R Z5276 u42 42) u106 106) u127 127),Z615,Z615⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z5708 u42 42) u102 102) u106 106),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2547 121),(R (R Z6712 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3703⟩,⟨⟨(R Z887 u20 20),(R (R Z5376 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1792 99),Z5814,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2858,Z7076,Z2858,Z2858⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4357,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z5419 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1845 99),(R Z5852 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2927 u116 116),Z7209,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4769,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1128,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1128,Z1128⟩,⟨(R Z2082 u102 102),Z6188,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3206 126),(R Z7619 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z496,(R Z5194 u93 93),Z496,Z496⟩,⟨Z1322,Z5618,Z1322,Z1322⟩,⟨Z2412,(R Z6496 u28 28),Z2412,Z2412⟩,Z3500⟩,⟨⟨(R u7 Z714 7),Z5307,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5753 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2651 99),(R Z6850 u31 31),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4468 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),(R Z5443 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1923,Z5968,Z1923,Z1923⟩,⟨(R u121 Z2956 121),(R (R Z7292 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4811,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2202,Z6252,Z2202,Z2202⟩,⟨Z3319,Z7673,Z3319,Z3319⟩⟩,⟨⟨Z546,(R Z5227 u93 93),Z546,Z546⟩,⟨Z1378,(R Z5649 u127 127),Z1378,Z1378⟩,⟨Z2454,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2454,Z2454⟩,Z3564⟩,⟨⟨(R u78 Z800 78),(R (R Z5329 u93 93) u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1659,(R (R Z5769 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2770,Z6940,Z2770,Z2770⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4564 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R Z6014 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z7474,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4837 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),(R Z5574 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2261,(R Z6334 u108 108),Z2261,Z2261⟩,⟨Z3357,(R (R Z7738 u28 28) u31 31),Z3357,Z3357⟩⟩,⟨⟨Z580,(R (R (R Z5258 u42 42) u102 102) u106 106),Z580,Z580⟩,⟨(R u84 Z1428 84),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2507,(R (R Z6666 u52 52) u116 116),Z2507,Z2507⟩,Z3615⟩,⟨⟨(R u65 Z851 65),(R (R Z5353 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1724,Z1724⟩,⟨Z2836,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2836,Z2836⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4620 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5505 u127 127),Z1088,Z1088⟩,⟨Z2044,Z6092,Z2044,Z2044⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7535 u31 31) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4872,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z6412 u28 28),Z2334,Z2334⟩,⟨Z3427,(R (R Z7783 u31 31) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5282,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1539 126),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2556,(R (R Z6746 u52 52) u116 116),Z2556,Z2556⟩,Z3722⟩,⟨⟨(R u84 Z894 84),(R (R Z5380 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1797 99),Z5819,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2873 u127 127),Z7112,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R Z5425 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5861 u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z2939 57),Z7242,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4775,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R Z6200 u31 31),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z7628 u52 52) u108 108) u116 116),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z512,Z5199,Z512,Z512⟩,⟨Z1338,Z5626,Z1338,Z1338⟩,⟨Z2418,Z6516,Z2418,Z2418⟩,Z3517⟩,⟨⟨Z758,(R Z5312 u127 127),Z758,Z758⟩,⟨Z1639,(R (R Z5757 u42 42) u106 106),Z1639,Z1639⟩,⟨(R u99 Z2659 99),(R (R Z6861 u52 52) u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4492,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R Z5456 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u46 Z1929 46),Z5984,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2960 121),Z7337,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4817 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1186,(R Z5551 u93 93),Z1186,Z1186⟩,⟨(R u99 Z2230 99),Z6276,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3323,(R Z7691 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z551,(R (R Z5234 u93 93) u127 127),Z551,Z551⟩,⟨Z1388,(R (R (R Z5653 u42 42) u102 102) u106 106),Z1388,Z1388⟩,⟨Z2463,(R Z6584 u31 31),Z2463,Z2463⟩,Z3572⟩,⟨⟨Z804,(R Z5337 u93 93),Z804,Z804⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2807 126),(R (R Z6957 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4569 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1053,(R Z5480 u127 127),Z1053,Z1053⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6032,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3032 57),Z7495,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4849 u42 42) u102 102) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R Z5581 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2266 u42 42),(R (R Z6344 u52 52) u116 116),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3378,(R Z7754 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z589,(R (R Z5268 u42 42) u106 106),Z589,Z589⟩,⟨Z1433,(R Z5697 u127 127),Z1433,Z1433⟩,⟨(R u57 Z2518 57),Z6680,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨Z864,(R Z5362 u127 127),Z864,Z864⟩,⟨Z1741,Z5790,Z1741,Z1741⟩,⟨Z2840,Z7022,Z2840,Z2840⟩,(R (R Z4012 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4637,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5509 u93 93),Z1103,Z1103⟩,⟨Z2061,Z6104,Z2061,Z2061⟩,⟨(R Z3120 u108 108),(R (R Z7555 u52 52) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z443,Z4887,Z443,Z443⟩,⟨(R u121 Z1270 121),(R Z5603 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2345 u110 110),Z6440,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3445,(R (R (R Z7796 u31 31) u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z683 78),Z5286,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6773,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R u84 Z902 84),Z5390,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1808 99),Z5825,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2877 u127 127),(R Z7139 u31 31),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4275 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z5409,Z908,Z908⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5834 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7160,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),Z4667,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1119,(R Z5515 u93 93),Z1119,Z1119⟩,⟨Z2075,Z6146,Z2075,Z2075⟩,⟨(R u126 Z3195 126),Z7582,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4896,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1288,(R (R Z5610 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2401,(R Z6456 u28 28),Z2401,Z2401⟩,⟨Z3471,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5297 u127 127),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5736 u102 102),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2612 u116 116),Z6812,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4416 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5432 u102 102),Z958,Z958⟩,⟨Z1895,(R Z5867 u127 127),Z1895,Z1895⟩,⟨(R u121 Z2949 121),(R Z7264 u31 31),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4783 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R Z5540 u93 93) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z6224,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3303 126),(R (R Z7641 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z529,(R (R Z5212 u42 42) u106 106),Z529,Z529⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5637 u127 127),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2432,(R (R Z6536 u28 28) u31 31),Z2432,Z2432⟩,Z3527⟩,⟨⟨(R Z780 u14 14),Z5319,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1652,(R (R Z5762 u42 42) u106 106),Z1652,Z1652⟩,⟨(R (R Z2741 u54 54) u61 61),Z6873,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4548 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5465 u42 42) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1977,(R Z5996 u31 31),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7386 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4824 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R Z5562 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2248,Z6300,Z2248,Z2248⟩,⟨Z3335,Z7718,Z3335,Z3335⟩⟩,⟨⟨Z561,Z5244,Z561,Z561⟩,⟨Z1393,(R (R Z5664 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2489,(R Z6598 u31 31),Z2489,Z2489⟩,Z3589⟩,⟨⟨(R u1 Z823 1),Z5344,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2825,(R Z6978 u108 108),Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4579 u42 42) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1073 u93 93),Z5488,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2023 71),Z6056,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),(R (R Z7510 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4863 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1227 84),(R (R Z5586 u93 93) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2299 46),(R Z6368 u31 31),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3388,(R (R Z7759 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z5273 u42 42) u106 106),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5704 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2541 121),(R (R (R Z6696 u52 52) u108 108) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨Z883,(R (R Z5373 u42 42) u106 106),Z883,Z883⟩,⟨(R Z1762 u106 106),Z5804,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2852,Z7047,Z2852,Z2852⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4332 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5416 u127 127),Z917,Z917⟩,⟨Z1833,(R Z5846 u127 127),Z1833,Z1833⟩,⟨Z2914,(R Z7192 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R Z296 u102 102),Z4716,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1125,(R Z5519 u93 93),Z1125,Z1125⟩,⟨(R Z2079 u102 102),Z6172,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3201 126),(R (R Z7601 u31 31) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4901,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5614 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2407,Z6484,Z2407,Z2407⟩,⟨Z3493,(R (R (R Z7851 u52 52) u108 108) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5304,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5750 u102 102),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6842 u28 28),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4432 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z5439,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u102 102),(R Z5872 u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2953 121),(R Z7283 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4806,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,⟨(R Z3315 u127 127),(R (R Z7656 u31 31) u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z543 u67 67),(R Z5221 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1372,(R Z5646 u127 127),Z1372,Z1372⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6552 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3546⟩,⟨⟨(R u78 Z797 78),(R Z5326 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1656,(R (R Z5766 u42 42) u106 106),Z1656,Z1656⟩,⟨Z2766,Z6911,Z2766,Z2766⟩,Z3837⟩⟩,⟨⟨⟨Z87,(R (R Z4560 u42 42) u106 106),Z87,Z87⟩,⟨Z1032,(R (R Z5469 u42 42) u106 106),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6008,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R Z7447 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4832,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),(R Z5570 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2252,(R Z6316 u31 31),Z2252,Z2252⟩,⟨Z3352,(R (R Z7733 u28 28) u31 31),Z3352,Z3352⟩⟩,⟨⟨Z575,Z5250,Z575,Z575⟩,⟨(R u84 Z1425 84),(R (R Z5668 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6622 u52 52) u116 116),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3596⟩,⟨⟨(R u65 Z840 65),Z5349,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1712,Z1712⟩,⟨Z2831,(R Z6988 u108 108),Z2831,Z2831⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4584 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5498 u127 127),Z1077,Z1077⟩,⟨Z2038,(R Z6068 u31 31),Z2038,Z2038⟩,⟨(R Z3069 u127 127),(R (R Z7520 u52 52) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5590,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2308,(R (R Z6396 u52 52) u116 116),Z2308,Z2308⟩,⟨Z3417,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z620 u14 14),Z5277,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z5709 u42 42) u102 102) u106 106),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2548 121),Z6725,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3706⟩,⟨⟨Z889,(R (R Z5377 u42 42) u106 106),Z889,Z889⟩,⟨(R u99 Z1793 99),(R Z5815 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2863,(R (R Z7080 u52 52) u116 116),Z2863,Z2863⟩,Z4205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5421 u42 42) u93 93) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1848 99),Z5853,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2928,Z7221,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z314 7),(R Z4770 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5525 u93 93),Z1129,Z1129⟩,⟨Z2083,Z6192,Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z7620,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z497,Z5196,Z497,Z497⟩,⟨Z1328,Z5621,Z1328,Z1328⟩,⟨Z2413,(R Z6500 u31 31),Z2413,Z2413⟩,Z3501⟩,⟨⟨(R u7 Z716 7),(R Z5309 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,(R (R Z5754 u42 42) u106 106),Z1634,Z1634⟩,⟨(R u99 Z2655 99),(R (R Z6852 u31 31) u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4469 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),(R (R Z5444 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z5970,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z7301,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4812 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,(R Z6256 u28 28),Z2212,Z2212⟩,⟨Z3320,(R Z7674 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z547,(R Z5230 u93 93),Z547,Z547⟩,⟨Z1379,Z5650,Z1379,Z1379⟩,⟨(R u46 Z2455 46),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3566⟩,⟨⟨Z801,(R (R (R Z5330 u42 42) u93 93) u106 106),Z801,Z801⟩,⟨(R u1 Z1666 1),(R (R Z5770 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2771,(R Z6950 u31 31),Z2771,Z2771⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R (R Z4565 u42 42) u106 106),Z141,Z141⟩,⟨Z1046,Z5473,Z1046,Z1046⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6016 u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3029 57),(R Z7475 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z386,(R (R Z4839 u42 42) u106 106),Z386,Z386⟩,⟨Z1217,(R Z5577 u93 93),Z1217,Z1217⟩,⟨Z2262,(R Z6336 u108 108),Z2262,Z2262⟩,⟨Z3359,(R (R (R (R Z7739 u28 28) u31 31) u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z583,(R Z5261 u102 102),Z583,Z583⟩,⟨(R u84 Z1429 84),Z5673,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),(R (R Z6668 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨(R u65 Z854 65),Z5355,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),(R (R Z5786 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2837,(R Z7003 u31 31),Z2837,Z2837⟩,Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4624,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5506,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2047,(R (R Z6094 u52 52) u116 116),Z2047,Z2047⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z7537 u31 31) u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4875 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),(R Z5599 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2336,(R Z6416 u31 31),Z2336,Z2336⟩,⟨Z3428,(R (R (R Z7785 u31 31) u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z679 78),Z5283,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1541 126),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R Z6754 u28 28),Z2560,Z2560⟩,Z3726⟩,⟨⟨Z897,(R (R (R Z5381 u42 42) u106 106) u127 127),Z897,Z897⟩,⟨(R u99 Z1799 99),Z5820,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2874,(R Z7119 u31 31),Z2874,Z2874⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4393 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R Z5427 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,(R Z5862 u127 127),Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z7251 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4778,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),Z6212,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7633 u28 28),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z514,Z5200,Z514,Z514⟩,⟨Z1339,Z5628,Z1339,Z1339⟩,⟨Z2420,Z6524,Z2420,Z2420⟩,Z3519⟩,⟨⟨Z764,Z5314,Z764,Z764⟩,⟨Z1640,(R (R Z5758 u42 42) u106 106),Z1640,Z1640⟩,⟨(R Z2661 u116 116),Z6869,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4500,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5461 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,Z5988,Z1931,Z1931⟩,⟨(R u121 Z2961 121),Z7347,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4818 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,(R Z5553 u93 93),Z1196,Z1196⟩,⟨(R u99 Z2232 99),Z6284,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3325,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z553,Z5235,Z553,Z553⟩,⟨Z1389,(R Z5659 u102 102),Z1389,Z1389⟩,⟨(R u46 Z2465 46),(R (R Z6588 u31 31) u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3574⟩,⟨⟨(R Z809 u79 79),(R Z5338 u93 93),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5774 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2809 126),Z6965,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3862⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4571 u42 42) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1056,Z5482,Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z6044,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z7502 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4859 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R Z5582 u93 93),Z1222,Z1222⟩,⟨(R Z2268 u42 42),Z6354,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3382,(R (R Z7755 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z593,(R (R Z5269 u42 42) u106 106),Z593,Z593⟩,⟨(R u84 Z1434 84),Z5698,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2521 57),(R (R Z6682 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3632⟩,⟨⟨Z871,(R (R (R Z5363 u42 42) u102 102) u106 106),Z871,Z871⟩,⟨Z1754,Z5792,Z1754,Z1754⟩,⟨Z2842,(R Z7023 u108 108),Z2842,Z2842⟩,Z4025⟩⟩,⟨⟨⟨Z247,(R Z4648 u127 127),Z247,Z247⟩,⟨Z1105,(R (R Z5510 u93 93) u102 102),Z1105,Z1105⟩,⟨Z2062,Z6110,Z2062,Z2062⟩,⟨(R (R Z3121 u108 108) u116 116),Z7556,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z454,(R Z4888 u127 127),Z454,Z454⟩,⟨(R u121 Z1271 121),(R Z5605 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u110 110),(R (R Z6442 u52 52) u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3446,(R (R Z7810 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z689 78),Z5287,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5726 u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2607 u116 116),(R Z6783 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3756⟩,⟨⟨(R u84 Z903 84),Z5391,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5826,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2878,(R (R Z7141 u31 31) u108 108),Z2878,Z2878⟩,Z4241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4276 u42 42) u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,(R Z5411 u127 127),Z909,Z909⟩,⟨Z1818,(R Z5836 u127 127),Z1818,Z1818⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7161 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4672 u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1121,(R Z5516 u93 93),Z1121,Z1121⟩,⟨Z2076,Z6148,Z2076,Z2076⟩,⟨(R u126 Z3197 126),(R Z7591 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4897 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1296,(R (R Z5611 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2402,(R Z6460 u31 31),Z2402,Z2402⟩,⟨Z3472,(R Z7839 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5299,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5741 u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2613,Z6823,Z2613,Z2613⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4420 u93 93) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u67 67),(R (R Z5433 u42 42) u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1911,(R Z5868 u127 127),Z1911,Z1911⟩,⟨(R u121 Z2950 121),Z7278,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4789 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3304 126),(R Z7646 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z535,Z5214,Z535,Z535⟩,⟨(R (R Z1364 u28 28) u31 31),Z5639,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2438,(R Z6540 u28 28),Z2438,Z2438⟩,Z3528⟩,⟨⟨Z783,Z5322,Z783,Z783⟩,⟨Z1653,(R (R Z5763 u42 42) u106 106),Z1653,Z1653⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6876 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4553 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5466 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5998,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7405,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4825 u93 93) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1204 u20 20),(R Z5563 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2249,Z6304,Z2249,Z2249⟩,⟨Z3339,(R Z7719 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z564,Z5245,Z564,Z564⟩,⟨Z1421,(R (R Z5665 u42 42) u106 106),Z1421,Z1421⟩,⟨Z2500,(R Z6600 u31 31),Z2500,Z2500⟩,Z3591⟩,⟨⟨(R u1 Z825 1),Z5345,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5779 u42 42) u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2826,(R (R Z6980 u52 52) u116 116),Z2826,Z2826⟩,Z3880⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4580 u42 42) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1074 u93 93),Z5492,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2030,Z6058,Z2030,Z2030⟩,⟨(R u121 Z3058 121),(R Z7513 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4864 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,(R Z5587 u102 102),Z1228,Z1228⟩,⟨(R u46 Z2300 46),Z6370,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3412,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5274 u42 42) u106 106),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1443,Z5705,Z1443,Z1443⟩,⟨(R u121 Z2542 121),(R (R Z6702 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨Z884,(R (R Z5374 u42 42) u106 106),Z884,Z884⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5810 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2854,(R (R Z7051 u52 52) u116 116),Z2854,Z2854⟩,(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R Z5417 u127 127),Z932,Z932⟩,⟨Z1836,Z5850,Z1836,Z1836⟩,⟨(R Z2925 u116 116),Z7196,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4724,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1126,(R (R Z5520 u93 93) u127 127),Z1126,Z1126⟩,⟨(R Z2080 u102 102),Z6174,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3203 126),(R (R (R Z7603 u31 31) u52 52) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4903 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1316,(R (R Z5615 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2409,(R (R Z6486 u52 52) u116 116),Z2409,Z2409⟩,Z3495⟩,⟨⟨(R u7 Z707 7),Z5305,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5751 u102 102) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2635 u52 52),(R (R Z6844 u28 28) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4436,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),Z5441,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1921 u102 102),Z5962,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2954 121),(R (R (R Z7288 u52 52) u108 108) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4807,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2190,Z6244,Z2190,Z2190⟩,⟨Z3317,(R Z7659 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5223 u93 93),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1373,Z5647,Z1373,Z1373⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6556 u28 28) u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3547⟩,⟨⟨(R u78 Z798 78),(R Z5327 u93 93),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1657,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1657,Z1657⟩,⟨Z2767,(R Z6913 u108 108),Z2767,Z2767⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4561 u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R (R Z5470 u42 42) u106 106),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6010,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R (R Z7449 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4833,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z5571 u93 93) u127 127),Z1210,Z1210⟩,⟨Z2259,Z6328,Z2259,Z2259⟩,⟨Z3353,(R (R Z7735 u28 28) u31 31),Z3353,Z3353⟩⟩,⟨⟨Z577,Z5253,Z577,Z577⟩,⟨Z1426,(R (R Z5669 u42 42) u106 106),Z1426,Z1426⟩,⟨(R Z2504 u110 110),Z6656,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3613⟩,⟨⟨(R u65 Z843 65),(R Z5351 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,(R (R Z5783 u42 42) u106 106),Z1715,Z1715⟩,⟨Z2833,(R (R Z6990 u52 52) u116 116),Z2833,Z2833⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5501,Z1079,Z1079⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨Z3071,(R Z7525 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4869,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5591,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z6404,Z2310,Z2310⟩,⟨Z3422,(R (R Z7772 u31 31) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z621 u14 14),Z5279,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z5710 u42 42) u102 102) u106 106),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2550 121),(R Z6739 u31 31),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3716⟩,⟨⟨(R u84 Z891 84),(R (R Z5378 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1794 99),(R Z5816 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2864,Z7089,Z2864,Z2864⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4368 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R Z5423 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1851 99),Z5857,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2929 u116 116),Z7232,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4771,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5527 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R Z6194 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7621 u52 52) u116 116),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z499,(R Z5197 u102 102),Z499,Z499⟩,⟨Z1336,(R Z5624 u127 127),Z1336,Z1336⟩,⟨Z2415,Z6512,Z2415,Z2415⟩,Z3503⟩,⟨⟨(R u7 Z720 7),Z5310,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z5755 u42 42) u106 106),Z1637,Z1637⟩,⟨(R u99 Z2656 99),(R (R (R Z6854 u31 31) u52 52) u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4473 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),Z5452,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u46 Z1926 46),Z5972,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2958 121),Z7314,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4815 u93 93) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1182,Z1182⟩,⟨(R Z2213 u35 35),(R Z6260 u31 31),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3321,(R (R Z7676 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z548,(R Z5231 u93 93),Z548,Z548⟩,⟨Z1384,(R Z5651 u127 127),Z1384,Z1384⟩,⟨(R u46 Z2458 46),(R Z6572 u31 31),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3568⟩,⟨⟨Z802,(R Z5332 u93 93),Z802,Z802⟩,⟨(R u1 Z1668 1),(R (R Z5771 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2800 126),Z6953,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3859⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4567 u42 42) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1049,Z5476,Z1049,Z1049⟩,⟨(R u71 Z2012 71),Z6020,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z7476,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z387,Z4840,Z387,Z387⟩,⟨(R u84 Z1219 84),(R Z5578 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2263 u42 42),Z6340,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3373,(R Z7742 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z584,(R Z5266 u102 102),Z584,Z584⟩,⟨(R u84 Z1431 84),Z5689,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2512 57),Z6672,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3617⟩,⟨⟨(R u65 Z856 65),Z5356,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1735,Z1735⟩,⟨Z2838,(R (R Z7005 u31 31) u108 108),Z2838,Z2838⟩,(R (R Z4009 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4633,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5507 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,(R (R Z6096 u52 52) u116 116),Z2052,Z2052⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7552,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4883,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),(R Z5600 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2342 u110 110),Z6428,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3441,(R (R Z7787 u31 31) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z680 78),(R Z5284 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6758,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3729⟩,⟨⟨Z899,Z5387,Z899,Z899⟩,⟨(R u99 Z1803 99),(R Z5822 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2875 u127 127),Z7122,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4395 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),(R Z5429 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1874,Z5864,Z1874,Z1874⟩,⟨(R u57 Z2946 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4780,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R Z5534 u93 93) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2105 u42 42),Z6216,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7634 u31 31),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z515,Z5205,Z515,Z515⟩,⟨Z1340,Z5632,Z1340,Z1340⟩,⟨Z2423,(R (R Z6526 u52 52) u116 116),Z2423,Z2423⟩,Z3521⟩,⟨⟨Z775,Z5315,Z775,Z775⟩,⟨Z1641,(R (R Z5759 u42 42) u106 106),Z1641,Z1641⟩,⟨Z2719,(R Z6870 u108 108),Z2719,Z2719⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4512 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5462 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u46 Z1935 46),(R Z5990 u28 28),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2962 121),(R Z7356 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4819 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R (R Z5558 u93 93) u127 127),Z1197,Z1197⟩,⟨(R u99 Z2233 99),(R (R Z6286 u52 52) u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3326,(R (R Z7701 u31 31) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z555,(R (R Z5237 u42 42) u106 106),Z555,Z555⟩,⟨Z1390,(R Z5661 u102 102),Z1390,Z1390⟩,⟨(R u46 Z2467 46),(R Z6592 u31 31),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3575⟩,⟨⟨Z811,Z5340,Z811,Z811⟩,⟨(R u65 Z1694 65),(R (R Z5775 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2813 126),(R Z6972 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3864⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4572 u42 42) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1062,Z5483,Z1062,Z1062⟩,⟨(R u71 Z2019 71),Z6046,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R Z7503 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4860 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R (R Z5583 u93 93) u127 127),Z1223,Z1223⟩,⟨Z2295,Z6356,Z2295,Z2295⟩,⟨Z3384,(R Z7756 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z5270 u42 42) u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1435 84),Z5699,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2522 57),(R (R Z6684 u52 52) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩,⟨⟨Z873,(R Z5365 u102 102),Z873,Z873⟩,⟨(R (R Z1759 u102 102) u106 106),Z5793,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2843,(R (R Z7025 u52 52) u116 116),Z2843,Z2843⟩,Z4028⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4649,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1108,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1108,Z1108⟩,⟨Z2064,Z6112,Z2064,Z2064⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7562 u52 52) u108 108) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z461 u14 14),Z4891,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),(R (R Z5607 u102 102) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6444 u52 52) u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3447,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z690 78),Z5288,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1584,(R Z5728 u102 102),Z1584,Z1584⟩,⟨(R Z2608 u116 116),Z6787,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3763⟩,⟨⟨(R u84 Z904 84),Z5392,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5828,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2888,Z7146,Z2888,Z2888⟩,Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29890 ok29890)
