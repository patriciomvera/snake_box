import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s16938 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008911876761583680) (lf 90117) (lf 90117)) (lf 12819226795) (lf 974951) (lf 6641602569237720039448)) (node (node (lf 3288473609) (lf 136347495727194) (lf 3288473609) (lf 3288473609)) (lf 516151) (lf 3162395) (lf 819740898920677404)) (node (node (lf 1302559) (lf 10066984982) (lf 1302559) (lf 1302559)) (lf 14966972615) (lf 3490139) (lf 1008900880974020652)) (node (node (lf 12148121765) (lf 1900632) (lf 12148121765) (lf 12148121765)) (lf 7181492323) (lf 1080958477897957420) (lf 8855446060660679245876))) (node (node (node (lf 319495) (lf 131948912230472) (lf 319495) (lf 319495)) (lf 16174686381) (lf 2105581) (lf 819738700836945944)) (node (node (lf 29139004465171) (lf 1117024657037197418) (lf 29139004465171) (lf 29139004465171)) (lf 106115691421857) (lf 3326247) (lf 1008892084880998428)) (node (node (lf 12819095707) (lf 108862389141536) (lf 12819095707) (lf 12819095707)) (lf 66526963769431) (lf 3457387) (lf 1008900881242652716)) (node (lf 11879620745) (lf 136905372803303) (lf 100062269456391) (lf 8486367065097252634678))) (node (node (node (lf 614411) (lf 136347495727176) (lf 614411) (lf 614411)) (lf 12617949348) (lf 3195139) (lf 1008889885857857560)) (node (node (lf 48929945346069) (lf 855758701360300040) (lf 48929945346069) (lf 48929945346069)) (lf 56630687899719) (lf 3408183) (lf 1008892085149630492)) (node (node (lf 87046201075363972919787536) (lf 11140792358) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 191321466421276) (lf 3539321) (lf 819754094939258932)) (node (lf 95668988559498) (lf 7584211051) (lf 5771952139) (lf 1008906378800791606))) (node (node (node (lf 1187979) (lf 1117015860944044118) (lf 1187979) (lf 1187979)) (lf 172627486654490) (lf 3195149) (lf 6715389547731715719196)) (node (node (lf 10604470410) (lf 108861046964236) (lf 10604470410) (lf 10604470410)) (lf 1663117) (lf 3162439) (lf 8486313016404165951532)) (node (node (lf 2617548835) (lf 12751339582) (lf 2617548835) (lf 2617548835)) (lf 6510338081) (lf 819740903416971292) (lf 98963160629300)) (node (lf 8707709976289488437388) (lf 62129856716849) (lf 1117015862219309152) (lf 1116998268757803072)))) (node (node (node (node (lf 286739) (lf 105560230625344) (lf 286739) (lf 286739)) (lf 1450033) (lf 7986798647) (lf 774702705905336344)) (node (node (lf 5436219409) (lf 1035951066443448416) (lf 5436219409) (lf 5436219409)) (lf 864796144030826654) (lf 3211553) (lf 819740900799725596)) (node (node (lf 6375612447) (lf 93468823470106) (lf 6375612447) (lf 6375612447)) (lf 62128917192777) (lf 3514795) (lf 1080958476085690412)) (node (node (lf 10847144907794593103878) (lf 891817185193279550) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 195719848542244) (lf 98962757812235) (lf 1080962874132430900))) (node (node (node (lf 1368199) (lf 126450683035720) (lf 1368199) (lf 1368199)) (lf 132504104607889) (lf 7449862207) (lf 864774696171208728)) (node (node (lf 47832447000599) (lf 9126969352) (lf 47832447000599) (lf 47832447000599)) (lf 106115557105825) (lf 3391789) (lf 1116978477548503068)) (node (node (lf 14966841503) (lf 7453340377673756033056) (lf 14966841503) (lf 14966841503)) (lf 66526426882073) (lf 3408241) (lf 9150593961442522431532)) (node (lf 96768164659336) (lf 136355549880550) (lf 105562445103168) (lf 100061598515254))) (node (node (node (lf 1663115) (lf 136347495776328) (lf 1663115) (lf 1663115)) (lf 11437260579116744491030) (lf 3318163) (lf 83569595334680)) (node (node (lf 18143619751945) (lf 999873890375827464) (lf 18143619751945) (lf 18143619751945)) (lf 15436669062) (lf 3391803) (lf 9150593952646429409308)) (node (node (lf 123705863938201) (lf 104465013653546) (lf 123705863938201) (lf 123705863938201)) (lf 6510338135) (lf 3359103) (lf 864790089333997620)) (node (lf 24741897609229) (lf 7584211023) (lf 136348770959432) (lf 1035927976699265078))) (node (node (node (lf 1302667) (lf 136347495727190) (lf 1302667) (lf 1302667)) (lf 12953559197) (lf 3211535) (lf 774704903854850076)) (node (node (lf 15944730714125) (lf 855760900920426508) (lf 15944730714125) (lf 15944730714125)) (lf 5436465227) (lf 3342663) (lf 819749695013699628)) (node (node (lf 11476967587) (lf 13288210502) (lf 11476967587) (lf 11476967587)) (lf 6510223393) (lf 85767946993671) (lf 98962758090804)) (node (lf 4228259887) (lf 1153054011731837160) (lf 131950724382820) (lf 1035933474257289280)))) (node (node (node (node (lf 872488965) (lf 9150620994035402981440) (lf 872488965) (lf 872488965)) (lf 62126769446929) (lf 25233924214) (lf 810731501582188568)) (node (node (lf 10805715081) (lf 9150621011627589025888) (lf 10805715081) (lf 10805715081)) (lf 864796144030826654) (lf 3178789) (lf 864776895194464284)) (node (node (lf 4228112407) (lf 8781415875692177211418) (lf 4228112407) (lf 4228112407)) (lf 52232775721031) (lf 3457381) (lf 1035922479141011500)) (node (node (lf 15503515811) (lf 999907975236288582) (lf 15503515811) (lf 15503515811)) (lf 61029808136231) (lf 98965107064884) (lf 9150620987438333214772))) (node (node (node (lf 79791760533807327459983364) (lf 123152013983816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 450611) (lf 17249018097) (lf 9150449835259330035736)) (node (node (lf 84023517546408279848181766) (lf 6493992579054663139336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1153027620231151776) (lf 3244337) (lf 1035913683047989276)) (node (node (lf 35736342732825) (lf 11006574628) (lf 35736342732825) (lf 35736342732825)) (lf 66526426767385) (lf 3391859) (lf 1035922479409578028)) (node (lf 1400875) (lf 1630363545428901930) (lf 105562445217856) (lf 1008906378532274230))) (node (node (node (lf 9887652990688889487364) (lf 126450683035734) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 11437512784544503480342) (lf 3547567) (lf 1008889886529028120)) (node (node (lf 88520954929289) (lf 6272586616372495335436) (lf 88520954929289) (lf 88520954929289)) (lf 48933166964745) (lf 3522875) (lf 1035913683316555804)) (node (node (lf 123708011454617) (lf 11409227818) (lf 123708011454617) (lf 123708011454617)) (lf 123160269275294) (lf 3473791) (lf 8486367063997741006900)) (node (lf 1351106279510409228) (lf 7449960495) (lf 123151745499147) (lf 9150620988537844842550))) (node (node (node (lf 1695919) (lf 123152013983834) (lf 1695919) (lf 1695919)) (lf 1564735) (lf 3326223) (lf 8855211860285916020764)) (node (node (lf 2214830101) (lf 13288128532) (lf 2214830101) (lf 2214830101)) (lf 5302214727) (lf 3178833) (lf 864785691287486508)) (node (node (lf 29140078338083) (lf 130855172161606) (lf 29140078338083) (lf 29140078338083)) (lf 15101313184) (lf 85771235967004) (lf 98962758123572)) (node (lf 7449468971) (lf 974947) (lf 131950724382826) (lf 1008911876090445888)))) (node (node (node (node (lf 2483134469) (lf 123151745466440) (lf 2483134469) (lf 2483134469)) (lf 12953460911) (lf 17181909224) (lf 8486313005409049673752)) (node (node (lf 1543675923) (lf 131948912394340) (lf 1543675923) (lf 1543675923)) (lf 175926223028272) (lf 3211559) (lf 864776897073512476)) (node (node (lf 10805829783) (lf 15570518042) (lf 10805829783) (lf 10805829783)) (lf 12618104422856315822150) (lf 3424615) (lf 94564711612460)) (node (node (lf 8486322024707295297670) (lf 122052099637328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 131407277777095) (lf 864791193341919286) (lf 864791188845625398))) (node (node (node (lf 83572548509830) (lf 1117015860944044104) (lf 83572548509830) (lf 83572548509830)) (lf 169328347856916) (lf 17248952513) (lf 1035911484024619032)) (node (node (lf 100066162565254) (lf 9127460872) (lf 100066162565254) (lf 100066162565254)) (lf 5033746499) (lf 3424565) (lf 85768618590236)) (node (node (lf 53330676293657) (lf 104464745218086) (lf 53330676293657) (lf 53330676293657)) (lf 1558297154224209946) (lf 3424633) (lf 9150666019036560490540)) (node (lf 96218878664867) (lf 16175177901) (lf 1080969473014235200) (lf 1008906378532306998))) (node (node (node (lf 139275) (lf 123152013983830) (lf 139275) (lf 139275)) (lf 12282282134) (lf 3227913) (lf 1080947480969642008)) (node (node (lf 1269787) (lf 91268860657676) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 3440961) (lf 7084360466799689891884)) (node (node (lf 8265006124671624773776) (lf 11811881008) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14966964382) (lf 83571943997464) (lf 98961818452020)) (node (lf 8707709976289488486564) (lf 131957436039342) (lf 136348770959450) (lf 1008911876090298432))) (node (node (node (lf 2214731789) (lf 1117015860944044122) (lf 2214731789) (lf 2214731789)) (lf 35738356211759) (lf 3162391) (lf 8264952078723155656732)) (node (node (lf 103364831715482) (lf 104459510726676) (lf 103364831715482) (lf 103364831715482)) (lf 7449862223) (lf 3342673) (lf 8855301941074556616748)) (node (node (lf 55528894275589) (lf 14898937936) (lf 55528894275589) (lf 55528894275589)) (lf 6913040483) (lf 94567328858156) (lf 1116991671688183860)) (node (lf 11879702699) (lf 991351) (lf 702645109585575960) (lf 1080969471202115648))))) (node (node (node (node (node (lf 155653) (lf 8855446067257749012544) (lf 155653) (lf 155653)) (lf 16040452267) (lf 974935) (lf 774702703623634968)) (node (node (lf 5435957257) (lf 1117019159478976602) (lf 5435957257) (lf 5435957257)) (lf 516143) (lf 3195163) (lf 819740899860201500)) (node (node (lf 2214846491) (lf 10067050518) (lf 2214846491) (lf 2214846491)) (lf 16040714439) (lf 3178845) (lf 94564711465004)) (node (node (lf 98967590576290) (lf 15972810840) (lf 98967590576290) (lf 98967590576290)) (lf 7181459523) (lf 1116987273641295883) (lf 9150593965840568942644))) (node (node (node (lf 581639) (lf 136347495612488) (lf 581639) (lf 581639)) (lf 132504104607917) (lf 2105533) (lf 819738701776470040)) (node (node (lf 29139004497941) (lf 6051162634893771505672) (lf 29139004497941) (lf 29139004497941)) (lf 106115691323553) (lf 3195179) (lf 85768618442780)) (node (node (lf 14966579355) (lf 10738073632) (lf 14966579355) (lf 14966579355)) (lf 53332287348761) (lf 3539307) (lf 8486511174787770613804)) (node (lf 15637815461) (lf 16175145191) (lf 100062269456395) (lf 864791191127326774))) (node (node (node (lf 1155211) (lf 126450951569480) (lf 1155211) (lf 1155211)) (lf 12617949348) (lf 3219847) (lf 83569595301912)) (node (node (lf 18143619768329) (lf 855758701897170952) (lf 18143619768329) (lf 18143619768329)) (lf 98530627489893313900199942) (lf 3424567) (lf 8486511165991677591580)) (node (node (lf 87046201075363972785569808) (lf 122056931524646) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 1826911) (lf 3187075) (lf 8486322028001467220020)) (node (lf 1417261) (lf 62129856929871) (lf 9328869448) (lf 1008906379203444790))) (node (node (node (lf 1302673) (lf 126450683117654) (lf 1302673) (lf 1302673)) (lf 172626681348122) (lf 3244301) (lf 7084324429206577840156)) (node (node (lf 1286173) (lf 9395896332) (lf 1286173) (lf 1286173)) (lf 1941645) (lf 3211591) (lf 8855247897879028072492)) (node (node (lf 2885984291) (lf 12751405118) (lf 2885984291) (lf 2885984291)) (lf 53332690018385) (lf 864776894657298443) (lf 1080962874132201524)) (node (lf 1433647) (lf 202317723713616) (lf 126450683117579) (lf 105559156768832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080969471202197568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35737416622125) (lf 7986667575) (lf 9150359763266782461976)) (node (node (lf 9731940489) (lf 123152416669792) (lf 9731940489) (lf 9731940489)) (lf 105565935550638) (lf 3244321) (lf 8486322014807327686684)) (node (node (lf 2080595991) (lf 765696604417376282) (lf 2080595991) (lf 2080595991)) (lf 12396644407632502259728) (lf 3375461) (lf 1116987273641525292)) (node (node (lf 10847144912193109417990) (lf 891817185730150462) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 195719848542244) (lf 98965375451188) (lf 1116991671688265780))) (node (node (node (lf 1630343) (lf 7114276936) (lf 1630343) (lf 1630343)) (lf 8855301943827497320592) (lf 210014640652382) (lf 864774698050256920)) (node (node (lf 84022336846697872777953286) (lf 82472499068936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 141300197630113) (lf 3457325) (lf 85767947468828)) (node (node (lf 1318945) (lf 91270471270436) (lf 1318945) (lf 1318945)) (lf 66526963769417) (lf 3457393) (lf 1035922479141126188)) (node (lf 127555161342116) (lf 61030076604459) (lf 105559156588555) (lf 1008906378532159542))) (node (node (node (lf 1155085) (lf 1117024657037197384) (lf 1155085) (lf 1155085)) (lf 11437512784544503578662) (lf 3350935) (lf 83569997987864)) (node (node (lf 48930482233365) (lf 127552476282888) (lf 48930482233365) (lf 48930482233365)) (lf 126457663250566) (lf 3440955) (lf 85769021325340)) (node (node (lf 106113677893777) (lf 108863060230186) (lf 106113677893777) (lf 106113677893777)) (lf 6376087639) (lf 3383707) (lf 864790090273521716)) (node (lf 26941055082509) (lf 7584210991) (lf 9328869462) (lf 100062672486454))) (node (node (node (lf 1433739) (lf 126450951569494) (lf 1433739) (lf 1433739)) (lf 12685058221) (lf 3244303) (lf 8264916049926136627228)) (node (node (lf 1946378261) (lf 10066509844) (lf 1946378261) (lf 1946378261)) (lf 5436465223) (lf 3457353) (lf 8264961094718503436332)) (node (node (lf 11476983971) (lf 13288276038) (lf 11476983971) (lf 11476983971)) (lf 53332287299617) (lf 85767946993675) (lf 1035926877187522612)) (node (lf 7449485359) (lf 9445818464107210014896) (lf 136347495727115) (lf 105560230510656)))) (node (node (node (node (lf 1409359877) (lf 1116998268758081600) (lf 1409359877) (lf 1409359877)) (lf 11215908654132681342992) (lf 206716307161176) (lf 810731501850624024)) (node (node (lf 11879456905) (lf 1117015860944126048) (lf 11879456905) (lf 11879456905)) (lf 105015575691422) (lf 3195173) (lf 864776896133988380)) (node (node (lf 6375596055) (lf 111061009776666) (lf 6375596055) (lf 6375596055)) (lf 52232775720983) (lf 3539301) (lf 94565114232876)) (node (node (lf 12282355879) (lf 127556637032518) (lf 12282355879) (lf 12282355879)) (lf 13208400242012121219142) (lf 98963160465419) (lf 1080962874132480052))) (node (node (node (lf 9740205138888510980100) (lf 1035951066443415624) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1482805) (lf 17249018081) (lf 83568655663128)) (node (node (lf 100615985504407) (lf 91268592222216) (lf 100615985504407) (lf 100615985504407)) (lf 9445602264933595480224) (lf 3309873) (lf 85769021210652)) (node (node (lf 53328528777241) (lf 15570599972) (lf 53328528777241) (lf 53328528777241)) (lf 6376087627) (lf 3252619) (lf 9150620983040286703660)) (node (lf 7181017131) (lf 1630361895557480490) (lf 105560230330375) (lf 100062269718582))) (node (node (node (lf 11611021453) (lf 7114276950) (lf 11611021453) (lf 11611021453)) (lf 105015642742935) (lf 3383707) (lf 9150593950447406153752)) (node (node (lf 10268885128) (lf 7010456379322219577356) (lf 10268885128) (lf 10268885128)) (lf 48933703852041) (lf 3350935) (lf 9150620974244193681436)) (node (node (lf 123708011454609) (lf 15570649130) (lf 123708011454609) (lf 123708011454609)) (lf 15034212510) (lf 3539327) (lf 864790091615698996)) (node (lf 97318390292621) (lf 131957436235982) (lf 123154631229530) (lf 1080963973644107830))) (node (node (node (lf 7600842271574581133446) (lf 1035951066443415642) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 4362592311) (lf 3178773) (lf 9150359765465805717532)) (node (node (lf 1946329101) (lf 655380) (lf 1946329101) (lf 1946329101)) (lf 6375989323) (lf 3211601) (lf 864785692227010604)) (node (node (lf 55528894275619) (lf 13556645962) (lf 55528894275619) (lf 55528894275619)) (lf 140752589668512) (lf 1116978478823964700) (lf 1035926877187555380)) (node (lf 4228243495) (lf 974899) (lf 136347495776267) (lf 105559827890240)))) (node (node (node (node (lf 2483200005) (lf 6711590984) (lf 2483200005) (lf 2483200005)) (lf 132504104607919) (lf 2097401) (lf 8855247886883911794712)) (node (node (lf 1812111379) (lf 136347495776356) (lf 1812111379) (lf 1812111379)) (lf 175926223028256) (lf 3227943) (lf 864776897476165660)) (node (node (lf 12819112095) (lf 7453340374375221149722) (lf 12819112095) (lf 12819112095)) (lf 12618104422856315822102) (lf 3457383) (lf 94565114265644)) (node (node (lf 11879637157) (lf 15569977424) (lf 11879637157) (lf 11879637157)) (lf 130857454854310) (lf 100061598367755) (lf 864791189785149494))) (node (node (node (lf 106507) (lf 126450683117640) (lf 106507) (lf 106507)) (lf 12617949348) (lf 17248821441) (lf 83569997840408)) (node (node (lf 1253401) (lf 9127526408) (lf 1253401) (lf 1253401)) (lf 1630279) (lf 3473717) (lf 85769021243420)) (node (node (lf 87045020344130017658339344) (lf 108862791794726) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 794715) (lf 3449251) (lf 819754093060210740)) (node (lf 783720904639398026) (lf 1941677) (lf 1116998268757737483) (lf 100062269751350))) (node (node (node (lf 253969) (lf 1035951066443415638) (lf 253969) (lf 253969)) (lf 4228210715) (lf 3260681) (lf 1116976278525476888)) (node (node (lf 6107144219) (lf 7010528436916257636364) (lf 6107144219) (lf 6107144219)) (lf 12175256455500754599946) (lf 3473729) (lf 810742495758942252)) (node (node (lf 8265006124671624741008) (lf 130853695766576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1843297) (lf 83572212580376) (lf 98962086887476)) (node (lf 8707655931444491223180) (lf 1080995317645164718) (lf 123152416636939) (lf 105559827742784))) (node (node (node (lf 3288473613) (lf 126450683117658) (lf 3288473613) (lf 3288473613)) (lf 35738356211743) (lf 3227927) (lf 810733701544968220)) (node (node (lf 846764701413228684) (lf 87970996813846) (lf 846764701413228684) (lf 846764701413228684)) (lf 13893198023) (lf 3359063) (lf 9150449846254446313516)) (node (node (lf 10773348923200854310916) (lf 1900624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7181475939) (lf 1008900880973791239) (lf 1008905279289163828)) (node (lf 12819243183) (lf 8121147495) (lf 702645111464624152) (lf 1116998268757950528))))) (node (node (node (node (node (lf 286725) (lf 9150593972437638709312) (lf 286725) (lf 286725)) (lf 12819226791) (lf 974903) (lf 774702704831594520)) (node (node (lf 3288604689) (lf 136347495776346) (lf 3288604689) (lf 3288604689)) (lf 106115691372719) (lf 3277083) (lf 819740900128636956)) (node (node (lf 2214846487) (lf 122055857782806) (lf 2214846487) (lf 2214846487)) (lf 16040845519) (lf 3318163) (lf 1035922479140896812)) (node (node (lf 1368103) (lf 130856782774366) (lf 1368103) (lf 1368103)) (lf 23891583074) (lf 864790088797028363) (lf 1035926877187637300))) (node (node (node (lf 1122439) (lf 123151745499208) (lf 1122439) (lf 1122439)) (lf 12953460881) (lf 1941693) (lf 8486322012608304431128)) (node (node (lf 29138736029701) (lf 6272523563778688778248) (lf 29138736029701) (lf 29138736029701)) (lf 141300197744817) (lf 3244331) (lf 85769021095964)) (node (node (lf 12819095703) (lf 10738139168) (lf 12819095703) (lf 12819095703)) (lf 66526426882121) (lf 3285391) (lf 1008900881645305900)) (node (lf 15637717129) (lf 16712016103) (lf 100064887128118) (lf 9150449851752004452406))) (node (node (node (lf 1269899) (lf 1080990361923141704) (lf 1269899) (lf 1269899)) (lf 1499191) (lf 3252619) (lf 83569997955096)) (node (node (lf 48930482233367) (lf 8191246156226359771144) (lf 48930482233367) (lf 48930482233367)) (lf 98531217785703672605851654) (lf 3522871) (lf 1008892085552283676)) (node (node (lf 123708011454623) (lf 15570616358) (lf 123708011454623) (lf 123708011454623)) (lf 53332690034775) (lf 3219847) (lf 819754095341912116)) (node (lf 26941055131685) (lf 62129856929839) (lf 123151745351687) (lf 8855446061760190873654))) (node (node (node (lf 1433745) (lf 7114358870) (lf 1433745) (lf 1433745)) (lf 12953559221) (lf 3293453) (lf 774704902646890524)) (node (node (lf 18143888236565) (lf 9395961868) (lf 18143888236565) (lf 18143888236565)) (lf 15839346828) (lf 3227975) (lf 9150395803058917769260)) (node (node (lf 2886000675) (lf 15570812990) (lf 2886000675) (lf 2886000675)) (lf 53332690018337) (lf 85767678558219) (lf 1116991671688036404)) (node (lf 3288719403) (lf 202317723713584) (lf 7114358795) (lf 1008911876090413120)))) (node (node (node (node (lf 1335435) (lf 1116998268758032448) (lf 1335435) (lf 1335435)) (lf 62126769446959) (lf 2039929) (lf 7084360455804573614104)) (node (node (lf 10805715085) (lf 1080987063388242016) (lf 10805715085) (lf 10805715085)) (lf 105565935550622) (lf 3277089) (lf 819740901202378780)) (node (node (lf 4228112411) (lf 765696604954247194) (lf 4228112411) (lf 4228112411)) (lf 12396716473473078771728) (lf 3391845) (lf 94564040491052)) (node (node (lf 88859811120685952352403462) (lf 8191264200311683235902) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 23891583012) (lf 1035926877187244039) (lf 1035926877456089140))) (node (node (node (lf 1122313) (lf 131948912263240) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 210014640652350) (lf 8486367048604578218008)) (node (node (lf 84023517438318590189256710) (lf 87970057289736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 869299194305052832) (lf 3178801) (lf 1008892084881113116)) (node (node (lf 35736342749209) (lf 108862657576996) (lf 35736342749209) (lf 35736342749209)) (lf 53332287234073) (lf 3482023) (lf 94565114347564)) (node (lf 127555161342088) (lf 1630363545429098570) (lf 1008911876090232843) (lf 100062269603894))) (node (node (node (lf 80999653353768227677749252) (lf 123151745499222) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11437512784544503578646) (lf 3449251) (lf 1116976278525394968)) (node (node (lf 48929945329673) (lf 999873890375893000) (lf 48929945329673) (lf 48929945329673)) (lf 48933703852103) (lf 3473723) (lf 1080949679992897564)) (node (node (lf 123708011454621) (lf 111062083518506) (lf 123708011454621) (lf 123708011454621)) (lf 6376054815) (lf 3408255) (lf 864790090541957172)) (node (lf 1351106279510458380) (lf 7449960551) (lf 6711590923) (lf 1080963973644058678))) (node (node (node (lf 1433759) (lf 1080990361923141718) (lf 1433759) (lf 1433759)) (lf 12685058205) (lf 3260687) (lf 774704904525938716)) (node (node (lf 1946378253) (lf 10737680404) (lf 1946378253) (lf 1946378253)) (lf 6376005711) (lf 3195211) (lf 819749696892747820)) (node (node (lf 93469629776035) (lf 122059079008326) (lf 93469629776035) (lf 93469629776035)) (lf 12986944728738332016672) (lf 85771235835932) (lf 98963160743988)) (node (lf 3154468903) (lf 1153054011731837104) (lf 126450951569419) (lf 1080969471202082880)))) (node (node (node (node (lf 2483101701) (lf 9150666030031676768320) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795126800) (lf 25233924184) (lf 8264952076524132401176)) (node (node (lf 11879587985) (lf 9150666047623862812768) (lf 11879587985) (lf 11879587985)) (lf 1581121) (lf 3227941) (lf 864776896402423836)) (node (node (lf 6375858207) (lf 10335420442) (lf 6375858207) (lf 6375858207)) (lf 48934106488855) (lf 3359079) (lf 1116987273641639980)) (node (node (lf 15503646887) (lf 999907975236354118) (lf 15503646887) (lf 15503646887)) (lf 13208400242012121219110) (lf 98965375500340) (lf 1116991671688314932))) (node (node (node (lf 9740205143287027277830) (lf 123152416637000) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 29140480991253) (lf 17249018049) (lf 1008889885857742872)) (node (node (lf 86871620378758) (lf 6494019600652427411464) (lf 86871620378758) (lf 86871620378758)) (lf 1153027620231053472) (lf 3375413) (lf 1116978477548617756)) (node (node (lf 53330676293661) (lf 93469628776486) (lf 53330676293661) (lf 53330676293661)) (lf 6376087579) (lf 3375481) (lf 1080958476085968940)) (node (lf 7181033515) (lf 13355938164155175485482) (lf 105560230330379) (lf 1035927976699150390))) (node (node (node (lf 11611119757) (lf 131948912263254) (lf 11611119757) (lf 11611119757)) (lf 104465886920854) (lf 3178761) (lf 1035911484024848408)) (node (node (lf 87971199107208) (lf 8191048000041778364428) (lf 87971199107208) (lf 87971199107208)) (lf 1477229061188665352) (lf 3375425) (lf 1116978477548781596)) (node (node (lf 8264866511433774596240) (lf 108863462883376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 123160269275294) (lf 810731499300257799) (lf 8855301945472603127860)) (node (lf 95119232770189) (lf 131957436235950) (lf 9328951386) (lf 105558888218688))) (node (node (node (lf 1187857) (lf 123152416637018) (lf 1187857) (lf 1187857)) (lf 4362592287) (lf 3195157) (lf 6715425576528734748700)) (node (node (lf 88521223397517) (lf 720916) (lf 88521223397517) (lf 88521223397517)) (lf 6375989319) (lf 3244369) (lf 864785693166534700)) (node (node (lf 29140078338053) (lf 13556711498) (lf 29140078338053) (lf 29140078338053)) (lf 140752589668512) (lf 864785690750451723) (lf 98963160776756)) (node (lf 7449468967) (lf 811059) (lf 6346382606463792283672) (lf 1035933474257322048)))) (node (node (node (node (lf 73735) (lf 126450683002952) (lf 73735) (lf 73735)) (lf 12953460909) (lf 2040040) (lf 9150395792063801491480)) (node (node (lf 1812127763) (lf 1117019159479009382) (lf 1812127763) (lf 1812127763)) (lf 175926222913568) (lf 3260711) (lf 9150449837458353291292)) (node (node (lf 14966595743) (lf 855768597501820954) (lf 14966595743) (lf 14966595743)) (lf 12618104419557713690646) (lf 3391851) (lf 1080958476085837868)) (node (lf 15637733541) (lf 127558852591782) (lf 100064886997046) (lf 8265006136212335362102))) (node (node (node (lf 221195) (lf 7114358856) (lf 221195) (lf 221195)) (lf 1540277) (lf 3162371) (lf 1116976278525247512)) (node (node (lf 18143619768341) (lf 15570370568) (lf 18143619768341) (lf 18143619768341)) (lf 47833655337027) (lf 3522869) (lf 1080949679992815644)) (node (node (lf 87046200935750735069642768) (lf 111061815083046) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 745501) (lf 3473785) (lf 819754093999734836)) (node (lf 95669055742090) (lf 1957999) (lf 1116998270033264704) (lf 100062672404534))) (node (node (node (lf 385055) (lf 123152416637014) (lf 385055) (lf 385055)) (lf 172627486720042) (lf 3293449) (lf 1035911484293300248)) (node (node (lf 85232590831888008332066826) (lf 8191120057635816423436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12175328513094792527882) (lf 3522881) (lf 810742496966901804)) (node (node (lf 8265006124671490523280) (lf 108864402407486) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 6510338137) (lf 83572212662296) (lf 1008905279020531764)) (node (lf 8707709976289488486540) (lf 131407076245678) (lf 1080987063388209159) (lf 105560230395968))) (node (node (node (lf 5435957261) (lf 7114358874) (lf 5435957261) (lf 5435957261)) (lf 4362592311) (lf 3277079) (lf 810733701947621404)) (node (node (lf 103364630364300) (lf 91269531746326) (lf 103364630364300) (lf 103364630364300)) (lf 14966972619) (lf 3408215) (lf 94563771940908)) (node (node (lf 10773348927598900822020) (lf 15972810832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 6778806339) (lf 1008900883859898412) (lf 8486511179185817124916)) (node (lf 16040468655) (lf 8121147479) (lf 702645111867277336) (lf 1008911876358930496))))) (node (node (node (node (node (lf 286731) (lf 1035933474257403968) (lf 286731) (lf 286731)) (lf 16040583343) (lf 7986798679) (lf 774702705502683160)) (node (node (lf 5436088337) (lf 1117024657037197402) (lf 5436088337) (lf 5436088337)) (lf 106115691372703) (lf 3178785) (lf 8264961085922410414108)) (node (node (lf 4228128799) (lf 91269800181786) (lf 4228128799) (lf 4228128799)) (lf 62127843434569) (lf 3490145) (lf 94565114118188)) (node (node (lf 10846928735012479320070) (lf 15973810286) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 195719848542244) (lf 98965375369268) (lf 98963160858676))) (node (node (node (lf 1237127) (lf 6711623752) (lf 1237127) (lf 1237127)) (lf 16174817457) (lf 17181802684) (lf 819738702179123224)) (node (node (lf 10182728842672787832836) (lf 6493884492663606050824) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 141300197744801) (lf 3260715) (lf 1080949679992668188)) (node (node (lf 14966579351) (lf 122056528871456) (lf 14966579351) (lf 14966579351)) (lf 48934106505241) (lf 3375473) (lf 8855446056262632734764)) (node (lf 15637815433) (lf 16712081641) (lf 1080963975456096310) (lf 100061330079798))) (node (node (node (lf 1400971) (lf 131948912394312) (lf 1400971) (lf 1400971)) (lf 34638307581975) (lf 3293443) (lf 1116976278525362200)) (node (node (lf 48929945346057) (lf 1044943974328483848) (lf 48929945346057) (lf 48929945346057)) (lf 13826056326) (lf 3359035) (lf 8855446047466539712540)) (node (node (lf 106113677893785) (lf 130853024677926) (lf 106113677893785) (lf 106113677893785)) (lf 6510338139) (lf 3416479) (lf 8855256909476329340980)) (node (lf 26941055131661) (lf 7584211047) (lf 9328951368) (lf 9150593966940080570422))) (node (node (node (lf 1695889) (lf 131948912345174) (lf 1695889) (lf 1695889)) (lf 12953559213) (lf 3162383) (lf 774704903586414620)) (node (node (lf 2214830107) (lf 7453340366678639755276) (lf 2214830107) (lf 2214830107)) (lf 1695823) (lf 3260743) (lf 7084369473998944649260)) (node (node (lf 3422871587) (lf 111063962566726) (lf 3422871587) (lf 3422871587)) (lf 53332689952801) (lf 85771235803164) (lf 1008905279020646452)) (node (lf 3288719399) (lf 202317723467824) (lf 131948912345099) (lf 105559827857472)))) (node (node (node (node (lf 10872766598) (lf 1035933474525855808) (lf 10872766598) (lf 10872766598)) (lf 62126769446957) (lf 206716307161176) (lf 810731500642664472)) (node (node (lf 11879456909) (lf 1117015860944076896) (lf 11879456909) (lf 11879456909)) (lf 105565935485086) (lf 3326241) (lf 9150404801462079504412)) (node (node (lf 6375596059) (lf 8191120065332397817882) (lf 6375596059) (lf 6375596059)) (lf 101553901350691461298454544) (lf 3424613) (lf 94564711579692)) (node (node (lf 12282290339) (lf 104459510874174) (lf 12282290339) (lf 12282290339)) (lf 1892455) (lf 98963160465415) (lf 8855473082258443518004))) (node (node (node (lf 9739988966106397196292) (lf 136347495645256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 434227) (lf 210014640521278) (lf 864774698452910104)) (node (node (lf 84023517546404981246148614) (lf 6272631650169745866760) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1153027620231151792) (lf 3211569) (lf 85768618557468)) (node (node (lf 53330676293663) (lf 11006509092) (lf 53330676293663) (lf 53330676293663)) (lf 66526963769369) (lf 3359091) (lf 1116987273641754668)) (node (lf 127555161325704) (lf 1630363545429098538) (lf 105559827677195) (lf 1116992771199664182))) (node (node (node (lf 9887580933094851559428) (lf 6711623766) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 11437512780695877238806) (lf 3482023) (lf 1008889886126374936)) (node (node (lf 48930482233353) (lf 127552476348424) (lf 48930482233353) (lf 48930482233353)) (lf 44535120453641) (lf 3506491) (lf 1116978477548732444)) (node (node (lf 123705863905425) (lf 11409162282) (lf 123705863905425) (lf 123705863905425)) (lf 15034212558) (lf 3441023) (lf 864790091213045812)) (node (lf 1351104630041640972) (lf 7449960527) (lf 123151745499143) (lf 1035927976967716918))) (node (node (node (lf 1695903) (lf 1117019159478976598) (lf 1695903) (lf 1695903)) (lf 12684992669) (lf 3293455) (lf 774704904928591900)) (node (node (lf 18143888187405) (lf 11140382740) (lf 18143888187405) (lf 18143888187405)) (lf 7449747535) (lf 3342667) (lf 819749697295401004)) (node (node (lf 1351717) (lf 15570878534) (lf 1351717) (lf 1351717)) (lf 17181712606) (lf 85771235917852) (lf 1116991671688151092)) (node (lf 4228243499) (lf 1153054011597586608) (lf 131948912394251) (lf 1116998268757917760)))) (node (node (node (node (lf 1409392645) (lf 6040502344) (lf 1409392645) (lf 1409392645)) (lf 11216124835161333678096) (lf 17181909224) (lf 810731502521712664)) (node (node (lf 792721505079361672) (lf 1117019159478976612) (lf 792721505079361672) (lf 792721505079361672)) (lf 35738356162593) (lf 3162407) (lf 8265006121918684200988)) (node (node (lf 10805829787) (lf 10335485978) (lf 10805829787) (lf 10805829787)) (lf 52232641372183) (lf 3408231) (lf 1008900880974168108)) (node (node (lf 127005875298467) (lf 127556637098054) (lf 127005875298467) (lf 127005875298467)) (lf 13208400238163494748198) (lf 1116991671687872523) (lf 9150666023434607001652))) (node (node (node (lf 10268844169) (lf 1080987063388209224) (lf 10268844169) (lf 10268844169)) (lf 169328347856932) (lf 17248952545) (lf 83569595187224)) (node (node (lf 819742003801809030) (lf 108860778528776) (lf 819742003801809030) (lf 819742003801809030)) (lf 1153027620096835744) (lf 3391797) (lf 1008892084881145884)) (node (node (lf 35736342700049) (lf 96768163708966) (lf 35736342700049) (lf 35736342700049)) (lf 6107521051) (lf 3408249) (lf 1116987273641803820)) (node (lf 90068884478223274941366282) (lf 1974509) (lf 105562445267008) (lf 100062672371766))) (node (node (node (lf 774704907479523466) (lf 136347495645270) (lf 774704907479523466) (lf 774704907479523466)) (lf 12752183462) (lf 3211529) (lf 83569998069784)) (node (node (lf 10738671752) (lf 8781343810401557757964) (lf 10738671752) (lf 10738671752)) (lf 12101460473106039095304) (lf 3408193) (lf 9150666010240467468316)) (node (node (lf 8265006124671624773784) (lf 11811815472) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 123160269275294) (lf 810731499300257803) (lf 9150449850652492824628)) (node (lf 6936768500368374268044) (lf 1080995317645164718) (lf 7114276875) (lf 105559156654144))) (node (node (node (lf 1140957193) (lf 1080987063388209242) (lf 1140957193) (lf 1140957193)) (lf 532543) (lf 3227925) (lf 810733700873879580)) (node (node (lf 103914654638221) (lf 909831583300042772) (lf 103914654638221) (lf 103914654638221)) (lf 7449731143) (lf 3293521) (lf 864785693569187884)) (node (node (lf 55528894341157) (lf 720976) (lf 55528894341157) (lf 55528894341157)) (lf 17181712544) (lf 94564040146951) (lf 1080962874132348980)) (node (lf 7449600047) (lf 203417570787378) (lf 6641530511643681980440) (lf 105560230543424)))) (node (node (node (node (lf 188423) (lf 7114244168) (lf 188423) (lf 188423)) (lf 11879686289) (lf 17181909224) (lf 819738699897421848)) (node (node (lf 29138736029715) (lf 9150666050922397696102) (lf 29138736029715) (lf 29138736029715)) (lf 106115691421873) (lf 3309863) (lf 85767947354140)) (node (node (lf 10671579287) (lf 91270202834976) (lf 10671579287) (lf 10671579287)) (lf 53332287348809) (lf 3441003) (lf 1116987273641672748)) (node (lf 15637733513) (lf 130857387475110) (lf 1008906378532012043) (lf 864791190724673590))) (node (node (node (lf 352267) (lf 131948912345160) (lf 352267) (lf 352267)) (lf 1482916) (lf 3187075) (lf 83568924213272)) (node (node (lf 13745439023113) (lf 7305766411889671651336) (lf 13745439023113) (lf 13745439023113)) (lf 47834058006599) (lf 3359031) (lf 1116978477548650524)) (node (node (lf 87046201075363972919820312) (lf 11140726822) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 794653) (lf 3506553) (lf 8264961099116549947444)) (node (lf 94569476931722) (lf 62129856929895) (lf 5771952135) (lf 1116992771199811638))) (node (node (node (lf 81605370723245044590002182) (lf 1080987063388209238) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 172627486720026) (lf 3326217) (lf 1116976278525526040)) (node (node (lf 86871888846986) (lf 8781415867995595816972) (lf 86871888846986) (lf 86871888846986)) (lf 13826089098) (lf 3547567) (lf 810742497637990444)) (node (node (lf 1335331) (lf 111063425695806) (lf 1335331) (lf 1335331)) (lf 6510338129) (lf 774704907143184412) (lf 98962757976116)) (node (lf 8707709974640019669132) (lf 1974385) (lf 1080987063388209163) (lf 1080969471201968192))) (node (node (node (lf 2214731785) (lf 131948912345178) (lf 2214731785) (lf 2214731785)) (lf 4362592287) (lf 3293463) (lf 9150395794262824747036)) (node (node (lf 103364831715468) (lf 108861718052886) (lf 103364831715468) (lf 103364831715468)) (lf 16040714443) (lf 3424599) (lf 94564040376364)) (node (node (lf 12148056227) (lf 14898937944) (lf 12148056227) (lf 12148056227)) (lf 6778806307) (lf 94567328940076) (lf 1008905279691817012)) (node (lf 11745452199) (lf 8121147447) (lf 9150287705672744402968) (lf 8486511185782886891584))))))
set_option maxRecDepth 524288 in
private def p16938 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf6a0ebc1db084a075a2a5c1e5141606da2a3c207051d151607b80568a8711dc053453b89ba0a6a299c10f08cd129625f84b4892b1254252452d80f600640e5852c8a5f115c230804e890700842414345821e0d12296c03b141911e6010847889c30084270452587fe288a290c2f11421146e0f38a3e800b07a40024003820a000a28cc2eb1479014601d80508a2b07b4507450f85a6231a019c01d006500be00e802e8063007401841878042061a0dbc03f036d037601e80dc858b008c162404d8076013216ec04105b90b0e01182c2831b00840c6418b8042062a056c01f015902be00f80ae8163007c05840ab803e02aa16dc04105b5013e01d804e8a1314ec28c44ff8a7613fa261c53b0985137e29d850e8953151c25444958a66125223bc53308ed119e2a18466887b150c21e44dd89be1372268c4df09a112f626f84bc8a0f142428345018a121402288c52d0a41140e296851a89d714b427544f98a5a14421fbc54b07ed134e2a585148927134c27c448d8a4a1232220c5450881111e2a2849287ef14bc1fb43418a060d02005c44700151106220800a887b10f400549cd80422912164c0471399070602381c08377011c0dd41bd808e06f20dfc047037d02de01380b68173009c05c4039804a00e205ac0270169037e02280de858f00ac164419980560b1a014c029033112ae29684aa949f099c0ec4a4d87760762525c1e9010a0a5c1094a4984ce0aba4ffc43b094f099c4d842cb80560b2a242c11d06b10ad62538484855b0ad421182ac8e1b0d2438644ef89a613ba240c5430901120e4ff81b3090528ce01d807b03960064026449f801628cc24f446d823201ca0c4c0210311017e236805e84330864039413b852e04ea508c01d008228445014a3f803a28fa28bc39308ba145a523c04300920b92270c4e100bd29160f689fe89db15142764a43812a0552295c05f0a5602b2129c25305250b7e02482de948313c418540518022014251fc217138627fa501c2e9003a0ae45014a3d803a280e16782c48a63011c17f82de88e311c402f450586ce28f223fc45909e9119e233805e88f3280c0c4445d8a8e14c41fb4009803a002201ac07f003a00d2004c015005d000e061807f03ce000a002c297042d000e00e80030a0a127c0c38009000a11e2001c01d08ba11fc00144e189c2062a221c00b00be110c22044e989a613a21a9c05f06a60c2a51ec05f061e0d4e1a9846683ff011c0ff41fb824207ec1474a3b84ee0a6251cc54d0993151c26444a78a4a129a51bc15106ed28d629c84d88897112c27c41ff82d607fc0e04a338a0a111a29cc53b0a7111be237805e946302f411c49e5845e08e2263c9e5098d28be17e82e4945b27ac11b4a2b88060d242174a29845e08da513c12105252896118828104bd15262a5854913e5288e117825f098e152c29a8410944308bc51044a3836e017c22184a2893714cc24d44598a661162510c23713ba097a50fc54b098d287601d81cb00a1286e0378292943327ac2084a0b8946282c10a49ed93da1042230c54508c127ee4fd8214942f26ac2854a0987ee28242854a0f807e00840b28a0f036e285624c854509451386270849a9427053415b40578086015a508c4e90897017c225847088d711ac02f44e58a661392507c1650311000e017800301552836026821308c2282e2a284ae896712cc02f447b8a6611ea295c47b09c314cc23544b388da26fc0554449889212ca1a2c01f0689125e02f852b08a9120e4e1821288d3150c24b44458a861382221c54508d110fe243813c868b027402f846708d211ac21f8443088a121c241847b027a03741a280ac88fb11f4292849c88f302ac01784790a86115223ac54508e928262a5852e9403011c5004a078892127a502c14d06e914762a3851c9407127c02f844908dd280610081bc93ff05940c349fd842627ee02f84ad0a57150c233444f889e14aa229c3f908a610b2070c04501c126be1fc89ae851b0fe4208428b851a01b414549f980de0a3a262c22707dd114622884c493bb277426349f793c6114e229854893eb0fec20749f387f210ba4eac9d5098d27c611789ef882627b611c89eb8a6e12de2a384b6889b14e422684d90531114e22985350825278609489e1051d27a621883a70831105e218841693cf0fe420949e588a613524f1c405085d12fe2a584be93c301c41ab44b989720a6c22684d893bf15244eec54b0969276e116823893b302a4126466d867e19b24ebc435083527562a58534882f0e8420b49d3829a0dda4e8c44d0986093227dc54b09f5273e29d84b8843708a410d8072863702a418d4137842204dc14e49cd83fe06ea4e5c42b07c615242a58526939310144e3c27d04952716132823a883f10cc20f49c3892e150c25649c180ce01bc0aa48c7859a231a4dfc52508f90bee01582fb058d26f6182807286a304741a849bb886a107a0aec091023203440aa415782ba018c0ab43538a8613c21a7c35300de0d3a4dcc26f084d26de1348426936b10441c389b38a6e14362a3850c93630eec21349af882210b44d6c5351357152c2a449a987fa0ca420949a78866106a4d2c3ff0825268e1f982369343083c1f3499f846209cc12e419982d607fc0cc499d933a0c8419287d8933b1f5419587e48f6326743d3832b0f61267619083250f55) (ReplayFast.packedGroup 6 0x2c3e5878698967f04d42fe4b3d8692213a52fc3f914bd2a2e1338a8a90bb0cac192885c8a8709f42a14b3b80de0b7a59cc20102420a3a59bc0d914cd2cd6104829c966710dc1b74b31880a09f42164b2f81b203f2591c43716452b861c083fb15c127764ee8a10965b09dc14689d5142127ae4f289eb05192cae5938b199632153a594c27d0e890f6617f83d8964f10041e3842a964b0f041e68844964708841f64b218696216a1bac43706e9035e17f839881ab035c06a4b1f94ce277451445498a92104a58ec2c107250ed61c083cd0769211e10e81e08a1f143c42344538782114a4cbc99713492c6e288855108592c6629c828c962f0f1c5544b1584460e62589c5370519288613b8a2096230fe44da4b0f826618aa586c30907cd231e04188c693ef10144fb454b80f2152a572c40115c92a660448a98955b008455640ab822202aa290c0830a41146e040851a943b006450e4b0b876e0fba002c08500092c1e0478b0695f3005c57c4ac988722b22102c1250409266e13e89e29327048c070491d807a00fc53348cf860a080c03948cb8a520f922a2c08d0a89210e1f38a9d0829035e06b80b687af080c1eb418d82ca0632074c0e91239143e1e383c1108511f623e88cb0a1e233a23ec99b132502c623e80b0954b05840f98186951f0fe4547439988720fb2164c399154905ae0b582c895c709bc21b8ae287ab049414843d387a601c41ea4b09888e1262583c1d300ad2c161fd83790b4a1042581c37915c32b84208490987222422580c0f102792bfe503818895fb044c18b80ac95f7083c14e40f781ee109a57cc0ef00f2013a57bca9d07c52bd629e84148897112c1864af382c2061a576c1b3133d2b961e38392805700ac5728aed15d225aa4cdc2d1059e266a578c16508f12bbe561838c95db0b44575c2cf12ed2ba6169896895cf15241464ae58056009445b88bb059a22e2571c3b9084d2a3e2078a8f0a69265e29b84b713b5264e4c982d3132d2b861fb853495bf0b6c276849895bb07044a84adb87e60c6256cc3f908552b5e0b08a9a93e709dc4f94aaf82162aba56ac4b7046d2b4e1bc8384958f2b1c20a4ad182ee0e32231c463009d2b261338223056d23ee19b8a5291db22ec06288aa818723b406180c911d523b647680bf11f52ade14c8ab389ba154a548c26f15212a6e0f38478950b0584484c1f50311231e18588c709e9094e0458038840b081412945e180ce01941ee418d83da06322e9ca6b0829170e0a983748b4b14dc2cec50d0709161e1bd83848afb046c54d44df87820dec26f83ac8adb09bc1dd805503b91586157820907c9157e49a893d0756251a2adc37b070e0cde5428512848706041214049866e10ec20d83370092176455b833d0ae50cde02489d70bc20cec2ec42b18572110a024c55f0afa01242b0859d01b6011c022890903661692024c55f159215f41ff804905620cf42e9843b084e09942c38acf0ba90ac62af857d00920cf456485d3056205442ad833715660cc42e1433780d601a414942b1884a1084035806905260ac2024c56d0092011c02285710366242419b894c959f05dc5514acd82a20ada565c9ab08592b2619f857d067615b22bec043008a09a407e4579877a10b22afc579067a0cec2af8ab70af92b1e29b84b713c92b161db8a46958713e425d48e984ce010c023822311d12b0611680a304712afe021804501f92ade1348043008a2ada55ec9cf14512aee14089ae957314dc25b8a28956f053407d49d983660eba47cc40b13b123a61dc81dc899b14442664599850209dc2cc445187fe1142074c8f901d223a24e8c9d10a9d1146126841308a21502028c01100a200c255ac043008a052407d4ab3808e011448b895104b6258a558c043008a03ea546c26715192abe04e852a955b07cc08a846a9557048406f4aa9880210b2553c095023a01ca552c303059515262a4853495470e34550c9b308210e2e1bd838a94c7298c1d74a9f87ca2a76227853c8a8729ac4d2425186f20e043e5424984920fcc12841638756058a231c54308c52a6e023820100e5014622b846100a114ae00f852a95330f8410b4a97823e02e254ac26d04792a4e4e784d893ef0a044fb4a9180aa03fa547c9ab0855142e269850a951b087415b4a8b886a109a544c3c1085917b62188a508bc7178c2f6837b14ca137e1c284df0a3d2a1e1fa838a950b12f411b433986960ce2541c27704c1073601d803f03992a0621d836e94ff10dc2134a7d886e0dda53dc22d04fa093253cc265047929de0a4837094eb0f041d84a73829a0ac2538c439044e0ada537c201051d29b6020803f076129ae51a829a839b083c0e64a69839a12ac2664a67845e098a532c041007e0eca531c5390a3d298610e82ae94bf14e420943b386f60eca513c201144d28fe08f80de8a97013451f813c82c707140b1854a94bb04a41ab4a5b80aa03ea11dc26d047502ae1238099139a11f405542a985560aa42134a5985da119a52bc027024a01ca52ac0e9009d11b6013846c94a70de41c54a51876e109a4dec129137912560b181b7092a05ea522c36b061528fe2308488937b081c4de4a3d88fe0c2a511c3010331120624080dc8a5f14bc0174a11845e0972507c36b027928360328063051d10fe233843e941704f42a1848a918f116401941db840e)) (q (ReplayFast.packedGroup 6 0x10842b086c716ba2ecc3644561878e294c5b4850d04e214a42b04a4984e22a624e2c1b1142126ee176811516b119e6281855087d70de427c838484cb1a5c13285370a7a14d4286844f13560fac5c384350d861b0433c8bb30d8e0f1c58b8a5307ca09c410482af04ce309a33cc2650a6e1b045c386c30a1a05bc52943eb8d821a5c36483f907d619ac5678a790cf10fae34b83eb0d8e099429e8267043a1b141e0851087d71b241f5866b0b3b089c1338439055e09c44d783bd16290fae13285370a1a0fac36483a30d860fe45678a530cf205bc4e243eb844e10e436483f904ca14d44d583eb077a10b413885130cd62b3c6114513844e10e4524426598361b1c14686c9170e1b0c3608379078e099410483e5070f16742944265851a1b245c386c30d820de44dd8c1f184e30741c382650a2619e425e8a28984f19ac0bb8c25938a19e2611c67904ca0aba60fcc1f0d8e306e5d98c1a983f307c361816f078e0a3436484350d82294c5b485130a1a09c425e852907ca08241578265145219e2610c281162d307e5c38c1a983b2e1c21a86c3055e09c45b486c7074e0fba5b4cb17142e294a4ddc6c1043a099c14686c9170e10d436182af08020de413886ad13760e9c36386a1162e0f1c1608b690a9d306e14686c882eb05d45144c19828e0ab2601c08905da27f2288c37b09f21444601838697df0f045f782b304122e32252c4050949305e1c8896e93a310144e889e2982b044c1898bec98270bc415c82c2854f0a9c1508426982325041238962981f266c606cab317c9302e1398c09845e097a603c35f07c52a761f28a9d0821301611783f6938f08c44e34c03975e05bc0d881d895330824157449f82c2127c5524a1d83d62a62502c43b140912ce03d8a1c8907007c25941b5836a120a1a2c03d06892abe01e8aae977b0b044b5421b84362ef421283ec980309bc4d84a6b94d610425ffc22f13df028c4f74bfd83fa2a9a5d4cba917c902fe47a88bb017e240a5fdc277156d2fe619d8838971306545c44bcd87f22f325efc34306e52766537811b024203ea08bc11701c123b65b88bdf10f122b61e6838113b1030e06188ed115909860d880d904c12fde0e2829897eb046c506815a97e709dc12f4bf1836609725f7c271135d047e08f80b4837f05a40df4bed813202b25f5cbe10dc92fa612c8257024b049405a44b9897208da5e0c06317812f362018bcc97cf081c1ee4be584ee0a6a53dc0b504a912965a784a514f5000e48188bb12b22504001892497c706cc4ee4b97802600c2320cb970c812f860d9879497bf0d2442b4a3984ee10bc51c8260968f2d1c3a94bdd86862b625edc05505c92f664b18959052e24925ebc27704b92776514827713b92f5655c828c963309dc58b4ad996322b624e5c3c113952f4e1388a8885fb0bf41724aef95de08da5e8c7a30c5e02a43f54bcf86962e4a225c3e108952f36200886e97971ccc0bb87909793063c12c4bc786f60eb20d6c03903590c6e1a5831a978b09f414c4a9f87822a7c4f34b1d877e2c7217ec2fd05bd2f0e559842c9783019c1ac4b4b86862d2a5dfc859064a20c25dec43904360ada5ddcb191725123e249848e8a930fe42a44af595ea0e1a5acc1e9011227f2262c3b70989297e21c8b588c7f28ac52f854e865f0c84197863e82ff05fc0074af589f22bd24d9c9b308292ee604483e103d627ea565c40f136726cc1c545279596149a5dbc34b13352ed606c80f897670e9c4dd4bb1868e0d2442a470d868e1c324efc99b13be2d3a58dcb1b175f0dec1d74bad845a2eae0bb855a89b7136c14c4ba9952608e226dc44f09b52e9e1e08b8c974b0f045984ba3880220725d0c20f07c92e7e1e0820f171927d65c58a9d13e90e760c8839c973b0f041f14a6394c610422acc22d07fe092a015c02b0ab12e6e1c083bf075d2e661ff83fd0e792e5e1978321065618ca558c06100d2056c55846418c820ca419888188c8318d41928640972b0ffc1fe879a83f307e40dd4b9387822b6257bcaf713cd2e4609582ac956f2adc2164b8f878214dc29a851d135629d41998ad8971b2a7c1464b8b878e0f8a5c4c39d07360c0e1818198970f0e944dd4b85874a10725c1cb050e612e061608ae496ff0c245bec401078e0d244e54b7b87f20a344da853707ea2b5219bc17715462b441f98336939f2dec19f89ce96f721d419e86c496f30cec449477f8eea0cec3bf4b778dde2b043044b7586420cac40f4b3d868e2cf25b9c27d1455223e440833b111d2dc61a5834710c12dbe5b78879067a1b225b7c33b067e1afa5b6c7c106761eea34ac69506761a5a5b5c34b10b12da6284839296cf26cc2074b6584fa26942a1853506c226ac4f144c58872131258ac3b916291136226841096c70ef410483ec95432a842c3429d84120a724e7c33b0d7510ae1e684010855268e4e789a296c3023402b4b5f85820c945af841289a7134c29a4b5f8a7a140c1c94b5d86f20fec4da4409845a10241fb4b5b87020f3458e4b35877a2cd41f64b59844e0aba516ca2d13490e661138398853b04ac14e4b57832a095a5aac3fb08212d4e1de83ec96a305dc5a7c22d046d2d361c083cd07592d2e095837496930be44fd4b47879a1d4229dc53b0aa528b61168a2c968b0c9431b4b43826a04c4327484784ce211a5a0c0db0d45) (ReplayFast.packedGroup 6 0x2342213c2ef17710f9e1fe8b5e87930fec581431b88060c6a1bfc43b0b85035e1db80d685f7205c1a4882483eb0bec17240ad821602b2026c1c70099007e00f811108dd006600c81f511c900660b0890908d2115400c80331176260460e81a712b107d61f38161121212842748391084e126c2588493093207d417b80230572280c1bf88bb12b2094c0448a1d17520f2423c812f1249109e01d804111ca0f9e17089748793034447a890300360264220437f87222a1425084e90a3222ec152c1a713010a7e14f82a5084d0d5e219836e82670d5c09981390d350d5e59f862e869b0a2c4b142b7877226e20e0c27304fd052e134822502960ada0b4c16903810b5e08e835680131dfc00489a70f2909fe11888f88493100c13b8a3b156610ba108c43b06ed002633e800906862b9c138827714e61d4a004c36f08661e541fc843b0ea616443c9859318c21d843c3800906620a344fa88430a6e14f429a8541041a0844286844f097e13741f183c9049209fc16b89c908f22b5c1bf89b485af0fd41c2427f88661e54146854109ba09243c68745032a1d8421987950662164c2708940849310ec3a9812d04fe0a6a004cc610f0e1db42c8836f08661e543b083f908761d4c3c98593064a103c4fa853d0a6a1e34275844f135612fc1f383e3041a08441e48009049209144a084e104fe0d342a4424986de10cc3ca83f9064a103c29a89ab08761d4c3a2899b06961dd2004c32507f2163c2c98185032a1d14594899b049609241a683f5062e11ac4da82d708b20022630c5910f260dbc219879508761d4c146854109ba31841f08a3a98c310cc3ca843b0ea6317e13b89ae98bb04c45f24c5b832a0952293c3c70802149a2c8c591166519f633e833d0ee92f7651a8be48b23164462d876c8b2310dc1db8bdd07d216443ca89e70a6e14341d1878715a61e325eec3bd0b222f743ca4c5b8b221e541928760890b12141bb459586f20e4a2c8c3b7086e16442ca8377074e0fba62cc17711f5227e62c889f079a228262cc3c1078e227262bc381079a0e52293c52707c52ff61e3838687df2ff41f744a3807e128a62ac9d70de1314e1e38b8c95e309c45784c5184621172627c177150d313613b89e70a9215041b084dd17c92af655e851e989709dc5154c49820a04f2577c22f15dd10661d28418988f0f045d74c45836615da0e4c04103912e6e0d98b9a951f0ebc266825c873f0e7c1de8a8e8f3709dc3cd4a7f876e29fa621c273026229aa620c4390772088c1f74af1836209722e9c1310ba523ae13780f889b7136c1f2424384d6090a157c421084a0aba455c851069221ca454cbb110ed099619d833d04c902fe05f88a911d6033445548a9818e0304454435793820d5a539c43b04d229ca37fc70106761bfa1c3c379070d27ee0f68af093df08b44f742b5810a27ea06ecc1f144a06dc15a80dc987f0a0411880a90652114261ec1b3183d2f6e1dd8bda98770bb408a84668a5b03bc2964c398132091c24f42b384d20aca52cc08714b130de27a830a80670b3c019421b8872086a61ac107052e05020c3c247030d1416084850491970bac4654c3380fe033c018450585da1412618c10703d2119a617c03f03de11aa019c08300652bc601f8af09387270c0c54c2d838a14525d4c08905de0f841864ba3877208846164abf84ee2032558c27705021e7a3d0c2770f411b9e13b82810dcd298608c80b493ab02642414567807e159a028c07700a111fe04182d3061e11fc01848b58e7e1bac0bb87c09163100c5d148a782fe08fa452c17717c5228e4d289d5133d17561368abe8adf175419e856e8b97108c558456783de120a158c5cb067a159a144c22f1751072617882b080d3229403488a3038a229a034c1c7039222c2024c06b00d2012414448af80d601a414745f184ce29822c0c581036617c2452c8a5115e072c45a4b6796ce161a26fc2e505b2137a34ac695067e0cf43f84c2d84d606040ec4bc384ee2f0c5f24ad5812200e2474c8e900912a1e2868a8715a902be04c80ae82cf05840b3823694330ffc50c8b4e941328241c24c2b82c2079c0c44c2985d60c2a5f6c11117d929ae1ff8a6a97fb2ff41f44263845e06cc1314a6387020efc5314c2784121442612c09102a92ff61828bfc8a5b0a5c0f4852c941702640828a0a98470fe45504c1f850208c412e4c1d8932118425947a185021e82101c107010e11c20e0c203038106ae0ca81aa809b004402640ad813a02b260dc26901f52ece0e381e504250b1615c82f10589097e118825e91a300fc01e88d093fb00fc0f281c513f92da60f28216959f24ec123895c953318541a4861082b7024408c815a949f1a841a3869e948b10cc1bb4a0f810e283a465c2cd14891b0e00f8021049d1a5e12981a88c7f0ee45274561828e09a453843eb864218fa1c3c38707c5099634b8265159e15843648bb30d8e1b0c2128421078e0fac104821d0cd61b043628b6911950fae1578271162e15441f586c0949326bc5248b8c8ac31a5c13285610d820edc363840d15312b3e13283b70d2e09942b08ace97a729245444b698a3a2d660d98bae959f1b1c5c386c115331b241fc842508420a3429a89ab153219ac10e82af17a61b1254cc6c907f22b3c61245618d2e05bc36085610d862e1c36483f9136a0dec3624561884a))) (q (q (ReplayFast.packedGroup 6 0x149621b8b3e89ab0cfc33d44b996d621c2252cb7510690fa621b83b707d10dce21b8b0a86df0cf443f422582a6089415643658d5e0cf4427434d8d320cf43f9434594522a4c51d42b787d61f9a12fcb3116c62f12125c0bd141503760b789f4813b04d411c8135018a092c09a809d018b20e419d882e813b04d411c80dd026a1d9404e84370fc21ebc11888410502097c59f863d056e2ea4062425f826a1ebc140834c81bb04d411c80dd026b0d9455c809d026a0d1412f4365813a059409a825f068a1a7c3504345850210e41b7429b82a229f212fc1650f5104d60b2809d15ae0d141b9825f0d220d9414d8135094a28942648b12894b036c41243658d420a6c1b28ae684bf279c2a485370a82132426e825f149e036c3eb86c510490dce56b8c11086e0a6c09589b906e50d163408799182a0906120834517c9090626a89ab048227ca1a2c12b14f905960b28269013a0bee21c8a508497027421c89d282cb2b5c0b28ae704770bec1a3834b103105960b2809d15ae10dc59f823b0c5230fc3ea423b886e092c11d8a95056e2fdc1a286030c6605dc252831313bd0d161188c3f0dfa05dc062424b8c6e30fc40d40c5894a031425c424186862cca11dc9f7169619420b2cad7013a1eb40b287ab07d61e9a0b2c437167e2a5457189a8813b02740b282398d5207b619e882e82cb02743d78165105e08c4140833b107210ec59f81ec82cb02744178165013a1f843b288410f5e0a042028823069610bc4ef855302de2ee45d441ed8c7a208c054834b13a1059604e80dd8b9208ea04ec0dd048205943d48281051a14dc264825f18d20a0414685370992097c25b8231013a0cf407582390eb505963d6875f05022d0429240dd81c609040f68269068a171c140809d0ec6149419b80d90f261c2204ec28104620ffc1468abb15ce14dc29a83cb099226ac25f8c1f144a0934125810f013a059406e45c78e760cdc5bd8ab30dd10d1613487ad0ebe0a0429280d901f2053442141ed81c6090456b8b1d051a14dc29a84b7099226ac25f85c707fe08c412f825d049a092c0f6810b013a059455d8ae705f203743b187df14d61134518808506890376573825f07fe2a2419a875b066e03722e3c28d0a6e132439d8c27066e302409586e901b223aa120cc65152a090414085c70d4e0a3429b84c918ce097a2e3c5c70eda10ec1b7cae706860dba2e3c3ff081e152422985370992097c19a882a8483319454a85c715ae09023b6cae706ba1db4527424187fe0a3455185370a8205bc2648c1109ba090412f8a6b146a09ac07386648b8f171c4534c698d4e319e06d882c98cb2a543d44c638366311a630c21d0d2e211a159c43b029a0aca566c43b1599156628a855898af0a0411883f9102e26942a185370a6a15044fb8109099212fc26e82f9183e092c51d808513f5284e1e08a1296832d044134c278f5e0a6c3cc4ad784ee0a043cc4ab9867a2b5a114c22907d915162a28a7e93531cec37489a902ee2ae24d4c7af0c3e26a43d347d9867e20da348c691067e1f6260ac33f0f550ece0d983b28f531a0419e87a898231a4419e87d6981f08bc5d54bf78eca183c194875897bb2d3c0b7829c9773137414eca91053a278a5d9c9b300112ea65d4876494c709bc5314b1d908220fc3ed87ad163a1d7a5d4c1770e152cfe0a48376908720c419d88268433089410c4025804a210a11dc02504750fbe01283ee914f00944534219804a086210dc025043505fe012817e8afb00942be4aa7804a2a9a4dec025137901ce0128072801f00940074b29836208242b64ab382de2aca58ec27307fe14942268a6b01b2083c09588eb0e0515161db8b3306ee151417e4b0387762a2a56bc33f10492ace10e89e2953b05245484a63877601540ef4a13889e309c1f2479380aa03f2191c3230f25045e02a8a91022e03f2069c381163900ae21d89d2804b0094069802a940b05bc4f14143887609a4509413f8686281202dc14300b604fa161c2eb0585295600888c6946b09cc5fb899e944309bc0ec43bf87f60efa50ec22113c50efe1df8a9c93eb08244f1c26f00aa0eec0f040279822240a012c027004a02fa4e4c315128126e61a18ae68a170de416083850a162b92069c025004e034a1e1c3c3060e0f8a4d6c1b311151ab635b834b0d59266e35f834b0d69159e04c856692eb005c52a48d185de0f8418745678222159a467c377023a0dba0a7c4110a6e147454e81c5075d025e1fd8a62806f00dc0a78096892b1f7c4258b2d0ec506de00d8494830f05940f681b68163044412380b1030d210e02388ce8a6700f42994817934a26b4598480187522602017c01300fe03240174795807e079423543238c8220e4191863c8033260c498897712d600644a0423b82fe08ea29dc53b162d1e4e320864710460cb4430478d80ae0b923c3c16f14511dfe19e87708d3f0cec34f47758d820cf4438476d867a20923b0c27705351d4e211836f06ee0d0c0958c0e8c27010c0eb429b853628d414645ff8c9a0cf42ff45f78bee0cf4309474584e6097a362c13517c919465ee89e683df07cc0f78934826704cc40086c50262194233ec16f144118fe0728be48b8709dc604459386960c622c8c28113c5163e2008c56830f07cc0c3407b80f62eca28cc2230c7d056e068815a8183030460a44e18076) (ReplayFast.packedGroup 6 0x1d6c20785370a1a09ac1218097044204dc1c081d703c21da413eca050715075e2048534826f075c0e1875b0bc60f7c2078307026e163413e43078efe218a04bc307000e00a413583810eb6103c29e8503081a025c1df82c107ce0e5c1d4831c877f1dfc4334097812e2ca41df431d858e305a183c0070eb6103c29b80290486150426e84b7060e2f7430c4307860e001c2f1875b081e14d41358243135604dc3d7878e826f14dc25b8535169e04dc4ed4307800e1d6c20785370052090c2a084dd096e2f743b5426b8052001c3ad840f0a82137429b84b704862f7400440bd8e961d4405e875484bf0edc12f41d78efe1952073ca2d026e265a014c00701ce00a40eb833f02cf0cf43dc40e7800e1d6c20785370a1a00a4073816704d609ee2c3879e84d71d6c20780e703ae150426e85370a1a09ac09a8381086e161c31187b3076e04c459a83e684d718943d085d282cf1d6c207853d0a0614dc28681350b0e101a073c68d0c4e16643d140298052001c0b380e70eb6103c29b86c50eb62d9a0f0c3cd07cd06061e68b5e81cf1d6c2078535097e14dc26480e682cf00a40038167101e2c1440441678eb6103c0b3854109ba14dc2648c430cba182432b8a3516b9059e29a84bf0d3617f40e086b282670b0418e4029800e1d6c20785370a1a00a40ab89250266161c1834029805209ec11083b9000e1d6c206809d02ce06040eb81e104d6188c582862484d71d6c5ff41e1886e1d043a1873d06f62d4c1f341d78d162c14344418180121a345ff862682cf103413d83b9013a00a411080070eb6103c29a84bf030207840b3816f15961e4c3b4874f030b070430b4167881e14dc2648185132e059c3bf873b0c550616207853704420ee429e85030a1a09ac1c08447030a06a412981d70362228c2c3874e888f10dc5a9839484d71d44621861883c31dfc2fd86af03821a620c0c437081e14f42818537096e002423c8997088e11441608b530b2900a613d818104d6001c5d1822100520ee434b81e088f31b2c32b8ac10011114636880a30cb9111e35980a30c89101e3e687c90f9602f43d943f78f9e1f4c3db837917010c1e4578b43161e1ff213dc007081a200213cc80b017a1f9a114c3b70451045e137811684e701f44ba424f8112234203bc4030b25013603b804c839b021c46541c9886a17c20c4c021187105ee010849e82e3008c0e4416787fe27ba096c0851861034e0848a58817b101c0694049882a14d425f833708a21bda003c5d5000d002e3e583370ddd001e00584150a82137429e844f0a6e12dc13980490efe001c3e6879f02ce02a63c3829c800f09cc005840d013a01240c4877f082a14d41c783ff145a02a400385af0c5604dc3f34007871e001c0b8822d0a82137429a84bf135614f42278537095202f409681370fae196209bc01b097e08b43618816825b07342f340bd8c86173443383c3026e2e8457d83c5025a02f423c824e800f181c003870e815328b41ff877f082a070c054862b000e1f9a054ca2d02de10545dc8540800f006c29a84bf045a1b0c29b851d013e02a41fb824f000e29b45428b0902f50626563804882cf1bb4052c3c11741012600580a500921602052c77f0017103404e8049001210542a084dd0a6a12fc29e844f0a6e12dc1c785a70016202443285e50f96195c44c83fd045a28b40548137014a23e4127827904f6059c0c4847909320c1c22389a102f5002e02482730b4e002420a854109ba14d425f85370a1a0e3c19b8b7b02f205bc0b98235070a002c14e84518c121bbc0e087128017105429a84bf172a2f4431787a30b6a16cc228824f013e002c0f98afe870b0df41c248af8d3217ec09c86c08cf72ddc337427384e617561d1898084e719ec139877f1562114c2ea477f882a14dc373c50d0b0d09ce02485a7082a14d427d82728cf7012420a85370a1a00242c387410c2e19ec621874e8b731dfc33d45a7958e00222c0c7410f121ed43a7427384e6028c19e864a85630cc4192864484e717f434686b306361aea074c28d142614f2024c24300922b14453404994f20ac453c80e9114e011c2dc85a70b02012413989488bab202c32c85d30d99166613b85d281d303a453c82b1847e065412b88af02fd03a6206809d14f20ac4373828b114e011402185d50b3203a42b842b1864a229c2ea82b091571a3419e87bc8dcf279c29b851d08a60f045588b590dcd213e19d833f0d71210e19f866e8f771a2419e87ba904b0cf43fb46eb8cc20cfc375481984ee114a13fc28104fd199e1e085290a9a2f4c1f2431d81520c722fac1b102d9039e328874504e6150c073866704fe17d240bc09f07ed1f5e32b8ba50c550fde25f80a911f2093c0b081f303121264220838307ed1ed61e088168f5f00245d287508bdf17bc53285e68f5710ec51b47a98cf60cfc3bd479984ce087456646c78d8e0cf443b44b9967a12e23c9ca29097a150420983ff07f61f223adc3fb0eb51db6455834716411d6e1fe83ff0f6904d620681348e77150c0728c0a8dc7002461e86e28dd3315c3fe46c589921bd461e88088d3f1a645b286c08d031a2419f87c08c6f03640258c1a84fb09f440b86370a910fa61de83e88ca306cc451463787a226942a084dd102e0be42a18bc502120ad2319c27114e5172610e81428b8f0a1c059c0b304a9)) (q (ReplayFast.packedGroup 6 0xa3429b84b715b21b9c1a1800906ea0cdc0a8867a878b0f1419d833d0cd50f1638b833f0cd10f0e33083370ce909361a486aa8497092c12643bf8a6e150425b84c909ba002a0d5c227074606aa114c4390451062600d81888757021c2824397877a2aea1c6cac315a10e260f5844a86df2174252436d80e227e212ac2ad01a2095211dc34f12fe25ac4bb88bb059e08ea1acc30515010cb61368ad705821e82191c161183a24220c3c9cd142a061a18ec84f0ee90c1e363833f06761af2064c0c915f50bf60308038847b08f444d42b7802a00ca059cbc106b226f405942938ea629fa13ec30506b108fe08c80b8847b06cc397417f847a08fc2128a4702fd09ee33c8b1684eb019403383da84db0a043cd426b913e261212fc33b11050946184836c84430f4c110424392022584123893e844306444c341818d9e0cf44404135826a06020bac1751165053e0a7832283232c94287414f8c82053a063c941018e23f20c0c96b15d622ea0bac93b059e24fa0b3c06500da05520b2c869069622020a7c14f065a0c7c323414f8ca60c9c430413792fa25cc1d5894e826b04d445c82cd116d04d61688ae882532ec442f834b115103ae0388a1a815304a452e8071052502962698410812f0cc4192864280930fe41e0814e80530bf4599400b8b8618fc4f24007805201244558097000e09440248029012e001c0a480091522002a04bc02900921f0c19d87bc8093308c01487bb000e00a40248c230f660ff4208854109ba14f422785a30b421e7c1ad80bb01c6149454e87cd0f5a1bb457d83c31742268410783c5010e1134083843e809300a43d8802900922a54340837b15ea05bc11f404980521ec40528029000e105429b809701d6038c05d80a9009103ae19d8b6d116a26ca054c4c9096e1b9c3a086ed13ca098c0ba81b30136284405382750441029601487b1014a03ac0b38686814b029420a854109ba14dc25b8135015103ae19f80a5082a150426e80eb07fa1a0c09ac3fd053a2e643d9813382de2dea075c33b067e029420a854109ba14dc25b868501532a840548740814b105429b80498a1a09ea014c04900520294365833d10f90296052804900520ffc07584110a82137429b84c90a1a04cc51a838c826719bc19e871a80532a5402480a501d6002450c83ff0822150426e8537099200a41ff84110a6e132429a84bf066e267c4e3851506f23012075c049101203ac2db88a681d7012405286f7066e0022052c2430092045c05283ff082214dc2648009045a27b409980eb0e8904ce11683ff082214dc2648a1902de15c4365800f07921b440c885f5133d0296412869a809304cc0528007009205941ff8aa104a204d2052c04902660ffc00380a51542090c09b842304da15140c0413787fe2a8453f8251030102960998049014a09ac12186510cda1c82052ca95009304cc003804904be05940528137026b04d41928364814b0ffc208853d089e2a7409a83251542219c052870e84bf09ac02481330f6a0ffc20885351356219c5db887e83031ed41b786cc809304cc024843707fe10442a084dd0a6a26ac12f4049809204cc0b281810f520ffc2088537096e276c13e86c101e2150a13ec33f0d3d06063bf816587fe104429a89ab026e059442c832b103505961928b73106101261ff8133082214dc264840d022e0594024832515420602024c133000e14941ff8117082214dc264853513561434024826b04fa0e3c5b986e884fb194436f822d0ca22b84395426b87fe2d9a099c13304d509e61bd8a0884d70ffc550834c830b108c59f41338266001c0c2825184da2ad44534185800e04cc54e818504a20c9409a425187fe103c29b853d0a1a12dc2818525026a161c2d8874f10161fcc13c822d046e201c0b7800f032205b40d88b8e8443120423941d784122c32099c99d07fe103c29b850d0266161c3fe4133826e2ac415b4007800e075c099862706521eda099c3ff03ae04cc31784110a6a26ac3228bb70c95078619e885283af07840eb80070c420c9430f41e1800e075c19483310f4d075e0998007026e2d1432141c18a6e132461e41858e961bcc5d687e6826f0ffc5504133800e0cc409a40978d021bac19b809681cf06cc1e68bae817b0f0454f8453172626ec1f140978cea0cfc39f40498b0e0602014ca350e59001e09a8049000e025c014875b081e14dc28682c70b0e2ef43d94029812e01240738029000e00243ad840f0a7a140c29b850d001609443e580bd0442278c0b78388817b0fdc3e540978092001c3ad840f0a6e14343e485870f9d012609a8029000e1d6c2078535009204cc54a8137012e04cc1c0875b16be2d1c1c0875b03ae103a04bc77f0fcd01260738049017a0e0404b80070eb6103c29a84bf03822d9c2048184838314dc264877f03032bb438740e7952a00a205ec0490052001c3ad8a95081e14d4183877f0bc6195407387848093025c01480070eb6103c54a8009009214d425f86570382219204bc1350052001c3ad840f0a6e143404b8133152a02f411081e10702060413e87e683c31d6c2078535026f178c09b8750817b001c3ad840f0052025c0998a950a7a140c05e822d15c2001c3ad840f0a7a140c014809702662a5405e85350bc604de31680e70fd104ce3ad840f0a6a13ec31787eb0266203a04bc029000e) (ReplayFast.packedGroup 6 0x1d41a9812b050a0dc42e24285927e019c4a082cd033224ea135c945059224ea12fc0cf1281013e02780e31555097657c88ee84b7015426f425183660f0412e8a8f09a20fc42a98a8884770f046038b9281fb03f40d88b36844b153409583e684330f044f1856d02de06c46238b1b1346147a109c37b16360fcc5474211840a07f41ec420593c605a42b641f984ee03720d7cc3b148103fe59d80e081bb015413780fe809706bc02588110466084410480dd13ba06c40fc856d0e6606cc44e40dd8466084c10280dd0421084e11981f8842308cc025881104ee0a641a284d7099228440d8816f03f2298c102cbcb112d07e6025881104ee1e44369800b0aa621bc229834b110506ee13b805501ff03fc26b84c9165e302207fcbe5147604ac1048a5b13c6036433e404b912e03fc44e837b00961f44118889f080a0a040cd842c81ff03fc21c84a681ff220c0fc81af0e66081425a8a1f03761ccc07f889c840b225c0258b510fa1012e02581bb84be2242025c1bb04d2053407c80d914f2012c14380e083f30cf436941bb8da60cf444141af82fe1e4207fc22f036618cc12e404b8f220acc104814d04d203fc548804b0e6622740d98a6904c506b60bf8008833b0ee451041539792003a017c02f10960674353817f02a5067619e882c805f053c0d686a7152a1d8c4d38837033a20fc515854d0a1a2e1408b8845005e1c220d6c9a70fb1067613b89d70fbd064e6068c4a82a720fc3b183370e12054c0c5c16f17a9054e02a83bb081a298c0d888470929053e0a9881b029e2074458818b033a064c410419d84ee08bc1bc8b17033711742a641938b7e17040a7881d1162062c0c989e91045064e13b8761165a0cdc4d78ae7089a021408481f1078e2d220c5c22f029e22c440e85c10b7e1f540c5882308222f5419b85370a7a05bc37e84c9089e099c0c6882114be2bc428c418d96560f1c1f189af13762e320c5c22f029e207447d817716061bf20aac3a71881054e0bf8758829f2e14411881f1846206a005c4dd097a1344005414b84ee1f8208fc2770e9104361a4824882171ad4124869c81af0e4417b8a9a816b008c02082f108d502060f38af280f72dec5d9407987920e8c5c4404d887226da019c447164d00be0bb8a52802b0f4c1a788ed04d5000e001843b06ee000c0a98039002a0a8c01783f7032a000c0d4818305420dd2017c0030422000c00a815313ae0a8c01781ad05420ea421d8a50805f000c0a98039031e005400182a1054610ec4eb802f006606746204033802a0a1c142800308760a8c0a989d7029a0a840c780d7005f26c40174015800610ec1bb8003028a005405a8c5a802b000c11280390006051421d85f113ae00cc11383a912ca29ec10c82e7150200544c9810d123100ce21d85f1044a0abc53d818f032601cc1ac8399005f0ea40c181ae802b22f400e897b010605ac0cd8953126630bc00a845900660b1c4b7400393ae053c017826900f20a1c0268801071e06541fb807b0006094c07f4003924a02044a088bb000601fc10e81f90432254417389fa810304140818903023e245a001c269048a0944001407b92820a5412282a312b2079c0c5849b09622b544a0895903ce22ec0d480810426070c0c1404d850e0a141348439044e29c40a58073009a2b5445d404d85ce256421c83df052a01344a88c0114010136040801d01c6091401f851b03ca2da44a084af095a081423084671206013408588e501ea245a03cc25b14be2002017c9d7029e0a54122802f04a623940aa8285050e3094492807904760e3c0ca83f7128201ec0e1821d12b2079c203407b852a09140dd8951031a126c258807b054a256211dc14f184a20041138ac9082905560a7825b1002089c0aa402f93ae053c01788010872089c0aa8285050e08ec54684148477053c4e082cb047505564b182ad02ce270416b897f08520f744c1402f87ee096c1428add04b60a1c0ca894111760a5412289cd093611a4258845502aa249401788f482ab290c0aa808d12b201ec472425b87ee258c62d8409023e08740fc891704b62542126c24d0d59094608f80f8849b0d1c12641d783ae09421e1c403085619e45ad42518656279c29f85070a920f0c12844798aa628aa13dc27b0b1d074625d84b50956287c0e88637181111ce1fb800e88a72f34217445182a60842225c54d0af1111e50b8ad2882b0edc06b85e10731035e1db807301ae1e3210fc1851569014e19a89f2806f014c10f8036881f065c5f44409855a298462d44079386084a0cec19d03fe14621ffc0470c250fde0c78be883b307640ff81a88793001c0a8c17f02a10bee54486e70a990aa613482fa82a30fdc0a883c907760fe415489e302de2a8a1fbc15115220f2614685370a1a161c0048c4f07921bba1f3c4c907b50f661ec8bda87b72ed460443c9851a14d425f853709920fe41408aa1160a15645084151800e0fe45508151139d0f0e1388b9082a327fc0a84375887626c20a8c17f02a20dd41fc833d07862a8438d43c3851a14dc264850d066e00241bd838b00921b8c3a3437582a205fc146853513560fe41e1828106ea19bc544867082a305fc0a883db07920f121edc15106ea0f121e4c28d0a6e132419b833f001230f439f4375851a14dc2648337001230f433a4151876e05441de839882a3)))) (q (q (q (ReplayFast.packedGroup 6 0x44c0888935128624e4180857c8027004c00e891f004a01f40ba4013927e004c041808901ca22ca009c01d123e009401a88ef00ba24f4009893b182613a422f8b9700fa22ca009c93f12762504012801d123e005c022815d11660b4402e893d006a23bc00980830062115422282c5071e115c23082f1009e0c84008811902b2275c02b88d905c62d8415385130029015e00e891f004a0464477827301be241a022c93b1282007448f80250232017449e82f106b624fc166804f008a22ca027c8ef006a004c0418092802f013c459893b12820b44477801301c6007448f805d127a24ec15c8023008200d400b88d9008603d4483893f0136020c0188455087a057c007404f803a247c0128119008b03440274025927623f44e4893b00ba24f447e8025182601fc49f402591de026402e893d05720bc401a801109c6139c27689bf05ba02bc57e80ad17da09144a18907127201144de8a270abd0076012893f06ce0d0c0958057003a008c459893b06e225140d382c9126e251c1f085dd07460b1a02bc025127e0d9c043805d127a0bcc084804111de00d402b80f1087d015e06388d9004a24fc1b3808700ba24f41798109006a01cc47e807500ae0c0c4a381eb03e224dc49a808f160e0f7c071830d091e04f202bc93f1276015c03fc2cd1281015e02e893d0572139449f8057058501d6012893f06ce021c08488ef006a122c093813c80e7009449f8367010e0424477803500e624dc03f83df011e251c03a847b09162c0203ac8ef0132009401a8074811f078c06388d9002207dc0f88939126a074c171829f045501fe4778025127e0d9c043805d127a0bcc18684f508f603044a0407391de0264012893f06ce021c02e893d05e6042402080350712251c039830d09ea11ec03acafd04d501ce4778099004a24fc1b38087021200d4106894502820b24245893b08f62bf202bc095004b017449e802505d224fa012c94301a601d44a380ef1272041c4a0894300ba24f402088ef0022015c459801300fe30cc09d845b03de1234012808f06d624fa02bc0ef127201cc067805703d203960798936819f250c01180ce80e7021c49f4057928601d44a3830501de24e4083894100ba24f402088ef002211bc22480c711b2010c0b480e301ca015c48381c3024601cc0fe8a4b126d05a6083805d127a01042338487006a283c49f407580ea031c46c413b803a04ea03ac94300ea034e069893e8277125c619407581de24e40fb89411286288c49d8023127e017449e8041010e0dac03a8202824f038c0728a3f120d03be4a088ef127e031c043836b11b203bc459801305a630cc22f8075892601d2077c0ef01e7069c4a240ef8256031c46c8943127e021c4a0836b01a6004402189bd128e24dc12781eb07c213dc0178449042e0a5453e89e081a7250416680cf944624ea002c005025a12b2063c8ef01de005a02ec05d05c2236203ec01101a200e202ec8ef01e6005e0698017034a251200bc94501a624ac47780cf0136241c022809911fa24fc03e8017006a00440d38039126e03440e58a331282247c232836b0a9614b4224805d021224e410a8943137a031a069c8b311de24fc03e8017006a14ba067c93f00fa23bc00b803508c5031e1f08946816f021409d409586222502049ca3d0061023e4778035024e047409188fd123e241c0728c4880eb0b840b4830a80cb0c4c0cc8301128501460bf8003016d00d601a8051018e22ca028c0bb002200e201ac0bb006a247c08c804f97d202da01ac8ef01962502008c941012a22cc00888d9011a247c067893f06d6023c49b80d312760bac01a894707c211fc00988ee806b004446c8941012a22cc046891f019e0a1401a893f002223644a080951166023448f80cf06d6023c49b804f00ea116c2468051186a24e2028c06700c629741bb843b0a8d00460308067009e0194008891f154e24dc04a88b3050a024c02881c30396071c49581bf126905a6174893c812702544598941019a23ba008c095116600444a082851866024c22b4095812a24ec069c0670331025649f8091123e022c46c8941039a13cc049c46104b9013e49f8943009e0d8c4a0404f9286097c49d81d511b2013c48f80910541013e01d8023127e0bb4142807501a6013c49f82ed050e22cc049893703ca24d415284f308c212cc0b4892a809f251c0278937012a247c04988b3050f24fc176828500ea30dc14284590545034e0698a40809f00ec011893f05da0a1403a81eb07c2093c1d584f309e2247c2308c3b0a66024449c89071166004402741d584be24ec0118943050a24fc047808d126e247c170893d008207544a381eb07c20eaa0eac943127a0104046891f0212023c49b808b1166008c49f828503aa24d40f28521050e0eaa0eac93d011622cc49f82af056607540df42b391660adc49542af927e0bb4142807508aa117c222849314060c3c143c38f07be09d212fc94304be24fc1768285054a13d422c8287126e023c04a809311b2247c45982a3802230cc4a0428783d62514164894684bf24fc4a182ed050e2364045808d054a22cc48f893f050a01d412f82a2854b0a1449f807506150a8e00e84f509e21164069800100610a1e49f894305da0a14143891f0122295445942a19166004449f82ed050a231a143c943021200ec49f82ed050a) (ReplayFast.packedGroup 6 0x175a000c0010a0200ea000c0010ad600f402083390ac900ee267803a80b3000419f833b0ad500ee0008143007a00fc54185628003050c00085bb02fe165c01d8583007a00fc48e8b1f099205bc26b829c8077000401e803f02fe165c58f81770bd500060a189a7000201c408e8041007e00ec138894d02d6095a01dc03d0082244c020803f00762ce44a6403b8082257a000c07101fe0a2c01e8041007609dc48d88e701ea23dc494800113262632000c0010b3e0cec2cd4001807a00fc54184cb098609dc0718405046201640008361049503fe2d6833b0b5501c60bf8071023a15d42c2803d007e2c7c0bb85ae80e301c41a1803f007a28e42008b850bc501c607f811d024606f403882de824700f401f890f024600fc01e891102be176c1e083cd0bbe105c2f1415f807a00fc1af890a824700f401f890f077a242c09183631219048e01e8041007e16b42ed8a83099a0ec208ecbdb0246047413785ed0421047602a84e1023a07ec2b6411d80aa04740af41238a622cec53780ff023a015401e803b11aa235c21488d2823b015413781630246047407d416380aa0eec517835482bf00ec01f88df11ba10a446d414589a211e20a1c9d7024b17cc0bf85970bd6299429184d11239030e1048142817f05fc19b805c812331341ae89f280a302ec0288ac50005014647480bb0122030c092814500a202fa092c2a911d202ec262809101860e8c4e08167017e11b41ee82288187024411382ad017604940614091898a02ec048415d81762b52048c3a3044e0bf401c806300ce02441568be7043505661db83ec82ab27940634149818604d40524141843a06a209ec3a9044104ee4aa895d052e248209cc38d16a1049e0bf876a82330c7c4bf410b82fe013a07ec09d06562efa072c0e501fa042c089811918460ac208cc0a50652053a089c149030a03e44c98a768217039407e809d064a025c432802b0a4a2a743f38867173e1c3a07ec10b01fa0ff4192811315421a92089c325067a20ac1fe8aa081fb03f4611810b86ca0c9404e40fd83c21aca072c36f01fa0cac07240fd87f22a845df40f387160022078cc2306761922052c63b01e202741bd80a501e60a5421a8b8702aa099c0e4821d0c720f4c0c8802f04e2256c200827b0a4e2c6c044866718a206d2079c0f101e610045c2863881e703c407985f9067e269c31a40f38c5209dc0bf8017013a18a4079802f0782029455b820904310296301817f002e027407980a5005d03ce4f480f081bf0a341e08ba70a7a0cfc4d78ad903d2113c06f83e281e318f414685370dce0272077c3bf051903a609c8192816f041c05b40e7809e1e5a059c305016500a61db802881cb0c840a740df81120bb40d7409d81de037c04e87db04ee039c42083f908222f54596844d077e05bc0d88209038a1a8c0ce8702813b037c04e8155013a037c21c884107f210445ea80e50a6e05bc26489c50a31027606f870301ce210404e83f908222f5429b816f0a3a06ac41d88ad1079039e4f480df81be1f6c41380e713ae2102073c3f9005e104429a89ab029e2f3c41e40df805e09dc06f8841135e0f1c073883a81bf03a406f841e81df05fc3af40e7907a039c074c17f01d1039e01783c118be039a074c8310ebe00bc1178277067e1a8c06e870304a220f2073c84108661062072c2710be1037e017827701be1c0c1078a3b09b613641e3853910760a341d2884081bf09dc01781c301be21040bf89af0ebe0f2c1e08bd5165a06dc4f540df907a05fc1d2875f107608bc2008b190702066a069c28105f5033e2238b18818f033c06387810efa1d743bd850b0ecd031e0638b850f05033e06389e90f05031e02e877a81830a0412840ad98c6002202ec3f900b902966318177157901ce13b881480630cec32640178062186c30780170c2a184454c840300e6002200bc9a7002d00c600b80090c2e00c42f640178c3a005c30b401d86ae29141d383ee802f103400b840d0792029430c800906f6007430d8b1102de06aa00ec01d0c02099c00483bb01d1007620681c30039005e00b861c814b002430e80a50c1a0f3462f40a58c3a2d5429e844f0a6e1474004837b07f626d40b782950aae155400e83cd03860ebc0d88519031a186a00ec61d0c0200743068151051a14dc286851d00120dec1c5816f0092186c0d580e70c31007600e861c812b0cf4354409382fe1d92047c27d07d9020e1e6800880ff266c085407d84ee1bea03ac3bb04b501ce18489ca80cb089c1b9405d9542002202bc5870011013e14685370a1a00242c38788808b0f0457b403180620f3430c841700f21872018c5f7084600c201ac1b3042500c61348c010c1a18040d9802584ee084a00ec295002f001c122800907f20a3429b853d0a6a143428e85031356185c1c5837b002e18641e6858f155210ac1c98b4d154a0bd415c833315bd005e00480170c020a3429b850d0c2e0e2c1bd80490c3601e430b401783860a342a084dd0a6a26ac1fc80090c1a155c2aa82770ec2317c4f98a3b151204241e783d105690056137805501fa298a009c3fb014a0e52008c0111166004c0cc893f05ce0c044a1894105a60d8c0274011928a2504009801d123e004401c80d111fa0194477809900ba24f449f82e9008200d416481a5034e251c495893703d602241f0852b02c6)) (q (ReplayFast.packedGroup 6 0xa2206fc33107f2024c5ff80c582fe024c020874d00e21de41fc83310826150426e8c5c8127017c1ad80710d7e0fe40bf8331082614dc28685690cee1ae45bd838502e605e44f88341013e0492038c9a700bf01c44f4805e80e3010434a807110f21adc0bf80ef018d01c60388b6e80bf0c1c02f833f049a0d3c017830912f101c619f827707d61aaa02fc04102fe1fc406386b700be03bc43c405f90ee03145c288728083275c020805f0126037c0388717066e21c2038c0710296109408f80df0126275c020828d0a6a26ac29e844f0a6e147425b83f9052a2e4c5d383c115122e741a18089022a0bb41bf878d05b229d41d68c4507ea27f411b414b823e10ec4eb804100e20f04524407181be024c4eb804100e20edc228878d05be0bfc1cc411f81be024c4eb8041023b1c6c19b887c81bf275c020828d0a6e05fc3b886e70011024e4ff80930386017c4eb8041051a14f422782950b9e037c43b811d022a10a414183e302be0f9208ec28d0a6a26ac1fc8a8910e9037e4eb859d0081024e4eb804115ce09c428989d700822b9c138805f01be024c43a40df93ae0104573827100be0a3429a89ab172621dc049c43b0be1017e4eb804106b6024c06f8ad9077a2c5402f40df86b60cfc126409386b6275c020817f01be0f141ad89d70126010206fc6dd017e1dc2049c337063901060bf804104ce2dbc06f8223159a024a06fcb6f00821e64443804104ce1afc0bf87790062028c4f284bb07762204509888480831c7c35f817f0ef222040bb8a29097612d42558a1f008102961e983a9130d027638f817f0ef205dc577409380a200c202fc9cf07820c1a02bc33b0f8100ee44480bf0e4500be02b89a7005e2e1402b402f805e20cc017833b105100be052809301be00ec02b817f0db627a4017809d15161d2408f805e8127015c4f48093005e30842a6850d15a60272049c11d012600ba08ec0df00ae047462a827700be027208ec11d0836015a08ec057086610d408e814f0d220f1c20080c517861a841b48b7c823b015c21a8423013a01d40dd87dc80bf0de41e38aa90a76136c293854f0aa2021402f83690a12128457284931851037e06f809d045e316206fc17f012600bc1e3840100ae02dc4eb8748816f083c5fd40a5813a0de42008093005e0f1c1408aa90462066a049c9e900ad00ee1dd809d012600ec0bf87490db609dc052802f041e0a6426b851d015900ee01d809c814b10942f6805680770eec049803b0de2303c3ee403b80ae109401d85ed005d00ee1dd80b70842015c20c87050076199419f80a4818b2c6400585528077100405b83bb0e0e0f04212827700762c6205bc177016d029602b89a70e01024e4eb805680f702240da4057812605fc04e828d0a6e143402b8093013a0f24146854109ba14dc286807b16f605bc062811d153a029406f858702950476049809d066e0a3408e853682970a743ee40c5851a14dc28680c50b0e1a92062c28d0a6e143419e8587105501ee04e8093051a150426e853702fe0314017814b07760394373807b106a05bc19f86a500aa0a7442387dc82970a3429a89ab0a7a113c05f870704761c02062c093017e1bfc049828d0a6e05fc072807b02de1b9c41a833f143a1a9204ac761025609dc1ed4093812608bc0f686a9012a03143f0802f04ee037438582511091031611c80c514f21d940a6843b012a21240a58a8d0e15052e117802f0c66094204ac82f17f205fc3b281750e1620bc0bd87e10296037404a417b82ea1c2c1338223159a029421b809d109205fc3b281750e160ee40ac83bd040a1aa428880a3097627920bac175087220bc19d833d1072274c354417582fe1d943f0809d02ee2f8c4244163810a058a09eca29018d049e431812700960a3429b86e710d5049e4d3885b024e0cfc08b86b0824f049c431871102ee05d43f4813d13d2218c388804b02fe0cdc3b5417593ae218c0258127017e1c44133821d051a14dc26480bf0e222f540b78a4d13c606c43588a6701b6214209ec86d016f083c1a2405f88020f1c1bc84f90a06294c040839480270f1c1bc8245051a004c5958c5316ba26bc29e80810a06113c24d8ae517160bac044813c800b041c0f480b7091a017a000c001000905ae00089d481af000406b40bd800202f200fc001003d04b6000812c82d300040c44167800205ea0b1c0010885057e0008c02828b000421341438002120a09ec001155904ce0008440824b000421e4123800211c202fc00100bd03fe000846a81bf03fc0178337081a02ec21d813d032a004401080df0266048a06fc0010e0e0f0452480df04d21992091c3bb18c103fe14685370a1a05fc02b828d0a6e03d40bb817f023a014407f411d8dce1c1a07fc3b716461b9c1de8c5f0fb903d60bf8b130a1a12dc51480f281db051450840718e3a0cdc43f4059802a131c14e4041910a06cc13180ed039d00fe19e86d4806300f40188652807b00f4318843b094e05fc305865b0cbe303c00b403d807a17fc137817f0376005a01ec65b0c1605fc00b817717c6197a01dc22517850006000803b08220fe4000403b8a6e05fc28e84c90076299448e8008807724742c4400180b2000401d833d0ba100ee000803b0a46134419e8143007a00fc54185aa8077049401d8041007e29d41da85ef0bc60e8420f403b867a) (ReplayFast.packedGroup 6 0xc14a82648007001c01587ab02fe004c2b78002809f001c133821d051a14dc264804f00ba05bc02d83bb149a07640d881ff04aa09c4508405b809e1e6410e817f00261da402d80c680bb013c3cc828d0a6e12dc10e817f002604f4514876900b70fac1388c1909a9013e0bf8013005a05bc0208bd50b1500b610e817f07fe000a00bc64f01e2195a00ac43702b100160428004802701741e4828d0a6e12dc514816f0992004c0478015002e1694146401780160cf41468535135614dc264801306f60de436881950282014c34d4015805a002c017805d051a14f427585370a1a161c543801701ca0b5402e8179005e0f24009818f02de0a3429b84c9096e00544f2816d031e09140d88a671422026c06d86b3057a059c008401780260eec523800e8027013c0098c23017e005c0bf80510c121c942b08842802f05fc028829b0c11004e14685370a1a161c02d87350026013c0a8828d0a6e12dc514817900b627942648535048a0fe402f809100f6005a048c28d0a6e14741e08bbb178e0ccc005407b832a00440c38a67142201e604d81668027013c0a8817f00b6004c3708195002200240a8828d0a7a113c29b851d048a0a545ce8c4700f62e9a02dc28d0a6e313c02d807902fe00ca03cc28d0a6e313c085405b82fe0a3429b8c4f0a3a2d6400440538b8627cc19a800a809f016c14685370a3a01e4029817f015a013a02dc33700a7014c0bf86d9051a01e429a86f900b602441bd86f680a705fc03c828d0a6a26ac029804f04ee0fe4544800880bf0df46024053851a14d44d585370992017c0298761012a27cc095842317bd02461fe8c0480bf01e41468535135614dc05984b702fe0fe413b80911512031c2bd805f027902ce048872680f302fc03c8b130a1a161c5c14053851a14dc29a89ab00ba03d40bb84c900160cf4117866300a62fca02ec17f00b9017e0b9805e813b223c04e81810056203204ec09d00160a5455f822f10d20594201842f0a9a13245eb823d101a09dc19e86cf01ba02760bf878a812f0cec42c405788fa00ba00ec05b0fda002c1db8057086216a419d801d0fc9016e3f3817f0e96016c3798177045e156c3f5405b80b61f9c3f2833f0d2601d43f5405b934e015e0bf874b0fde27ac3f3805706f61faa02bc7ef07f205fc3a5828d0a6e1f9c02b823508b9015e3f7817f16f61d2a022c68f08161ad2020c17f0005005e398873500261cb2003c00700ae05440178097008a005c04e805702a2279c020853509f6002c19e805b0d5e0c6c2fd405b802e027402289e70a6e01042648269029a03e406c8a248083054437687bb04d2053402087ca808b054402240578f56054418e80bb002e054414a80e304d2051c01580fd01f22a5c00584b9069e015c4828927145a265c00d8099014e11d4244833b00b5015e0a88056813b05444ff8045807a1f041468535135612e42c8401782a229e401780170f12027405980c70612011400440b394f2005c0a88789087602cc134814d17de0022059ca7902a216e204ec32b018e00ac2dc4071867a002a00bca79005e01c4198832b002e0a6c063407194f2054403887410dbe00240e089e680e329e421c81510e82088c1cb8158807b0cec005c00b13ae00f2005c00b0fc600f44f487f900e21fd401789a716fe1fc2005c17f00161dc40bf809c814703ec13081dc813b002c01e809d170a1dca04ec00b007a27a40678776809b08c4060403387820022005c03d13d200f44d3800b005e21dc1a7885502520462005c00b007a269c1a78b85005e01340198bfd0a160d7c426404d824e21cc3b681188017013438c81f900150136026807110f610041e380b680e32e1401e404d90fe27a401ec03d009a308c04e404d80e202740d9803d009a1fcc0bf8b2d0ee101c6005811700e1027604e803d023a06b204ec04d02fe1fdc005826f03760022049c4c9096e023e514816f002901c638d803d051a14dc28685870e31017e146854109ba14d44d585370992170c596876113e628ec62f810f03e2021417c84a2809b05fc026877100be00f4005828d17aa14dc0b784c90029017e026871900be21c40bf804d0ee208bc01e800b04d221f414685370a7a14d4264844f13562fc411d827114be21fa02fc00b009a05fc3b8803d04d20534020887c809b00f4005804d14e609c409f8ae6809b00f405f804d0e2e0a3429e844f0016017c2b0871d005e1c340eb405f8aee0a3429a89ab0a7a113c0bf82950c0a0cbc028871d017a1c6a026c00b043a0134502817f014600f2026c03d031608744f1800a80830a3429b84c9176a098a01ec8810082221c1db800b009a1fec13b800b00be1c7c06e803c80bf00f43fd817717c62212020c8810016027403a8884807b05fc3bc400b807a002c03888870082220442b8403110a09dc17d403d8016017c4f4803d0bb210dc01783b714fa2ccc16388cf07de04d40d3808e807b002c02f803d13d2024c0ca83a30bb20e6c0598b32812727a4020805f00160a4c3df40418082002c03887fa807b024c005805f134e00f2005c04100160a3429b80c50a1a161c3fb828d077e1aea062c05f02fe01043a680c504821dda062c04102fe1d3400480e51031028e14685370a1a03ca005c17f0ee21ae414685410082002c3f94093805e024c038804101be1fec09880c50146))) (q (q (ReplayFast.packedGroup 6 0x79c00f808512460344480816911e5007e503849b05e202d400f810712020344491402d800625dc4bd806511720e9c4bd81a711c6255c0d2892f033e00440b08c1d12120f4c4be402b800625dc012802912d2019445c897b04a600e40d388e313d2067c0d2827512ae0044497832312f900a61638025970a000a00bc017117223cc0668976802f05744918977019623ca00ac9d70005004e06387c502722232006c11b052100261d28002800f26444cc80651191000e0098003001a01fa001c009002a00340198003005605fc0598025019e001c201804b00822c6a00ac00d00fe05fc00b802b00f202cc06380cf18960d2401b854d0a9e132427f8adb17ad00360158015001a08cc0018009005e00a403a802c805f000c00588a500bd0056017800d000609dc018803f0806011c1048009002a0bec02d4015802a1b9c2254031800605dc01a402f801a000c117805902de01ea006c01700560074006803b153a024c01884fd008a00ba01dc00d005608bc00e80170006014c0898177006208dc02284b509f600be03b800a802f004c00b802f00760eec119804f001b00ac006403b802600bc00b802b01262a740fc84c1006202f400e827f00860174025840f001d00d65f18008805f00bc00b800302ee08bc03d402f8056004c00b80e3000601f4029803f006a015c0898031008e100c0118071005e00ec01e842e808f092401ec34b001500ee2a68553096e132426e8a2913ca28446048be502e6006c04f81e50206058a01ac0230326043462580ed01d204bc042854d096e132451489e51812006c04d80a700e211dc3ca4017806a05fc00b803a806b05fc00181c3007a02cc015807904ee001c021804b001200d4020c3a307d100f6015807904ee02cc0018023018e0cec0c9810d14560214097820b0a9a01c401781230a3a13bc16d808e806700ac0bf827700f100ae015800b018600cc01e833b008e164419e854d012a13245128c1f01b206c4475856d0556300201ec0330016015419d8049008e015c0268008806700cc1dd800302fe00f404180088067291c0198195002609a402081470b8e038407c4033812e0244019809781920292048c0310ac2004a047c3b30011020e0638c0f00ad01fe0bf801680f7156c004407380a222da012c009007601e40628083004900b6039817f012e0374073402b93ae00ac00940078076001c016402f857a00ba038c2bf005d01ae166802e80d30b3c017406585a200ba028c2d3005d0116193802e80870b040174037863e00ba019c17f00a1005e01980e70386005c00940338012000c03a8012805b039c00480cf006600b4063403381ce00cc03c8003006a18cc0094033816e09dc1f98250805b00bc18483e30a5214746238002802f00ec5718028802701c4009809100d603041d1806506e6082403f4013800601c400b8037001205fc019822f0ab62eac0b7808f080601a417d801304ee00b4021403780160cf401b801304620024001804504f100de06080bf001e01ac001800902fe065c019822f0ab62eac0b7808f02da2d5c3cc80370372054c1b68a5680d700bc025800900160cf406d83c3002d01a620280d280bf0cec02b405585520302014c3b90052013e02a826f03f2031c0598277021a064c62582090256153426480a280530aa4006c03d01590026006800900d609dc038809d00f50036004806b04ee000c0068069001201ac027820f0532135c62781ac801b0034005833b00be0edc21b802901ee29f204ec0dd0359000e001809c808b000c0224031800600c2039c00300e501f6001807c80ff000c03f40db8006266a025c0030095033e0018bea8193000c44f40c580062f82061c00316e103060018b6e817f000c2b940bd800616f2059c0030edd02b60018804812f000c40a409580061b22048c0030dad023e001867280f7000c36a407980061d5a035c003102501a600188a080bf000c449405d80061e9202dc0030e71015e001872880a7000c37d404f80061cda024c0031129011e00187c68087000c34e403f80061c5201dc0030dc900ce001867e802f000c35a401380061a3a004c003001600fc001800b001217245bc40098016000c01f8003001209c453980128013000c004814d002500260018013000605fc0048737013a05dc51480c303a1004e01e8892801b000c03886d4800f00cc0734003851a14d44d585370992001c001817f00260d3402985b8800f003413783bb00aa07d4003856d03be06840d18056800f00341378055000e000c0ff89d904ad003600b8113000e11cc00b828d0a82137429b84b7000605fc009800d008e010c030806b0b62162c2bf821f158a060c115803913ca15742f480c900d1005e01e80030026005c0bf87fd018e26b45964017851a14dc26484b7000605fc00980170e9e023c37a4017802e0d0c1468535135627ca00bc00b002e004c04b4017802e004c0038195005e0c941fe828d0a6a13ec25c831905760e7a00bc28d0a6a26ac0018013002e0b1c01782c1007600bc19289948077004c25c4017900e312c44440038076000c02d817f002601442b080168077013c0038003051a14dc28e803b032a004401e828d0a6e132425b824502fe004c09e80c702aa2234390888b009208bc00d826317e20e0c03c403b802600f4446872111162e6c01d405b8016) (ReplayFast.packedGroup 5 0xb844b382e901fe04241a7896c80130034163807312d5001e0048017000e00bc000800b001b01ac03488ba800f001c0758009004a0b1c00a8041000100260068017001200040288025058e001c1738067116e00e40d3819f0176034447889550022096447f80990112079c075814302222572006c017001200040288025058e001c12280eb047e23fc45b819f159d002601282c712d5001e00380bb002e0094000800901a2069c0d2819f001a256447a80890596240c0008025000600644b581db07ae0bac4b180270ace2542006c001002e01ac0128009033e004400380d10176000c00681db07ae00a4020894b11fe02ac478400d802e01ac0128009033e00440d3800701a2003405d801f058e01040f9804111fe25c44788955048e04441778042801b005c012802f00020024005c033033e0962004c009117601a4165896a8013014403582cb116d001e00380090035001e00380098056121401b4007800e003401a8472800f00941658007001201840074007807a0d440058039007e001c1a5803a808702240b5404192ba01ac4b1403f808200fc028806b117d0106460898900ca263a01fc8c300d2262a016c92500d62482004c00908420032004c0670012022c16f82e4801300240c7802d04ad0026031803f01aa02e4033800905960522004c06703320022003c0070082231403588cc808301440348994807f0234006842105ca019c16f400980120e7200ac015065900f600a8bf480770054136400393d2000a01bc357000500d600a85ca806700540ad4031948a000a017c9a7000500b600a8a0c805710cc001401d802a007200fc0150515006e00a8156802f1074001400d8836000a002c015006e031c40187fd0f3a1ffc20283c7045a0de428b400180062e141638977005625a403288b912f6069c4ab802d033e06941708011125e25cc0008005010200bc4b08207040225f44a78137072230b2002c96912ee019445c802b12f6067c0d2892f05c225cc000806d057200440b081a712ae091400289230172021400889010486041410380d712f90016008816100460344480824311e60264103801b026625f424c8908800300544bb8065117200ac018824500020344006824280030054018824505e225dc4bd80651172069c4ab801103ce00ac00b8923010a00044808243062a2abc14881211229000600a808505e205840f38023002e0f544798961003604b400f8107000200140b88491185624241c380a102f900c600a897712f6019445c81a712ae00440f3802b0102127424d89bf005e25840188923010a02d4080828e8063005c068890111e60c54057402f8572)) (q (ReplayFast.packedGroup 2 0x24001896b00460bac0068981034e06940cf895912620064008816104ea00e405d800b03b60f5c4b18bd912a2041c4fe400b80de0c1407580b912fe258c48183170161002600b80250012067c00881a5034e000c00382c7005a002c03583d30031002e0438021005e09144aa892d03ce020424d8c1d11c2) (q (ReplayFast.packedGroup 1 0x1ac028836b12de22dc0d3819f12aa00440108005027602a44b68109001a03ac0ed8970801b0f840098144800b001400e400b800e0094163802d010e) (ReplayFast.packedGroup 0 0x10012001c012800302fe00c4163802d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16938 : (runProg 6 (evenMask 217) (s16938,get4 s16938 0) p16938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h63 h64 h74 h84 h92 h93 h102 h104 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u105 := (R (R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u125 := (R u121 (R u105 Z2959 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u97 := (R u105 (R u98 (R u65 Z1694 65) 98) 105)
  have u34 := (R u98 Z1712 98)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u41 := (R u105 Z2083 105)
  have u107 := (R u121 (R u106 (R u105 Z2112 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2119 105) 106) 121)
  have good : Claims4 f s16938 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5634 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u71 Z1169 71),(R u63 (R u57 Z3029 57) 63),Z4768⟩,⟨⟨(R u7 Z340 7),(R (R Z5826 u109 109) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u63 (R u29 Z1566 29) 63),Z3441,(R Z4954 u100 100)⟩,⟨⟨Z705,(R (R (R Z7252 u28 28) u92 92) u104 104),Z705,Z705⟩,(R u71 Z2021 71),Z3739,(R Z5251 u100 100)⟩,⟨⟨(R u84 Z901 84),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u57 Z2518 57),Z4244,Z5400⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5677 u100 100) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1221 84),(R u126 Z3201 126),(R Z4804 u107 107)⟩,⟨⟨Z446,(R Z5869 u117 117),Z446,Z446⟩,Z1635,Z3506,(R Z4995 u100 100)⟩,⟨⟨(R u71 Z745 71),(R (R Z7446 u28 28) u92 92),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2248,Z3806,(R Z5292 u114 114)⟩,⟨(R u84 Z1008 84),Z2697,(R Z4345 u114 114),Z5438⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5696 u100 100) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1339 u74 74) u89 89) u122 122),Z3319,(R Z4869 u107 107)⟩,⟨⟨Z550,(R Z6851 u104 104),Z550,Z550⟩,Z1773,Z3574,(R Z5036 u114 114)⟩,⟨⟨Z783,(R (R (R Z7593 u28 28) u92 92) u108 108),Z783,Z783⟩,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3864,(R Z5321 u114 114)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u63 Z2827 63),(R (R Z4479 u100 100) u107 107),(R Z5488 u114 114)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5800 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),Z3373,Z4922⟩,⟨⟨(R (R (R Z651 u73 73) u93 93) u109 109),(R (R Z6994 u28 28) u92 92),(R (R (R Z651 u73 73) u93 93) u109 109),(R (R (R Z651 u73 73) u93 93) u109 109)⟩,(R u102 (R u98 Z1957 98) 102),Z3642,Z5203⟩,⟨⟨(R u1 Z814 1),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u46 Z2458 46),Z4064,(R (R Z5359 u100 100) u117 117)⟩,⟨Z1128,Z2888,Z4668,(R Z5596 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5639 u114 114) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1182,(R u57 Z3033 57),(R Z4780 u117 117)⟩,⟨⟨(R u7 Z344 7),(R Z5838 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1600 u93 93),Z3470,(R Z4960 u114 114)⟩,⟨⟨(R u7 Z714 7),(R (R Z7333 u28 28) u92 92),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2047,Z3763,(R Z5255 u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z7777 u104 104),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R Z2584 u34 34) u52 52) u58 58),(R Z4291 u114 114),(R Z5405 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5682 u100 100) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1228,(R u63 Z3231 63),(R Z4826 u100 100)⟩,⟨⟨Z503,(R (R (R Z6738 u28 28) u74 74) u92 92),Z503,Z503⟩,Z1646,Z3528,(R Z5000 u100 100)⟩,⟨⟨(R u71 Z751 71),Z7455,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2252,Z3827,Z5296⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2713 u100 100) u114 114),(R Z4436 u107 107),(R (R Z5446 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5703 u100 100) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1362 u28 28),Z3326,(R (R Z4877 u109 109) u114 114)⟩,⟨⟨Z557,(R Z6875 u104 104),Z557,Z557⟩,(R (R (R Z1815 u97 97) u100 100) u107 107),Z3591,Z5040⟩,⟨⟨Z797,(R (R Z7643 u28 28) u92 92),Z797,Z797⟩,(R u63 Z2407 63),Z3880,(R Z5340 u100 100)⟩,⟨Z1082,(R u63 Z2833 63),(R Z4508 u100 100),(R Z5494 u114 114)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5805 u107 107) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u126 Z1542 126),Z3384,(R Z4929 u109 109)⟩,⟨⟨Z657,(R Z7005 u108 108),Z657,Z657⟩,(R u7 Z1981 7),Z3651,(R Z5210 u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u46 Z2469 46),(R Z4089 u109 109),(R (R Z5384 u107 107) u114 114)⟩,⟨(R u7 Z1137 7),(R Z2925 u104 104),(R Z4684 u114 114),(R Z5620 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5645,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1202,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4790 u107 107)⟩,⟨⟨(R u71 Z365 71),Z5845,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1604 u127 127),Z3488,(R Z4979 u100 100)⟩,⟨⟨(R u7 Z722 7),Z7342,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2194,Z3780,(R Z5280 u107 107)⟩,⟨⟨(R u84 Z947 84),(R Z7824 u104 104),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2632,(R Z4298 u117 117),Z5410⟩⟩,⟨⟨⟨Z163,(R (R Z5687 u100 100) u114 114),Z163,Z163⟩,(R u57 (R u29 Z1248 29) 57),(R u126 Z3301 126),Z4836⟩,⟨⟨Z518,Z6795,Z518,Z518⟩,(R Z1655 u92 92),Z3547,(R Z5024 u107 107)⟩,⟨⟨Z770,(R (R (R Z7527 u28 28) u92 92) u108 108),Z770,Z770⟩,Z2262,Z3835,(R Z5303 u117 117)⟩,⟨Z1023,(R (R Z2743 u54 54) u61 61),(R Z4448 u114 114),(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5791 u107 107) u109 109),(R Z270 u38 38),(R Z270 u38 38)⟩,(R Z1366 u28 28),Z3339,(R Z4885 u117 117)⟩,⟨⟨Z577,Z6920,Z577,Z577⟩,Z1827,Z3596,(R Z5047 u117 117)⟩,⟨⟨Z803,(R (R (R Z7648 u28 28) u92 92) u108 108),Z803,Z803⟩,(R (R Z2449 u107 107) u109 109),Z3884,Z5347⟩,⟨(R (R Z1102 u30 30) u54 54),(R u63 Z2840 63),(R Z4623 u109 109),Z5501⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5817 u109 109) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1553,Z3390,Z4934⟩,⟨⟨(R u46 Z665 46),(R (R (R Z7130 u28 28) u74 74) u92 92),(R u46 Z665 46),(R u46 Z665 46)⟩,(R u7 Z1990 7),Z3689,(R Z5235 u100 100)⟩,⟨⟨Z869,(R (R Z7753 u28 28) u92 92),Z869,Z869⟩,(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z4108 u117 117),(R (R Z5391 u109 109) u114 114)⟩,⟨(R u7 Z1145 7),(R u57 Z2939 57),(R Z4712 u117 117),(R Z5625 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5673 u100 100) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1213 84),(R (R (R Z3119 u92 92) u122 122) u123 123),Z4794⟩,⟨⟨(R u1 Z389 1),(R (R Z5857 u114 114) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3500,(R Z4985 u114 114)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z7360 u28 28) u52 52) u92 92),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z2210 u41 41),Z3787,(R (R Z5286 u109 109) u114 114)⟩,⟨⟨Z969,(R (R Z7843 u104 104) u108 108),Z969,Z969⟩,Z2645,Z4320,(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z5691 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u126 Z3305 126),(R Z4844 u100 100)⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R (R (R Z6843 u28 28) u92 92) u104 104),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R u1 Z1672 1),Z3566,(R (R Z5030 u109 109) u114 114)⟩,⟨⟨Z777,(R (R Z7588 u28 28) u92 92),Z777,Z777⟩,(R (R Z2321 u41 41) u61 61),Z3860,Z5310⟩,⟨Z1050,(R u126 Z2813 126),Z4460,(R Z5481 u109 109)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5796 u107 107) u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z3353,(R Z4891 u114 114)⟩,⟨⟨Z599,(R (R Z6961 u28 28) u92 92),Z599,Z599⟩,Z1871,Z3616,Z5195⟩,⟨⟨Z808,(R (R (R Z7693 u28 28) u92 92) u108 108),Z808,Z808⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z4002 u100 100),(R (R Z5354 u100 100) u107 107)⟩,⟨Z1124,(R (R Z2875 u117 117) u127 127),(R Z4644 u109 109),(R Z5591 u100 100)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5821 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1558,Z3422,Z4945⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R (R Z7141 u74 74) u108 108),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,(R u7 Z1997 7),Z3696,Z5244⟩,⟨⟨Z884,(R (R (R Z7760 u28 28) u92 92) u104 104),Z884,Z884⟩,(R u57 Z2509 57),(R Z4224 u109 109),(R Z5395 u109 109)⟩,⟨(R u71 Z1158 71),(R u63 (R u57 Z3019 57) 63),(R Z4739 u100 100),(R Z5629 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5635,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1171 71),(R u63 (R u57 Z3030 57) 63),(R Z4772 u100 100)⟩,⟨⟨(R u7 Z341 7),(R Z5830 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u63 (R u29 Z1568 29) 63),Z3443,(R Z4957 u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2022 71),Z3742,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R (R (R Z7765 u28 28) u92 92) u108 108),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,(R u57 Z2524 57),Z4247,Z5401⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5678 u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1223,(R u126 Z3203 126),(R Z4807 u114 114)⟩,⟨⟨Z452,Z6717,Z452,Z452⟩,Z1640,Z3519,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2249,Z3809,Z5293⟩,⟨(R u84 Z1009 84),(R u84 Z2699 84),(R Z4347 u114 114),(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5698 u100 100) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z3320,(R (R Z4870 u107 107) u114 114)⟩,⟨⟨Z551,(R Z6852 u108 108),Z551,Z551⟩,Z1787,Z3575,Z5037⟩,⟨⟨Z784,(R (R Z7594 u28 28) u92 92),Z784,Z784⟩,Z2401,Z3866,Z5322⟩,⟨Z1076,Z2828,(R (R Z4484 u100 100) u109 109),(R Z5490 u117 117)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5802 u107 107) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),Z3375,Z4924⟩,⟨⟨Z652,(R (R (R Z6996 u28 28) u92 92) u104 104),Z652,Z652⟩,(R u102 (R u98 Z1969 98) 102),Z3644,Z5205⟩,⟨⟨(R u1 Z817 1),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2459,Z4071,(R Z5360 u100 100)⟩,⟨Z1129,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4675 u114 114),(R (R Z5617 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5640 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1184,(R u57 Z3034 57),Z4782⟩,⟨⟨(R u71 Z361 71),(R (R Z5839 u114 114) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1601 u93 93) u127 127),Z3471,Z4961⟩,⟨⟨(R u7 Z716 7),(R Z7338 u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2052 u38 38),Z3775,(R Z5256 u100 100)⟩,⟨⟨(R Z942 u20 20),(R Z7778 u108 108),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z4292 u114 114),(R Z5406 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1232,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4832 u114 114)⟩,⟨⟨Z514,(R (R Z6754 u28 28) u92 92),Z514,Z514⟩,Z1652,Z3531,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨Z758,(R (R Z7491 u28 28) u92 92),Z758,Z758⟩,Z2259,Z3829,(R Z5298 u114 114)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2735,(R Z4439 u109 109),(R Z5447 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5705 u100 100),Z247,Z247⟩,(R Z1363 u28 28),Z3328,(R (R Z4879 u109 109) u117 117)⟩,⟨⟨Z559,(R (R Z6876 u52 52) u104 104),Z559,Z559⟩,(R (R Z1817 u97 97) u107 107),Z3593,(R (R Z5043 u114 114) u117 117)⟩,⟨⟨Z798,(R (R Z7645 u28 28) u92 92),Z798,Z798⟩,(R u63 Z2413 63),Z3881,(R Z5343 u107 107)⟩,⟨Z1088,(R u63 Z2834 63),(R (R Z4592 u107 107) u109 109),(R (R Z5495 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5807 u107 107) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u126 Z1544 126),Z3385,Z4930⟩,⟨⟨(R u46 Z659 46),(R (R (R Z7043 u28 28) u74 74) u92 92),(R u46 Z659 46),(R u46 Z659 46)⟩,(R u7 Z1984 7),Z3656,Z5215⟩,⟨⟨(R u65 Z849 65),(R (R (R Z7750 u28 28) u92 92) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2472,(R Z4091 u109 109),(R Z5385 u107 107)⟩,⟨(R u7 Z1139 7),Z2926,(R Z4687 u114 114),(R (R Z5621 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5648 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1203 u20 20),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4791 u109 109)⟩,⟨⟨(R u71 Z366 71),(R Z5848 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1605 u93 93) u127 127),Z3489,(R Z4982 u107 107)⟩,⟨⟨(R u7 Z723 7),(R (R Z7356 u28 28) u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2196,Z3783,(R (R Z5281 u107 107) u117 117)⟩,⟨⟨(R u84 Z948 84),(R (R Z7825 u52 52) u104 104),(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z2634 u52 52),(R Z4299 u117 117),(R Z5412 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5688 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1288,(R u126 Z3302 126),(R (R Z4840 u100 100) u107 107)⟩,⟨⟨Z525,(R (R Z6808 u28 28) u92 92),Z525,Z525⟩,Z1656,Z3550,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨Z771,(R (R (R Z7529 u28 28) u52 52) u92 92),Z771,Z771⟩,(R u46 Z2297 46),Z3854,Z5305⟩,⟨(R u29 Z1032 29),(R (R Z2744 u54 54) u61 61),(R Z4453 u117 117),(R (R Z5475 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1384,Z3341,Z4887⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),Z6923,(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,Z1836,Z3613,Z5049⟩,⟨⟨Z804,(R (R (R Z7650 u28 28) u52 52) u92 92),Z804,Z804⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3886,(R Z5348 u117 117)⟩,⟨Z1105,(R (R Z2872 u117 117) u127 127),(R Z4624 u109 109),(R Z5503 u117 117)⟩⟩,⟨⟨⟨(R u71 Z333 71),(R Z5818 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u29 Z1554 29),Z3412,Z4935⟩,⟨⟨(R u46 Z670 46),(R (R (R (R Z7132 u28 28) u74 74) u92 92) u104 104),(R u46 Z670 46),(R u46 Z670 46)⟩,(R u7 Z1992 7),Z3690,(R Z5238 u107 107)⟩,⟨⟨Z873,(R (R (R Z7754 u28 28) u92 92) u104 104),Z873,Z873⟩,(R (R Z2503 u108 108) u110 110),Z4116,(R Z5392 u109 109)⟩,⟨(R u7 Z1146 7),(R u57 Z2941 57),(R Z4715 u117 117),(R (R Z5626 u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1217,(R (R (R (R Z3120 u92 92) u108 108) u122 122) u123 123),Z4796⟩,⟨⟨(R u1 Z392 1),(R (R Z5858 u114 114) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3501,(R Z4987 u117 117)⟩,⟨⟨(R u71 Z739 71),Z7364,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z2212 u41 41),Z3789,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R u84 Z997 84),(R (R (R Z7844 u52 52) u104 104) u108 108),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z2661 u113 113) u123 123),(R Z4339 u109 109),(R Z5434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5693 u100 100) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u126 Z3306 126),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨Z546,(R (R (R Z6844 u28 28) u92 92) u108 108),Z546,Z546⟩,Z1765,Z3568,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z779,(R (R Z7590 u28 28) u92 92),Z779,Z779⟩,(R u62 (R u46 Z2351 46) 62),Z3861,(R Z5315 u100 100)⟩,⟨(R Z1072 u117 117),(R u126 (R u102 Z2818 102) 126),Z4463,(R (R Z5482 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5797 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u29 Z1461 29),Z3355,(R Z4892 u114 114)⟩,⟨⟨(R u29 Z609 29),Z6973,(R u29 Z609 29),(R u29 Z609 29)⟩,(R Z1893 u38 38),Z3617,(R Z5196 u100 100)⟩,⟨⟨Z809,(R (R Z7696 u28 28) u92 92),Z809,Z809⟩,Z2454,(R Z4020 u109 109),(R (R Z5355 u100 100) u109 109)⟩,⟨Z1125,(R Z2876 u127 127),(R Z4659 u117 117),(R (R Z5592 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5823 u109 109) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1559,Z3425,(R Z4946 u114 114)⟩,⟨⟨(R Z702 u110 110),(R (R Z7192 u28 28) u92 92),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u71 Z2016 71),Z3716,Z5245⟩,⟨⟨(R Z887 u20 20),(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u57 Z2512 57),Z4225,(R Z5397 u114 114)⟩,⟨(R u71 Z1163 71),(R u57 Z3020 57),(R Z4745 u114 114),(R Z5630 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5636,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1172 71),(R u63 (R u57 Z3031 57) 63),(R Z4776 u109 109)⟩,⟨⟨(R u7 Z342 7),(R (R Z5833 u109 109) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1584,Z3446,(R Z4958 u109 109)⟩,⟨⟨(R u7 Z710 7),(R (R Z7254 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2023 71),Z3756,(R Z5253 u100 100)⟩,⟨⟨Z917,(R (R Z7767 u28 28) u92 92),Z917,Z917⟩,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z4263,(R Z5403 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5680 u100 100) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1225 84),(R u126 Z3208 126),Z4808⟩,⟨⟨Z454,Z6719,Z454,Z454⟩,Z1641,Z3521,(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2250,Z3823,(R Z5294 u117 117)⟩,⟨(R u84 Z1012 84),(R u84 Z2701 84),(R Z4356 u117 117),Z5441⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5699 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1341,Z3322,(R (R Z4872 u107 107) u117 117)⟩,⟨⟨Z553,Z6866,Z553,Z553⟩,Z1788,Z3579,(R Z5038 u117 117)⟩,⟨⟨Z794,(R (R (R Z7595 u28 28) u52 52) u92 92),Z794,Z794⟩,Z2402,Z3868,(R Z5323 u117 117)⟩,⟨Z1077,Z2829,(R Z4485 u100 100),Z5491⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z5803 u107 107) u114 114) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 Z1539 126),Z3378,(R Z4925 u100 100)⟩,⟨⟨Z653,(R (R (R Z6997 u28 28) u92 92) u108 108),Z653,Z653⟩,(R (R (R u102 Z1974 102) u104 104) u110 110),Z3645,Z5206⟩,⟨⟨(R u1 Z823 1),(R (R (R Z7739 u28 28) u52 52) u92 92),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2461,(R Z4087 u107 107),(R Z5361 u100 100)⟩,⟨(R u7 Z1132 7),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4679 u114 114) u117 117),(R Z5618 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5641 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1191,Z3071,Z4786⟩,⟨⟨(R u71 Z362 71),(R Z5840 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1602 u93 93) u127 127),Z3472,(R Z4962 u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z7339 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2054 u38 38),Z3776,(R (R Z5277 u107 107) u109 109)⟩,⟨⟨Z943,Z7784,Z943,Z943⟩,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z4293,(R Z5408 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z5684 u100 100) u109 109),Z141,Z141⟩,(R u57 Z1239 57),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4833⟩,⟨⟨Z515,(R (R Z6783 u28 28) u92 92),Z515,Z515⟩,(R Z1653 u92 92),Z3545,(R Z5022 u107 107)⟩,⟨⟨Z764,(R (R Z7524 u28 28) u92 92),Z764,Z764⟩,Z2260,Z3830,(R (R Z5299 u114 114) u117 117)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2740 u54 54) u61 61),Z4443,(R (R Z5448 u100 100) u114 114)⟩⟩,⟨⟨⟨Z268,(R (R Z5789 u107 107) u109 109),Z268,Z268⟩,(R Z1364 u28 28),Z3333,(R Z4881 u109 109)⟩,⟨⟨Z561,(R Z6878 u108 108),Z561,Z561⟩,Z1823,Z3594,(R Z5044 u114 114)⟩,⟨⟨Z800,(R (R Z7646 u28 28) u92 92),Z800,Z800⟩,(R u63 Z2420 63),Z3882,(R Z5344 u109 109)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u63 Z2836 63),(R (R Z4599 u107 107) u114 114),(R Z5496 u114 114)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5808 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1545 126),Z3386,(R Z4931 u114 114)⟩,⟨⟨(R u46 Z661 46),(R (R (R Z7072 u28 28) u74 74) u92 92),(R u46 Z661 46),(R u46 Z661 46)⟩,(R u7 Z1986 7),Z3663,(R Z5216 u114 114)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z7751 u28 28) u92 92),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R Z2479 u64 64),(R Z4092 u109 109),(R (R Z5386 u107 107) u117 117)⟩,⟨(R u7 Z1141 7),(R Z2928 u104 104),(R Z4695 u117 117),(R Z5622 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5650,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1205 u20 20),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4792⟩,⟨⟨(R u71 Z368 71),Z5850,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1606,Z3491,(R Z4983 u109 109)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2198,Z3784,(R Z5283 u107 107)⟩,⟨⟨(R u84 Z952 84),(R Z7827 u108 108),(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2635 u52 52),(R Z4300 u117 117),(R Z5413 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5689 u100 100) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,Z1296,(R u126 Z3303 126),(R Z4842 u100 100)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z6818,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R Z1657 u92 92),Z3563,(R Z5027 u107 107)⟩,⟨⟨Z774,(R (R Z7568 u28 28) u92 92),Z774,Z774⟩,(R u46 Z2299 46),Z3858,(R Z5307 u117 117)⟩,⟨(R u29 Z1038 29),(R Z2745 u61 61),(R Z4455 u117 117),(R Z5476 u107 107)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5793 u107 107) u109 109),(R u102 Z293 102),(R u102 Z293 102)⟩,(R (R Z1388 u89 89) u92 92),Z3351,(R Z4889 u114 114)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z6929,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R (R Z1842 u34 34) u52 52),Z3614,(R Z5052 u117 117)⟩,⟨⟨Z806,(R (R Z7690 u28 28) u92 92),Z806,Z806⟩,(R (R Z2451 u109 109) u127 127),Z3985,Z5349⟩,⟨Z1108,(R (R Z2873 u117 117) u127 127),(R (R Z4628 u109 109) u114 114),(R (R Z5589 u100 100) u107 107)⟩⟩,⟨⟨⟨Z334,(R (R Z5819 u109 109) u117 117),Z334,Z334⟩,(R u29 Z1556 29),Z3413,Z4937⟩,⟨⟨Z680,(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108),Z680,Z680⟩,(R u7 Z1995 7),Z3691,(R Z5241 u114 114)⟩,⟨⟨Z881,(R (R (R Z7755 u28 28) u92 92) u108 108),Z881,Z881⟩,(R (R Z2504 u104 104) u110 110),Z4203,(R (R Z5393 u109 109) u117 117)⟩,⟨(R u7 Z1148 7),(R u57 Z2946 57),Z4734,(R Z5627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5675 u100 100) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1219 84),(R (R (R (R Z3121 u92 92) u108 108) u122 122) u123 123),Z4797⟩,⟨⟨(R u1 Z398 1),(R Z5864 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3503,Z4989⟩,⟨⟨(R u71 Z740 71),(R Z7366 u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z2213 u41 41),Z3803,(R Z5289 u109 109)⟩,⟨(R u84 Z1000 84),(R (R Z2663 u113 113) u123 123),(R Z4340 u109 109),Z5436⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),Z3317,(R Z4847 u100 100)⟩,⟨⟨Z547,(R (R (R Z6846 u28 28) u52 52) u92 92),Z547,Z547⟩,Z1767,Z3570,(R Z5033 u109 109)⟩,⟨⟨Z780,(R (R Z7591 u28 28) u92 92),Z780,Z780⟩,(R u62 (R u46 Z2358 46) 62),Z3862,(R Z5318 u107 107)⟩,⟨(R (R Z1073 u93 93) u117 117),Z2825,Z4464,(R (R Z5484 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5798 u107 107) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),Z3357,(R Z4894 u117 117)⟩,⟨⟨Z621,Z6979,Z621,Z621⟩,(R Z1894 u38 38),Z3619,(R Z5200 u109 109)⟩,⟨⟨Z810,(R (R Z7734 u28 28) u92 92),Z810,Z810⟩,(R u46 Z2455 46),(R Z4028 u114 114),(R Z5356 u100 100)⟩,⟨Z1126,(R (R Z2877 u117 117) u127 127),Z4661,(R (R Z5594 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u63 Z1560 63),Z3427,(R Z4948 u117 117)⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R (R Z7217 u28 28) u92 92),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,(R u71 Z2018 71),Z3718,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨(R Z888 u20 20),(R (R (R Z7762 u28 28) u92 92) u104 104),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u57 Z2515 57),Z4228,Z5398⟩,⟨(R u71 Z1165 71),(R u57 Z3021 57),(R Z4747 u117 117),(R Z5632 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5638 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1175 71),(R u57 Z3032 57),(R Z4778 u114 114)⟩,⟨⟨(R u7 Z343 7),(R Z5835 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1585,Z3469,Z4959⟩,⟨⟨(R u7 Z713 7),(R (R Z7322 u28 28) u92 92),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2036,Z3762,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z7768 u28 28) u52 52) u92 92),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4284 u109 109),(R (R Z5404 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5681 u100 100) u109 109) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1226 84),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4809 u117 117)⟩,⟨⟨(R Z462 u42 42),Z6720,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1642,Z3522,(R Z4999 u100 100)⟩,⟨⟨(R u71 Z749 71),(R (R Z7450 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2251,Z3826,Z5295⟩,⟨(R u84 Z1015 84),(R u84 Z2710 84),Z4360,(R (R Z5445 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5702 u100 100) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1358,Z3325,(R Z4874 u107 107)⟩,⟨⟨Z555,(R Z6867 u52 52),Z555,Z555⟩,(R (R (R Z1813 u97 97) u100 100) u107 107),Z3589,Z5039⟩,⟨⟨Z796,(R (R Z7596 u28 28) u92 92),Z796,Z796⟩,(R u63 Z2404 63),Z3875,Z5324⟩,⟨Z1079,(R u63 Z2830 63),(R (R Z4492 u100 100) u114 114),Z5492⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5804 u107 107) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 Z1541 126),Z3382,(R Z4928 u107 107)⟩,⟨⟨(R u46 Z656 46),Z7003,(R u46 Z656 46),(R u46 Z656 46)⟩,Z1977,Z3647,Z5209⟩,⟨⟨(R u1 Z825 1),(R (R Z7748 u28 28) u92 92),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2463,(R Z4088 u107 107),(R Z5383 u107 107)⟩,⟨(R u7 Z1135 7),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4683 u114 114),(R (R Z5619 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R Z5643 u117 117),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,Z1197,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4787 u100 100)⟩,⟨⟨(R u71 Z363 71),(R Z5841 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1603 u93 93) u127 127),Z3475,Z4964⟩,⟨⟨(R u7 Z720 7),Z7340,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2055,Z3778,(R (R Z5279 u107 107) u114 114)⟩,⟨⟨(R u84 Z945 84),(R (R Z7787 u104 104) u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2613,(R Z4297 u117 117),Z5409⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5685 u100 100) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u57 (R u29 Z1242 29) 57),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4834 u117 117)⟩,⟨⟨Z517,Z6794,Z517,Z517⟩,(R Z1654 u92 92),Z3546,(R (R Z5023 u107 107) u114 114)⟩,⟨⟨Z768,(R (R (R Z7526 u28 28) u92 92) u104 104),Z768,Z768⟩,Z2261,Z3833,(R Z5301 u114 114)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z2741 u54 54) u61 61),(R Z4447 u114 114),(R Z5452 u100 100)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5790 u107 107) u109 109) u114 114),(R Z269 u38 38),(R Z269 u38 38)⟩,(R Z1365 u28 28),Z3335,(R Z4883 u114 114)⟩,⟨⟨Z564,(R (R Z6879 u52 52) u108 108),Z564,Z564⟩,Z1825,Z3595,(R Z5045 u114 114)⟩,⟨⟨Z802,(R (R (R Z7647 u28 28) u92 92) u104 104),Z802,Z802⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3883,(R Z5346 u114 114)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u63 Z2839 63),(R Z4621 u109 109),(R Z5499 u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5809 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u126 Z1546 126),Z3388,(R Z4933 u117 117)⟩,⟨⟨Z663,(R (R (R Z7097 u28 28) u74 74) u92 92),Z663,Z663⟩,(R u7 Z1987 7),Z3670,(R Z5218 u117 117)⟩,⟨⟨Z864,(R (R (R Z7752 u28 28) u52 52) u92 92),Z864,Z864⟩,(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z4100 u114 114),(R Z5388 u107 107)⟩,⟨(R u7 Z1143 7),(R Z2930 u104 104),(R Z4711 u117 117),(R Z5623 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1207 u20 20),(R (R (R Z3118 u108 108) u122 122) u123 123),(R Z4793 u114 114)⟩,⟨⟨(R Z386 u104 104),(R Z5855 u114 114),(R Z386 u104 104),(R Z386 u104 104)⟩,Z1614,Z3498,Z4984⟩,⟨⟨(R u71 Z733 71),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2207,Z3786,(R Z5285 u109 109)⟩,⟨⟨Z958,(R (R Z7828 u52 52) u108 108),Z958,Z958⟩,(R Z2637 u52 52),Z4307,Z5415⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5690 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u126 Z3304 126),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R Z544 u107 107),(R (R Z6841 u28 28) u92 92),(R Z544 u107 107),(R Z544 u107 107)⟩,(R Z1658 u92 92),Z3564,(R Z5029 u109 109)⟩,⟨⟨Z775,(R (R Z7578 u28 28) u92 92),Z775,Z775⟩,(R u46 Z2304 46),Z3859,(R Z5308 u117 117)⟩,⟨Z1046,(R u126 (R u102 Z2812 102) 126),(R Z4456 u117 117),(R (R Z5477 u107 107) u117 117)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z5794 u107 107) u109 109),(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z3352,(R (R Z4890 u114 114) u117 117)⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),Z6931,(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,(R Z1843 u52 52),Z3615,Z5054⟩,⟨⟨Z807,(R (R (R Z7692 u28 28) u92 92) u104 104),Z807,Z807⟩,(R (R Z2452 u107 107) u127 127),Z3987,Z5350⟩,⟨Z1123,(R Z2874 u117 117),(R (R Z4635 u109 109) u117 117),(R (R Z5590 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5820 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u63 (R u29 Z1557 29) 63),Z3415,(R Z4944 u109 109)⟩,⟨⟨Z692,(R Z7139 u74 74),Z692,Z692⟩,(R u7 Z1996 7),Z3694,(R Z5243 u117 117)⟩,⟨⟨Z882,(R (R (R (R Z7759 u28 28) u92 92) u104 104) u108 108),Z882,Z882⟩,(R (R (R Z2506 u104 104) u108 108) u110 110),(R Z4221 u109 109),(R Z5394 u109 109)⟩,⟨(R u7 Z1149 7),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),Z4735,(R (R Z5628 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1220 84),(R (R (R Z3123 u92 92) u108 108) u122 122),(R Z4801 u100 100)⟩,⟨⟨Z443,Z5866,Z443,Z443⟩,Z1634,Z3505,(R (R Z4994 u100 100) u109 109)⟩,⟨⟨(R u71 Z742 71),(R (R Z7413 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2247,Z3805,(R Z5290 u109 109)⟩,⟨(R u84 Z1006 84),(R (R Z2665 u113 113) u123 123),Z4343,(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5695 u100 100) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),Z3318,(R (R Z4868 u107 107) u109 109)⟩,⟨⟨Z548,Z6849,Z548,Z548⟩,Z1770,Z3572,(R Z5034 u109 109)⟩,⟨⟨Z781,(R (R (R Z7592 u28 28) u92 92) u104 104),Z781,Z781⟩,(R u62 (R u46 Z2364 46) 62),Z3863,Z5320⟩,⟨(R (R Z1074 u93 93) u117 117),Z2826,(R (R Z4477 u100 100) u107 107),(R Z5486 u109 109)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5799 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),Z3359,(R Z4899 u117 117)⟩,⟨⟨(R (R Z646 u73 73) u93 93),Z6981,(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,(R (R (R Z1923 u97 97) u109 109) u117 117),Z3620,(R Z5202 u114 114)⟩,⟨⟨Z811,(R (R Z7735 u28 28) u92 92),Z811,Z811⟩,(R u46 Z2456 46),Z4056,(R (R Z5357 u100 100) u114 114)⟩,⟨Z1127,Z2878,Z4663,(R Z5595 u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5825 u109 109) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u63 Z1563 63),Z3428,Z4950⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R (R Z7250 u28 28) u92 92),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,(R u71 Z2019 71),Z3719,(R (R Z5250 u100 100) u109 109)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u57 Z2516 57),(R Z4232 u114 114),(R Z5399 u117 117)⟩,⟨(R u71 Z1167 71),(R u57 Z3022 57),Z4749,Z5633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16938 ok16938)
