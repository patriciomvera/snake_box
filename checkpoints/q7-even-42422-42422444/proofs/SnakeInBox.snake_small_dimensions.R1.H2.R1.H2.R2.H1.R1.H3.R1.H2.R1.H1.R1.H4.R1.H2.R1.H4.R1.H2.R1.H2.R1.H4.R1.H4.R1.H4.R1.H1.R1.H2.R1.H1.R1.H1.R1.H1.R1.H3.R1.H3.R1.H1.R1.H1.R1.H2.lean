import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 55528894275589) (lf 1008922871206674443) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 9150620983040286703660) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642343) (lf 5534653800828964536328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 756683911430455428) (lf 864776899690758172) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104984289417) (lf 98966515908636) (lf 128104984289417) (lf 128104984289417)) (node (lf 6376005711) (lf 9150620987438333214772) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 6051225687487578062860) (lf 958563) (lf 958563))) (node (node (lf 5570224147) (lf 954857684640038923) (lf 5570224147) (lf 5570224147)) (node (lf 91882494649641645356941328) (lf 7822194198753371848744) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311441649815) (lf 136347495727162) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 738675003700281370) (lf 3195139) (lf 3195139))) (node (node (lf 10671595675) (lf 7114014731) (lf 10671595675) (lf 10671595675)) (node (lf 8120705079) (lf 8855401018067335692328) (lf 8120705079) (lf 8120705079)) (node (lf 53332689952801) (lf 15435874404) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 8781695105466144456742) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1117010364661170262) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1008905279020417076) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957033582760) (lf 747672307484590088) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 112710479126669) (lf 85771235967004) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 8486322014807327686684) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 12214632502) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 7453223273088327909388) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 98959939239947) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 819747495050919976) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 9150503900445091135552) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 8560262112390119358490) (lf 3195149) (lf 3195149))) (node (node (lf 120956816408716) (lf 1008911876090232839) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362575931) (lf 810742494819418156) (lf 4362575931) (lf 4362575931)) (node (lf 6778806307) (lf 1008922871475208276) (lf 6778806307) (lf 6778806307)) (node (lf 3473723) (lf 7969930285327948841008) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3473779) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 131948912394251) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 126457193447558) (lf 112162266251316) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584211047) (lf 7453250292487068925960) (lf 7584211047) (lf 7584211047))) (node (node (lf 647179) (lf 11275395112) (lf 647179) (lf 647179)) (node (lf 130303739125901) (lf 864776897073512476) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761491) (lf 963875879145439290) (lf 1761491) (lf 1761491)) (node (lf 974935) (lf 7969849200743446724620) (lf 974935) (lf 974935))) (node (node (lf 117108525670533) (lf 1116991672963498036) (lf 117108525670533) (lf 117108525670533)) (node (lf 33538661720085) (lf 7527136365566029725736) (lf 33538661720085) (lf 33538661720085)) (node (lf 14161633435) (lf 9150593972437638709312) (lf 14161633435) (lf 14161633435)) (node (lf 3375389) (lf 8191102056431446442020) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 14362435670) (lf 14966579355) (lf 14966579355)) (node (lf 4228341807) (lf 94565114003500) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616135) (lf 1080981565830103126) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 8191327255104513048646) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 7046766629) (lf 8855193845887406506012) (lf 7046766629) (lf 7046766629)) (node (lf 1495239061920055308) (lf 7896161325630509187124) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129454063665) (lf 666609712812425228) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731785) (lf 1080956278874701864) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 963856088875843612) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 1080976068271767610) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775456473) (lf 7674755343157132083220) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118209782145171) (lf 100064618643510) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 8265060171711282511912) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 14227898452) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 8560054953404329705510) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 16107266160) (lf 11476967587) (lf 11476967587)) (node (lf 4362477601) (lf 136350985551916) (lf 4362477601) (lf 4362477601)) (node (lf 131407143526567) (lf 131948912394340) (lf 131407143526567) (lf 131407143526567)) (lf 3375445)))) (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 116555346771979) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 819754092120686644) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227497) (lf 5682272789415183171592) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 614411) (lf 918820090991050763) (lf 614411) (lf 614411)) (node (lf 1044931881915957384) (lf 8264952078723155656732) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449731147) (lf 12214288438) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7010456379322219577356) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 6715425583125804515368) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 112163071557696) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 6125057707475405668378) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 136347495383051) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120606761) (lf 1008898682622050344) (lf 8120606761) (lf 8120606761)) (node (lf 1585320401457250336) (lf 15435907174) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 7969849217236121141290) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 123154631311456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 116561454579844) (lf 1080962874132086836) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076604459) (lf 7231862342004387381256) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 1116978478823964700) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 918820090991296540) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430988) (lf 136351656640566) (lf 131956429430988) (lf 131956429430988)) (node (lf 958565) (lf 7453232280287582666764) (lf 958565) (lf 958565))) (node (node (lf 10537312403) (lf 12080701492) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 9150404808059149271080) (lf 12282405043) (lf 12282405043)) (node (lf 14564384981) (lf 8486457142587358347328) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 1044925280483049504) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 105562445267008) (lf 2214846491) (lf 2214846491)) (node (lf 4362575925) (lf 7896017206044386557996) (lf 4362575925) (lf 4362575925)) (node (lf 15504007363) (lf 1035944469373681748) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 8781695110963702595632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 6346436651858344083484) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175202411205714526218) (lf 12080414772) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7449960551) (lf 7969849198544423469064) (lf 7449960551) (lf 7449960551))) (node (node (lf 81605370723245044590002182) (lf 954855489039663144) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 112160655638556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 1116998268757737530) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 8781695091172493295628) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 864791193073483830) (lf 1237015) (lf 1237015)) (node (lf 134152566751380) (lf 864783494143279144) (lf 134152566751380) (lf 134152566751380)) (node (lf 120960373571738) (lf 1116998268758081600) (lf 120960373571738) (lf 120960373571738)) (node (lf 3522845) (lf 7969759141945038684196) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293661) (lf 15033524320) (lf 53330676293661) (lf 53330676293661)) (node (lf 105565935550622) (lf 8265006130714777223212) (lf 105565935550622) (lf 105565935550622)) (node (lf 108203214782563847118798918) (lf 1117010363385987158) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 8560262138778398425162) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 7084324429206577840156) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871749) (lf 8855392017465150701620) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107185) (lf 6493920523659648335884) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5436088337) (lf 810742494416699403) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 8855446047466539712540) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1080980466318344250) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905574121688) (lf 7969741119849947774998) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14563860629) (lf 1080963973643681803) (lf 14563860629) (lf 14563860629)) (node (lf 135802505322663) (lf 9150503887250951602216) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 136353669906516) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 8191210143922015158310) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 1008918473160097803) (lf 12013854883) (lf 12013854883)) (node (lf 1581246) (lf 8486457131592242069548) (lf 1581246) (lf 1581246)) (node (lf 131407143297191) (lf 9150666050922397696102) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3408231) (lf 548875) (lf 548875)) (node (lf 99517145063557) (lf 1008923973604081750) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412128323) (lf 7896026217641687826484) (lf 46734412128323) (lf 46734412128323)) (node (lf 13282196226605860044840) (lf 8191029983444245594120) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1663115) (lf 954848888546885643) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 8855247889082935050268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 105565330604086) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 747674506507845644) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 94567328940076) (lf 12013756563) (lf 12013756563)) (node (lf 132503030800529) (lf 7527082322370501181480) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002144061571222) (lf 12885721152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 7010528444612839030810) (lf 3547567) (lf 3547567))) (node (node (lf 33537319477269) (lf 12885426187) (lf 33537319477269) (lf 33537319477269)) (node (lf 1405189058061565992) (lf 92366091092008) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123709958095064) (lf 16643981418) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522871) (lf 7674755355251759988778) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 1117015862219309152) (lf 100616656707747) (lf 100616656707747)) (node (lf 56630687883331) (lf 7822284277342989189172) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630361895557480490) (lf 6494001586253917896712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980976582794) (lf 810740295393411083) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068316686594672508964) (lf 85768618328092) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1728595) (lf 8855392018564662329398) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 7969759128750899150860) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283283) (lf 954862086377865268) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 954855485616898088) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 8265105220901695832128) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293461) (lf 972874282441244704) (lf 3293461) (lf 3293461))) (node (node (lf 2080595991) (lf 13691314252) (lf 2080595991) (lf 2080595991)) (node (lf 4094074909) (lf 9150395803058917769260) (lf 4094074909) (lf 4094074909)) (node (lf 57731139018789) (lf 9150621005030519259220) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 8781541996272953114686) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 7084306414808068325404) (lf 57727649128487) (lf 57727649128487)) (node (lf 112163810721930) (lf 136351522422836) (lf 112163810721930) (lf 112163810721930)) (node (lf 16108085478) (lf 7674755336560062316552) (lf 16108085478) (lf 16108085478))) (node (node (lf 1302667) (lf 1008898681950502923) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 10469802012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 15033172026) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781975) (lf 7453178241490100633620) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238822162438) (lf 12214919222) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691405351) (lf 116559507521576) (lf 3691405351) (lf 3691405351)) (node (lf 1810637) (lf 123158993305676) (lf 1810637) (lf 1810637)) (node (lf 3244321) (lf 8560081973902582349860) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972919820304) (lf 1138788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819284126) (lf 112161729380396) (lf 12819284126) (lf 12819284126)) (node (lf 128108608643271) (lf 1080987063388242016) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 8781650096957661364312) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8264916049926136627228) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132676) (lf 8486466143189543338036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057856689) (lf 7453151215494289850380) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940557) (lf 94567328596012) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605713) (lf 1035913683316555804) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 1080981565829988410) (lf 52232641372183) (lf 52232641372183)) (node (lf 16376496348) (lf 7969849206241004863510) (lf 16376496348) (lf 16376496348))) (node (node (lf 14496743572) (lf 105562444922938) (lf 14496743572) (lf 14496743572)) (node (lf 1107989974220161190) (lf 8486457129393218813992) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321431) (lf 14362165334) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 8191246172719034187814) (lf 3375405) (lf 3375405))) (node (node (lf 8338730055520019054755) (lf 112159514984524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 963864885371519020) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 1103509463061299236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 1035945571368353878) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11953868503918561476612) (lf 12080070708) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136904835915945) (lf 6272586614173472079880) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000833945388945089052676) (lf 1008892087766876188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11544125578) (lf 100066027552796) (lf 11544125578) (lf 11544125578)) (node (lf 62128917192721) (lf 112162400469046) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 936825693675978764) (lf 2023651) (lf 2023651))) (node (node (lf 29139004465171) (lf 1080958477897957420) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080961228892078224) (lf 8486313014205142695976) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 136352327729216) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 8191120065332397817882) (lf 3227913) (lf 3227913))) (node (node (lf 10478020867438799912972) (lf 918839886428602432) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11584834534455804051498) (lf 8855473075661373751336) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1859683) (lf 1080976068271964236) (lf 1859683) (lf 1859683)) (node (lf 3277113) (lf 8781695107665167712298) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 819747502366670982) (lf 131950724382820) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12027736550504854511622) (lf 8486367063997741006900) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131957301805228) (lf 7674593206973476683784) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 385041) (lf 92362869374987) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 105563585773596) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 9150620988537844842550) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 7674638245168773726220) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925125) (lf 98965375500340) (lf 12147925125) (lf 12147925125)) (node (lf 3557187605) (lf 1035920280117526568) (lf 3557187605) (lf 3557187605)) (node (lf 1117015867454570708) (lf 8855401031261475225664) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277079) (lf 1071984262045827104) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (node (lf 4362592315) (lf 954857684640153644) (lf 4362592315) (lf 4362592315)) (node (lf 13134604253569890156580) (lf 1008923970986836054) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342661) (lf 7969930296323065118788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 3288670245) (lf 7895963154052764991516) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 918833286741590068) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 8560262102494514708488) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 92366090600459) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 16107044922) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147497) (lf 882786895388737556) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282224791) (lf 918834388870463542) (lf 12282224791) (lf 12282224791)) (node (lf 3691307031) (lf 126455112319016) (lf 3691307031) (lf 3691307031)) (node (lf 15101304989) (lf 131955086458956) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 8560226089090658467876) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 868363) (lf 2617548835) (lf 2617548835)) (node (lf 4362592289) (lf 11543543852) (lf 4362592289) (lf 4362592289)) (node (lf 131407277777063) (lf 1117015860944126048) (lf 131407277777063) (lf 131407277777063)) (lf 3244369))) (node (node (node (lf 1188972292462395396) (lf 810733704162213916) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128104447402121) (lf 9150359765465805717532) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 8486511179185817124916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587504) (lf 8559955859918876213260) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 936845489248239752) (lf 11543830572) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 91880723694654925561987088) (lf 6641602578033813061672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748167) (lf 1080987063388209210) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640521278) (lf 8191327228716233981974) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1269787) (lf 116557292929082) (lf 1269787) (lf 1269787)) (node (lf 4362526773) (lf 8265105207707556298792) (lf 4362526773) (lf 4362526773)) (node (lf 123160269340830) (lf 126458870415456) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178801) (lf 8191327237512327004198) (lf 3178801) (lf 3178801))) (node (node (lf 55528357437477) (lf 963886877550231636) (lf 55528357437477) (lf 55528357437477)) (node (lf 6644359235) (lf 9150593961442522431532) (lf 6644359235) (lf 6644359235)) (node (lf 1908841) (lf 936853183950094398) (lf 1908841) (lf 1908841)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 1008922874092453972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1080958476085968940) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 5682227753418909384712) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 106507) (lf 10470088732) (lf 106507) (lf 106507)) (node (lf 792726454291169416) (lf 7527082315773431414812) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449747535) (lf 1116991671688314932) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 6125012663782550487052) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 954857688331354156) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766697) (lf 7895981175048344272936) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 1117019159478976570) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227907) (lf 765696601867157530) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 9329000506) (lf 10537361555) (lf 10537361555)) (node (lf 8120623145) (lf 9150548923247225389096) (lf 8120623145) (lf 8120623145)) (node (lf 53332287299617) (lf 868452) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326257) (lf 7969786166841337839658) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 123152013983755) (lf 56628540153895) (lf 56628540153895)) (node (lf 116561924366530) (lf 98962757861428) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355080093864) (lf 972852292208558088) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 95118293049477) (lf 1080949681536499740) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350187) (lf 9150404801462079504412) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085556881) (lf 126456051843126) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 7674584201973245181964) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122309) (lf 98965375107124) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 7084369471799921393704) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248956297302) (lf 7896161332227578953792) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3244301) (lf 8781695098869074690074) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 1008911876090232843) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124085) (lf 7084360466799689891884) (lf 4094124085) (lf 4094124085)) (node (lf 7181492323) (lf 8486511196778003169364) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 8560226095687728234544) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 131950724382826) (lf 1384489) (lf 1384489)) (node (lf 126458200121478) (lf 116560312827956) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856897071) (lf 7674611221371986198536) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385055) (lf 11274616843) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 8486367050803601473564) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 1008911876090232890) (lf 14430134467) (lf 14430134467)) (node (lf 974903) (lf 8781505939988143390732) (lf 974903) (lf 974903))) (node (node (lf 117110136348821) (lf 100059450884107) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025196665124454420) (lf 7822284270745919422504) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122060556353738) (lf 1116998268758032448) (lf 122060556353738) (lf 122060556353738)) (node (lf 3440925) (lf 8560036937906308562980) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 15033171975) (lf 12819095703) (lf 12819095703)) (node (lf 4228341791) (lf 1116987273641410604) (lf 4228341791) (lf 4228341791)) (node (lf 61029942616103) (lf 1117010363385938006) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 8560262136579375169606) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 9150341751067296202780) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 8265096207105371308084) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138960) (lf 6051198665889813790732) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3288473609) (lf 1116985074618007559) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 8486466129995403804700) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 963886874261880890) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437736) (lf 8560226080294565445652) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118209782210711) (lf 100062269456395) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 8486421100596199784488) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338135) (lf 126458065109076) (lf 6510338135) (lf 6510338135)) (node (lf 3227943) (lf 7969786164642314584102) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 16644104312) (lf 12013838499) (lf 12013838499)) (node (lf 11806208975238779502624) (lf 918828888695078956) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 127008828350631) (lf 136347495776356) (lf 127008828350631) (lf 127008828350631)) (lf 3391829)))) (node (node (node (node (lf 548871) (lf 3506533) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 1080980468130512980) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235375299) (lf 7084369478396991160372) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738601) (lf 675614713043927048) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155211) (lf 918820095219302428) (lf 1155211) (lf 1155211)) (node (lf 1044931881915941000) (lf 810733701544968220) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6375989319) (lf 100062269489206) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7231817308207136849932) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1008900883859898412) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 810740295796162600) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804116066455) (lf 116561118134336) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 6272631660065350516762) (lf 3416479) (lf 3416479))) (node (node (lf 18143888236557) (lf 136348770959418) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705065) (lf 8855446054063609479208) (lf 8120705065) (lf 8120705065)) (node (lf 1585320401054597152) (lf 131956831289446) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522869) (lf 8191210146121038413866) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1080987063388209163) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954875284410613892) (lf 1116991671687921716) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545429098570) (lf 8191093033839028895752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 6346382602072256233604) (lf 774711497837576203) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538393350181) (lf 954848888547131420) (lf 33538393350181) (lf 33538393350181)) (node (lf 123159329734800) (lf 918834386253217846) (lf 123159329734800) (lf 123159329734800)) (node (lf 958549) (lf 6494019602851450667020) (lf 958549) (lf 958549))) (node (node (lf 12147925139) (lf 12080021515) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 864783491727310888) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 954868681233039424) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260687) (lf 972868784883023904) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 1116998268757737483) (lf 2214846487) (lf 2214846487)) (node (lf 4362575917) (lf 8264952087519248678956) (lf 4362575917) (lf 4362575917)) (node (lf 15504007331) (lf 116555346903124) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 7969876249829001691198) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 6641584557038233780252) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328513094859710474) (lf 126455917625396) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 110620845065368920025317422) (lf 8560145008904202862600) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 954855489308098600) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 116558702215196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 13690830906) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 6051225691885624573972) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447049751) (lf 864791188308672523) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098977826827436180) (lf 864783494545932328) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122059885199514) (lf 9150666030031676768320) (lf 122059885199514) (lf 122059885199514)) (node (lf 3522847) (lf 8191120070829955956772) (lf 3522847) (lf 3522847))) (node (node (lf 10625612834976808796176) (lf 819207) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12886466742) (lf 864785693166534700) (lf 12886466742) (lf 12886466742)) (node (lf 108203214782563847118798886) (lf 9150666042126304673878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375437) (lf 8781695125257353756746) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 7046766601) (lf 94568469331996) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871693) (lf 9150539922645040398388) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192074449) (lf 7010429357724455305228) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436219409) (lf 810742500255236140) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446959) (lf 1035913683048103964) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106488855) (lf 1117009263874179130) (lf 48934106488855) (lf 48934106488855)) (node (lf 958525) (lf 8191102048734865047574) (lf 958525) (lf 958525))) (node (node (lf 14563860617) (lf 1116992772206690358) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322647) (lf 7896161319033439420456) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376054863) (lf 123159664394326) (lf 6376054863) (lf 6376054863)) (node (lf 3408169) (lf 8560145025396877279270) (lf 3408169) (lf 3408169))) (node (node (lf 15235080355) (lf 1008918476045942860) (lf 15235080355) (lf 15235080355)) (node (lf 12953567408) (lf 8855392013067104190508) (lf 12953567408) (lf 12953567408)) (node (lf 135805189808295) (lf 1117024657037197418) (lf 135805189808295) (lf 135805189808295)) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 117656804687958) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042021443) (lf 8486322028001467220020) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282196226605860028456) (lf 693629111553441800) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1155085) (lf 954848892238331932) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9150395794262824747036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 7822284278442500816950) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 765688905285763084) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 94565113888779) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 7822230227550390878248) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076770979996205891734) (lf 126456722931776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 7305676349792728727578) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799962132) (lf 12886040640) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1405189058732671016) (lf 1080956277062664232) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123709958095056) (lf 136355548954736) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178809) (lf 8191264189316566958122) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 7114358795) (lf 127004935774371) (lf 127004935774371)) (node (lf 12027664488512300269574) (lf 7896071253637961613364) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177933) (lf 7010510420318724866056) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980775231620) (lf 810740301231980584) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068316686594672508940) (lf 85769020981276) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839167571) (lf 9150548930943806783542) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 8191120057635816423436) (lf 2007221) (lf 2007221))) (node (node (lf 10537312389) (lf 963869285632622644) (lf 10537312389) (lf 10537312389)) (node (lf 819754100241744018) (lf 963862685005856808) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101272277) (lf 963875880085143616) (lf 15101272277) (lf 15101272277)) (node (lf 3326229) (lf 882809985133166624) (lf 3326229) (lf 3326229))) (node (node (lf 4228112411) (lf 13690830859) (lf 4228112411) (lf 4228112411)) (node (lf 4094009373) (lf 100067101294636) (lf 4094009373) (lf 4094009373)) (node (lf 13134604255219359170628) (lf 1080980466318524500) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3227973) (lf 8781587032269226901566) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 92369446043676) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 1966319) (lf 8560199052099731406856) (lf 1966319) (lf 1966319))) (node (node (lf 1302663) (lf 92365687947275) (lf 1302663) (lf 1302663)) (node (lf 1062946280693858444) (lf 126454307012636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623764) (lf 819258) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781943) (lf 8781343814799604269076) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965446) (lf 12214255627) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691405335) (lf 117659019165736) (lf 3691405335) (lf 3691405335)) (node (lf 1810589) (lf 13691027532) (lf 1810589) (lf 1810589)) (node (lf 3277089) (lf 7969849213937586257956) (lf 3277089) (lf 3277089))) (node (node (lf 10625756967207516225552) (lf 15436144742) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 1117015860944076896) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539277) (lf 8781695132953935151192) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9740061023700435124228) (lf 756690508633669660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 774704904525938716) (lf 128104447402149) (lf 128104447402149)) (node (lf 8117504253868195217548) (lf 8855401024664405458996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057660081) (lf 7674512144379207122956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456905) (lf 864785690750451723) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 8855473069064303984668) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 1117010363385823290) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7449862207) (lf 8191210135125922136086) (lf 7449862207) (lf 7449862207))) (node (node (lf 118757323341960) (lf 1105978) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220161174) (lf 954855487093506088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321375) (lf 131955757547606) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 7969903258232626429990) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 112157300195339) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 9150548925446248644652) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 855777395541000234) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (node (lf 810740302977712260) (lf 1080981567373705302) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 11953940561512599404548) (lf 918833285130829876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803241) (lf 7305604282303086018568) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 85768618082315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94569476931722) (lf 7822239228152575868956) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396644407632502292496) (lf 116560447045686) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023635) (lf 6125057699778824273932) (lf 2023635) (lf 2023635))) (node (node (lf 46731190509587) (lf 1116987274916986924) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080969475564863632) (lf 810740299017388072) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287348821) (lf 7896125303430559924288) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 8781415875692177211418) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 954868683447631936) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834534455804051482) (lf 9150620980841263448104) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6913040483) (lf 1117004865827848268) (lf 6913040483) (lf 6913040483)) (node (lf 3309881) (lf 7969849220534656024624) (lf 3309881) (lf 3309881)))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 1035920284480454790) (lf 136348770959460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768159698950) (lf 864790091615698996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 8191102041038283653128) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 864783491727163403) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 7527136358968959959068) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 12885426234) (lf 1745107) (lf 1745107)) (node (lf 8121147479) (lf 7969786150348663422988) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 1080962874132037643) (lf 14295408773) (lf 14295408773)) (node (lf 4094074917) (lf 1080956277062320168) (lf 4094074917) (lf 4094074917)) (node (lf 14967087259) (lf 9150548936441364922432) (lf 14967087259) (lf 14967087259)) (node (lf 3293463) (lf 6494001601647080685604) (lf 3293463) (lf 3293463))) (node (node (lf 86441664369572614550798358) (lf 14227767307) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592311) (lf 963864884029112364) (lf 4362592311) (lf 4362592311)) (node (lf 13134604255219358924836) (lf 8855446079352376918102) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3162439) (lf 8560226106682844512324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 8264898035527627112476) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 8486421107193269551156) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 8781695088973470040072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731789) (lf 92368305733672) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8265096193911231774748) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 16643981370) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147481) (lf 909808493555613716) (lf 8121147481) (lf 8121147481))) (node (node (lf 14429708439) (lf 954863185621057590) (lf 14429708439) (lf 14429708439)) (node (lf 7986405415) (lf 11275157544) (lf 7986405415) (lf 7986405415)) (node (lf 14832804045) (lf 136353133035596) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 8560262117887677497380) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 1138794) (lf 2885984291) (lf 2885984291)) (node (lf 35738356162593) (lf 126455380754476) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805324288199) (lf 9150666047623862812768) (lf 135805324288199) (lf 135805324288199)) (lf 3260753))) (node (node (node (lf 1188972292932182022) (lf 819740903416971292) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318121808009) (lf 6715425576528734748700) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898083468) (lf 8855446060660679245876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919390896) (lf 8781316788803793485836) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1204243) (lf 11543085067) (lf 1204243) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 774711498777133096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 1117015860944044090) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014103650366) (lf 8560262110191096102934) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 32437673631771) (lf 117653516009483) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691421737) (lf 963862685945610280) (lf 3691421737) (lf 3691421737)) (node (lf 1843297) (lf 15033253984) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 8560262118987189125158) (lf 3211569) (lf 3211569))) (node (node (lf 55528894308389) (lf 963886874261880843) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 1080958476085919788) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 1103509466550960216) (lf 62129454243941) (lf 62129454243941)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 116557293060180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1116987273641803820) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 6124949611188743929864) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 221195) (lf 10469212171) (lf 221195) (lf 221195)) (node (lf 1044931881915957412) (lf 7822230220953321111580) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302214727) (lf 9150666023434607001652) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 963864887317676076) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 8264916056523206393896) (lf 97318390276241) (lf 97318390276241)) (node (lf 118211661586583) (lf 136347495776314) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 882790193923620890) (lf 3252619) (lf 3252619))) (node (node (lf 711654513434574986) (lf 131948912001035) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362510377) (lf 1008898682219397160) (lf 4362510377) (lf 4362510377)) (node (lf 1585320401457315920) (lf 16107044964) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 8560081977201117233194) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 1035951068926492768) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284410613892) (lf 1035926877187293236) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1117024664621465768) (lf 6125057697579801018376) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 112710479093893) (lf 1080949679992307723) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 864776894657544220) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579089) (lf 12214681654) (lf 132505178579089) (lf 132505178579089)) (node (lf 1108019663920054450) (lf 7969732107153134878732) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182981059645083369476) (lf 864790093830291508) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 100066832859176) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 8265096213702441074752) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162383) (lf 747687700647411744) (lf 3162383) (lf 3162383))) (node (node (lf 120956816359564) (lf 1008911878976176192) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094124077) (lf 98967589650476) (lf 4094124077) (lf 4094124077)) (node (lf 6913024067) (lf 8855446078252865290324) (lf 6913024067) (lf 6913024067)) (node (lf 3162431) (lf 8560262124484747264048) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 136348770959466) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 117659824472116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 8560054936911655288840) (lf 7584211023) (lf 7584211023))) (node (node (lf 647199) (lf 11275427880) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 8855301932278463594524) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 105559827677242) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 8560226075896518934540) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283269) (lf 100064886734902) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 7896071247040891846696) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060556353690) (lf 1035933474525855808) (lf 122060556353690) (lf 122060556353690)) (node (lf 3473693) (lf 7453250307880231714852) (lf 3473693) (lf 3473693))) (node (node (lf 14966579351) (lf 15033491552) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 105564659515436) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273252903) (lf 8855473100950141190230) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 8781650087062056714310) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 6641602571436743295004) (lf 3288670217) (lf 3288670217)) (node (lf 121510062301387) (lf 954862083760619572) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657386792662138928) (lf 6124985642184786214924) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5435957257) (lf 1116985074618007563) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 8855401011470265925660) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 1008922871206674490) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905708437720) (lf 8781695095570539806740) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7896026205551422750854) (lf 100062672109579) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 918826690074476584) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001951) (lf 14227947604) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 8560081975002093977638) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 16643981323) (lf 15235063971) (lf 15235063971)) (node (lf 12953567408) (lf 8265096202707324796972) (lf 12953567408) (lf 12953567408)) (node (lf 135805726941383) (lf 1117024657037197412) (lf 135805726941383) (lf 135805726941383)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3539301) (lf 155659) (lf 155659)) (node (lf 99517413531813) (lf 1117009264881107028) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 100067638165556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 6051207670890045292552) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269899) (lf 954848888546885639) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8486313007608072929308) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1080963973643714614) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 94567060504620) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 7084360464600666636328) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798002144061571270) (lf 117660629778496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 6272640667264605274138) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 12885426183) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405158271735988264) (lf 9150593959243499175976) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 123710025179345) (lf 136354877866086) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408183) (lf 8781505956480817807402) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1117015861950873696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 116561924366468) (lf 105565196386356) (lf 116561924366468) (lf 116561924366468)) (node (lf 1630363545429098538) (lf 8560027915313891016712) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7526974222789667537028) (lf 774711504212951080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 963856087936090140) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955422757008) (lf 8265096208204882935862) (lf 131955422757008) (lf 131955422757008)) (node (lf 958517) (lf 7010528436916257636364) (lf 958517) (lf 958517))) (node (node (lf 14295408787) (lf 12080734260) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 11274764328) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 8855392024062220468288) (lf 15101272279) (lf 15101272279)) (node (lf 3293455) (lf 855777391849848864) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 1116998270033264704) (lf 4228128799) (lf 4228128799)) (node (lf 4362575901) (lf 810742497637990444) (lf 4362575901) (lf 4362575901)) (node (lf 126459072495778) (lf 1080980466318475348) (lf 126459072495778) (lf 126459072495778)) (node (lf 3522881) (lf 8560172060188781084734) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 6715371533333206204444) (lf 3288670247) (lf 3288670247)) (node (lf 12175328513094792527882) (lf 12080463924) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16108085478) (lf 8781505937789120135176) (lf 16108085478) (lf 16108085478))) (node (node (lf 1187975) (lf 963862688294420520) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 117658213859356) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 14227767354) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 6272586620770541846548) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256632915856606773254) (lf 864791193341919286) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134152566636692) (lf 9150449844055423057960) (lf 134152566636692) (lf 134152566636692)) (node (lf 1843421) (lf 116561923440716) (lf 1843421) (lf 1843421)) (node (lf 3178785) (lf 8560054952304818077732) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164884652048) (lf 1106020) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12886466718) (lf 8486367059599694495788) (lf 12886466718) (lf 12886466718)) (node (lf 108203214755541699262988326) (lf 1035951066443448416) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391821) (lf 8560262142076933308496) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 7822194192156302082076) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 130306155323533) (lf 8265105214304626065460) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074417) (lf 7231790286609372577804) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9731940489) (lf 819749693805658123) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 1080949679992897564) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 1008923970718318650) (lf 52232641470535) (lf 52232641470535)) (node (lf 25502318652) (lf 8781397859094644441110) (lf 25502318652) (lf 25502318652))) (node (node (lf 14563844233) (lf 1116992771199516683) (lf 14563844233) (lf 14563844233)) (node (lf 135801968320663) (lf 8265096200508301541416) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 14362116182) (lf 6376054815) (lf 6376054815)) (node (lf 3162411) (lf 7674728331454972461094) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 112156897542151) (lf 12013887651) (lf 12013887651)) (node (lf 1581232) (lf 9150539918246993887276) (lf 1581232) (lf 1581232)) (node (lf 9076870068535266394310) (lf 666609718516678668) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 117657073123414) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 9150404814656219037748) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 6051225685288554807304) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42334217805837) (lf 963856091224653852) (lf 42334217805837) (lf 42334217805837)) (node (lf 94569476931722) (lf 819740897981153308) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192781) (lf 864791190724673590) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 882782497342226444) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 94567328989228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446778294416) (lf 7896017203845363302440) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9076798002144061472918) (lf 12885770304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 7453250302382673575962) (lf 3178761) (lf 3178761))) (node (node (lf 10478020867438799962124) (lf 918839882200645639) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1405189058732654632) (lf 1116985074618499112) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123709958062288) (lf 954875277900152908) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211577) (lf 8560226092389193351210) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 9329000548) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736546106338197510) (lf 8265006135112823734324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177901) (lf 7305658325498614562824) (lf 16175177901) (lf 16175177901))) (node (node (lf 139275) (lf 819747500218302504) (lf 139275) (lf 139275)) (node (lf 11068316684945203691532) (lf 1080949679992553500) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839151171) (lf 1008906378800791606) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 8560054939110678544396) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 1008905281906409524) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 1008898681950650408) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 8486466149786613104704) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 972881979022753824) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 13691347020) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 864785690750566444) (lf 1564735) (lf 1564735)) (node (lf 13134604255219359170596) (lf 1117009263874359380) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3260741) (lf 8560262132181328658494) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 7046766631) (lf 7527028272577902870556) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 7896125296833490157620) (lf 44535388921925) (lf 44535388921925)) (node (lf 16108085478) (lf 8781587002582412951560) (lf 16108085478) (lf 16108085478))) (node (node (lf 86871083401350) (lf 92368305684520) (lf 86871083401350) (lf 86871083401350)) (node (lf 3288719403) (lf 10469851164) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 15435874362) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577650871) (lf 738671705165398036) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 12214951990) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 123156577386536) (lf 4228309031) (lf 4228309031)) (node (lf 15101305045) (lf 126457528238156) (lf 15101305045) (lf 15101305045)) (node (lf 3293473) (lf 8781505953182282924068) (lf 3293473) (lf 3293473))) (node (node (lf 10625756967207516209168) (lf 15435874315) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4362592317) (lf 117659287601196) (lf 4362592317) (lf 4362592317)) (node (lf 135805726957799) (lf 8855473106447699329120) (lf 135805726957799) (lf 135805726957799)) (lf 3178833))) (node (node (node (lf 1188959098322862084) (lf 774704907143184412) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318121824393) (lf 8486276978811053899804) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707800064226900869260) (lf 9150548929844295155764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789224625) (lf 7969660049559096819724) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940553) (lf 864785695783780396) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446953) (lf 1116978477548781596) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151126) (lf 123152013983802) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640652382) (lf 8781505945485701529622) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14496743560) (lf 1138746) (lf 14496743560) (lf 14496743560)) (node (lf 1107986125593821334) (lf 8855392010868080934952) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025162911) (lf 136353804124246) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506477) (lf 8560199068592405823526) (lf 3506477) (lf 3506477))) (node (node (lf 55528894275619) (lf 112159515033676) (lf 55528894275619) (lf 55528894275619)) (node (lf 6644342851) (lf 1008900881242652716) (lf 6644342851) (lf 6644342851)) (node (lf 9076870068535266164902) (lf 1071950177655177258) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 1117010364392734806) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940565910645915652) (lf 954862082686664756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549880550) (lf 8191047997842755108872) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 81000834017453136398098442) (lf 85771235917852) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11476942986) (lf 7896026204447548293148) (lf 11476942986) (lf 11476942986)) (node (lf 12396716465226540220432) (lf 117659958689846) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023603) (lf 6272631652368769122316) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 819754097288069172) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080969475564830864) (lf 8855247895680004816936) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 66526426882133) (lf 8486421113790339317824) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 7969849208440028119066) (lf 3293449) (lf 3293449))) (node (node (lf 86321998758028) (lf 963875879145439243) (lf 86321998758028) (lf 86321998758028)) (node (lf 11584834534455803985946) (lf 1116985074618548264) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 7181475939) (lf 9150666036628746534988) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7969885249331675054128) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 1117019160485757030) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044291) (lf 8855301945472603127860) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 8560036922513145774088) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 864783496760524840) (lf 253963) (lf 253963)) (node (lf 130304007577771) (lf 7822284264148849655836) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 918839882200645690) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 8560081960708442816524) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670933) (lf 1080962875944468532) (lf 14295670933) (lf 14295670933)) (node (lf 4094074901) (lf 1116985074618155048) (lf 4094074901) (lf 4094074901)) (node (lf 14967005339) (lf 1008911876761583680) (lf 14967005339) (lf 14967005339)) (node (lf 3326231) (lf 7231871364596804927524) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 14228217940) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 1008900880973905964) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 1035945568885309526) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 8560262135479863541828) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 756690506016423964) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495239061920104460) (lf 8855355988668131672116) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913457) (lf 5534689831825006821388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 1080956277062172679) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 8486457122796149047324) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 963882476215304250) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121032793) (lf 1071938082556870676) (lf 8121032793) (lf 8121032793))) (node (node (lf 14429905047) (lf 963870384875814966) (lf 14429905047) (lf 14429905047)) (node (lf 34638307581975) (lf 131952670539816) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 117661971955796) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 8560289139485441769508) (lf 3309861) (lf 3309861))) (node (node (lf 2886000675) (lf 16107233392) (lf 2886000675) (lf 2886000675)) (node (lf 4362575921) (lf 11543593004) (lf 4362575921) (lf 4362575921)) (node (lf 128108608413863) (lf 1080990361923141732) (lf 128108608413863) (lf 128108608413863)) (lf 3293521))) (node (node (node (lf 11342520453) (lf 85765799510023) (lf 11342520453) (lf 11342520453)) (node (lf 128104984289445) (lf 810733698726395932) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465227) (lf 9150593965840568942644) (lf 5436465227) (lf 5436465227)) (node (lf 1085498367650955440) (lf 675616912067182604) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 11543863340) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 7084324435803647606824) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881943) (lf 126450683117626) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162371) (lf 8781650060673777647638) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397651) (lf 123154631229498) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120623157) (lf 8486466136592473571368) (lf 8120623157) (lf 8120623157)) (node (lf 53332690018385) (lf 131956428636256) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 8781623047872106397734) (lf 3244337) (lf 3244337))) (node (node (lf 55528894341157) (lf 963886877818667092) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1116987273641754668) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1071984262515638376) (lf 66527500755045) (lf 66527500755045)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 116557561495636) (lf 95119098552483) (lf 95119098552483)) (node (lf 15235342531) (lf 9150666019036560490540) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642341) (lf 7453115184498247565320) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 352267) (lf 10470121500) (lf 352267) (lf 352267)) (node (lf 1044928033423917192) (lf 7896017197248293535772) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989323) (lf 864791188308705334) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 6493947545257412608012) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 963864887586111532) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 9150359772062875484200) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653068487) (lf 1117024657037197370) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260675) (lf 909811792090497050) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 131950724382778) (lf 1286173) (lf 1286173)) (node (lf 8120705077) (lf 8486511172588747358248) (lf 8120705077) (lf 8120705077)) (node (lf 1585320401457315872) (lf 16643981412) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 7674701312056231444522) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 123152416636939) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112163408068740) (lf 98963160514612) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355549880488) (lf 6493992579054663139336) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 112711552835717) (lf 1080949681804935196) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124898341) (lf 10469457948) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353681) (lf 131953610063926) (lf 132506252353681) (lf 132506252353681)) (node (lf 991349) (lf 8560027917512914272268) (lf 991349) (lf 991349))) (node (node (lf 10182981059645553156100) (lf 12080021511) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3959840803) (lf 8264961092519480180776) (lf 3959840803) (lf 3959840803)) (node (lf 136903762043093) (lf 954868680830386240) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211535) (lf 765702099425329184) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 105562445217856) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 7822230229749414133804) (lf 4094124061) (lf 4094124061)) (node (lf 6913024035) (lf 9150593983432754987092) (lf 6913024035) (lf 6913024035)) (node (lf 3277119) (lf 8781623053369664536624) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 1117024658312331376) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 123157382692916) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 8560081958509419560968) (lf 7584210991) (lf 7584210991))) (node (node (lf 647215) (lf 918826692289069096) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 1080969471201902650) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 8560262104693537964044) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230220957683957892) (lf 864791188308672519) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566751396) (lf 8265006128515753967656) (lf 134152566751396) (lf 134152566751396)) (node (lf 122060556288154) (lf 9150620994035402981440) (lf 122060556288154) (lf 122060556288154)) (node (lf 3490077) (lf 7674611236765148987428) (lf 3490077) (lf 3490077))) (node (node (lf 14966841503) (lf 15033171979) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 7896071249239915102252) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 9150621006130030886998) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 8781695123058330501190) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 774704901707366428) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 8486457135990288580660) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792259289136) (lf 6272559594774731063308) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 3288604689) (lf 1116985075893731368) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 1008892085149630492) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 116554944118842) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933528) (lf 7305658333195195957270) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10134659209) (lf 100064887128118) (lf 10134659209) (lf 10134659209)) (node (lf 105015642742935) (lf 8855355982071061905448) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338127) (lf 131955623329876) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 7969849215037097885734) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 16644137080) (lf 11476983971) (lf 11476983971)) (node (lf 12953567408) (lf 954857685714108460) (lf 12953567408) (lf 12953567408)) (node (lf 135805726941351) (lf 1117019159479009382) (lf 135805726941351) (lf 135805726941351)) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3359079) (lf 286731) (lf 286731)) (node (lf 95119098552453) (lf 1008923973335646294) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 7822239241346715402292) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 6124994647185017716744) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1400971) (lf 954848891969896476) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 810733701947621404) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1116992771199549494) (lf 7449862223) (lf 7449862223)) (node (lf 13651122103079349665842) (lf 738667307118886924) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161207443) (lf 94564711235595) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607913) (lf 98967321215016) (lf 132504104607913) (lf 132504104607913)) (node (lf 8191327264458147414166) (lf 123158187999296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 6494019610548032061466) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 12886007872) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058732671028) (lf 1035920280117870632) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 123709890961617) (lf 16107044970) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473719) (lf 7674728333653995716650) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1117015860944044043) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 1630363545428901930) (lf 6272640657369000624136) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046280383705464964) (lf 810740300963545128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90671650296583557193433100) (lf 1008892084880883740) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131956429430928) (lf 954863183272247350) (lf 131956429430928) (lf 131956429430928)) (node (lf 2040053) (lf 7453250294686092181516) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626131) (lf 954862086109429812) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 918826688061063208) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 9150539929242110165056) (lf 16711885015) (lf 16711885015)) (node (lf 3326223) (lf 909820588183601184) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 13690830855) (lf 6375612447) (lf 6375612447)) (node (lf 4094074925) (lf 8486313016404165951532) (lf 4094074925) (lf 4094074925)) (node (lf 57731139264581) (lf 1117009263874310228) (lf 57731139264581) (lf 57731139264581)) (node (lf 3547567) (lf 8781532989073698357310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 756690503197851676) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980291) (lf 131953475846196) (lf 13758980291) (lf 13758980291)) (node (lf 16108085478) (lf 8191246156226359771144) (lf 16108085478) (lf 16108085478))) (node (node (lf 1302673) (lf 963862688562855976) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 123155772080156) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 14362001466) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 7231817312605183361044) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777031044682629126) (lf 12214255623) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 112161460944936) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 117661435084876) (lf 1810645) (lf 1810645)) (node (lf 3211553) (lf 7969786163542802956324) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207516225564) (lf 819211) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 105565935550622) (lf 9150449846254446313516) (lf 105565935550622) (lf 105565935550622)) (node (lf 131407277777123) (lf 123152416669792) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457357) (lf 8781695128555888640080) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 7895981168451274506268) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886822541) (lf 963869283015376948) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507191877809) (lf 7305577262904345001996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 94561892663307) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 1116978477548732444) (lf 62125695672361) (lf 62125695672361)) (node (lf 47834326425623) (lf 117654455763002) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 7969786155846221561878) (lf 1941725) (lf 1941725))) (node (node (lf 10067542152) (lf 105557411708939) (lf 10067542152) (lf 10067542152)) (node (lf 855784546461073558) (lf 954855486690852904) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12913153249393488019486) (lf 126458199326806) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309867) (lf 7969885243834116915238) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 112156897542155) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 963864884968865836) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1103463281961631756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3228009) (lf 548899) (lf 548899)) (node (lf 810742502202319010) (lf 1035945571099918422) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 55531042021381) (lf 864790088797077556) (lf 55531042021381) (lf 55531042021381)) (node (lf 132506789404841) (lf 6125012661583527231496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 80999653353768227677749252) (lf 1008892084880637963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 94569476931722) (lf 7084369465202851627036) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750395921) (lf 9150449851752004452406) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 909804095509102604) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 1080958476085461003) (lf 1220629) (lf 1220629)) (node (lf 1080969475564863656) (lf 8264952085320225423400) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9076798001593970114710) (lf 131954281152576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 7674611231267590848538) (lf 3211529) (lf 3211529))) (node (node (lf 10478020865789331144716) (lf 918839882200645643) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576050203) (lf 1035920280386322472) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709823844560) (lf 112157300392012) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227961) (lf 8560262121186212380714) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 131948912345099) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736550504384708614) (lf 864790091213045812) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906480301) (lf 7453232278088559411208) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 819747494782369803) (lf 253969) (lf 253969)) (node (lf 11068316686594672459788) (lf 1116978477548388380) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5839151123) (lf 1080963973644058678) (lf 5839151123) (lf 5839151123)) (node (lf 991351) (lf 7453277316283856453644) (lf 991351) (lf 991351))) (node (node (lf 14295474325) (lf 98965375451188) (lf 14295474325) (lf 14295474325)) (node (lf 3557187621) (lf 92365688094760) (lf 3557187621) (lf 3557187621)) (node (lf 16711950553) (lf 963875880487796800) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 1044953867785797664) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 14227767303) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 11543199788) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678058756990325784612) (lf 9150666041026793046100) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293509) (lf 8781695118660283990078) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 7822176177757792567324) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 8265060178308352278580) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958118) (lf 8191327221019652587528) (lf 1958118) (lf 1958118))) (node (node (lf 1187857) (lf 1035920282600914984) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 131951865233436) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486509076) (lf 868410) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 765693303332274196) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 918834384642424843) (lf 12282159251) (lf 12282159251)) (node (lf 4228309015) (lf 11275108392) (lf 4228309015) (lf 4228309015)) (node (lf 15101305037) (lf 13691076684) (lf 15101305037) (lf 15101305037)) (node (lf 3326241) (lf 8560172045895129923620) (lf 3326241) (lf 3326241))) (node (node (lf 1335331) (lf 1106026) (lf 1335331) (lf 1335331)) (node (lf 4362592305) (lf 123156845821996) (lf 4362592305) (lf 4362592305)) (node (lf 131407277777095) (lf 9150621011627589025888) (lf 131407277777095) (lf 131407277777095)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 810733703893778460) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104984289447) (lf 774704904928591900) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898132620) (lf 1008905279289163828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919587536) (lf 8191020978444014092300) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027202705) (lf 11543085063) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 9150666010240467468316) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511405016791359471638) (lf 1035951066443415610) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014640652350) (lf 7674728322658879438870) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14496727176) (lf 112159514787898) (lf 14496727176) (lf 14496727176)) (node (lf 1107989974220062870) (lf 9150539916047970631720) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14967038111) (lf 15033204832) (lf 14967038111) (lf 14967038111)) (node (lf 3522861) (lf 7969930279830390702118) (lf 3522861) (lf 3522861))) (node (node (lf 29140078370853) (lf 1117004867103031372) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033746499) (lf 1008900881645305900) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 909831586185822270) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 810742502202318980) (lf 1117010363385823243) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747289283) (lf 963869282075623476) (lf 117111747289283) (lf 117111747289283)) (node (lf 1117024664621465768) (lf 8781343808202534502408) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 95118293082253) (lf 85769020735499) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 8264961085922410414108) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771728) (lf 123157516910646) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859795) (lf 7231862344203410636812) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509573) (lf 819754091852234763) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466419) (lf 9150395800859894513704) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 8855355995265201438784) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 7674728324857902694426) (lf 3326217) (lf 3326217))) (node (node (lf 120956816408724) (lf 963875882702389312) (lf 120956816408724) (lf 120956816408724)) (node (lf 11584825526706189451290) (lf 9150666016837537234984) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6778806339) (lf 8855401042256591503444) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 7969903263730184568880) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981128999046) (lf 1117019160754192486) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117661100425350) (lf 9150449850652492824628) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584211051) (lf 8781397851398063046664) (lf 7584211051) (lf 7584211051))) (node (node (lf 385035) (lf 11274616839) (lf 385035) (lf 385035)) (node (lf 130303739125925) (lf 7896071240443822080028) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 954868679756480570) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 7453340366678639755276) (lf 974951) (lf 974951))) (node (node (lf 99516339626117) (lf 1116991671687872523) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557072917) (lf 105564391079976) (lf 3557072917) (lf 3557072917)) (node (lf 14966939803) (lf 8855446067257749012544) (lf 14966939803) (lf 14966939803)) (node (lf 3277083) (lf 7674593222366639472676) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 14362402902) (lf 12819095707) (lf 12819095707)) (node (lf 4228341815) (lf 94564711350316) (lf 4228341815) (lf 4228341815)) (node (lf 57731273482311) (lf 117654858530902) (lf 57731273482311) (lf 57731273482311)) (node (lf 3227975) (lf 8781695121958818873412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751766537) (lf 8486258964412544385052) (lf 2751766537) (lf 2751766537)) (node (lf 1495237412451287052) (lf 9150503893848021368884) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 5682263784414951669772) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 1080956277062172683) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 8855392004271011168284) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 112156897542202) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 7453250299084138692628) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 100615985488019) (lf 1008906378532012043) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 136350717116456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832738461) (lf 123159530176596) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 8781695104366632828964) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 16107044875) (lf 11208532131) (lf 11208532131)) (node (lf 4362575905) (lf 131952938975276) (lf 4362575905) (lf 4362575905)) (node (lf 131407143526599) (lf 1117019159478976612) (lf 131407143526599) (lf 131407143526599)) (lf 3342673))) (node (node (node (lf 11342585993) (lf 85771235573788) (lf 11342585993) (lf 11342585993)) (node (lf 128104447385737) (lf 7084360458003596869660) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465223) (lf 1080962874132430900) (lf 5436465223) (lf 5436465223)) (node (lf 1085497268139327664) (lf 693631310576697356) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812127763) (lf 954857688062918700) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491159056) (lf 94569274638376) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 131948912345146) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 8781695096670051434518) (lf 3187075) (lf 3187075))) (node (node (lf 10404224882845061103626) (lf 6711361547) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362526761) (lf 963862686348263464) (lf 4362526761) (lf 4362526761)) (node (lf 53332690018337) (lf 136354475212896) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260721) (lf 8781650069469870669862) (lf 3260721) (lf 3260721))) (node (node (lf 55528357404677) (lf 1008922873824018516) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161584323) (lf 1035922479409578028) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 5460866824533992112136) (lf 57731273498665) (lf 57731273498665)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p34046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ec2c1907b0e49053607e814ca25703cc040c069010109ee027827aa253077c10c51278cea03cc13a83e906391cae2bd81d281931cac06450bb88fa42ea87cd0f916454496079802700424222891c0f701a9422614080808e53018439480c88e6f197c24e472980c21c943948853108a1c5439b908900e5448607781a4a23f1eec38a505b807a416a86bd0d703a501ee030871500f5424e84980c8a0c30b74830511d81ee446a3e4c8550f91446e04780d4a233094c03bc06101921c94429871500ee001c87e407580c201d284ac0c9212a053a03ac075001210ca88bc36707a1445603680d48947128c06a50c180f643040e951138af6127a888c35d0ecd443e01d809aa14b11f403090a4a21b018421a510b807e416a884c0c90e4a214c3ea849c8e5f1cbc064510780c2053a7fec5811ff91c160308704a20b0a8417c51038e4a0322880c06100f543fe3bc83e105fd43f68318228907b216c41e868ea1f7038c3b350f987722c8287bc061049200f403950f58e321df2879c0e1049e0b5c3b350f180c201d2877c061007e01d2851c3db05fd41d62c0849e8ecf018485187f90ece089c009800720e9428e030871d0e76428a849d09304591e9e41387a6a1db19d418c50eb877e25ba83fc019019241fc380476f8ff21dba874c66d0c9d439e0f090e68f6721143d947c58f521f12393c72701913ff6064849f1ffa1c92845c08f2115439e04782b90535439686081caa1c3018406c90e0a1c7033c18a50e1812e01d486fc7190e45437607f814c85230e5c14850db810e0a4286cc8690f3f216c3cf50d7a1321d4286ac1bf0799434e034804d01e60202853c08b01de0b0c85350d1876a0fa2867c63b0bed1c3e38787e890972134425472d8e5a03223f9c7f3100221ba3f1c85b0fc543361d183230735432e11a83708c9b196432650c98d82158c37c50c7837e0f423cec325077e0e6a389c7130f394316335865290cb219c4329042a18708d432b475f81da1d7a3b6c8530ed91d8e4228762a1831d4438cc8450e3142fe03180c9212a055285ec77905fd42ee07580c8a173219c3ce472190aa1c8285bd05d05f53fce34786ed1fe620ea85ad0b10df142ce353904321631bb47f98864a15f36ec401506b8b6a1a3c8358802a15b403c2da485d90ba1bb2853c0550155424e8498762a11f0194853475f8116012c055470994ea2a340fe8aea8dff1d7c3b386ff0e121c543e1908e8f7f1ca4064470581921c9439486ff0e0a1c543df908fa11e01da855c8450f7d42a63b387f90f85429e0ee8228a14b0fdc21a509180c64242851c073000a05327ffc04f1ffd0bf617e80c8a143025c17c909f8e4221543bd509d8122035284dd0950191424684880c8a133211439b509781ce0f8482f50958e6e424e4228728a1231cac809814c85fb1cb417e87818e121e02847c00908691cd64298734a11b018c01e80e120b701cc064905b0e291cfe413873ea117079c14e5089848608e41a7814ca0e341c43af508783620532842c3e105f1420e429875ea1030b3c169808f03c20a723ddc8530f7541fe42a8726a0fb0d3c1e8507b8dfe1d340e6507981ce41de0e580c920b61d3239cc739104e1d9283ac14d00e641ce39a907190a61c52837c0f301a941b606b80d4a0d7219c41d506981ce417a14cc08f0531419e031814c808b0cfc0228202a0cb1c243b3481d90b62072831c76701921c24396421f83860f3210bc2170042087a830c1dd044d417e17c905d81921de482dc8530e49416603681df0471415e03681df0475415643688338cca1c363868832a0a71adc37b8fe19fc21b7a828c0511fed1e4636a815d065e0dca388c7110f211b9635885270dc9413e0f481eb0d49413629a90288e1f1c3c428504b8d621bc2824c30f07d9411e03f8174a08b05741ba50438d6e1be2820c6df0d4e1c2c424478590b61e1281fc13520771acc81d47138e26215e42b86eca07b21642c2503b86520d2281cc1c7079940de3679028a06b161c42cc7fb0e171c2c42c86eca05b40b42c3503383c600da818c055043140be36186f8a05b1f8c42d87faa01b1ac425c85290aba04dc26f47878dda40343c3502b8d9a14bc814c6af0dc920fe41f868e8fcb21343f250278d5e185436586e28fdb219c3f65025909a1e1a811c31301a9408601880330b59407e20c80190f62214c37e501d8dea198c43288671059406e2c29019909621343fe4297811e078414b50178a12140c08a43478d660d1a3d2c2fb0ebe214c3bc444190a61e9221fc06f08821b4421f50158f82404e41387388bb711042e885db0d49404635485bb201f1bb4403900d909a21720f1c1e303ca1a92287c6d10a1e402e0378440a01301bc21f50078d321a7c28850058d961b9a801c55708f5400631b86f08dd31abc374427b80d203cc13d80809fff01a413f80809ffb214c3ea4ffb8256082c01b45158a2a1a6c2874ff980de0fec2204ff780d203d40404ff58abe1bc27f9c86710ad0a560f382949fe32124402c85b10093fbe1588fed8dda1dcc41a885e9fd71a547f4c6371fcf155c3784fe58d461a6c11a83749fc717a47ec4fe1908e36ee43388649b3f367c6d2851d1b75367e28f85211b3d3f7e25e84bf006d3f7619283b71fb70e841cc4fd983ce09027ebcd0d0a3e343a7eacc9d0a3e327a36fc6a70dbd) (ReplayFast.packedGroup 6 0x100c805521f8b2e16441f6917107d14876355883aa43716cc90cc807103d485e355920d09ad10b602d84268847108c011842ca42b119c2545213907648463868666a41f03c4057520d8fd22102905c6cd205148263e7845ca40f153c25d84dea40b07cc1a652038fc620142d9868909a1480625987e309a147fe25d84e2a3fb0ee41ce51fb82ba47e636a8516a3ef0ca48f551f5897213828f9cfed056947c641d88210c6147be25c84dea3db0ca41a551eb8daa05741b951e98d661bc28f3c5610a89479631f862ea3c7206c3e551e18daa05742948510a3bf1f9426951dd8e921bb28edc20d230505060a084e2a3b3206c42b51d78a42134c08b81a4a3ab12ec2a151d382860d2a8e8c13709bd473e17982b2a39b04840cb51cb8eee0ad28e4c30b07d9471e1cf90b90e81471642b832321720e7a8e1c323073d47060448083237546de0448087236d46fe0a1834ca37b0c0c1f351bb892a11728dcc08501060eb40e48194a36f167431851b58f9e1d128d9c0650f8642ac83287bf001e08a28d8c5510a911d2e2e588150e95457e0e5915f012d3ae607280d901c63ae28d7c3f7235b10d48d5d11f00e546a62ac81a4a34f00fc21a91a5a23e43c28d1c04b015946860de810b0309467e31b8478a33b196c2e0864aa1db09f4876519b86ae419a8b5d16b063146660888184a30b03cc0289184a32f06d41ae9066a32b13042a685710a85464e0b284fd02ed464610b821906560d228c7c0df0086116c04d51538e2a01ca2f2d15320c1177e2ef85e50d49412e2ad904aa31b1574378518b880e1014352518986ba437439c8226a30f15740d0518585020202838c1d921ee41c4113518386520d1a3c3c787068546061299100a2ff00ec22d90f121be02628bec35920cd45ee00e80808ce719cc378517981b200ec87851778ab61bc28bac2c70de145ce31a82d0a2e3071c891516f838e03528b6c3f1086545ae31986f0a2d304140b251678e1a1d2a8b2c05d0849458e0e1806b01a945862de900aa2bf1c843a7515d809e02028adc3ff0851439601d818b21c945663898398a2af08a400b8434a2ab0fec8045153a15210e28a8c7390459443e8879060a29f0d64843514d86460e628a5c45b013145262c181cca28f035c8805145806a109a0f1c1e30431450e35786f08f4b0b5c2e1865d0f4a08a28a0c4f102a944fe229849ca27b078c10e513b87e210d23d6c7ad0dd9443e3b28799071944363b187d8a20f403c2dc510386b243f68308739210d43ce0768080a1c30f4c1e450c18e324402200c3fb08510ffe20083ff0d490b2616486f0a14701cc8399086a1431c640395093a1621bd2846c7ff0b094226832871d00e50dde832871d22010dbe1b7869d06ed41d685484349ff71b741c9472980da1ca2433c0612181218e04190a090c3019487e485f80ca424a2edc06f0bb51bfe03386fe90b706ac846450f8a1e144242ac1391ff50a46043829090a7120483a484d85b2428a422c08321c105360d5814c908701bc844483f80de448a41ac1ab220d20ae0d590f2905311fc88648278106443a039c06100e501e603080788b6f1aa42db45b98d5216e2113c065044d026e041809a8527021c149417f810a05fa21bc067086d10d60338434812f020c04b443380ce10ca21dc067087510e6033843884570194115422f80ca08ba114c065045108b6032822c82ab018c0aa414f80c6053a0a8c06302a1054e031815288930224224444b8112112a04cc08301310276041809c86871ab41a144d78d56135a26ac6ab09a9134e35584d2889b022422644d18d5613422ddc6a90b7516ce35485b28b6b1aa42da4817909a20fa409c84d10251fc642687f0900f213440347cd90b61f32381c8450e05200642288168f2f21143cb47c790a6440a37ec8530df91ebe42987c683771ebc0dd47ad8f5e1eb23d1c7af0f451e2e3d7878a8eef1ebc3bb47498f5e1d223ffc8010ffd1fa640087e88fa320043e8474790021d1a410c8351041205641a88148f9f20d43e74809906a2022383c8670e0d206e433881a901f219c40747a98f5220aa3fac7a90fe91f7e3d487de8f731ea43dc47f98ff220a240cc7f910311e6e3fc879a8ebb1fe43ae4799904e1e623a9c8270ea51c0642a87008eb721543ad46ed90c61bb2420c8610dd920ee42f86ec8d1f210c347474b90821a3a383c83b0d1d06ee3a581ba80331c1c00c47038e060062380c70100311bf637e8018a1cb038403090e4a2730e5c0d982df078941860329060a10f03fc03190868dcb1b3437250058d5e401289bc0f5095d02ce04580b2815f022c057434b8d660d2a7f1c06d1fc508e6036823888a30244228424180da090211ec06d047908ee036823a847f01b411f4295811e0a5214dc08f0535137e35884de82cb01ac0b240ad811602b2055c08b015502c604580b089cb1ac427244e18d62138226ec6b109b9138e35884e286931acc1a4434d8d660d32371c6af0dc51b9e35786e6830b02340c2444380de110a14ec08f053944d62019008a26703d47ff4fd980da3f62872d0e500e543062c190c08ee720d43b951318c6e0b3276dcedb031606247384edb9d2e063476d512f85b2039c1ed82f8a1bb06cc032835d21b911160378444a1f7093c87d512d8af242ee26085488ecf0d643b3507b86120352392c0e70112)) (q (ReplayFast.packedGroup 6 0x16a436986a485270b540ed82a105252e8624685c108692ba611d8aa58042020254ec65f05fd2a6e0de810b02c929ee27d844294eb06ac84d8152879306fc1e44a6f858e03bc0574877851e18fc7c647e18abe02a40d246eb8d3a1b3c3f0834910ee0e9c1d183a514de1bac53a8a8924722eaa375c3a3074e0e8434e83490d9e1b3436586eb0d6a1a6c61c8c3314fe302c61a8559077e0c9429b859109be1584618902f096630ec43485a3107929be36787e10d3a0d2443b83a1074e0e8c1d286cd0d961ad43488a7b187230cc53f8ba30ac6154c37886350c6e30f46178a6f186d29ee1d283a3074e29ec54d8a6494f70e9c1d19239150129d629b817107d2070c1e84a6795d20fb243bc8770fc21b3c53a83b1075e29ec5338a9b87d20f4406781bf0386067c0ce816f0abe012c0574a7b94ea0ec443b87e10d9e48e45534a758fc21a741a48c1890ef1b2c3f08cd50d3a0d2436686b50d2221dc1d583ad07522e8453e8c1f14ea30842b18a7b18212a561ef924294f718d431b8c29183629bc6114a758d3a1f841a4887707520eb453e83ab17421b2c66a86b50d2214dc2ac923f0de2165c2b08635092230a454d8c2290ef1a743f08349182e29d443b8cc294eb0ebc5da83b1154a1b3466086cb19aa1ad434885630aa61bc431a8637198e32f46628a6f8bf629ea43bc69d0fc20d2460b83af176a0ec455286cb19aa1a442ac86f10c6a2a523f0c6cd0d6a045c53a8877181e29bc54e83b107522a946608cc7026e190465f87e11812330a3f0ca9f0ac61f84676cdbb0de9302653a8877181e29bc54e83a9152b331c32083b1154a1ad429b8559247e165c2b08491152a3312537ca6f10ee303c08b86cf0d9a1a446768c1f1812305c1dd83ab075a2e8453e8635026e1bc460e855918263082676c877181e1a441d883af07522a945da86351823154c3784c0f90ee045c36786cd181e04dc1f483d1038e48fc6688ccd1666333a607c877153a2eee1d88aa6975314dc3744ae38b2216542ab84ac953b29bc43b8c1894f719045dd487794de29d436786cd074e0e8c5718a9d026e14d443c8a8714f621dc37483bf0bf22c5454490c910d220142a78ba89777125480e4ba98d3613742078a8f1516168c2d94b158aaa487a574d1710b2d2a7653a8a6f15c60e941d183a7022e1b3c3668a9d14ca2a1c53d8a85077e304c544853707d20fb4184830307a2070c0ba804d01012a7653a8a6f15c60e941d181170d9e1b3435a83e907da0ed417483d1038e48fc574830b06062eec54e8c0f1826304254ec6cd07460e941da8a9d15d32eac5d48c13174d2a7617483b50d9e1b3436586b506160c0c32a823f153a31cc5748b14953b1ad45dd8c1315392eee63d8b1715d3190430190550ded2a766318c691626158c54e4ae3874a0e8c1d383a1022e1b3c36686b50d222e8c6058a7f18660efc09b8c31182630d429b85590de216442cb86350ac2124461e8c371537190454ac5fb203929be53a86cf0d9a1ad434e9235027a0d1c0f98a6f152a0e841d383a5157a2a5c55f8a69064a12cc1068a51158217fc5714a9595362a9454a83ab14ce08341bf8a4e95370eb465d4a7195560eb465f4a6f8d3a0d1c09e8a75022e1b3435a8a6f07660e9c5388a9b15d22eec599d0d118252ba635a86cd14ea04f434e834714de0ecc1d38a71153607cc10683ed022e0ba418590d118262ccc67785ff15d22c82646c3571dd12c862cd85b495d3202c40287e9105e2a7c6788adb8c82199254fc4b30a36134a54dc1f319c62ee410685631662339c2ff859b0b6a200c6dd90c90dea0ed432083e7061633a2538ca6f074e0ecc34e834703e604f453a86cf0d6a2a6c1068a711662339c2ff859b0b6a0fa41f68803076a0c2c6dd8a9f19d129c635a86cf14ea1a741a381f314de0e9c1d98a9b041a2b6c36586cd0d2229c467683ed15cb0b14570c54d0de12b6e5908c8b0bfe166c1f483ed0b6a0ed41858803191a36ec54fc6410ded2a6e5de85370dd20fa41f683d1019e071c876859494e312cc106820b047a07cc1f483ed06160f440e381c30caa40b459a8cf519f2180c111864115c60d4c7764a6f8d3a0d1c0f9813d246a29d408b86cf0d9a1b2c35a83e907da0ed41e881c7038640b483583a514de2a6c56d8a9f14e212cc192820d0616296c5738ae90c062b8a54dc3a5076a304c54d8a6d0ac608341858a5720b22b7c32a8a9d844619047bf4a6f83e62a74537820d061629645708ae50c06088c91dc59b0c8216d42e59237901e200a835caad1556304c557502d8a6e1ba491b8594982712cc9204aeb8966146c2b1902d09a52b8e3758aa18b3641aa53ac6cf0d9a1b2c35a869d24760e841d383a5182648d409e8347154229d45618ae315ba0c942598aeaa487146c2b19167a1922bce2c38af18ffe21ba575caeb041a297c37583ed05d20c2c579860915e218fc2ce91670cc9304e1d183a70742045c61c8c71151a304c09b83bf07d2319c25983d1038e48fc63c92418a36432426987e510d548fe29b923d8ab2164291dc6cb19a948e61f483ed06120c0c1e881bf038606740b780a3010148de8998174a46b04d41a451d18aba4742919c69d245d48c630586dea45f04f41a4522d8d3a0d22915c55509b948a62608544a44f041c0c252258c7e1bda911c4bb09b947f61d091fca443) (q (ReplayFast.packedGroup 6 0xecc5d8535b8aaa137a9acc6410c7e3622301c6030c0218345ac460396be180c6c65357989235840908ad0a6ab1b542848374a6a7361c3068b56a6a310545a7534f8bf6181c6c6506b9b0e41ac6c040978076025a9a6d2b70cc94d2e39c8152a69307641718226a34703b48d1534784fa0ae40f0c1e104314d1625d8544a687070491353418b5600da7f0c6b71fc21bd299fc52120810fce1f984550891457e06180b903160aa4020915ea67b175c805409781b2025c039533b81c201ca99cc0490b62106a99bc55926314cd60718072a6670244035836d06ca413c352840b006d4cc60ef8240a65f1a64349869f04ee413c11d4a0f80ae02aa4ffc023201127e650789ff0a3e27e2507c5210a3a283a975c5c725d54c5e2af81a4a497156c271446983b24c5a014c029003611a4213485990b2162a86dd0db0ede492a80ad01508754cb60db932b89e2053a212c463240e1092994c025003614cc0a3532783b2089a992c28f1fb94c8e32085c8a64319041dd91a48e1f1c3c36f531f81c6093c16b87c7181e1c540028072a63b171c976531b83ba2182847c2dd211d41c61249070a49b1b5492653198c6a1bc298bc24525e14c560d581d2a6271f0485590130f7e00340a753118d3e1a642894e479c8e38f22fac2e3222117c62fa86990be14c3e2ad91eea61b3984985c1ab1cb94c26008843aa60b1adc37a52ff86ba0b8c53a447b8c6e02a423d52fd8772410a922c3f708913bce0d892449dd707f42dd4e118c66114241bce111de64bfc7758951131e271429a852f137226fc982880b106e4bf4983c37f11814bf630c861b25fa2772775ce111dd64bfc4c789c5125214d429786ad075226e44df9305108146b600b800723593bce97f8e1101a601b403592f7079e25444c783bb0a5e15e4779530580d601a43f49303953e045c0b752ff9c2214d497f53018b3616ca97fce1125f6271408b89b90a5e2ccc4df52fd939a19642fc806d00d2274c3108b2103e60a0c1748adaa5f701ac034816ea34f15448f44fd18d8242d27e2c7150f7610ca7b8c6cd0dc53846708806d00d64bec77c8f7906b240dc4a84efd89661342708ce1111824bec814806b00de145436586e90c3619544df8efd13ba19044e94eeb8d9e4bd2708c06f00da01ac97d85151c223dc497e8eea9c2301ac037851504a638444df4e5787e2469a727c06f00d612e42894e1180de01ac0348e571c2213ac7274efd80de01ac7e88fc509d63bf297ec4eb137d4bee069920b0af10556117873902a94be637c908da11a21ba97bc6cf0dc5391e1228e46a5eb01b4035832906e94bce010823880eb1c6c3e08074a5e30b5c43046ff8dfe08a2977c55303494bb60ec92eb85ca08a2850d0a10fb14ba63148982a0ef06b41ec9076a5cf413c11c52e587ae099c17f52e3836203fc0aa52e180c606dc39652df836a03f48cd52dd85ba08ba96dc6b320014b6641d88210c554b5e223862aa5ab01b411d802d01a94b4e35c86dea5a312e4967c6d50d494b3625e8426a59716742d952c782ba1b5496352c98ab2164a963c4c10a86488428b52c58d6e1b7a961c689099a16e2230c3b3012a20ec3e78460a437167490d862aa58318f42d1862aa57f18dc05482cea57b14cc90352bb87ce4ae61748664a56f201c41852b5a01e2c82959c08b011e0c0c10682caa563022c046819ca55f0ecc38552ad8fda13d2953c091011600bc00e92a6a5431aac19292a0a557166c3548ff2a1cb06a48724f698d961b8a779cef306b23da2954c49520794a9e2148472a54b14dc814452b8a56482a944c55725114a8e6dd86f690ef0efc43b52a1877e07ba94fc4150b654a760f99010a5371fa426852998abe11da8c3c08b011a461a94bc63b0ded4a5618783d107cd499e93386eca51318cc94452938116023c185927ea523155429291eea51f3b540c58e62a51b1bb43a48196a5174a2c0fb81fd11a94a2e45981f9126d4a26048808b094211da76bc59d0b693b360478ecd2512062c0c68ed6a5133b34045808f1cce062474952878c1216d2942c091011a153c94247eb8f161faa942c4bb0a914a0e01d80728b9f173c352528190761c34331527f8c6a0b3a93ec8210f4149ee419883aa4f320ec40485b2a4ef07e45904ecd8116023c0468e851e06063c7665275904218b24a6c3bf077225328d7c485235d49ce8ec862ca4e342c437b41ef874a07ba937c0d124db0f441f448e18c16181c470526b841a0b42934c5612165499e3d1879ca4cb0d34931c27b07d949862578476a4bf3c7479a818b1d814976048808d2175437e01d90f121be209a92dc5530341496637781a0a4af022c04685590341495638784d2a3bf477c42e520da41a1342929c1e7047549460ef826f0475493e02b80aea49b057425c84dd1ff2144a8acc6490e1621a48d241ef851e45620f6c1ed03de1a92925c08705aa1cb2924c1df04e608ea923c5c70871491607f8c0ea483022424387c6a4730b8c0dc87bea43f09240ec8202a35704e41a651a58d7e1bda84dd09b1c8e094c7b2509b84ce09341328e3ca12b181c6c5506b8c0217f46c2486590ca211a82ac4c30a0e101c352502d8b3a16e27bfc45708aa39b2776c70d109d33c68d28432997b11fc8d58438986f17a41204097a1be025a60bc0fd01fe397a607c0632129302602e8036976b) (ReplayFast.packedGroup 6 0x158c81a53f9880611429fbc3851719305658f837f18294fd61c28a62a7e7167485652d98b3a4b629f8c55b08c6488a9f7c67b060e188a9f6c3a715014fae3038c4ea7d3201c81653a1a742352280cc58720321b7a9f3c6071b214f869f08c19074230b20a0c55b084205029f2c81f100e4b2a9f1c53509b94f861d483a319754f7e68883811941331e1d18cc6a7bb0ea41d18cc8a7b7352c1c28b9ea7b30e2c58953d78046086a9eac30305a54f4e2618036a7a3135c268833f25854f3e08b87e0a65f1b0c1dd86f6a3af157c42487e323ad2a3e9978a8ea79b091c2e553cb89aa4f263f4880aa78f1b4c1b853c5951a0eb461c53c38c024b4a9e0c5211af94efe320860120a54ef61c38d28a7770ec41d48ac6a773181c33253b795260eb461f53b5839206629d9c59b0bf649e29d8c6bf0c821bd2943c59d250d4ebe36585ec958b0ec41d48ac4a75b18fc3248d8aa757147c6ae53a9898a1a929d3c36702dd4e9602e8428a7470e1c6c353a1870a0e1c5ce519d8d5a46729cfc52109ad4dae9b5817499ef33e45198cf68f5b1eb41f151678ac6146c1dc81c922cd4e763f4885125894e6e9ac8d8ea73340242fb53978c7e414a9cac6ad0242477a9c9c3871a6d2a4654883ad18792bde57b81211b6d4e3e32091a4a71b00c414e538b9bb20e1c69e4aaf87460ec45574a7580c629d29a3c1c910b14cbe1d183b115654c8e385884925894b9654883a71851486690c85b4a5a32b64953c60715ad49362908d8696970e245a5524790921b7a91dc12115e92af691d83b107522af291dca85075a30c291cc6a92335064e0e48192a43f146c68652098a3631128ecc30b07cd472e067829d006206128e3c5210a3635d28e2ca0d06fa256a8e1d0d90ded2aae1d183b1155546761d191c4a33716748f851938646471c0cb518998460e9c5454a7d875a0e8453e4c278a423142547cc27074e2a3a8bfcc0d070231428a5c1c52325219e072886690c7037443151178bf648ea87dc6bf264501d607280748ecf094c3b350f385b24b9254ec0eb153943b60329238997b039465e50958a524932842c0e721093e4e246919c9f230b8c8c447a584a21e927a5c2d721f513de35d84f69e8f155c9534f458d624b42793c03d243d3c4e24692469e1f17f484a4f0b81be452a76fc0f721d93a760da919a9c83037c8bf429185be0a42429c0e910a52136073884c908b00ec4224e1980ba4d1a1f9c47d07e511ee2af847a94df070c88b4a338bf62c82500c3bb205d277e0e383ce829b018c0a6484381e6210a413c0d9104d226e2e9932e8fa7012c879446b88d60b0476f41cd80ba109a05ac89b13be02d43e98083010e022475786351256073414b8ea0839b18d40e6490f88a212ec1fe84e28fa702d40438083125628cc229889b27260a6422880350046087474e81cd939e07f447d40bd8b8e1bfa05ac92b113629bc3e980b501e21bbc2c989d927260224041808705323e4c7c88f2f0b0224249c58a22816b4e4c519938f08a602bc02a804b0162061c35680b5000602f40448083010e38647c98f451c82243c79780730e361d4c0e6858124111f4e495889b14de276451984530dde28040788451006a008c1fe84090a8a3c2c76f80b30336138c495938f043a1f4a785c6ad0c6a027c45283b123b128065198453272602bc480c02308a11f4e51986ef010e1f4c4808f4b1e8e164c7938581144610545004901939e07f4480490f83f607dc48747d38112020c22f87cb0fa642e43bb938d010a021c8e14edf853600d42284a6f93b224ac44d93970d5a020c0438a6f1e163b7c0f986ed23964e5276fc08701123d140418eaf0d5a28cc8ec84531e1e02cc0298ede9e1f022404380851e2a020c757819b1dbf0cfc76f4f0b9256226c356939723b20a6270cc453015e008414d4a6f9256226c3568a33272e476422980b50022000c06080850112020c0438451006a008c201853f043a0a6c7428f0b1e2602bc53780ed1e1e386412d80730e2a1eec21a85a323e1476631a8a3723b246da9cbc3af272b23ec9c9c63513bd226e44d892aa72312542c24901882a24028dad1c1236a46e244dc89b13b14e3e1d183af11dd4e36041808712fe287c4774a2f875e287e0fe82b4913728cc377808901064e441d8938d103e208c42587d12382117c22e840f0922287c44d8415272a28049118519271e4e4c51753958dde164a9c9c6072589287e9c68a330112020c41188210fa221b48e0845f08ba124431f89c70ac21bbc37a93050d82287c9c78596943f15c450f489b91364b2451153918112021c8f286ad23b14e3e4e38531139e10544dd5209a41220ea9c3cfed056528ce9c386ad13de18dc319890f146e28cc1d791d9271b022404391e4a71746dc0fe83af239620929c3d38711f618dc4d9528783f64a1a9c4c2e907d94e1e3568083010e07f41d791f2a70b18647b453838bf21b8a9c0c82f0cc949de2ff9276a6ff00c400f821aa6fb077c11e537b86b24d928d6d1ad04554de635085f2a6ef038c37f5089a11208b29bac35912a14dce83990f0a6e31a8c1ba536f84de41629b6c3f1086d4dae8b48176a6d303c40585367854244ba37fd1ad0dfd4d960ec8247044d4b760ee92dca6c701640a34a7194e20e841d38abca6c30e841d38abea6bf105481644f78a3a12cc27b535d8762)))) (q (q (ReplayFast.packedGroup 6 0x2cae1dd83bf1655551e0cd8176a63f019498f4c9799920efc64b554587720e8437c90d9073952a668286491a052d1e5a394a8aa8706040cf55418daa131419886a4a4134824621553f984e0e1ca9a543782ba50dc28a84c320154a660549298aa7b05741b7553b826a0d32a9cc6a306e147ee8fd8538a3870ee41d091c3073954de1c38379195154d668c8d0b0a42343aa99c6bf197154c61eb83d91e613f6e1dc8fda98d72ddc1c28c6a991f0eec1dc8c8eaa5f06042a4552d82c647e284dd09b04d6099c12a8e30a7ef15648a1519f8abe467a422ce59108a3b1a6a0c5530a852d1e9fb8b471a8152a663e8b17071630d260ac3b9271d2ca603580d3079a0dba584cb0916523052584d4a9161154ae5e28387174954a61c38c4ea823504468a552797a614745ea5401a8023592a92c6d10bdd548e1c386071a2d54863038bdea7430a349d0551f8ab21bc2a8ec6bf1b8d4e862238630879f033c1e74c83a742320aa8dc1fd03f62c1aa8cc69d2051545e2ce862aaa2b182c3038b5ca8371adc424886928361b7aa89c6d30bdd544635d9040aa1f53b41a3550d882a356aa85c6390de14f9614693e4aa1303842428e56aa0f1b04a7886f4a997532c15b4cb38d821b0c6595505a7121992a81c3bb2a0342c49c754ff8bf618f415354bb8ac652ea155c2ab258951963549464a9fb198485b54fb8d3e12f4a4654f98da21a949a0c5a9268153dea368036a9eb107c27154f380ba109c01a8218a9e31fcc27a47578fbe1d5a1efd0b3208621bc3ff83df0b0d53be16c80eb20bd4ab69568846a9db08241088036a9d71b5482254e9882a502c9af53f389862ed2155d45510910a9e35482a70e16215c9f9882f10361994150862c854f0aac4178805103a3b5c153862ca7cb4f9431650db85aa436aa73c0eb0cbe0b6c85b54178d52505aa72c6df1fe23b5aa71c4151ab1538620a8d50a5474a8c4165317814a4c5a579caf30df1537e31f86090dea53768578ed6a9b7146c9fe547f8abe51faa6cc3af1789535e08b81f30695535613986e2a433016489442ab8b3a199415182ab243218b2a69c40f0b71533635494cca9a304dc29a84de8c5b167431654cf8752487aa66d00f2595532e3bb880ca4eb20ec2ce92748447088c2e554c980de0352a63cc4503fa2f52a0bd41710b94eae20a93aaa8971aa4a2554c5a3161112a61c6a927e5401e2b09006a98320c43324eed9dda199aa5fc4c30d4952f6223840f08e152ee35b83ab206a52e61ec90b4a96f158c9d854b5892a359aa59c63f265d52c635f8d6ea95f0bcc33254ad901e20b2a37c63f0d861bd2a04c4c129191ec637e87b10835302ea378c3f07562ec2584cb0907025022584cb090716302aa55c2ef0561309e6238c2718852ca6594837906f62d32a54c38707120df459154a7870e0e245a15261811602440659260a75712cc90651c7a94e471c9d58d68a94f357c6bf851d1ad5529680485f0a907157409b85352906137aa51c4951881528628f8c44a93f168c31e862ca93b2e941d58c2ca9371af48204c15982a30faa4ccb0d07562be20d1c08d0116068a594cb29070a325aa4bc3fd08a1525629a86e8a11b158c28f908d2609524e09b81a4a1971b4c86554918d9e14d4373548f8c821804331548da01217caa45c5630a3e3f82a44c63f0c561a0c37b54878c324012a42c1fd075e40429e1c59b1466200c4048dbb101e213c9d890fb09d24f0aa41c69b209933b642b86bf0c82158c67654819b1e181c6c1547f8c66450aa3ec3af14ed51ee28f8d70979b0ebc5e65465875e07f4a325479810205d2a3bc1fd03f62c12a3ad02528e71a2c1a15471875e29e2a37c3a9075e2f3aa36c6d30b561a9261cc05301de02aa5d7cc3907562ebaa35c55d026e138aa34cff10dbd519e28c9040a8cb21748128807068651942dc442d8a9e12ec2164b158a662c52216c4dd240e0ff42165465881e045c271481f903e204c2e554638a9e12ec02e805909c5406e80d92c4a8c30de4656529b860e0b4a7f9d2cb17474a6c4054a7f83fa07ec57e4a65974629941d58a7e94d30ea41d883af14d1355e20a8d568b5f16bc7f9545f8d6e4cfaa2ec4152419516e08b8342a8b3105462054578c921afc37a5455882a480aa25c3af2895514e19c8ff2a8a32174403833925863fcaa27c0e920ed5136049828d05a1512e0fe93f2a6471464991544989e239daa23c8190f85502ea05880aa81b1474a0654458ac61bd2a21c3210d8e1c1aa20c30f07cd50fe2908acea87b1b4c1ba543b8d9a1b9a906c6ab241950e61da90b4a86f1b540ae8510a86b0c3c33d54338942164a811d02307d950c63679424a85f0ecc5d2542d894219daa15c31101a95076369941ca853015405954278d3a1b8aa12c61b0dc5508e36985eca8431aac0fe93f306861a3436e84d2a83f168c324862aa83b1854371541b8bf24a5c33b4ba387660eb45d15419812a0ad2a0bc80726bd47ce04a91f2a82b025442087d108bd504e02a80ac88bb124422e4b4787122d1a9fbc38727ed50461c38c4ca81f0ba41f1540d8b663fc4962540b8fd2135aa04c38316192d2e1c38b4aa3470a2c8d182d29dbb0e145b44ed39da63b740c58e7aa80f05e49144b4187122d02588c38b1621501604982d2a8070ed41f354018a3a35c29ffc4b323bd4ff620a8efca7f7) (ReplayFast.packedGroup 6 0xbc06a4b8f9d9e062c76c4a3b9cda3994737848d03b20fc483a46038c0628ec6ee8b930c022e3a6eec5fd0c0e2e6251dc6050c1618346ee46038c06364a4a0ca3b123607f44a0562d8c52276ab15c4cf1ac558a606a802d0471587e01e961eac4f09a48805625807a43c20e8c1d12c471d4c3bf40ff81fe053ab10c5d9047507b60f6829aa1eb43d417c561f84b601cab0ec75303a5586e07b84acac330dec5d956178d7a1aec64e5615819e12b2b09c53302ed582e0c2801f2c150e6e192839aac234344859560f83820612b06c36707c93a1604380851d09417616d905d1539582e0198426ac1303cc1f650d78356435c8335607810e0b54150905eac0b0b5417f514981d24522b01c1e7047136a66e68da90a42377ab00c403088957fe10b91292bfb0ca402c8348abf746cc21a95f98022005c43055f7891e120c2c255f58cc60fcca8b45cd8bfa1732af9c635059957c632285670de957be0ae8174abdb12dc38055ebabc65524a7555e988fa1272af3c05d04395796aa8803702560d22af1c5a9087a17caab3c4b30a3a4e769ce84d29f070ca47c19566abc3181caefc6a920821a0c85655dd83e6460aaedc553228557660a192069e9f1acc7a752bb8c822c84ae18805076a20bc95d52b78cc64adc2d955d7827a0d32aead5a92449574e22a8662aba3190451995cfa56e4ee2ae6c23506dd4f0e30093c2ab9712040dc94eeab930f1c1f255c7876a08841b855c5902a21b2ad4c3b52b51570e9c790af146518b62ce8809104218b42da55c18c7e1adc1f483b5244a56fe436870d2a0956f63fd88690b0a196c37a52758d5249d29bbc2d726ed0d0640287e30e1616ec1a084d48e6f03ac39b55b9a09e08f2adbc08f01160b2c45653e38bba3fe29a2c27120b14c6607a806922dd4c0e24283f7086545060db9140a3f703d42c684aa9ef30c1c10e4ef98a9e4d12594c06b00d23de24a4c3a7208120de4df8837147a00a4494806d070e0df477c8b2912913be64e2837d071225442b1851900de01b4035836f2b620ed443285f90be647ea41bc9c51df228749f188369df33be4ade496b92d6271251ec06b00d205d2014c029147a263c1c389289f8312340ec9074947b3f0451e892900520e241be89510da604041da88650bf247ee036806913a623049df8289061e27727e0c9c5005256dc28f89be9ef304dc0b7410180da01ac1b740fd820203f42694a3dab6e28f477cc563138928f62b08929005201ac034837d12ba0e24466817500da01ac1b783b52b6e1b4c50b80290dae1a4434d806f00d2006c0138519277e286c187828323f608742a79318941b12cc279496b8ac620da014c9c5005256e4adb95bf01a615e45068a1d145a01bc036806b2b823de477c8fc126061ad437c86f506ba171c4b586d31479570601495b92b6e14e2981c06b00d221a43f19302ab7356dc41b89c527c7158c4df4029ab6e1a6c4e280d30af256e437795bd2b7e150c01493e2ab7f158c50e55bd906e278aadcd5b913c556ee2a786f0ab73153c8a155b5ab6a24a2adbc6cd13c624a436a95b586fa254297ac6d525e956ce2b08864ab6301b403586a10d320dd2ad7c3230e0d56b614383030439495692a86de8c5b18b40f9828d059956ae31a830b0cf156a617483e6ab4f1b4c2fb4a2d89ce27e4506851b145956960e383d0ab4707b414e54d18bd208ea9ddd03b0435064e1d68192a76f4eec9db51178d7e445a54ec2db15393d2e1ac8f4aa33f02a48cf4a698aba5342532ca6914c93aee2a68ebaa447153c91155a18d9e4a92989c6a920694bfe03292fe88eb018c989447388ea1bbc239534986aa4d22879c2d90e5a1e0487950758b8e41d4975559f8eca1c6c678c073000e08a203ac075202620d400a800519e156760428ef2ab37013c81955998d521c2aacbc20d068d5656299935aab270e9c38555918a661642ac7c1c90b0d219643292c4ab1b022c048847882c305848058512a75355249d4558b82ae0dd2ac4c6d3046a5232076c0ed015d54c6a988f9b07c23cd2ac3c3b921695616616837d1921560e350869906e556060ac83cca4bb154c92e551d8d6e5472abfc5e70d4955f636985f2aac30f340df81a0a4bb4974ab08036aaf7033425554bf8daa52faabac29d05a143e62b1903c9dbb3b741c590f89dbb30b41c48b3e98bf3b7462f4b41968230ba7c1c1df29d53d3e1948bb485630a3c1584f499a1614746864ebb8ae248a2758c0912ae93a967528f831d760aa47a74ea59d4a0a841568eb09d4b3a941528f48aa4b0ee41cd431581960c52a04c69b28114b3e26092cea94b5494a52512da25a151aabcc0cf09553c2e0218f0aaaef0e94820557587fa00daab9ccd10a423332ab8c3af07462ef2ab7c14f001a1f1a8a6c3a3229955b635b9040aad71a8c1a455338df240bca99556985422f12a8ec6c12a39559e11d94eaaacb13c47795563851e0ad2ab0c5530992060caafc4510a9106060c08544aabb2d446098b54aab7326c64f852119515566255867e992f1b4caa486a4991f323c64b55578772322287cc387161d2cae59590f8a94f452c0b74d3b97060e1469d4b4587122d129ecd4a727b230c2aaac10f0d49554e06783cca7531b549d4412f825e00daaa8c32b065a00daaa4c32f2a91553e0368b28aa9b07140ba554b89823502aa4c331006d)) (q (ReplayFast.packedGroup 6 0xba42c4890317a223d4478887511261c2c48587ab0a4207249a383e31cfe115c797458993b64e0c43988a7120e151c49c845d05d21a9c2c48999110202548b9938690f71dcc1594589a7061a9c42b883b21721dcc445887b012a162243dc87f11420e0415895dd10f5222e4fa89771db60ac47ee81f3230625622c4d3830d4e20ec3b982b703e60acc8c1838112ce0a3c4a24547826a4ac222ec9db2706024404685891116224c22e854710fd224e048808d11e2151e2a68547077249a2445c6a701a20244046899b12e23aec2a683cd133e151c2a4885d0d6e12cc28e85610d361a8c3f884f5216605241b9894c88bb241c2c489db114e21cc9c186a701a2024404685f90e1620ec42088690ee61f3c3a3854d079a151c2a485610d46224c04a888b21664c141dc863b25d2117433e488b8116023c7568eab07b6222a449d65712ed222e15a94d70331162644388a713b6022c04788fd0b1227ac4d28a2912fa02541478eab07c23a4a2c4c873114e241c4ed9383111607cc47e808b011e17e42c481c91336266493591730a4202547558ea504ba05b414588bc9117229c445891512062f44a0b8910911721cc453890713b64e0c353883b0ee617e444c888b13fa16262c484910cfe1bbc3538091011a151c85d8561126640d22c4c6a70e161fec048808d0b1221642b0967b1265222e453888b11262284a0b889c913327ac514897d11320254ab149fd839226648b9941893b70fb4439926f120e460c00e802d061e086249cc60d10fe0e9443a48a7914e241a439c08b005600740468873250a496c0a34937870e24b2470ca3911c23c02499c9330a3a1484508493393fa147c5014907a706278430389d0914f1544944912c90f312542c54873811602340ce88a72706241c44e88790c1621cc82492b2920f4a1445393831d9a3b4448389330242281c30588cb20920e1c4cd4933a50a4e0c49889370c1624e4459862913b641244928e9510d21adc37b83b91245241e7688ecd114e4e0c48389370c1624e445986291266276e1d69049124924ce94289310d4e02440468e95108221a43f49305127a1584b3d8932920f229c4ed8ed11d9a4a149c18629137a0ec43538091011a3a54420885d10d21fa481289070982152c2b09304920f24f450a9421070e241c949899e927b12cc28e84d2914f4a14045808d033a4e0c50588a70c0e24dc44e8ed31469229e045808d033a24f452188a71da704847668ed10c52194c76952b3870e220248cc08b011a067445389191d99282e9c18a0b0c0e281a935d1f1110245cc76651f1a07649ba8b9c971134e45cc14789a8934f4e0c9498f07117a182c4d35173a706244447a860b209222b27bcc28f23e13c1e045808f0c6a49aa76dc977051e27d2306c3ad07660e9c4b8860d11e13b46048808b011a3b6c7688f07031e3a32768c0910116023476d8ed093e30e8c1d788f0918f4e0c4f8860b118d28e6045808f22e5238600e802d1ef2086a3d6c3a10f5918369c192932566238446a860d147123864709382a25b0344048808d22593f461dc8fd0a5b31aa496c4ff58c6e3fd2947c3b924e13cbe048808f011a3cbc1cb8f069cff022c047808d1cfe0e5c749527f846a0a22780c08b011e49fa76ac6cf0dcd3b2e9478eca944b3a3c780818d1da9286650c8563144909a612b826904c63ceab42c08b003a023c016821b05955a0e0bd817d20fd4e0e9c189e6a6f31a749bc522da45a1b8ab40ce630b6239b29c1c0d1012202349c1869b0d9a5a042bc854d0a915a069c180910d3602342a5567f82da0d228bdc0cb22f559f671786291c7d261e11a85f30d420dc248cc91914860a3c4c3442b805e0074942842aacf713042a554d389621a24a699634acf30834a9d56778c6a450a8d8c033098e46c4b07d60f0a8551a6a3492caaceb04dc3f0567385a203bc0565671841a0b32b37c6a70c0249ea7f6cfed056d59b6ad98592acd71054965566986b2435a15dc2bb0ebd599e2c081af03a559968078a32acc728cc2e581f304420a0a7f8c3b52b6534ee7f88a32968b34ec1c38b44acc317dc3115477962e31dc0fc8baa83ef51dc5fa81f71709597e23380f109594ad619e833f2569597614083ecacb71c8404c52798b3649e2b2cc0e521dd595e1dc90b2acab048456c5653870e311250ec37d184d27e64fc8a1ca49b35dc9268d60aca30ebc5f0564f9ac2181c6b355d38fa605da82ec0eb20b90e7e191828f073d537636183bf074e49c2960d4dd2449088e36382228c7b18f4ae992c08c5b0ba4316518d8d624632b26c5f725ce0d84352564ba0b208e40f48346ac9307e476b564789f644d2b22d3430a850ac61d282b0a753480c9235145804245127b2d3a9006d391e7b28e471c593d967b2824f04923d427b2cf4304b63d92b21c1b10352382a87ad61f04b643d2b20c4b92b771b540ae8512a9e31ac4add46f98d8253c437c563f89661b0486485630a3653c2076c6ef059d012e02580ecac7b015490751e189724782b1dc05b09b958e61df8325073158de0ae8172ac6b1574271501d8bf6190435f901cac670d54b18c2e3045954e634d9538ac5f1714afd40bd891a02f2a93c1ad01d21cba782c23505093b662ad84e49d9f186c3744e958d561c2a745ce8b031a062474a4e8b9d16063c782491baa4e246a6eec0f52012) (q (ReplayFast.packedGroup 6 0x41dc3d381872272061472f5153810e0b7c3df511d8bb21942888d0c502ee43146ff80bb018e05741a791111ce611fc23e84831cde39c473d91552c0239b42de85e921de399438a8253210608b2888d0c51bfe02ec063815d02b24224737848b21be39da844c34f1bde455422190091cda16f4369918b007e0d947328253211143160b590c4a2130b5c16e8e69223a399a86fc58d0af1431686f90c51ce5437e0ae847f08fa39bc86dd1351ce1431686280f502ed43160bb815d02b201ac6ee8e6f090a428684e8e70981314fc72f43ff87fe3022827c06d1bde587c0398e630072077c01f803707fe39b27c9c1ab0f7b05ac72e464d81d2019c23e80890f7a39a4780864d0fb21efc0d58e5d1f2624445524f938cb2197c7a5c6531cf53c1e1b38e648f7b461473683f708fa3c1c21a87bd1e5f1f241f94f078922111c8c284731efe03cc14085bd1ffe02045a78e630042091c11d8e648c9b42ac981864d1da73b4c73b464d9e0211f41fb90ab086a16f498184e70ec601a432681ad035606a47358e5d1cbe023454d834f06ce39942e3824d044e418473d81d71cce19548b7829b2392554a326cf0108fa0fdc85584350b7a03a403380890f8e1c9c3a687790f9219347318edb07c23aac732824d0892125417f464d9e02019c044847d01d21f1c3bc83f7215610d42de83e104b2417417f864d1cf53c0616a82d705b6399c7328e7b03ce09e4b104ee18e9a3b6e1f081d29da713c42748e5d154b05ac73a44f99cd2096c07582db140e197c92982fb0542399a151c2a3093d07ae0ef8e63154a07a66f7803503d607a427c81e703e603d40798e690596079c73382a11cea39cc7308583006a37bc804900b0a0e17742ca8e7904ba2c1227cc4f920113b4672e80631cce282c04080d701e6398473483e103560964b034ecda2de5122755c1df04e208ea505c48b141639da212c51922da39b40289303086639c41f784249d4b004c11349db9cca276c51d4e9381ca01ca2b2c1df27750fe60758661093d0a8e2468829214a10e41518e710aca0fe473b4ba18b825a045d094470c1d39fe13a8e47a5e6020271ec16b1bfd26964d28e6a8a830d3c73085410356305c8334d2f810e4c6a27ec4fd0af132fe0438c95a236399a645c22d10be420c001915294ff0944122824f1cf2398c6ff85e5226639ca2f2c24d0cbe03ac0f982e50b8e12346f695fb14861df43ec8a9d05f6127c1d583bd0ad21bb485a87770d821b0c2f282b49487171c24690ab0ec610d400b92ea946b03ac172824f017928a623194968f4b039c0d787a4942b01a407a916f07c628468628e789417121423f8e711ce6024498c49fd88c639b23fcc1d703ba1f3e14e8e668f4b19742e182510f9e021c0078e670f4a0a7c14c47cf85ae019443090b703ae07743e5c29f0536399a3b7cf4b1cb91cde8888e5c87f314fc72f82fd83523982151c3f11cda00441f782db0cbe03ac23f80670e5e1cb488487a90ede114c151864b0b7a171c73281cd1cc60a4c733829524a60a7c12194e685470fdc1f883f9002e0044075847f00ce37b422f87cb0f9e206c41d863105460bf41d090da8c231cdc30882671539184613387370b820b6c32f80eb08fe019c6f682fb075627f421a87c3215620643fc87d90c1e18447c9849f2b32215c434881b236e1efc1de8569208527f632f82db01d61cdc17d83ab0b8211fc033801113fa10e43e190ab10321f643df8611093e0ef42b490b293fb004432f82db01d61cdc17d83ab08fe019c6f689fd0fb21efc24f85650d820ef485a49fd87e239b400b80090cbe0b6c075873705f60a7c2e087190ec601cc1148dff1cca014450589fd1cc5282e13891288e6f11fc3be878321561f7c5d0873707de0fdc22984511ce1281e73482db0cbe090c0758a071cf2282c3c089f094171f0c38e8ba1001201ca503c2db01d6090c05e8e650cbe09cc731803d00e61c743c082fb14070a7c4fec2a113eb0a5473349f185fe27ae1f08e6093b709ec4d3c2471cc526963798e768bab171c1f8848d0875074689783db035a07422e7c5d50b9d027e04f81a4933f137c8e8922693370ea41d18cbe933318d4183967092fb349c1dc8ce689ff13fc64a83bf198913fe1dd83b9191513e627f84f90d49141e2818507209d25de4bb823e8b9b166c2e64977a6620a2a4b8cd2f158e048461f416382c61b5428841818aa606024b3c3a929b125664ac8ee108b239ca4acc45b08aa39c24a6c0e5214223d24a2c6230ced24e695692c4924709845ab4915835613ac0a9491188fe160c24f490b82ba14e2483c48f0f8d240e06c90de91fb01b488d48f588aa57a2348c6910d2e0dd2478cdc70c162df246ac0510101231e247885a914f0ff421448a1875a4d1a44ecc0f08ea0054219488b91163d0c1358e249117097c1308e3c910344b406a42699c8e222c13488811c8e222c1348e2691330eecaab4893961a29fc5a4488b9c8e0974131824b1c6122061288e2490ff0eb41d08aa690eb1b04a58487387560eb4535460d871626a22c4c3871165068e0a181a288bb27c449183a511d5115e09084d4834715740d143e3a50a21cc045808f114e241c1f186351e0e269c16888c703e6115c30683a10a8e21fa22bd3830d4e2174403838b11aa232c9af88da87c721cc45393830d4e276c2a3893908ba) (ReplayFast.packedGroup 6 0x214ace872909ce00fc8aa8e6c918f071c73088c71ced3b360f38e6703be398c016802721be17a400a8ecd1cdd437e0f38e6703be398c2738035005a009c2228e6f09e213ac73b8e7522de071c88990df01f14a360f38e6703be398c2738035005a009c1708e7b251a45bc73b84f11cde17a4222528d85c239ec16a8e69002a444a893d16f1ced44960e18164924703cc13a80811cf2014402796811cc609d4491489b86ce226c8938e7291374614736836d06ca37bc44d86a51cc20d9c73581db01d24a3413a912504754a362de85dd0bb239bc73d806708fe0fc4173843521561efc04286f31cbe14f473b509784be398a768c0e52ccd2e8673683f117412c3613a82791cd2184473c47db888239ac2de847f1de639940a487db1cd209d411d925300423b423edc47f212e16f47798e651cc203a40d5806700d20f84b038b0d1cce1f6c047925322de09e473b8e790b020fe284bc5bd1de6399473080e90356019c0798e6907c2581c733807f24a53bce73080e900d2425c2de85c70b8a39ec73c864d1ce23bcc0798e6905ae0f849b28b0d0ec93bce048916f01aa39dc0df84f11cbe0214779919385ae43a4734509783b239840d5806904561d948098b0d02a6419c1f084f1182e39a473b808d01e645ba80ac1d925d64d941158e7b05ae44e4734454181ea39840d5917b20a2020498c8e6d004239dc1f8823b09e216f42a04369888239ac73081ab04860984123825922f639e47328e69230a03cc73f80811cda282c1a7802107e208ec2de83691ce64c6473b84f10a8340540a9436991360da46f783610d4a461473683f1141639843268e71086a1f048098540888339840d5806706ae1104739847f01d227d47328f910486098412c8e791cd2461407980811cda00841f8823b0b7a176421a8e7b0f821f1417390131126549a7c8c0671cc206ac23f80e913ea39941ab83d9161a3e4484c915320ed3e4673081ab00ce054c83384f1001a305c73b80c9011a070416c8ded9cd203cc88a4b0d9cc203a40d58ded20261d4c3cc908703960e341d8928c93eb0d5c0ec824705c6089c3b2876320261efc449c00d20cd11061ab8e6103560f1473281d9048e0b8c1138f910eca397c809815309ce13c473b81c121bd0f1673083b5112639b4828824304ea39a41f289f501ce0b641ab83d903e606ac14f82cb225e0a343be87790efe42643cb84410ea6421c1c683c503960cec8c949f587b255a44fa489381ea0d5c73083d9076a07cc0d5934723da4d7c13c91271cd20f9416c8e6904b22c3445d81f300ce224c5a481fd0596425c929848d0bb239ea9afce6107b20ed473c82610b622d5c688827507c94d1e73f83e519214ab61ab8e5ca35f39e48a8c3e301a927f63798e7a8ff31fe4114485ba6ca398a395d15102a5183e9108e7084930b2c1508afe82ab27f42564013836a018c1ae800f0f7e42fc3b18013045d003e006800f02a908162578e7283b706ac0d680c39cba0d9c7354015810e17a473780670bb239e406b80cf019600546ff80f520de39cc7308e6908fe198416a82a104ba42dc17d87830fbe3e4c4888e74802b076c0f985e91cde176473c85bd01ae00f41318073235e1c5438b871d1ce200543ad87811cd20b54150820505f65a0433083fd1ce6118c228401581ee39cc00a847f090639bc2f48e7a802b398407b8e7301ae033c39a87bb007a16f40438def049239bc65e88291d26139c00a871b0ea6183c06182df05c239ac73d85e10bce206472e84f120ce39dc1a789df0af20f4c395481986ce059408695548c1f018442d87c71cba06a40d68e5f1cd60d9c54d42499cc203dc73980d7007a018404385e91cf60b8442d87c71d2639740d792ad0b7a07cc38a871d210620641248e650bd2177473d8e7904c6196c30791552d0109260ed82dd049208a2979c0f71ce611f423f84811ce239bc73b84030a124022889c0f31bfe00f473080f71ce6035c0d592f31cca444c23e847f0a0e39c4737823b04825804121834f09ce01cc8398152a227035c0798dff1cc24bcc73281ab007a021c6f791131cde4c6c11d824104860d3c039885b0e2a0b7c39a8e6b02a60d841b484e72989444e73080f31bfe06ac043806101ee39cc06b80cf00ea13c4b1284e71cee1c5438f87c70fbe0b8473d86550cb2444c2bc531b806a402a283cdef08fa11fc2408e711cde39dc2839600a5e706ac16e8766a1c30b5415090e121e94ba60d78e60a5673f8c7ec8e6f0b7a10e2956c5091ced3ff62408ffc8e4b14f403781c72236035c6f787251cd203cc6ff92ad0ece3992956c295060a580c92986d306c2178c35247258e4a472e29f8e708e4b071c88d87251cea13ec804803505391c960318725030e472a2e1c4e705ca4acc95685c31cf244cc9bd8e62a5671d94809835902a54ab617283590459269e12180f522ba269a935c04f134d49a63ec87d5213255ba92dc2431ffe0204731802322e6091c73251738bba402a89cc5bd0b8a19543368e78a0df01a483747af8f8e003c113456580e205bc0ae80f71ce6035c1f991551cde42943e2871f22025894878824304a6398c01c85651cc90fce07b8e7301ae39b487787150f5e0fca88fc26b086a447c88047a786ce39ac888815702b201ac1a7809101aa035c73087a720ef422c73347a787b206b404382df0192))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc73581c71cee06fc73080e10a8239bc3e08e5f010a057c7328065034e1c6c87b8e63057203223e0c48f090e39ec2fa8e708573057c73282dd05ae0ae22a0c43f1cd606fc72f80851cc203840e38e770386397460b807b1cf2057c73281a7091613c4996931f2aca404c73482dd0e36399c87b80bb1cc510fe03d8e7902be39940d380cf05c610fc72e81bd038a397c73b8e61010a03842a08e690cea0f643e0874d03a615ec25747c182be399403281a724821f1c738848f091639ec73785f588064cf22a0c43f1cba398407081bd1cbe02140e28e7700f639e40af8e65034e033c12783db0a82074c2bd84af02be39941718065034e1964335884d1cf6241c3bc4541887e397473080e1037a397c04281c51cee057c73282e300ca069c3a687530f8e567c24585bd0a8239ba21fc15f1cca0b8c0d38e6101c21d9a15cce671cd202ee15c8ede80f701ec0708e6080f701ec0af8e6504ae069c05d8e6f0b8a57ec1718e6b0f9641cc88040bb817639c4044815f1cca095c2fa8e7700f6069c21f90ef21ee01cc7368e63000e3fe42de886125e20b7473490e71ccd10fe044815f1cca1c5438c873521da39ac0e181bf1cba453c72f40bb8806057c73282571bde488489a843f0b7a02ec736803f00e61c54841908f1cce1304ad140bba26a118cabc9291084501ee0af8e6504ae02ec2fa8e77091639bc3e0807a8beb057c73281a7038a071c72e85f51cd51fe61ae8e6a8f83420c063815f1cca1f042de87f88f831cd405d815f1cca069c3e08e6b0a8239dc0e285f51cb91f060e181bf038e398472e8c171cee20d424384e72c0239c22a0c4870c1d0816377867e82bf057c0d385411cd209d46ff8205270e01843e08e6b1cee1c6c38c87531cc203841ec81d326be3b442bd8e5d1ce606f472f80850f7a19bc73d9347091e1efa3dec0cf095d15062a0829181ce3982102c2050e6a0a440af81a7038606fc3e58e5d182e39bc463814f1cf63b3461b454193d6081439a815f034e15043be877f0e321d4c3e08dff04e2398473181d30f7a269473747bd8f9639ac4ff87bd1ced27fe0e281c11cba305c74e47bd9cc215fc73a84410f7926960af829113fe17a473d88c7134927fe98d82408a830ba4148815f0a82280c5748e6f13fe398c14585dd1fb2399c16a910493ff077c1398c371cf227fc73d4ae9940637fc3e0871900c2081439a829102be069c3e58e6b05b22ba413993311cf216f49c38e7709161efc008911e95d337fc1e28e629407081439a829102be150413c82711cc239e473189ff1cf608cc73381e71fc639bc3e58e6b225e0a7c14d47cb834e070c0df81c71cba305c9958e76840b0a440af8541034e1c543a687790f8237fc13a82711cc239a473183e101ce074c2bd82051fb2399c119c2d505424212102c54102be09e473c82751cd239841f080e70466081418096050f95081606786590cc208124ffc2db27051f060af87c11cf209dc1398e691cc6038cb0f47c182be15043e08e6904de398c01e80788f83038cb1343c581c60f5c16c8a0321e90a460ac8e5d02be231c8618e7a82bf0f140af8dff02b21f020afc15f078a39840708061038a39dc0de8e5f038639ac2a081a7019e01cc38a871d0e321db43c089ff0472580c0eb81df1cce398c9b39153052239a42478481053e0c6473d866f1ce527fe0ac83c482bf0f1406980d11bde00f401f8e631cda077c11d82390da60d940af83fe878b42341e28e790f820d3c7308e471cf639742a081a7124639a407382db0cba27fc1f0815305fe1e0439d43c58f82391c73d8e5d019e425c73783c50b7a2ba284bc1eb210f177411d4e478a82421c0678021010242324ffc14902e21f040a484e70a82033c4fe8e6f09e239dc0e38e6b2b06110473181df1d563ffc843942293fb033c4ff80808f83033c72345418486150472e81c3038a39ac73b909702d64b844fe45418f82150484b47c1848608e401080cf0102425a2a0d4190b7a090ca5885d90bba39ec73783c5891a033c46a8e6d069e39843e08e732266398c2a083c51cd51f0624683f101d2512421a8e6b0f8206fc0e39013182e450473b54b19cf2248ca4bc2671cd1506612180cf15d1425e6ff94191cf2525c9249096a92f506473c85d91cf64d7c4d2ce5d038607144d2541984d637fa843c23b0bb25344737863b210d4e1e0e2908da6be3972843ce7904720d3c0d381591cba4e1c2788e77038e07047358e5f1cc2421c9af873b2132248c3c0879b0ea239a407383e1109a0e4c76d866121194e1e11c81591cba0d3c11d85bd034e054c39e90130f8a1c6c9c38dff00f2002421b53878472248c7308e692b920f8459f52e19cea06f472f8159268a08fcb018e630bb2399c73c9005072e098436e8b3ca1bf13c421c48c78486437c4638e60a1bf090c73582e726be09e413a8e611cf239a41ed865d01ce0d5c17f877d2132421c72f86f32831231e0df81c71cbe39dc04292e11bfe4d1c86f88c7270d4b86247827904ea39e473482db0cba039c1f092e10f020bfa86fc1c71cee123c0df8e5f010a305c0d38dff01c24d1cab290df1cdd51260d382e7091a50842788e770382397c60b9447810a4242a10c47514ea021c0088e67087616f49295419838239da9c3c1df1cc54e0e32e82fea6bf05240b7534785ce39ac0e1816ea1bf) (ReplayFast.packedGroup 6 0x1a400281532141057e23a843282a701ec7808e6101ce0ba48998e6301ea01a4002825902a6446c13c82491ccd054e73784850112019c7308e65147639ec50a8e6b035a418c9a4407b80d2001403d83fb0806057c73c820502a6092c0b842058046210c7348e6101ce100c738808907f639b4739895908fa081473a858309363cbc3eb42059e0239840738a7b1f26175c2ee8e7b1cca197c03287c707c2093485e415f80f6100c738808907f639b41f7802f1cc200140af8e7308e6256423e82051f2641bc4d78e73066601a4734866104ce43cc5a78e6b00fe45ba102ce73066617e47308e750b06354424d87d90f664ce4731827b1cd219846ac82050b2d057e034800502be3974125c5091bb9057e03d83fb080610fc0a9c58d23f644dc319855108f101ee730900b2012139c27d85091cea397403d8e650bd2177473d8e7907c6092c0a9815f1ce5054e24181528497001416d81c482bf39e41f1800501ea44520a9c1ab00c60ccc2c1865b24d2127a03dd0090a12397428184e7201616f47308069000a37bc03d8e7302be0ccc1258e790ba2175c73d82e52b3a004c0a98e5f1cd649ac0468c9707a1092e0af807b1ce6398400283e3017e054c16b81c5a0de39a20a9d00b0b7a402427385091cba06ac0a98e6b066634bcace8e670e4a397a0afc07b1ce6398480485091cba06ac273900b0b7a031c2418e7b267a39e405f83590e55054e1ae934b2c6102fe12582511cc609ec734407ba0121424034800501ea01d473d933d235d01d67308e5d0356269c2e1400580f639cc002847d1ce2120473b80751cde02fcb238e74817f057c732807b1ce600142408e77038e39ac0e28e5d06ba39840e08c170666160c1ec90d6800b01ec739833302a639840028dff017e39ac0e18e5d038e39dc2c081bf182e397c0af8e6506b2453c86b873b07c24194734827b1cc60764123822a817f01ec739833302a600146ff80bf1cc2057c7328065034e0b8c0648753088239740e28e770b020f640e9444182be399403d8e73066602fc0d382e300ea39bc1ae801310be139c12189fc817f01ec739833300ea39bc0af8e650112021405f8e711cbe100c0de81bf1cba39ac00984e72011001603d8e730666057c7328005010a000c0068e5f037a06fc72e8e6b26e6465a002c07b1ce60ccc0a9815f1cca069c0028e7904ae01dc1718e6b038606fc72e8e5f22021c5439a914e800b01d4737815f1cca001473d85d7232601ec739833302a6057c73281a72231001603d8e73066601d4737815f1cca01940d382e50f7e1c6487790f11cda00e400283fb2012100421384e7261e303c2808e5c866703a473041538b7a398403a8e6f02be39948058443244210142738e710112056c72e92ff1cd606fc0e3854a80eb057c73280751cba070c73582e300f639cc73080e902a637fc23f84410b8e0ccc73d444184a61bfa199c07b1ce601d472e8e6101d206f472f8085034e057c7328065038639ac17181c51cee3ff415cc6590b7a19520a9c0751cba05ac03d8e7300ea397473081c51cee160473a859509d2056c6b5407580f639cc23f815f1cca069c73080e900ea13c473b81c7038239ac72f8c1705c60d74a23407580f639cc73080e908fe054c73581bf1cbe56740af8e6505ae39a40a98e6b00f639cc730847f01d201d46ff815f1cca09ec731824706b23bca0a9c07b1ce6398423f80e900ea37fc0a98e7502be399406782e30026171473c8fff0882398a0a9ce6109d601ec739847f02be399403281a701d2160c0a9873d21321f143ef87f50ea210cc21c8f131222148c8a481d300220eb43df82d72cdd01ee0af8e65057239e412a807a82a7057c73289150f961fe203dc1530a8239a403d8dff02be39941998e5d038639ac9a4827b1cc50cce199843f829205c2199c1530a8239a403d8dff02be3994067827b1cc64d240ec8e6b038639741ac82270456405417285bd1cde39ec221866f0a5a12ba0a9ce6102be39940d38def0eca404c3cc87c11cba10fc8a783591cee397c8338153037e03ec27384f11cd60dbc73783d9088640241c68035080a1bcc19a83330bbe39ea3e0c1c31cd620d43e08e74906b01ec71e47c18eca1e6415c8e791cc2057c732835507b23fea2a0ce6101ce0ae473c815f1cca09440d380cf0f8212bc2bd8541106a216c73583db03a61d443cb83552c6618041c9485b8af63984073815f1cca070c0df8e5d182e0f84b3448359cc2039c0d387650ea63b6a3e0c6590a83057c732807b1bfe0ae473c82510a811ce617482848a833984073815f1cca0b5c0d383e105fe1df43bf90990ec61d4c0e9843f1cee15fc73a816b1cba0d647529066887f071c4ff8e6a857301ec6ff8e6102be39946f7843f1cd20b5c07382b8887f033c1408675063212bc7f496148573057c73287391cee1f0421f8085001a397c0de81bf1cba39ac15c835d0a811ce639c81c51cb91ce60e08e5f038e39ac0af8e6506ba43742a0c7390a811f0624587c11cdd15060af8e6500f637fc899885a887f01ec6ff91331cc6057c7328065034e0324396901320ca150421f8e5c8a83057c73281c31cd60d549b2443f80f637fc8998e6302be399403281a70572305c0df89f51cd50ae60af8e65034e45f203dc15f1cca10fc73581c3037e397472f807b2026453a03dc07b1cf2)) (q (ReplayFast.packedGroup 6 0x5468d995f90875043e24595648193032473581511cd200140878e650216001c7378e5d02fe282c6ff8e6120fa20aa0bfc0c91cd6001483e81511cd20a440bf4151821e39940858e5d0362005401580050fae41bc3b38dfe821f05e4087810b00620544120410f82f2042c018810f04720546198811589920452087c1511ce6042c72e80250056001408780d482a308d412181b31cd205443eb85bd021639740d88085000e39bc031801508fe1704396872f1cf61e043e285d91cf2198486f82ff1cee0f4c4ef41b3806206cc739825704724dbc13a8e6309fa37fa12bc085021639740d880150fae001c73781b31ce611fc07d822f869e42420d9c02500560014891417f8216397404281b101f6005484841519cd603260038e6f02163974012802b000a032423f80d51ce6043e07a935e8193042c3eb8e5d03620214031801501f60324809810f20cd001e0038151021e39aa0a8c007069e00141e840c78cb2197c27d4007800a001c7398151018e37fa0a8c151036639a20a8c0071ce600ac002883e800f00cc80585bd2012005419982fd1cee01ec6ff81b302a239a439d901302fe419438d8e6521e2001c11741b38066402400a81510e76404c832871b0366095c73242fd866600cc80585bd20121314273810b1cba005407d8def036e120485f8085001e397c73281110bc506ce14890ef2c4e39b49f18e7882ff00ac018800503664454392817e84af093c24d8007044d05460858e5d01f6139c0a8422d84ae322a0d9c10b1cba005407d80250056001406a906f01ae37fc73081ab20ce424480980030e3643c20bfce7b0bd21eca087d2ad021739840878e7b0f96042c72f81a9045a39bc01991610bd639940858e5f010a00540158025000a035406b81b302fe173c735422d821e39ec0d9802b004a001406a80d70bd639940858e5f002a171c24682fc821f06cc0158025000a035406b817f1cd617ac732810f021a042c00a80331bde195c32985bd0bbe196473785db1ce21dfc2288453094a5694739834f08fe1274886822c8bb706cc0158025000a035406b85eb1cca042c72f8015090a0bf617e95fa8b9f41f442f41b3805617ac732810f021a00cc6f787f51cf206cc2ed8e6e836700ac00285eb1cca173c73d8a7f1cd241bc0d945cf821a043c0158def0bd639943fa8e790b9e1954336824d1cd106ce1298dfe82ff1c1439f810b1cbe00c43e781b301f60e5c0bf47f5800a094412b8e6920de37fa3bfc4510aa21512382c7050fae042c72f81b30bd639940328085021e043400a80331bde03243fa8e770efe11fc23e8e6f1ce214242ef96008eff1c1400a85eb1cca1f5c0158025000a03543bf8765006239cc89180f51cc239a46ff83db049e0bfc32c86550b7a423c3e747f59bde122c73785df20151f5e012802b000a41b2382c025005600148368e7b0216397c0d985eb1cca0194042801501f600c414e8e67072e1f2c38280c88f9704340858033091e123473b8e6f202e4022382c73f02fd17ae0ab85ea8b8312341218b0d1bfe281c13b87050b8239e22f5c10f021a00c46f782410f9639bc2f1c5e30bd61a923e5cdef021e043401882410f5e39ec11c80250056001406a87cb1bfe2c3407a8e728f9700ac012800501aa035c6f7810f021a00c412087af1cf6123411c82430b7a042c72f8085002a0bf438247c184e6398a16ec3050535031e012802b01ea035200ac2dd002a39ec1709076802b0b7406380b90066007c012802b006200146f780d5053a399c16a82df1cd239ac8378dff0f6616f42ec85e10bd2005473c8e6f1cc64dbc1a78c9706ce447c13581131cba00248518e5e8f671944188823a8f5f1784abf42dd9cca0b749c68e668ef344fc228473d83563982395c06300ca3c1c72e4725890612342448e731cde39c4048883e89fb00f4121833300e2001413b8e7907c601cc88a871b061a1d4c8468e61066600143928e6b035a0f64768886703a639dc73a857b09f91c961b383ce8cd7494c73345d18666460224dc24f266911a67308e750b0612442e18e690ac206bc2ca84810666126c91085bd0bd239944e3846889371244738849b1cca17a480583fb08e63dfc6a8449b81121204199806505ae11a492085bd0faa402c1fd8f7f0935170e002906f003a0f8c4218e788b1b0f8c73c45419cca076473792eb0ed21f147898ed31cca39bc0ec92eb0eca404c3b1848d05ca019473081531ce60ccc2a08e7502d63e4c72e87bf06b2224a2a0c3331cca39bc0ec92eb0ed21f7c7308a3b1222197c32d8e69230a39e2124c00500d203dc124452381c243c205dce630176399a281c27725a913ee32a8e7a893f0014140917b20dd092e730864d1ce20244002824b1cd203cc88a866d1cca171c73d424b8b7a092c220c44108f309647314441a4920934732424b9e0219647308f930b7a11fc19980670496398c0b5924907c2397473282ff06b21df43bc87630f5d092e78086590b7a11fc19980670496399c32b8e7b0b8e399413c9252887f02441aec00501a9092e04382a1216d054e07a8069000a46bc07a8069000a054c7348249850245ec06a4153a266398c07a807b1cde3984073815320a2090c13c8e6507c2092473d8a150cd639ac25781ad269215ecb0e8764849339840ec8069000a4bac3b1877d046708cc64a415381ea) (q (ReplayFast.packedGroup 6 0x271c4e1905d1cf5003e0318e790cc2090c7308007000a0b5c0078e5d088201d473780c10f061f7c1fc88531cee1424862816481830a444f8407585ae11fc2e283f90fb242ac3b19156801f0b5c148824300c639e473081ab001e39bc23f962e801f003c73081ab05ae01940318e790cc20a447fe801380f639da007c0891ce2021472f80c11cc206ac16b8291226a488427385bd001e004c1a790c71cd5018e73082331cba018c0d580751ce60ccc0af8243050209e413f8e691cca398c78083e106b24d943b2876320ca404c3a9877d20ce13f417f800d09261cb20afc0751ce60ccc73082331cba06ac03184fb1cd23c0411e8e7b02be39bc2eb933d244208147388e7724821604770415f80ea39cc730864d1ce208cc72e815f09e239dc12480851811092627d8e691e0208cc72e80631cc206ac03a8e73066611fc3e3874d02be13c473b84e7000a3b6c2bd857882bf39841198e5d00ea39cc19984fb1cd23c0423f81ab113a13ec7348f010466397403a8e7308fe39840d5833308ea057c73a823d1cf6004421d85bd049619420afc47f035613ac0af8011113908f627d8e691e0201d473983331cc208cc72e81ab00c6120c32f823d1cde092473a891109d649a2124ce6f00ea39cc1b48e6514fe127211ec0751ce6120c27d8e691e020ccc73082331cba06ac03183e100f639dc2c084fd0eaa1d343c087c7153a021c006824d1cce435c732834f2c0501d628385f9142239ec1198e5d1cc203d40a98e77091e44cc73181ab00c601a400282911e0208f403a82791cca0d649b28763197e1efa03ac5f9142239ec11980f50102008c804917300e908f678082910bf2284473d82331cba39840a98e77091e06ac737849f09e2008402884751cda17541f88e65087609e42de9421069e08f2119caa5057239cc07a81531cee10948998e631cc201a4002857f049239a412c84fd0eaa1e041194507849239a227ec2911db5127e2fc8a111cf644cc73180f50102090c13c8540884b39840d781531ced0ae62128e61057206bc0d48e771cbe1424737864d23950ae615c849f1cd113ee8bd8479800a41ba212c005084a39cc23c8e6f1cc2193473884fb057239a4048906e89f739840d781a909f5109623c8e6f000e00140b290c502d639d473081531cee06bc2bf84e909fa39a414883e103a61d44855842489fb17e45088e7b2266398c8c2889b13b511e60028e6100d201ec89a8e77035e11e46ee8e7288f339c424882b91cd20a048c280f308e63dfc92d8b4e8573110478082e91cc20ccc2488007000a0ae473783e102d601ec0e98e770b2a1d342408479226a059473892410e560f944d044799cc237bc1f081d30e9a3c04174815d0a16141423c87c700ca399413c92e688f302144d18e5f218e0f92220ce610b062a9215cc16b1cc211fc78083331cea160c1f0844103a639943a88755049a290c3c095fb05fe0ae473d44419cc219342208e7082bf06ac275815e888339841f082e904f2024403480071bde110412c8e6303be013c01b8409268a4ccc0b8444187da2cfa1b4ce610c9a39c4217816b1cba13f485583691cd211e473685030b7a110424e447980d2001c0288eb103be11e424e450388fe44ea1b4c47f230a03cc13d8e7f1cda398c1a783f106d21f6c21a44fd9cc219347388091000a07143a88e6102d639740d5847f00ce0ccc16d8edb0f7e160404284fb981239da24ece6f1cc213ec73285e50b8e398c97687630efa127227dc6111cf239843268e710122197c16d806908fe019c1998005161a13ec3c0816b1cba06ac1f0872d11be408c45d44fb9cc212761f08a9c8893030c00282dd0a06163216ec00501864452131ce690462099414882631cd60b6414d829f210a43043be426380e24e9a0f3d2491cf1030e9288e6301ee39cc06184fd047d030e9288e63007a398407b8e7300c2035c0ed81e704be39e403982770e3208ec92985071cce454c88980c283cf03dc7398e6103b64944731806101ae098c880871903ce39741b38e6b222213f48a9866a83cf494473191131cce494c0f382dc85bf438473342938ca2035c32c877884af00f42918e60845f093c14890c0818f39b401f824f018e253430741b59cba06d439b407580ea39920e6c03d05b60a4405e80731cca1c54036876d000a0a4c64a41b38bb24b52088d1011bfd042e3b78dfe81f712b42ab84ae819301847ec93311cce398c04382df20b50056017809107c639c473c8485267a39ba003c0071cde032472f8015091612148e58e76802b1f5c0858e5d0e7a042c72e81111cca0d640858e5d002a03ec12b90908227090c8804111839a1f5c0648e5f022604440858e5d002a03ec0188def089237fc73081ab093a39ec3d781b3045e090224ec0c91cbe044c0038e6f0066007c012802b006237bc58682390476325c2e98e79124618447344449800e39bc0858e5d039a1f5c00a80fb0062095c39e844884af095c73b80c91cbe02248e5444980c642443978729069e1f1400482410b7a20a20e6c2571cee1f5c0648e5f000e39bc0858e5d00c6005407d8033004a00ac01880051ce6398406a81ab01ea37fc29f8e7101120fdc39387290f9200fc01e84491cda398c22981cc85fb16f49844257821639740db80071cde13c400a80fb0fae303c0d9c031010e1f3a0bfc5c714fe) (ReplayFast.packedGroup 6 0x44440b24021801239940108e7300f6004c16b800f1bfe093c14886fe80f7171c03d40bb807201ac05d8485087e39c205dc0211ce6004c0048e6505ae003c6ff824f052205440bf807b8b8a284473d403980260024732800f021500860048e65001e37fc009824f05ae11fc14886ff0b7a28d432b8e7a801301b4009800f1bfe001484e8e71004239bc1328008804301b400280d5005e0f8c8b98e7880130024739806d000a446c06a8e6707c6284473d862907c6284473d8e790026003c6ff81cd0f822312004c06d000a46bc00982e9001e37fc0108e6f00f616f42ec8e7b140e0b6c32f80bb04ca0a440078dff1d2600e4004803d1052398c3e181df0f02086414f82fa8177197c23f800f1bfe0a4438a871f0f761f7c151407b800a4b540108e6f00260ba49248e63001e37fc12d803d1d261c743c084f91cf60a4488e865900f6399c05d8fd880f70b5403d40bb80260ba40078dff04c63982010c5dd0181004e0078dff1cd2004c73c80bb004239942ee84488043003c6ff825302aa399c7348021211e420c38a81531ce6003c2e88dfe82ab39a405d806f000a446a0a9ce69000a004c73c80bb02aa054c732415584ee177496a4153802639e433a80bb1bde08145088e7b000a01bc88d8e6705c2008418c81dd001e37fc121827d0452398c841803d02a502ee0098e791bde39bc0d98a110cea39ec0ed8e65040a055418c8243017505561fb83f102aa39c2102c4ad01f640020edc0130366284473d8e79001e001403682772c52445488d808d0122399c72f8e710c52260c1cb93a71cd5071623184ac8177123483a8fc103ba02ea0d9ce6f0042001473981c51ce206cc733808f222a39940078dff214a1f1438f85d0836707147388e6f1ce6004c73c800503b6399413b81b3222a58b473d41db8042003c6ff90a50f864194129908e838b39cc0e28005012244547328e6f03b63d2a0f5d15303d31d8c96e41c5800a024488a8e651ce639bc0098e79001e37fc33681c51cf5076e0078dff038b0b94129800f1bfe0ccc05e415fabfe4dba0a9c71526763982010c0131cf20084732815f02a639ba0afc5bd0181054e2de85c721d239ea060c00500e902fe3ae871c80eb01bc06a802f201500862de80131cf209dc00292d48027003c6ff83e3002616f4010801307c600142e294c91cdd004e00989d3002601bc036806b0bf24de4a1e801300da399403593751cb9018e1bb908e80430b74732401387c60d72007c15f00c639e40798e6904ce00840098e7b00ea39942f385e100c639e40798e6901ea39cc33080bf1cde11fc2de8e61000a37bc0078e5d08820fe43ec87dd21561e0421c884d09ce019e40c8e6a801f01d473280631cf203cc73480f51ce6198405f8e6f08fe035c01085bd00ce398403480070356003c1fc87d90fba1f548558781086a140c21c884d00220fdc7368e6b0f8e39c4028928d1d61003e01080131cf601d473285e101ea39cc0798e6901ae16f405f8e6f001e018c73c8e61000a37bc2bd85811cee030416a82d91cce39acb018361259e15e2060c1ab08fe019c06087bb0f8e004421a40c18cc243fa03ac0bf1cde018c73c80f51ce611fc0798e6901ae00842de83e31cc21fd416b80c100e9008605f8e6f00c639e41f18e61004239942e2815f01ae03cc07a87f51cd239cc03a82d708fe0306220930b2bf500860078e61047e494c11d8eab03b6399c0108e630102021c05f8e6f00ce018c73c80d701e603d47348e7305aa0a8412e847f29f902fe007815f017e030473181531cca07a411d415380c639e42e18e6902be03d473986610182398c12e8e6102a61f743c0884d1cd61f643b1829105ae076417f822707a60d3c1e740c1817e018c73c85c31cd2057c07a8e730cc23aac73282d704a2054c3ee87810181054e05f80631cf2170c734815f01ea39cc330829102a6402a05fc0631cf2004c73d85c31cd2057c07a8e730cc20a441f18069000e16f42f48e6505ae094405f877d0f061d8c3ef822903ae0764731804f006e054e1fd84031cda23d473840bf802639ec2e18e6900c639e42f48e6504a20b5c0af80f51ce61984060407b85420bea009c01300f639bc0318e790c2239a4079865b001e09ec46a8e6304c22e8203dc0631cf201eca4b807b00c639e41f1800501e6445405f8e6480f7018c73c83e3000a01ec7328ded001e01ec73281eb1cc2081473b81c51cd606b41ed81531ce6120c0318e790cba0ba431d800f1ce619f446f88dd20b907160318e790cba0ba431d800f07c6398498c82391ce619f40ed872b09060712102c0631cf2197417483e30c76003c7308069000a123c0d786f31cd6035411c80f50e5639cc33e81c591be0f8482e407b80f639dc24780631cf20f8c73080050f4a0712007c00f1cd2018c73c83e308f1057e0318e7907c601a41ae400f801e004e739800500d203d403191ae801f0a4412180631cf20f8c7308069001e39941388e6307c2057c72e81ab002639bc7c882051cd6160403f91268027018c73c86610522398400981d30eaa1e04b0283011cce0a7c14a40139cc21604009420588fe074c3ab83f882bf1104730800f1cca0f841388e6300c639e43308291048605ac73a86dd02be39bc48887d90fba1e5c4008781072a184c0fe830082bf1244730807b1cee165424081af08d2)))) (q (q (ReplayFast.packedGroup 6 0x2f4c5ea8c1307722eda1fcd02b07f10ffe120828287f304f45e98bd50966045c1f983f70a322edca9d8a6b074e477a1fbd519068d0fce3548bd8879f012c0b743c58322161a1cfc32510790dde2cd8376873315f49d843979f06460a1bbc86910d62014409966286db40ec8c1813922510da60fe88050f0a51cc2da4365802e17ba1b0c3b9219108f62ae81a4845f08f4117435da9c6359a199c665105a36ec37d430189661aec92a42fd8cd21bc217dc3070cf10b962cd86c50d1d010e1d983a71785010601d8041008638a2171d18b20110b866248c41082a310a16ec2dd16ad0b7e02d915a85bb4d445a842b98c324bda156d46f215e4b2a151ce831e1a0aa478442a19d2611fc7e242958342014c0cf4293851e527a148cec71f9a3ef47208e58821304249e9426382ba1b5411a8fe506ea144c34b86a1087a325c03e817484c3155409e84df0d4612f425f94ed069509761948f4f29ed095e31a94f084a3591485d424f8da208d4822953d02ba1a8c288955322dd092e2fb85f30c7617e47f0424996b217ec5ab423d84aa222a119cd1919520de4628422f9116094c1238e2c845b15cc0c04229806a0a6a102c031003e08620f5c6090c824d3493b41e7a99616d20eec4950cc5076e3198fe6839b18d4107929a836b12e425e958883671084925419dabfa460a0c6c32902720d2a0bfc15d0a5a054411a8237230605fc261843d0a2505fe0aa815282cb16a421e85ec82ab0164027817282a700dc09593ba82a30ca4a7541138d4e49ea088c63705a5042e2aa859681f312442ca4015802a3af475382a11d690326a0f85a3103d031e31a8637095903162fd859b256d030e19183b103fa0e7c1478a1f031a0d0a060c52923dd02f61d9941481770ecc8f9407b851e0c941df83a5073101de28e93fc80cf0e9461040638d3a48d2030c3ab2b3100e601b8fdf083e58d2010c6372531005e350869906e1005600a8f8505523d4200ac2ad054a3d32007c1bf033900262338901241d001e8358f0f269e364a002c0051cba003c9af4005802a057400280150012003c6ff80071cca030c3688016800f00540078021000e1eec004800501ee39cc00a84e708fe3c4c01c8438802f001c3dd8009000a0054273800f1bfe37bc061936f0b7a398c01e801725ce141473792f30871005e004800f1bfe001406185bd01ee39cc00a84e7048632f40104007802a00240078dff000a005c73280c30da21c5406b80cd0196001c6f7825721de398c736936f03be0d941ff40178e2a003c6ff82530012035c0078110800b003c6ff8e69000a39941178751002a005c73785091cee140473a8e691cc206bc2bf84fc802f39a40028e6505ae003c6ff824f002a139c03087150f76420c031807b0452005c21b4063802a139c03087150f764c0c7388e69000a399416b800f1bfe002406b824f017a39ec38f87df1ce611fc9bb84330b7a0fbc1494061801e37fc73480051cca093c8a38008800b00540078005004339bc2808176800b00540ae8e690012035c0078dff000a1c54b0f8e6303be044c11c40058f7600540ae8e6909ce008473b848b000a0b6c16a8e7b2566399a002c00f1bfe39a4132800901ae00140308e6b00c616f44bb92491fb20b7c731406389161eec21c406189161eec00480d7001e37fc03081b90f8e0bf40644021801e001c8a540158012035c06680cb001e37fc00380051bde05941a79111002a39bc0108e6900c639941b3836d06ca39ac16c83d704ca413c38d871d0f321e041c982ff00ce398c0ef83ff1cda395c2de860103cd019e00783c51bfd018e01080151cde0024007806300f603e2031c0211cd20b5c0078dff049e00547378007000a0594888800901ae1bfa010c0151cde001c002816522220d3c00480d7001e37fc0108e6b06ce399412991010e2a420c8d685c7007344e473d4021801200547378007000a0594888834f01ae003c6ff80211cca0b8c8388e63007216f42e385c51cf639e4336827d0c4100e600480d7001e37fc17190711cc639840d680611cae08b47368e791c3207ac73340218012003c6ff8007000a059403080c30b7a15943d38e70802b00240078dff22aa005407c83f321b50056003800502ca002406b80cd001e37fc6f780f7211239a4804844322120b642d486d300ce3992009c51f0a42348a004c0211cde01bc0078dff00260024732824f0522001488d8e67002a16f40314015802a39cc0108e6f001e37fc00980091cca3fe40634015804239bc0378005002a45445084015804239bc00a85bd088601dc01c92e91ced00e6284930c802b00e47388e7b004239bc002806f2236399c31480091cca005400982d7001e37fc127908f0ec21da43e487a90c9619642568453089501de01c8e71011201dc00980091cca0b5c14880391ce202240078dff00c200540108e6f049e16f47fc910b1cd901de00a80130012399416b800f1bfe093c148807680730084737806f001e37fc00980091cca093c002911b1cce48842de8a29211e39b4841803f0e2a126a00ac005004239bc03780151cf612248504015807239dc00980091cca0b5c148800f1bfe093c05d81b51cd60084737806f002a45ba01cc0211cde01bc002803881770084737806f000e001488881650a1239dc01cc4872141008600380050042031401c80bb09ce) (ReplayFast.packedGroup 6 0x23746598d87120e14d4294903b195235d435484e30f66241c29a922f0d4617ac1e78987134b241c29a853309c626862838d7e930f0e941d38a7891bb241c294903b2c2e1ecc91786a30bd60f3c483851909c62374820498396be36342ff8d8692ef01748c8495984f605ba4a6c4631f6d248e7b082531c89245609e834d245e241c19683ed04f640ec294816f224a0fa2488c13d23e1241e09e834d24c605da480cd53092a361246ec3a5074e29aa271d22f11ba1a8c09e854f09c523d6665849519b12376917869d209a336c09e903b11ba1ecc46fcb2d0706322246eccd3245e1a748268cdb027a0d3402e8975245e103c0f9832d0d46237447a85eb11be2edc1e78aa707661b7480848f592e600da46fc13d069a237491786a300ba08640f985eb176e0f3c55383b32bc2412466c43cf827a40ec2ae900d033e069454d83ce91bb0cac91748d58aba1392463c4550cc52276305956c91372c3c1c58c2c83ef07dca3b418983123b2a449c6ef0349222e84582cc90cf217c39d860710c30df4653485f9892216e1be8ca0831f52046f193e71bd50626512818f03123a02429c3c707d121360ae817090871ac48e38dfa907f592c58448358a5e4012419c77705611f7e1d18bb88f631ec4a8a93531b091ec66c993530c122d7a138c7b117c108e60ef827104723aac41a883324c6013c04095530fbd20d602781df04e2086a419c271009e077c11c8167277520ae04180891d1920a606883cc903f1b5428993110d461faa40cc2ed05ea301a400c6a90d5636ba3fcc0870106022475747f59fbe138a3f5d4bf1ec9043e042810e8fbf1b4c3ee44e18c9613823eec32906e5102604884090895132626484c7006d1f6e3ed87dd152e0e0c56347dd86fe0e2c55147db949a298c1c08a50881310247a747d998be34823ebc51d0a422de23eacb9f160e0bcc5a647cf84be4cea3e5c6cf20991f163e283a907622aea3e2cc2f075a2a0a3e1c3a707462a4a253c4a70cf51f066cf8ddb1b96146c6db47bf9ba2158c6e041abac86384c0d58e088f6708341a6462b837e466222ac4550c551ec62908bd68f5301a403f80d48f4f0d9c1204511898214423d2c04f23210a967ca8ec5054a3e8a3c7c1c307d2438a3c2d19901a61544309955085ab021c16a87be8f0703dc257467f8aae128433f847701de11c23bfd1dd032512fe35184bd097e53b48e941e787560bb40fc81e68ef31054a05929e8a7714f49a1853b09bd1dbe34e86a10bdd11c623b8a0f08e11db69fa8ac68ed318ec3214767892a199a3aec4b9018214a42f3864b07f613720b1c57502c51d5e04582ca804700cc01181468eab182c688474d840e083c01b473f81ce0be4b1181d281b30364941473d8772215c85a90b90d0e173a04dc0db01350ede1db839a8e774fac62847398c82077239bcb41070e2c42397c4a10cfd148e2918a008e571e742b094068e5300a4727450f898248a48d0850e8e4f1fac1a147259a224e8c624471f82f2479a335c69d0d2e19aa388d2a715d91c1697286ff87460ec455a46fb8c0e334c1d38ad08d1f0ec41d38c1e821b0434892466b8d46568a32fcaaf0cbe2a22330d60f0a91197e55783a71841197629490088cb70efc8644651877e40ba326c3a30e15192e096813b006d10d62fd843485f7186c17d46438d825112309c44f2361173635c85cc8ba71a7c2e94485890a491227dc55509f5184623f916c8c1f18dc8d341658da205922f5c55b29e917a618595f28bcf14a4b2045e58da2578a2f1c2472691177e2a791d48bb7020c74245d980d2566a2ebd0432a65175636593988ba7131ca0445d1876247322e7c3a12a49171e2a995428b8b0cbca3645c387f6101427141b180b240ca07fc1b101fd17062ab85968b1b1a6c9b845838b3617f4a06457f882a14849d4457d8966475a175c2eb0c8619922b2c2e90922199a2a0c59b29b617ec9e4929e8a63158c97c45278c6a4632291caf12b1d142e2cd85a70f61142618683ec8a0f158c1df90b48a0b190421245038c6653c2280c23703e113f635591de89f714c426f44f98ab2299c1f444f1826e05da276c53323a1130e1eb8832893f0f5c9c7449d8d9640a224dc3b310b912362aa95908913155ca1944878da6261a23ccb890716376223ac1fd164111a66418b4b16360e2c61d446388c637a43248dea88c718fc3208de688970674af241ad835e06b443241818aee0602224c3b3012a3fb20f5c2ef03d5110635486ab1ac110d62cd93b12b8a43ea212d2a30cc5031632080c487f3156c26e43f387f22e942128bb307e610d221fc2210e7110d608b8379178a40aca4a86e917aa2f4c29b8b3317ad0fce21a8aff07f22e942128bb306420fcc2fc861b0c322f7c5ec8bdb0b361b1c21f878f0e222054438902b17aa190487d86f509da1a3a21fc425176610d457f861917b62f6430d8bdf0bf20fe45d2843f0b360c841f98379178a190495d833b08820d54a8044418d8e0d7c2e583b510260f9c41892b8887f10945d9843515fe18645ed86c717b2166c30d8bdf0bf20d5c1ac843b8c824e3cae285ca886b0fe45d29619084b0fe42128435178910e619183a3068510d681b8ba5086a149c2988bd7176e0e8c5ea85630d820fcc21bd43907d110d608b8bd32b4240ac5eb8b3317a9109636790292b422f5c08b85350a5e)) (q (ReplayFast.packedGroup 6 0x97600d825c941f006c84e4a0b8036448a01cc01b0071281e00d8c969103006c4404a05803641ea501c01b2bc9280600d925c93ff006c75849fd80365542251c01b094527e600d954893eb006c81149f180362c524f5c01b22dd278e00d917090ab006c42a40d58036035201bc01b006d277e00d8fde93bb0e1c8bf49d3875229f24e6c3a9188d27169ef8d8690e721cc55c83b31789270e68c83a918a126fea948d1693730e841d38ab885eb40fc17a4583882a160a4bcc6bb09660c942d795108557181c15546918d2234224b9c689253d25ae31b914292c30f8443c46838d660ca4171457f882a15fc3418685174616ca4aed455248d256e35781da92a32c845ac49498a6e165a497c4a10b8124a60668c88923b0bd46884907874a0e8c5d2490587464fb2419c8331dad23fe669860719b123e65d98c0d03fa3bacaf084cf087123365d98ff5153123261c38c42918318dc05482d08c5b1c343168664916b0ed4a9e48af846a054244acca70c0e32a2447cd170c0e3462441c387189520ce419880c8bd307cc2f4483786fa310a394d4b51abd1a461c38c408c3f1ec42c7c30307d9144e68583811935126e1d283a117891066077831a86d335a4a868d8685eb0e1c62442158a9a16420ead6551ad1073e2949206825f006ca874101a53e4f249fe40d3882a342a066c37d1831031e20f83f880df006c09f812e80d708dca89406980d23464648837d026a30b2034c069026a45fa034c335070e08ca014c5fb2575006e00d902b137e006c4e9896b0035009e1f884188037073c4608029004e278c00d85f90d2209f403480c7019a01ac03740cd85ea00a401385190c3e241c41b406ba58a2124353892900d6223a063c029004e031a034c691003609f417a83030052009c4f185f900d2031e4b0883680d3271429092c510921f8c4258069022e01be1a6883680d31a9c54f890509362252014c01b0d220bd4069802904fa01a4036d18324d901aeac9897880d3006c2fc89e3004e28f428c92c510921a4417a802906064bec08b89c300d224bc47f83af06d22812034c8490fc624f44df4029839e006c2fc89e3004e4bec08b8a3d0a32270c46683011191009e10a8729138a278c00d85f90d22073c17a802711920c0c13e88ff005224bc4a8891d238900a6394806f00d6258497a8347111e256c351869d07661af4a338512804f278c00d85f9138a148401389610d6e1b7c42486a71106564c4b94027805227144f18521003617e4037806d00d601a40b78117004e12c428b856110ca0ed41b795b4804f006c2fc89e30a424e7200dc9e3147a006c4b085190d22073c17a806d00d22304441830f06060a1c4ee88f903e60eccaf089cc804b12cc1d384fc8037146417a806f00da006c01392fb26524b241f48561076a56d4ad8957d0049009e4ae851900de01b429c95b5020256c44a483b52afa1584012c0250d22073c01382f4804b001c432401b80360092013c30f1181006e34882f500da01a400d80271372163cad68691039e0334457837d116a07543788673018e0c624dcc2f50d22073c06687832af60c3c185855f115e45ac1be81d5116900960358069004a006c0b79329028e2576394883692a314844dc4929827a20da48ec06d00d60dbc7f889488d230fb417a41cf839e278a10ac52d1479073e1c1895112520e0c1c48a3d00d201ac0b781cf0486460c2a68690839f0bd448e932903aa156437883ed042a18d40e7492992ba01ac03489290a7205d2494c38312a20e240368151125125764ef89c30e5220dc1c1813d20762572394c5290e52481a4efc9c309ce20dc1c1813d207625424edc14323a61a8c26f469185ea006c013869123d1275e12f82531e811a461f682c50431187e51689f8842b090c066806d00d2006c0138319042a19c411741d580da01ac34841cfab62090c037806d00d20b14329822f2b4e187a05bc1d5016e073a4b0c06b00d225824e9c5371479270e2998a3c9363200c59049af8bfe4c024d2c54f23fd263e23f843284d3187c134411181520442394c13d0e5116be2d7920c92c304d40b7494980de01b4035858d23f124460a1956b2c690dde35593fe85eb553c17a898f13c60e044a842f5aa9e263c488895105ea186c98342f592a224442fc898f00d21b0c4ee89cd12924cbc436870d0cca0ba417a88c10c320ddc4e949498c7e275a488c98f12a20eec37486e30d3a1b344df8379125248d429a8537110626e44e281c9248524361268e2691bb127431048a38c6a47a2285c5a50a1519762cd85fb0b65138e35493b2879f1ac4917834d09c6241c488903b0f661a8c34e86a1065a07cc28c85330a6a14a41e794ed0bb2197459489c513c601b446e80d3121a4a54451490d934a1b7c036890d12c2433c4a449a58d761af44ae49499092213c402870d0b760774207924b1361228e50d88a30d7625224b0c90d12c24b4c36f86bb142d258642488051642274a486c961121a284c364957691bb17e414485f3061e001a1e7c9070a5214cc271834d03e648bc35187b3207617ac1e788dd2092269435389af0c0e2b446a98bd9271211224d7c711074e1a9c6538d7d1ae6269e3648506934b40ec4838535245e1a8c2f587b3079e138c4c389a70d52241c2948535195235d436489a4934f241c29a8d8691bb241c29485352076) (q (ReplayFast.packedGroup 6 0x9441fe850e855b12ec299848d2456158420782ad18990f3e42f86a72ada217428c88072446103c9658ca482fb053c433809f029e05f4494848f077e0df4496900d13e231146238a7d079d123e8688955201a27c464e8c9f1faa0f3e2b1886482fb08cc0a7c09f122a0f3c588809f122a027c0be83cf0d7a053c36f88490d4e0e044ee43cf819a027c65088952ada05f628c8ae8829f027c0a7817d079e0e0448a888e879f05f404f81430aba0334a4d851911aa29ec11e846f23d105f604f80cd029e2254ab685192bb1053e65083cf13890336066814f120a2eec60c414f819a21fc48a809e819b05f404f814f120e03341d18c49189e1cec2478519026e0d7a247c3bf0a2503360a780cd02f90d7e53d80a90479053e04f855d02fa050c0d1835f091e0e840a7851913b6235453d84df047a017425f80a92321053e0a789151a2d053e0a18607029d123e04f817d06be050c47f848f0a32053e9628849100a12ecb1a840f029d123e0d181430aba137c25f88de86bf0f3c53f417d813e32241d083a319222454606414fa40a16ea04fc09f029e364c66d8c51074632a4220817c829f027c2ca835f0ade027c220885f0bb2187c1af8441013e15bc42f85d91612110404f856f06be123c42f85d9029e55b22eccca7181a22541c486ed10762c943c588090466163c47c4595906e326a247c09f0bb21654247861f86fa1cea247c09f0ade1764ab6837d091e08ca2ecc595013e15bc44a956d16f208ca2cac09f10bd15be04f93e106be24141d18c49189e303439d83bf091e144e9cb8c4c891f146427c8c2686bf24a404fc4410c3e027c6c98ca919b605f61df86c302f7215c6dd8b4a813f187c04f817b000e23fcb2786b702fa181c1af93c10a3214746b986d11d7615c48d0851086bf05ecb27809f0c3e23fc35b817d25a2181c5a087b108820e0428989791ae60efc42b90b5217215843ce8179245259ec2a884470b1e0d746ac80bd17bd05f65a083bf1b0a16544349225031d05ee04f861f088255b42ec817b19362b2c6b394dd0c7e35920bdc09f0c3e55b42ec851908821474466814f2782175c6b9414f8e260efc192851d0a421adc3ce963902f22abc74a94dd02f605f485a878d091e19041c1856f0fee42643b1814f211e0d7a557ca251d762b3a466c5192ab632742ebc54d0bad176628c8ccd2ae614742a68ccf0baf3aec2b891950a1e468420185148b2b3a546b0409f8c3e11042a988cd013e2d0409a819f02f2499a289c88f1389027e46685530c3e1acc55785190a262de4594809f077e44b48e38135246a13040d2819f069a05dc34e832d02f2176411c87d300961e7413f844f0f4617942a188710ac2175a289c513155e146428e8ad5278216546b94ad5955e147456a861f119a22645d1879d02f2154c09a819e97471adc3d18871244a0e0468a4ad58a32556c2ca8c9c955f187cab648cd8c3e333447f8bd72936322230fc61f119a336c1d38ad8919b187c5dc861f174223341d38acb15ae2abc28c8a250a422b3c2a685710b212abe1df939715a923365db887e8c5b18fc316461f919a336c1d083a51a322f8404f861f155d027e2a98519026a0d3404f81769653146427c4aaf874a2f8465483bf0d86364c6c38d690c1e54346c8920310d24892466c8cd0f6223fc55783a50b1e54845ec48cd8aa62e8c1d083a5119a146459484f9026a0d340d2819f2a8e027c138c27117a5027e09a9679013e4572594c5191e921654a9a48cd980e233464d8d67077e4e5c6b248cd8d6e0e94359895d119a2ca45ef8ff51ab12ca61df92c51092480c1d286b3272e355c7fa8bdc919b061c4668b28980f361465083bf272e360a5d1cccd17462f5e28c851d2ae6333c2cac1350ae246548d4965f0b292e8e66c8ba311324e5c66b40f985d2158407c9212977323fc37d83a715ad2ede66c8ba3ab82335a5d0cc89074e2a6227cd25709f12de628c955b12aa13e627c923c969748946c84b11962227125a0c89519412ca664d8ca705563262512ca2515952c6e1c08f48962b155c96d4aaf91fe29fc1d0888e913322645578c9096230e044474aaf91320efc65d4907955e241c60c4b0d870a3122302c6051b012c261be8c4e95db0c3406a43cf87062d5c09e83ce95d304f49034abb827a47b255ac13d207526e60d9803690ff21fc4dc8cba93bb2ae4ac98cba846727741194a9d953a2c3a53dc55d09be139425e8a7a955f0e8c1d78bb6954b0c741654aa38aba050c4ed88d526b6017496645658aca11ea54ec1fd15fd27764ee95848283050401c4a9797b607f46254a8982f20eda53fccd30742344253ed4a1188d29ee2138a6780ae069251eca3d18a1290e6bc851f1add126e24d8cbb07562eda47fc8ff19b506d634f81b4947b07f45f04a3b837e067a51ac55d09da04dc29985910a7a067a516c60b0bfa2d62514c4411ada3124568935709660ec48ef4a2595b214745664a1f876250ba3fac0ef0161006e00d87f49437006c88d481f8036207a264c01b09911fae00d87ea8813006c20444e1803613823aec01b0eb906c600d81b0897f006c25f474d80361d32325c01b0c95112e00d844a89f3006c27c4a17803650aa130c01b04c105fe00d817e82a7006c0a942638036098a084c01b0211285600d93409427006ca7c424f8036093a508c01b2bd5) (ReplayFast.packedGroup 6 0x1b5c3d882351ae61a9c2fc81491ace015c3888ab50e760ec413188fe80af17e46be8d73046a05246b381b50da60cc428f856307c6157409b946b034a015c50a95890b86092a131c5630da6564c85a8869076a0d9432141498966158c28f86d304c61a8400b8375076a0524b1f42638d6e1b4cabe85ef085e18ec27987f3260906de25985ae83071b5c00381b703061b5c3d883e30a5a098a098c131006d169e2a685d30cc1169689a85938ca617c20dbc5b11ada1b5c3d881b7030608d41f185f90ba605f427b964f0a3a28a227bc6d3046a0cc4359818d04b90cc6198958a836f06dc36b87b0836f06dc1f483c707da0f8c57641b7a07e24720c1c5931aed04560c18114803312cc35c85bf0b4e169427b84f3003206dc80990668b2736142c9903f0bad0d9631d83648baf1b5c3d886010b261b5c2eb851f0bb217a46b645d78dae001c36b85e90db223fc6b68c490746175a305c6b128c644f22ebc5630d4e175a2f4c2350da60f8c2fc815d142204cc03e816e8bb336a48068dbc8baf1c2cade45938dae1ec456885b1046a361436c86d70d4e35dc6c186fb11fe164c3858d6d10d222d491245b18dae001a2cac1f3022e10e22c9c6d90dba1a9c2b195932b7915be25981210e4e134a0c6c2110319150e194903b10aa0d1a29dc53b19220e0c59f453b87020e2c592452593a62ae41d88c2c8a27259ca4e450f875a3a521dbc4b3076613f2192c37d2ab5095e56983b317b509463948d4c83ab2b4c1d88c4a829f18fc0ee4069801e361c6548cdb0d52095c56c83a7029e003c12b8ad900d232a41198cdb074e0c946c386a91ad2094462881d5076e01a48e4823288c3530c6c8425184a20e9c354860f2a1a537442b863b217256acb1c85f9051a17a480843b7947a1e1a12bc0690466003c6548cdb1b0e095c628837b20922d7a12bc3250d520efc1db8d691b22095c0f78be0876f154c45182519b224a845f04233801e32a46c380691a32143c6bf85130466336c56c837f16be07241d086a9077e1b0ca6e87ad0a0e215c85a863b05d235d485c856104a213041db8fdd1ad205e4146854513321bbc2a88be10cf654346ad849108c1144e007850f1afe34646c386a919b632a41d083bf0d86141c42b90b51aea42e42b08553151248a2287c23300d2003c66d8d870d5232a419283bf0a9a228c1e7cbe103de364204fc32d013d03368248b56801f01a4066800f079e0c941f483b507061a9c82491c915fe07bc5ad43cfa092237a007c0cd001e01a46508c890a1e0f3c48a8c0d064612ec12b854f176651942ce8ca4879f2a645d08c891936556c1e78c0d02421a9cab6885d242e40942d88438879f2e8464483cf076a510444e8b24879f327c35383cf0dde154464c857f0c163a54592941b0a1212aa1e7d1e91146329431983cf1765143e0078a99174232246508069019a143c24685612c21143e3538c9b0a1e14648e4904917660fb44978b2505d232640fc84488a1f144c1f483b50d4e153428745138d4e3034191812123922ecc0fe87868a1f1acc45181db176632941e7cc9903de1a34a2e40cd801e1a9c44c887f0466271406683cf070232ec0a78cbb10fe1a9c685953512f234342878d090aa21a9c42b90b321721caa287c6a7082a517441d92171012045c90292c2879f03344e28233001e21fc44c83cb0d4e322454c8c91193e0e2c59283cf027a1ecc0e78bb31faa52ec64e43cf993e072435b86a71936556c9218af3193a15841e784c10aa248a42a18179088e143c3bf81170f65143e652859d1ef22eca1e7cc9b0846326420a8f32819b2714119800f10fe0f3c1c083831976264c59f8261019a14642eb8b1a819b1a9c0669266879f08cc4aa8c9107162c941e782618a6609821e7c00f19122714119887f11320f2c0348c9b079e147446643cf99361a9c2a688a317660f3c42e87e50a1e108c64c841500ee3eac2968c9c8a1f18cc250941a897f18cc397448f8aaa14942c842ad8ae2144214ad43f159503360bc86a71a1625e475d8d0c801f01a4066800f052a0df41c19049122a2c3a14ac00f019a01a48248915164a0e24606400f80d2033414a800f0a32556c2478a1c801f01a406684bf06fa0e0c8248b0f23920fa409a9235069a0f44156800e897f01a406686b7194232248248b25239248c45d983cf10910a562ac83e923920f440e381bf259212240d08295241d123e8248135069a47243d28176879f0e94acc42ad865640c2066c233246a0c7c44c86a7019a0e041c18cbb167e59e45e281ef1a2903361199235063e22643538c8919220e2c5929679176607bc652409f8ab246a499b81db2c7a012ca53859280d3027c0668d871952336c354806915b20e9c0a7c25110ad01a60668ca919b60efc4f3809f0aba053c1e782ad0f62027c0668cdb029e361c3548ca90d86279c1198069097e4034aca89a11ae90ab604f80cd19b6053c2ae8ca9077e279c15683cf826e40344f88d75033e35fc864817910d21e7c3ce4251877e36ec85c902f0ac209441cd42ad8466027c0a180cd19b6053c6c38911069a103c94e425182f23be20a7c3a10746346448a8c50819b053c43380cc82fb153c25d848d0a6614ec2cb854927e210b2066c17d029e0334353809f1252217c1e786bd077e0df462784bb0a9e0ab4ab690b50a3229f42b084df2446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1e343904911050296052805e8d0f0cd412184490d0e003c1a786d3065208d4a75837511060f4c8c1903b122a0a5c0b483ed04fa20dc8c181f30f19220e0c1800e8f1b11243c68867a986500203dc07b19611a1e00786d3065208d41b883b529d6060c8c1891503e61a1c42fc4492b825002343c4490d4e578482086870d7633bc5f781ef1b7d215609e956b2b2906ce23791a882630cac09881b313f920de7cb910f1ef51fde31f882f10d25754332403193fa00c23f9d499075e0ea457e47df8fbe2e9c1d28c1c8fbf0ebc3ef46dd8dba2f345d747ef8fde2ac41d98bbe8fdf0e941d38a728faf1f5c6638c3c8faf0e841d48c28825f10bc5064031940600c4097407b9b662fac03d8ce88f5f0fa40e1d36b038605d23d6c21123551ea6090893c8f4b148428e8c6c8f1b36b428e8dc08e234f141d883a9158504160bb810502e906f60de819b02dd073605181cc8a1f143c388472b99ce32bc6d58be7264a349a02bc0570e562b0233fc67f14a20eac524478787620ebc52441bf8c5606fc91383488ae32354927823c827f0e94661406f827e0844104806e827f0d1c1a6813f13f913062608c23074a2eb2037c9fd00de0d22247c571091d1dbe5ef83b315ad1d5608392068e7718dc825472f8a5212e42ad80c70c960302395c3b317951c9e299892e8e0f0df459247038a5a13e235eca1f14d60ebc540467f87660eb457e456f876215ba33dc2cd059e1a5c99b94128bdf15348f4450f87420eac5df409f8d6648d409a809f2a7513169508cfe89830e8c1d78bbe894b28542f7444b87123122224c019001f1b5c007441180960692182c30500fe0a2a02ac05500b206920a2c4c502890d2e4ef8260864f0fa42c889e30b2d0bd60b3858c85e32c641d18b3885ab1f5c225426385621dcc3f342618c9656520b0c3c704c5004e0098d310a3a34920a2c6d502c101460288172823f158cac7411b894a035205ec4f30c661af433f4019817a006417a867b09820f8c130891c817b0514260867b05ea00642fe83e304c202ee4418d1280af0eac1d68a72803302f439780bd0e4e358439d8d6d0a3a12cc4e589cf028a1adc2608d1105ea19ec02b834f0dae1a9c2fc8ad1075a1c9419491db17b21cac6a9850f09fa483442b87ef10d2045c08f811b08220d2c00c8cd303e61c1c97e8327017611242b6856b0e060bc416a473b817a1cec397d03f0e5d1cee26080bd1a220bd433d83e30e5e2b4419486b3075a05740c691f702a214b41da82312166401c3f5472f89822472393c1451b0202f602b82f5098205142fc85fd1a2602f46b78727070e1cba393cd630a3a12cc56983ad28ba1cac6aa40bd828a17f405e87270e5f40fc62540bd828a17f46b1805705ea19ec3538ad30e4e312c8ed8bdb0a5a24bc6aa8415017a111c8ca472b8cae13ca393c145098217f41c38d128e232f2c1d28cc48dbb0ea45d746bd8c764b5a349c3b127291766810954085eb1a4c6bb87270d260bd436e87270bb21c4435c86931ada158c66986bd15a11ca62a790948df312cc2b186f90e52304a35ec3b90d791ca608b935e8e4f1a4c2608d108bb31a4c26081451a220e1c62491f721aa0f3481c967b24421762388c693028a360237dc38718e11b661ec85868d7b07245794693828a17f46bc8cd50bfa05142608d1307420ee402b86a70dba0e1c625903f15a60724450959327f640d4248941b1ade158437792c68d1b1adc93844c18cf6412402b41818982060233dc1450c0b28b43028b568c170f1c4fa460182e205d40268ff6828b015c0a28601078e182a30fc17102ea04cc04045d78bae0ebc1d18afa821714cc085460b87c627d2300c3e9028917b6a3d8d7a8bd32694b058ef88bc30ca48c195ff06e1041e25d854f0cc2041c2a445d9898215dca9645d796160e9457c45d3819e15e22e1c3ad155916fe35884bb0d49131e900886888972dac28f8b6c87bf0e8460e426382b20dba0dbc3ab1779051613181b706520f7c35986d30d0605143d7823707c6131c225414587c617e4abe85ab0b7d04c60a2813087bf06dc13183290d661b4c2fc83df0b860b8c2f645c3846e0f8c2dfc5a9089516c62ad85b109be137420f864a8b63156c25e89df0c96108427245af8b561a7c2d4864b09bd169e6b6851d1ac116965a9851d16a10f7e2f8876f07be17ba131c1b70d660ca413194eb0bc24b3a131c5f902ca06dc1f18263046e112a131c151036f06dc1318387113513ce319942c86cb58ec26f42638eaa2cfa0dbc1b7046a1b4c1f185f902ba284403e8287043f01640b741b780ae0d94131821f0bf208d41f1854d0ba613cc2b981b713d513ce86a854487bf1a4c17143658bf20c3c93f83e32b921ea2131c26300ae087c0c183b5188a311c61685630a3e0f7a131c33500ae087c1da83871a1e34342b193e12165050609b8140849712ec305421f846a0f8c2fc836f02b203540dbca1700fe49fa0c1c2350da6060a02bc6d7000e1b5c3d88057046a17e4a7586530edd015e36b80070dae015c3d8418386520dc40a4c21f06e9015e02b8149030e08d436985f9066216942d341498292015c0c186070dae35cc96884f90a3240fc39d805703061adc36b86a7146a23fcb2783a3064606da0a4c1830dae092c81f81490e75092e95381828293548c0c140578b62060c30386b71afa) (ReplayFast.packedGroup 6 0x17ca140c0410a72069c04c817505020a241f2960d03850a0602081a701320c34853824307a60cd41ca87990e36471c29c827707c60fa48b1817484ef396406c8ec6834f01043d8809907a60cd4931827705020fb41f4925101be439c08b81a70f5e0d3c231864f1f323e0472d8253221d069e0208519034e146458a839f9b2635a46c68d870ef2356a140c3ed07a6010404c9263238e14e472c833524a20e7c7bd834f04a6439c41b427787da026402090a703564dbc1cf83e901be01640df8219006a079432994a4837f1acc57241ab8f620f4c19a834f0da60e3c3cc871b021a0fa40d581750ca629bc34185f083570ca4359819d0da640ec0b4837515ca44a2086d1c70a723b1c8bc8e58813306ac039d183008201a202ec3030f5a0c3405582770502187412183d3066a0e543cc871b0f2e1d448c183470d421a741cf857b07d206fc086865300ba17dc03980d9080202621cfc5390f5d06ae05c81aa85470d34026827dac1202020d5c0410c4d069e6ba8ad91ad20edc5f040db82ea1e3c9b5406d835601b2020c0410136036c371869d068e0d2408b92f71ed24df453d83e9076a069c13e406d955e0954036427d8c9e4eb40568e5b04aa38fa0d3c3b5022e069a0d5c26b04a6248c7c086291ee9069e32793ad015a09ac1298f808137498c04d40db8082036c310418b84ca097c1298f3a821f097c1298f251d363cfc79e8f090316390204cc03d0131036e32980da80b7016c70b8e2f1c0a457c71040db81b601041f483470d3a1acc35086a32c9a44d48c1862b2b4a152a06dc3e907da036c020865301be04ac09c8a7b076a045c0728a15021e0c248948219006a1752087c0df025604e453d83b5022e039450a83450d961acc06a83c720b20b8c2fb40e5937a272460989c081bf0d24086816e81b70104310405b9c0a38e406f805a815b55745a9405b9c1e385c71a810f1c75010602086e30d3a0d1c931805a80db59f471b405b8082163c371869d068e08441a48aa704124bdc3749385048629ec0b483e90482016c3de83d080b70f4c19a83950f321c6c02d9179220203940708e9880b70d2408b83d3066a0e543cb87510f261cd41da864f07a206fc0d38ac1155a017406d8a7703964d640c58e1e80830a8c0208a7b00d90106020824307a60cd43d68509072a1e6438d917900f2440401e805b015a2254055405b81ca3ae413e8ea28083010405c83f68083016c2fc93850c9e090c1e983350f5a14242c7839501561e543c987970e421cd4841875101720d1c8c1834d06560a6c08b816907d20fcc1da82410c560174560844314ee0e7c04a804080b70f4c02d842907fa00bc01a84230bf24e143278243066a14242c7839501561e4c3cb87350ea202e41a39183069a0ffc3c28a730452045c0b483e904ee2ab45608ab300ba0ed453b839f0b02062c70e40b984fa0fb2039c3950f261e64841871b267601cc06c80b91d1e39f49bd8e9080bb06ac1ca87930e6a2ab456080db03a5016e02d805d06990a8e13f809b87ee05b41a6406d8f7a0fb413e806c813300fc74f404195822ab402080db013602640c582a31c3e386c98e8e1495833804702914f1c052ace72a8e510c52390a557ce531c8a18a472d4aad9c1638848a78e12884b18fc2124aa78a1202aa098c41f02611036350840c9513328c2fd8ca09503339c1478be694ff0a3c5f64a7b87da568429b83f704f61eba1cfca99159a2b2c553844115a21b0c259859d073e1fda53bcd731826359a539d5a507d129ae48a84fd1b6929466b88d650a3635ea524cd711aca304c6bd47798bf6166c3bc42ad8daa14b40ae82ac823f35446a7811f159128b62d1864928ae13a42e44a29900a207496594bd2a2d13b609b84ec944b12ec4b383fd0a91287e30989f8940f2ed450a8a06943b1ae435d8d34942336f41b08cfc93d71aec4f54a0d91f21b7a4f5c51f2081278e1eb866493bb147482048f9909623e24edc5b30d1213524b9c117133d0d064b98340835f12540ee88792722199cafb82db035e41e24e9c51d12b92716047808b05a125e62078978844714a425c83f8836f168c3248222827f04fc1d081b69343311428e8c428e3f1b5c5124193ab1e1c7c0c947a58f4a318428f8c62933f103c4d24191832221e24ccc3fd1a8113b62ac81a501461f84276853313074b3446a497983e6159209fc13f179125de68d94551a4504c6098834892cf12ecaaf48a38a9a228a4aacd95092a36824a4c63f2be9008623d89ff004124b68df814312ee24422b2c565022104c63518130813f40fc04f49298d5a56ba278c53309e115fe290857e8c0b18144c1415f8616057a035c5ab00d520ae2ac89488f9f00f43e742fb8c6a0bea309c5510c252006042882a86c71a9c400410d86c604322f5c4bd0bd50d06356834091ff0214b4146d18d5a4ad20bfc6d102fd054e0a9821a91f31aa442e48df8daa2842064c64901910976359825c85cb1aa417241d181ce07420afc27d02bd233625d899e916b038c87a48a18d5a510a3f7c8c12742467a343c4490d0e220c00786d3065208d48ed9183207e0dc40f9889d0fde0ed4824876f0d6e4b0244ec89d07660e94559489d97820e9c53b45c3a6c2170c9b08cc0913734f46958a9f1a6d2256acb820d060619ac89846878d0e476c007488f853a23023c6c451020d)) (q (ReplayFast.packedGroup 6 0x9403680db9f06009407b8329033a40ec8c186b327e624540a8812b03be00dc1f189e712ea221c4e489bd074e517a036c0f72076045c012819d2306036c25486b323b60824a14810f0c3a001c48a91f702a205741da829b04de01b428c8271103e0a944f089b5092a2722036c007073e01b435c9041277e1dba087c8af004902666538099193103de034902b0049037e28b81690a19036e012902b004a0fb4187830b00d21b548c180f72bdd01b612b956c804b0094932806c804b04d401240bf8346050c09840b98ac62d52056cd931ab612546bf409b8aba157c211406d804a04d40364025922a009204cc495193d01ce065831880b74eb49cd4041817e3c9a012c02500e6010402d9183068e1a74371806880b70094036904900b501b606f83e880b70d1408b81f3008200941e986b323920fb41f4829705d20c4c02d817503860d9c3c78099015a195c3748409141e01b404d40ad8dd20cd4302826481330dac1b38313015a026433781e0815b0ed4072916281330b8c2f8405b815a195c01280990082472490c80ad14f6146414b8059022e13cc10c8605006a114402d806d113a55b46c840ad804a01048e483ed0132486402c80ad0cd217ba056c5f1043200d48044099804a0fa41da83ed0626472414b8059022e010435985391ed249440568a490132195c33b8219006a384403640998ce619bc036846509550106012804100e7498c1a6804d209209f2020c025209201cc8c1804100d101ce1f6807320760d24196809880e70094185807302d20fa40e1836b0d060094185807302d2070c1f4836b00820c2c0af866d0d6602e434f9660817301640f1409b96b62bfc5a98b51165a2d7c131893c80e7009402081750a7219c42f7405b96a62d44ab38b5e808317e401283d30d6629ec30a804123060d1c1a683f70d461a74196832b24de045c09c83e902d256e401b91c907da0ed4335862b05d20c4c33a80ab1492110c1da8117015a569402d86130845016e02d8253048e38341ac807280b7043c02d404187da00941858205008240ec04c404194f60f94012804107da146481b830b01b501060128041206e47240e1405d80ba0d641aa8ef080bb32347b3404187da010402e86e101ee081404cc09907d101ce5d98ca11066322202ec6e1008207cc2fc811700b20d1410c83ed03ca0ba435986a5096201746b08ccd10662f4a02ec4d30fce20243b98ed719a60ac45ec4041a3920096012809b008201741f680731b210176012965d004a0a8c9318025804a29ec0d583e901be045c2c78041031e102444e8400804b01740d5804114a202e40d39183068e0d34143832b022e09043438af51b9236d40128d04834f010452880b90a7206ac02e818f00d208343d6824307a60cd41a7838d0f321c6c13b80ab214e411cb0682888173017402083fe80bb06ac05c828114f60fb40d3805c850302e41a6811700820eda05cc0b903570a040d5830105be460c0e14401aada37246da84b314d50c061f683190196153419342df850206ac0e1804105be0a04200804105be0c041408a5103561b4c194819d07a60cd4894818f0bc20dd4132c2651cb10c0631382df85020c020d5c2810356460c3d741ab83560a041808041031e189c16f8409a802364216fc64f05bd1006327818f0c4e294416fd39b1fa506ae140830104161ebc2de82810082063c3138177068a1acc36984090d060b7c200940107da429c0d544019cb23cdc7e18fc92a123ef2180c8dd0dd10a0628c8041050211241f480df022e35c41808d6487ff1b8c34e834907cb045c1dbc3e9076a2922140c0411b2235c46b285371af614645998cd70df2045c1df903b194903de81d83292bfe05a41ba4099a24a2562020c04101ee0a04931834723060d3419581392c120204343807304820a12039d263069a04e48c196090102090c0b6816708921b5c1e9833504ea0c0c14c8073238e0fa404c83d081ef010407b8395a306003a140c1a70081016e02d8e2484cb0d3c14b83671ef6094c41b41c38386036c1f2410d81c60b5c17c877d0e321d8c67840f78082069c0f984490d4e0cd407b8687041208340868175050209942d38ed710be201c3b7885c84cb39641328f3685030a243d383e484cb090c1e990a704de3b1c87390e5106e3c841a78a9a821b03dc020868707d20ed428c839481ef0a0408683ed037e0c6407b81e18a9a165a0dfc1bf07d90436140817700b204140ba8041034e112436b83d3066a471c72c810d03c244a47cb8f7b04a6443c1a78355224a3ed2086c0410892069c36b91c71cb205d41e98335041604341f28fa5038609941a7960d053a20da086c29f008211240d386d7238e39648538ec7021a108c2298902821b471c7638e59021a3ef438b8721231e209c7e6845309510a06020851908920a021cac449275a414a140c1f30d6e5704a728d84834f1b5c30e86870c4d02660e38ae280e73bec7bd8359106d0106039809900820f4c35981a70486084410682810a120fb41f480ab04f609bc06f8345072a1ebc0ba836b0ca646841db800708c63ce47648e5b21ca3c8a1dbc3ff0b520eda1cac3d307d2037c2bd833504860e543cb8751013201040b48401000e118c3278f391dfe396c07093148803010404c83ff005e164c20284f700d10ffe80485928503498c14043b785c6) (q (ReplayFast.packedGroup 6 0x36c428d8dd6800b3a2c5c7800485c7403c150c5b9205a166c6f341319a96350c0988d4684733014a668bfc84670eb41d08ab6831b06348ed8030831b0094441818c836757740f040ab84e6460a04fc5570156027c18881b2815702ac07781b2831b00c455a8031046609dc10486b302a2057411c816f0bb20632119c031207e0094018801904ee07cc43982a10465063636a8329004a1acc0c691f702ba20a481c87eb021200dc203851685bf0dd40b38286859720a400b42a9a1aa40e42a242a7ab86571c88b42a59ace14746b942a190ce169a14bd03b006109f636b91c684ef460c01842658b36172a119c02510e600c4116c0192ad908a62488a28841b10b43aa41b38cae129a059cd4915ea02cc3bf8dd881cb09940728bce828748842ef900b20aa110a072c26501c904c66a494ff179d036e20a93cb253d02fe11680d4816735241d68af480db137c8f7869b29f5018e0368062813f128480188a708e1026629a8ece80f755349b5406f81b616ea01ecd01051e2ff2018c031007a027c018803d00f6495c037407b85c600f401886b300f614ac570844301321ecc1a48639089e06cc13b4099826a00c203dc2e30c9e009400783cb191e02ca036c3a50756332201ec031007a151c037406397860e845e7403d804a00c401e8063046500f613e8031007a0b8c16f80250796003c0599427246900f601e8031006a026411482e3004a0f2c16f807b017e01b204dcdb514fe33aa03dc03112220b7c01e8035013208a41718025079601b603d809b0a1e01b204dc02505be00f4018803501320b8c2fc849b013607cc098409baa7600c204cc20d111d00f6171803d07f600c44888025052e101401a827d05be59e425483cb053601ec02d849b0dda3ebc7d9806d0aa615243d180fb013205e41cd88f4807b00c401e86b3013500f601e803104ee48d204dc09b0846050c3d9950a84ef1a8c206403d806259e413e840b04ee0a8401883fd1222111c01a802507960a6c16f807b0796126c02d803d00da4b646ab8fae854318649d742978122100c03742939076485c90688092585018e031942484fb00c413b8135245a09dc01892350d3a509430c865480f71aa403d40e5875a29e2036cd811b0a3284a818d10807b11046b18d671a16540c64d40318f5a01b401895970656083413b8241050100c6036820d04ee0fdc012806d041a575c3d981172b2e1a7413b942504821eb49c288990796090c28c852f02da05a413e803d01ca0fbc018427d8a5e110a01ec64f0952016c43f8f551c9a3ecc7d88ef5007a094415084ef09f9090629b83f683db59cc16640b38c3a001c4a6406d80da02cc13b81e38a6e3b3a087c85d27d20a92059c06d10aa0094059810f0a6e0fdc37481f3052e17e443983cb03c613fc03d8873107620846c08d8319a62f641498d8483c72264098d4c30261043e012800f10e60d8c087418f9a0237946a18c151bbd047ea6190111aae3592087c463191e215c6dd91a50595036e816818e816702cca438276816700940368537046501ee3558df3150236aa036c06d00f60824108828080f701b41a68347025604e419581a280db09dc13e802510e60f2c03d81f328520a5c08f8ecf290e12a4327889903c601b405980db0dda1e8c395810f092a016c7d941e38c9e108c354883b1042016c0988ec31f5e545ca61845906ba17ec6aa411f84ee09f401288730a5e07b4a1286b5023e11046b68d771942141c669411f8d5209dc0f694250d3a0d2408b86cb0a5e146403d81f304fa0094439885d1082201c3ff8899149216740f1811f29d245646b141ed84ee14bc28c807b052e07cc13e802510e60f2c254889905c6193c0f6806d01b602cc42b8dbb1a224e3c50841ed8c9e21cc44c84a908460f2c354885d108220ec02d8131100e1ffc4108fb31f5e167422a811f03c502ce35589551bf101ee13b802507961acc1a6834702721a8c34e80b303da509403d94871132193c02d83f31eaa3e341548ec280f709dc1a3869d284a0094195831f069a045c13e88730a3214bc0b682e3113209042fc8a4900b60fcc03d844103de334a03dc6a910ba1bb43f287a3054e01ea120c241050d0b8e9c2827680f701ec1ae84d685bf009444c42cb801e118c6a3932f19710a966da8d9b27563722151c6070afd0a060d186130056280a13ec13d06921a748268277804a08ca137c5eb0a9e243c330426587660eac5634263885a041a102c6a903dd07962cd81e083c7344468480d30b71078635490ac8387033c18d41ab9dae28cc6f341a79bd6530c6f241a38c2615448968036833b1afc28241818af215120afc4151b6d056e0c080d481ef568c1654025804a03dc931918282a73dec1268fa4804b03dc81f80248263360c6c495c31b1d043e66f8cab1b2e4a845f140fba9c2357a06dccb519ea373c43b8bf480db2fec65b8dad098a3782012c0db00da009429695ee81b70fa403680250a5a05d40ad83d080db009481580db239201a48c180db041601b431b91db004a1b54194819d0d6624548ad80fb021e3e0a07dc08b01f64982087c3290d664fcc0a940db804a01a40ce918301b601a4012918302a209bc1f640fb8122032c07d847281b744a40a84043930e010c55b406d804a40ac01280f7230601b406d8329004a1b54359918b021e402a036c0f72306) (ReplayFast.packedGroup 6 0x2c635b80b12081094612880b18a32083405841b98c82523c9c793b12b96044a0ccc6a70e1620bc420874710ae36ec320948f09c617bc9c793b10226116c0dc8198852b103c9114251889219b407c825107460ec4567904915520ec41d783a3258a21443ff88471b76213c38688490f9a1adc12183d308ca4704af888790ece077443e81ad05b641a2128d2c5109200c435385bf20924b14427870d109200c42a5419183fa577a058c0b1032206bc00c885a835f00c46244191816203e436b924d016206442c9956c832302c419280f9006231dc63f8c5915163194962956d05c20642058c4490baa03e40d7829501f206bc2ea86a7107621041be87e904a2202407c81af01620c0c2ea83410a321b5c8e3955b137a0574ae483e5a08e03521a0c521082a4a7c567868908ad02c60d7803101f202c41f9852107c902c62ea832506fa06bc07c80b104a335342908d5081631a9c07c883b10121b5c1a085190952471c138955b02ba07f482380b1159609441fe43418dae10547758270835f175407c832507a655b41d183b1159e4b1455488510ffe213c386884906822b7c448888d035d1756192803127d61752192c4490cd20c942c980f90dae0c94926866c864b03e422486690cde0c9414ac3b105290c9607c8449064a18a4ab991c90dae1a9c13886ed107607f43c5880920222c84b158438864b03e436b83248cdf03e422486690cda0e8c1d88acf155615fc554466d889255b2334c0311892175607c80310dae309c200d2c50d4e21242ea840088cb00c438240f981f2098e2998263257903e607c800f0032460c13a8669071216a43368b7b08ca2dba336c0f9001e460c33483890b5209d400c86d705ba5334204956c8cd309d400c84ad184631bc5458c650d6e0e9c4ee44ad87fe09d400c866888cb1adc4ee427588ca0fb207cc00f209209d4256858f23061af400c86a70d6e0fa41da90410a320a941f680f9216512b60858533095a098cb094669934213a647c92c488e34ec427490fa84eb460c36a852d081a57bc1f6804d04ea11c419881468cab14b420695ef006601f40a34629861e185c78246258b264622303c1fd012a3a9a247c533091e488c828807a895b03d4256456f864615ba302c6bd2ad9019eab8806682b700bc0ad45fd8a9e28920a2c54f12cd00ce01981448be700c47c144558b561152063c4bd018d17c61d0873c8bdf17f436845e18d5e210a2ecc7370fb114c6360853081931afc06443e587ca2b3a2eac6a7109216fc2bf865f11f1160e2c18c5c8b7f2a0cac98c1a8b530ec41d18a4e8b33189c00a401b881e006a05fd257017d0d0640283408b270ec41d18ab08b132dfcab38b7284d3494c134454b900a3134965859d103a152c627458398f615fc634454b8c7e231a2a4cc5b082a319a2a3c2ef0ecd0d0620a83408a8b1fd49b486570cf914762f385dd29d50f46666851d199d06e60dc83d08a2f04cc533450f8a4a4102286cfd7070e29f20f6c1ed071616220f6c925071222f2029c05303d9138625c852909c1141e2aa90948a0b4e4c6264501958a2a4227fc6bb0d721bec50e44fd8dae54fa0b9c15d0a5a05ca27bc01307160b52277d53d0f2208ea26fcee5067e3d7a203c4bb0a9e101a262d47b17110f6e25d854f07b616fa25bc5e727f21d52253c55d292511c6b0d810a88cb0574206852d21a605d222cc177121605ba22ac32f0a0111462998754888705b420844419ff256ea216c2832c1a05ba206c52d1099102e353868c880f23340c0440598d23184a5b8c6280cf019c5d542b385660ad20c8c8510ffe21243f1852103224e7a201c68f150d1006542959318390ffe4828c1887fb025475143fba946311a1f9c3f307620ebc53643f3974e0ecc54243e587660f921f7cc4d076251f462643e587622eaa1edd19903010f4616c83db0e7d0ede7a48387134107b614e81ec85670964159420984121f521cbc031072d0e7e1ba816920750e6e35d893884bb132412e438d8b02484a1a2c08f0116032c552432d8a5247d2104c8191a96206410443138a7218947d242a386fe32a214bccfb19d6146c679428196762cc459b8b3505462cba04fcb93013e2d9a13bc031125908ce67c8ce119fe15fc674421194ba296c52b857f14a908261778bce8367338c1558cdc835707e40f041a796e62e445b28b970b062dfa0c7c4b7203d060e20a9278813f2dd45c08583173100c604f8025030600c20c6d43d2b024f1a055c233158e0e9c664409f813e00c414b92f701560cb404fc39b013d04c62af84c9089e3504a978578813f0c4c098803123b60d1413b820904220a04319809e8263009401891db10e606343278463053204c41c6827703e6217442b88071b76063c00381a6826300c48ed832902620a640c684630c9e009443980070c3a3e647a2803d0b3206ca098c27703e60634231864f004a00c48ed8873000e18746fe846302622174403839f2a3a4a3a0d3c1ab034d0e7e6818d011466341a1a2c345073740fc018434580620e6c3678297068a09da1cdc18d0062476c012831306d20d8c13b81f310e60b8c6c3438d8d56026c6fa436b86c237221b3c6a905c50d16a6a832d8d9e0ca41ba8169206d0cae3549106862704f414b415f82be3672185c84110761fa440485b90d12166c26a8db0807b00f46f143019b8e)))) (q (q (ReplayFast.packedGroup 6 0x2af4155850083470edcaef40178062068c3698617046a06e42e68533018e09840688653079a402400b85f684c314cc0638261079a05642f145efa07216422f1c235287a05d42eac07d13f1098611a90cb2a720cbc13045cd803214342dfc5252ad915f635884bb0c26171432589b8837308d401880190afa155429985bf01a210ac1e681b88b7f02c4107820703e600c400c89df09ba103c29290108afb1494287c0b103e61434aef41a38dae187431a857d0a1e195c22b416f846209e4942861302de068a2dac0a70276108402f450f8062143427f80190a1d164e103874d02df192c0ab816e8afb00c4131857c8aff530c626457d8032143405881f309fe1b7c4248805073115ae49a852112610ff63d28583277e06ce1fe8c5a80171adc36f88471b76212400588050d524104326833b0366432467b44f389e60e1c63d8c730afa31a2279cd3f1a5a15f469c43f3909e1c3442488051a520fcc6964471902221a4238444d98d2319c1f9cb2112f24c0203bc4ff0032004c36f88510ffe211c6dd884f0e1a21243f1858300ee0fcc4ae8c55296e316a1f9c58318a630c44b084f2868300c427f801900261b7c4238dbb10921f8c1c3824312ee11341f9893d067a0d02226cd291a5a1134692454b8676151a2a4d40321910f1663c8c7118ce2a342b183c5153d0e9e00c86df109220145909599151a0e9c61245478fc6201459085b52b321a241d8833d09a62b72226d4b708990e6659087112bbd044e01880b103e6006408980b103e61f1455e85010e220fcc1cc95c28227044c0f090110b36152420a93bc8027004c1c387a48a8b023c3ab45158d361a6426e81f1081e4f921ccc3d507310f7e1ef8c30884b2174a3a81e0845318fc9128425045221a2237ceed25891136962884f0e1a205442488050d6e166c5909301291e4efc32085cb0b92178c8548610804f009c17c87810f6d0b6e09b84a708de12ec92542d582664c5a119c2d507121e92073c03527ad002e354864d046500069c888790ece47040a781dd0ad2039c16d82f920be1dec000800b0f92218c22691ba89e7160c3b38c5280ef31b4631807718ad12de69d92d288cb14cc23242e185c24aaa250c24d222d123e246848f021511d635b92c52082213c316870488cb1d549f8810a88b71aa40fe8fee88af12849f784f2889350d44a2442f83c240442cd841516e1102e8a295e687fb31e42bf8c66872b158c80d4105820a4d8a07cd56716dd02c61ca80b1070e03e462443fb846253aa058c0b11a2203e6007918301f1014e029957487e71aec4e9439998660ec455f40f9816214941ca80f8822713fc39b824306820e1c62d8c5d0c82102c1eb811286831a9c4cb8995185e346c68e8d1f0c824f0c20590932502044c0fe856b0ada53ba07cc0b101f21a42170c33703c103e6007918301f2003c00c80b105c21434ab642e185c203e400780b107160e1c00c82b30bce47842178561161e1a9c859870b076a0ee4408953d044208d42e68c2485c303e40078019016255b4170850c864b30d44f58c3285c3003c05882e123c2158485983b52a7a3b742f3842f0d4e1c2c40882210b9a08d468942e1816203e40078019056713f4ab641b9aa7248aa07cc395001e0064ab68519041a003c05880190d4e217440380f90dae4f64b35846881f302c400780192ada1464159823501f21a8c0dc83b68567003c0588023803255b428c83b702ba008c82386a302c601d603a95ba8503344c61684752a55008e0ae91eb109a008c81c900b0a2906e60b18165879a54f207cc23529d60eda058c165001e460c31281650162003c07c82810566460c1c48c7f003206e2159c00f2306059414091c9071231645458bad012a1a9c61186ed0eee0acc1478c4c850302c45ab8165801e0594140918307120ffa140c00f02ca02c42d4918314960e9c5854211962e0ec452d41af84220e9c1404165816203e4007918302ca06bc00c8389189e06e61c486d70d4e189c25483fb242609647ac41afa392003c00c918302ca0e24353885d100e2e94b248c4c82cb02c45a780b1035e003c8c181b9064a00642bf82e10dae1a9c38589eb105e2d445ae81dd0ece18ec17496850c4e2d4c0b2806b0c96073a192c0f901622d52170c0b1169e03e4058800f230606e41708019161e2bfc353885d100e40944f5857f03fa512c77581e1081e1a2c1a1811716e60cb45bf42e1803207dc5b08b8b2bc21464808840f082a488c5b641b9a392003c00c80b123062c3c57f944b16b506be05880f9035e003c8c191c90333006414f819903720e2400c86a70e1655b462782e1189506e614f80190d4e1c2c1e981b916b90b86434882f0732523a0dcc869105e2d6446188bf037106663538199071231ec63c86b70c822174128c59b100e204c9e68b2083332c5c52d8b61170e06645c541af816203e436b86a705c2180c007918304a20e24ab681af0a42147c807834107e647842f38561085e2d7421a8b5884a3460c36b860304a21a9c385882f161e2e94627854718810b8605880f90dae003c8c1801905c20e2419243f3960611d45be434196e211d458043258c462bfc5298b4f0a8a181a0d7c6a7201e06ba170c01904a20064ab6851f0a42146462284b7188509460fb81e518f106be0fb8b21170e0e2463c40b1889202c41288593035d) (ReplayFast.packedGroup 6 0x36ec36b91c90c6e0b4c3e982cd04d22d64116833b042252dc201410d9ea238b47a18b21021906661468a7d148613142d4864924e9015635882cb03e6015416282c3094e45dc0cc40558596039c0dc96750aba015421381cd897651aa0dcc2cb0372006400986b705b21adc36f88471b76212440281f3164247240e642d983e6006425b83a705b2577a0dcc2cb03e6006453e8a430b360bd40f041998d6e004c8e48019033206e417a83a6837329f452181b907120ec49e18a5885eb0e242d442d987120ec452f420f8d6e083a165c58f002501d60ae858d00e90aae3f186a910ba152c1e2420f80321b7c4248547074d07366ea85491b8906e605881f314fa290c2cd86ff03c1068e1188207050903b646f82370eb9008e3428ff2803716bca4682370b61004e76e8013002e08d400d8307050a083c01188e111bd008e00b8013046a03b4017802281db004c00d8307002e0064369823506620a140f9820f051206e425f807f01aa0564a1e836f0c5a1a5c99b8525282603b42f78533034506e636b850d258a212442388051b763b5c2828c4d070e4e2c4d487690949006e00986d3046a0cc400b801b0bca54f4414874d00ed006e339801b09da0edc00c8670803719cc00980190b9a006c11a80170a66031c13080238596562200dc1b90555004e76e80130036057429690470046495c062d4370aea0352011c0130036141c292802280373b7400b801b060e18d405dc6570cf1006e76e8013003613fc00b801909da0b6200dcedd0026006c31b8557039a022c048958d08ee103c24889bf018a02ea0e6c01b09fe005c00c81cd05b30edc9628849109e201440a870d054e07cc159c9bf01761904132843f27710a9e4df8a33017507360e681ed841e16d20e6c017002614cc0638557069608c41038285050e0ba4089840f02b726fc05d805b2b9e1972089c3f905ea139200dc013016207cc103820f022614cc2aa801b0856137434d86a3137e0a9c05d401b816207cc00980190d5214cc2aa89df09ba103c2dd88070a4a2172009cedd0036004c0ad80d38152157cab080d323d5056e009801b201a19f206ec15b1401034e34b8ff480ef53ac2ea828680373b740098019003600bc292900b0bce0aca00dc01b003216fa00dc01309fa006c010c55b2129006e05882070a9e1d72009c01909fe006c016808f003a00ac04581ed01a6461c470801300ee1b7c01092bf109e13cc24882e92421034e06988e10035034e27f81cd003613fc00c850d0dbe2124402809d0c6e156c930401b80363b7204ec3990161006e00b8019003613a41a080d3060e02a42af8453030e004c121829f0dae558429c8fa51d8e3ed406e83d705b20be484f809c81a7006c009801700321b5c96288490a72108c0698fbc868313a400d801309fe006436f8849109e20143868077015213cc1a09203081e11ec2b2849103e6199caf08a3307ba53946a24341909e1c34424880507e60e1c2264077868201da274c01b0026006427441cd8026006428086de803713fc00c8623026e157431e8307039a143436f8849100a504430892cb0462006a31ec4ff0032143436f8849109e201440e870d2822167476b92cb03e6103c3f780bb137e18f434846238032143427445b580fa16d21ccc1f30731170e43f9040880309cc4e240178802005c45185c28bbb1b5c7a484090b3a07841d6871e8a3b415c1ba40178b860ca41a3820b2076016400b851d0daa47ac0a89087004a20a4084903901bd14762e1903f207604f419483470dae00948e381f3003221fcaef44e1879a033c0ac9478834f226c1c581a680a3057429485e70c46147421e832f13f2138432580508b87005c20091c91db9100600b86d70c4d0b46046808f0116496416841af83e6006411995df035e0e242004273805a007410d416394e2559c2e14017802e177434383070c2e18d4296815d0066411c139850702e602c41668feb02c6286a139c52d0cbe57bc13c94ea82e718d4018820f04e609fca7581730cbe051a343c58f0dae18742ee80170d0708d4296815d2a7a3f940b183cc8bbb163c2ee467782ba14a4823854f1101177600b86770d060c1c2ee86d70d1609cc343866b257d1a2e31b82cd211619ae33594ea8d0f1b54018827304fe0cc49b184588d07005c0ae80310bba13f433b80190dae187411a943d0d2e3fd42df45dd8cee18dc00b855b0446179c8f09095083e10842ee93550c2e49844fc4677806219dc33ec0190d2200c427e86b712ba410433e833b188519f601893e12bbd19de33b900d002d19de00b8031003202c40f9827f0cee149427e95de8cef05742948174826304c401b40178b1e005c01880190ce613b41db8671a58a19c442440d3876e1a44a2a80d28ce300c43384673803200c428692c5109219c6354866fa7c21c2a069c8c901a519b611a807d230e04dc1af816b287a0dbc2c689f920722664a3546698aba04dc0ac8a3b06dd197e34b951e8c5b056433583748c270a7416646118062143409b84ff00325044a72946903e6103c141946b11aa05ac2c646078e0a4e5c54740178b1e005a2f6c0b103e617b423ad5df08ea2a3a2f6c0b103e629f42f694c30cbe0ec428f8acc802f00c400c80170b9b0edc274450190921aa4292870a855700c41db8019016207cc34882ab034513a629284e88557)) (q (ReplayFast.packedGroup 6 0x2c0a041499a1a26fc9e18d1282830e1c627952b05e6056a099c285050e01fc18d41118dbe2124005809d14ca5662076c50d00160274532801901da04440c88019064904465e389eb179103b6286800b14ca006482086bb2ca5027676e8017013a28d40058019017e03b428684ff0dbe2124402828081db28d428684ff0dbe2124030952a817f04dc2f586d3046a185c0da9589066216ac0a0409d9dba28d4286800b0032027427f86df1092201405f95df16421b7205fc1f30032027427f86df109e1c3440a80be813b002c00b8019013a013a05fc0190dae187427f82b2809f04dc2f586d3009e08d421089f90292432a00bc00b0032005c076903f006202c40f980bf021b21ccaef40bf90e602fa076c017014f006400583b700db144cab640178016005c299855500da00c455d813d29e61392036c017001601b405885550a66102c91584e5097a192c0ef809faa7256042c6406d8aaa04dc20884f0802f2ad400b806d09fe143400580190a262832036c50d00160064036809d83e6144caef406d801602c476e80598aba04dc30b8235050e110c036404f846a04dca3588d51fca05ac11e84190505005e0058019002e016404e8edd046a027c0278282813f157409b8410809f157409b804e813b002c369824a80b3299428740178dae002c00c84ff0c3a143436f8849100a027400b81f31dba157409b805900fa110c4c191d080b30a2c027d1210635005e36f8849100a0a9a005c00b004a002c00b804f10aa20a48fb86b7207e460c0f980190bba170a00bc04f00161acc00b81db004a002c00c903b2306082c04f8059009e04ac00b85570c6e029c0f9825d0d6e03b4a728d89096e363a076c6d70d6e3d24152840900b608a476b83d72b9d005e00580250032005c005903b2306082c04f903f014e016435b85c3084600c400c85191e920f441c583b905ba13847d640bf9e920e2c16e9010814f013c42a800a809f002c012800b207604f481f918303e6045c0188019009e20a48fb81632986183446d404f8016183c005903b2306082c095805904ba013a04fc12b00b20ca435985f30212284a027c019001600c48c181f3207604f435b81170be613dca72870f034d004e047808b059d002e009800b07da0fa418483c7009e027c05380b124ae01ac16382bd1126115405f81330991029e1f68637138a281204fc0130016163c1f68309003207cc13982c513e201ac13a84ad071216a4ab694c320222dcc2678588809f004c00583e9078e0fb4027809f0162495c502409f809e004c00583e9078e0ed41f680190c6e155c4e2832709461464b36404f8026002c1f483c707da0c24174858f239207cc0738273058a0b0c4f88055009e01ae2ac86f10d2a02fa02ac4a3274a400a027c275003212b41c485a9013e57442178b628017004c02a800b07d20fb416881ae8017015400582cb002e1b5c053806b01da013c02c845881db09cc088821a80d7004c165800b00aa029c0738017239208cc0868309058603b416a821b0ca601aa076c0a7030e005c8e480190dae4594254915d0a720a42053c6b1094e04dc05193bb0976171202ac00b0026005c02a80ed07d202c40538637138a06be1e38a04814f18dc4e282d3059a029c84588de81db0b2c00b800b00aa03b40ae937f26c605c428c81f30032577c17a83fe81db055405886370446156c4e2842101d905562f3843d0a5205749bf827302aa00dc088c23711bd015600b80190dae015408880b10c6e14e42f081998aa21bc2088c2cb00aa08cc00991c903e606bc31b80132392006423a405580aa1cec058401b818e006a02ac6b100aa18dc8bb401b8ab61b4c00d40558026472400c8055058a17b202ac01303e6006402a85192bbe14648e483e700320ed4303405580265724203400b8596004c005805502220b441f6830909de0f1c06a411180aa002c1658013016218dc4e284ef078e281431b82cd24a619aa02ac00b02ba1b5402a82cb00261b5c9bf80e704e60fb4928827b29d6163422c86970361002e02a82cb002e004c8e480190dae14e410781990016044418481b30c3e23043f0816716ba494c117419980aa1b5c8e380170032083c165801323920f4c05886370d6e1b7c42487e304d20ba40cc81b9042109a68e385391eb60a7c18982d3059a1f4c9298e591ef60b5c45a420f8dae015429c91c7002e0a7c00c81f3041e061c086827b05862112107c6d7238e083a0d9c5830712027a088c00b05d20b2c0098055022218dc46089c524a60584502411180321adc11986df109e1c349dc864104660064ab682f1071206ca005c0130596015411991c900320fac08883b500160ff2108ca61163a2e043d48b748333006435b82330dbe213c38693b90c821adc11986df10a21ffc424884b055504361f6801280ab0b2c02a900d0bce008480580e701610156358801300aa129c2ae917507d9015602a82cb0026472400c80b1021a0ba40cc8b5d03730e2462741998d6e066436f884f0e1a4ee43208c4b07122d620ccc6b70d52146453e8a430c8257442cd93b9066e20bc41e88050962197420783f8821b004c02a80b10596472431b86d705a60b343e9826916ba006414f801700260f4c02a82cb016218dc16987d3059a494c36b91c904d21adc0cc86df109220140868019002602c435b86df108e) (q (ReplayFast.packedGroup 6 0x1c05781f30149050625d803114ca481c9258535081e049e0038058822b1b4c11a83310af9043621c8cda81df17e4ac440c98a6a521a059c0a70bce10f4325401ba99a006c11c4095800e025202fc7cb00bd02be354883b10122c840a48c8080bf0054005803100be153c25d811714ca1aa442087470ffe35fc05792230a3234640c98ad8815f136c10640958166363202fc05f0016005401880af012a02fe25c852908820cb204aca650d52215c6dd883b0ee635fc68c8d7518a2356c56c8be1219202540fe83d7056d02ce354883b101228f459040af8da608d419886170d6200c42a7824b050e0a1403e82fd094902962a790950c3a001c08b803114ca1aa4099822100b2103c911816d0516070c18d80170ba605e42ef8447016603246c640598d52016493c8c0080eb01f4503406398fa30fc63a83611855017e31c94f0802f12ec0c04015802a163c00a9675002d00e609b853506bd005e00a8039002d013e254861d000e118c32780ad1f9d00e609b855d0d620b240d24017a906005409b900d0aba00c400586a9240e12ec2e3818102f2005c02782a90162018c01c800700bd018e31a83071115017e327846309bd013e4d291450c3a18d418386128073013c63e4017826e157435882350cda0a0c37882c70349005600a855d0d620b6c37840158062005c00a8137094e012c216830d249e073200ac015001600e42fc9491026e07cc0188c0b0d522694125840f0da60b8a01cc05f002a04dc2f580a513f217e4a4886b1097604345038039000d017e00a85f92922002c0188c0b026e1aa403a805f03e620ec42b880929a6002c01880630bf2524480681051b1a166c6288cdb10ea24a2031c137081658d202fc0150bf252440058031181602bc2fc809f13be01f414382350bf201f414582e90d5220ec3b981370062001c18880bf00be024c03182b6817f04dc26c8570815f04dc2ae91d12c6a17e422181a50a2e02bc077828a816302c4143404f987e31d461585630be1005600a804f001602fc5f041058d463f94ac090ca814b04dc03e84210149027e118809e817f14d453485b1046219a41e6953880c707f4628404f826e005480680310016481c4d28535081e018c02780bf00b1023e6a4836b1a0900e609b89a5084217ac4fc810d007208c480680bf011e1a64082410d82ae0452082c29903e102c60b5836e811f04dc25d85eb0aba1ac435285ad04620aa41b8404f826e481c29a800b002a018c4d2840f253a04dc9038535030e132c121800b069e013c30e864f08c63d7c77281fd03fe049c1c8879b0e610166354948524f2320200ac00b00b2005403ac137240e14d45f040598062005e09b840b134900560058015286200c460581370d5226942079279290a01646404015806204dc3549207134a14d42078c0b290a321461f82f3015a484a005c0170196022c00e808f005a002c00c86d7002a0864082918300ea495c058928906321662082c00b002e00740168015043200648c1814108ba55b40ad856a80eb22b41c488ea802b00540058017003a00c408292570056006436b810d00ea051c2068409123626841e883ed03fa0ba4419410d803a00b4018821d24ae02c4944802b003201d40a38f47123212441f682e908dd01d692b809108a10056082800b002e00740168031043a03440658091011600bc015808f00321b5c0a0810d0a3224cc0c88147016258dc138842908e612bc1878629002a09e403a4191806215ac22e80190dae4ac408b8190821b005c005810c82834a1400b410d806211741164105802e00c449b899280db1aa4550401ba90a313200bc017004a006c036800b020a085c05882ad08ca04344d083890b49041600b806d003605f42a6810d0a3216442cb857315da0fac2519319016204140bb401b828201b400d800b00321b5c08686bd184e056e1c4815b067e530c80884cf16e5006e005802100da050410b80b10032043436d8a7d0712006c582851f1605006e1c4878703fa006c08b8148834f07f40a441418dae05040868c27021a1464005806d028209f442681170d7a006436b8191829207f413841638daa057428890470aee03520a0c00b0042005c036810d0a32481c09684bb0a9e0d9491184070eaa058411889fe821b002c036810c82232ffc5fb94b717e1043600c860480db005c00c806d07da13e41f48519076a0f1c505810c80db044400580190dae01b428c8141046605740b88117184e056e1c485d7029207dc0fe8521160105263548424828304dcae984a68223005c1f483c701d90436ad992c881db142406a406d80160064483956c802f005c005806d018b054404ec03106d901b676e801702ba02740058017004213f4005801900d9029e19783fa813b14b482386830189008604e80210e5e0cbc11b94ea813b403455a86d5049602c200bc017013a1adc81f80ed1e9200c400580190dbe21240538b430cfe3a52076c01700620274076838b0b4903b60058017006240fc1c5867f0459029e5e281f90219027655a8016803741048088519081e3b6200bc0a71dba03b400b8727003613fc00c850d0221006e076800b013a299400b80190d52185c991801a81db3b7400580170dae03b429985b10462098430e813303e6052400b853303e60e1c627815b081e05020adc3f92a720ed4ae18c4a8283) (ReplayFast.packedGroup 6 0x18c2fd865d100620146dd882f00ea2734687407595b60f74a5b8d0c80c7344c1d48c4a80bf266c1ef405980621f5a025c005002a0ae481580450096404402d851900a5012e01886a91076217427188090fca012c02d85191ac64f44625404b8d5221743f2883b1012138c2d986890096358c26a833f00b1012e2d9868909a2358a022c0310d5220ec42e88090fca362c980805b0a32012a021c9e3271d001601893e1002a002c1b48423095202b435480450086001428c82931ad1011630e80071f750016005801506d2108c25480ad0d52215c85c8005053e090c1a785bd046a010c7b685190a720764273815d2a7a08ac77b83b50ec21d943ad90130f32011407f8391242e4334675404f8d5220ec42e88090fca017c32e804e80bf32149e88db6809f36c49e88c80800b002c00a8005009d016e2fc8ed5000d013e021805b0daa40a4027405b80621aa402d835d002e166c2fd851301f620ec0f0870d15b6017c5ea8bd30a822f4202fc1fd05e630b202dc0310a26016c76a812680b740dc30e4059a41231e2021c4a90846093ca43803f86d2471c0568fb8800b00540028235001600c4021852f007d010e29c804325ed012e6b393d1189d010e11a851900621aa42fc8043002e166c28981e110ba215c3f28dbb009607f420281831881012e5ea8bd327fa2f42021c5130d5249e45ed94851895001600580150086012c29c800525ed014e354883b10120a4c2dc859b1ac5012e254842304860d3c0ae80a72a7a53ac297829b0c560da40568ef71eda3c7c87e8f8e800b17e400a80430062299421186a90a721b8430c804b02da1d7c0b5836f06ea0ed431580530009012e00a85390c3217e4021803114ca012c14181f32022079400b404b802a14e437086190bf2010c0254053802e0d7435495008097070c3fa82e9066200c41e6818506de05a4025835d002e016c3868ada809700c453284230d520016002901124f21c22021c04302da012c9774043802a010c14481c302ca4bdc29c40438016005401885f900860a0c0f980530c32016400b8b211012016e354851310750166289901080a70da46059010808717e400a81c302ca14e430c80150386059417480310d52010c1ae866f00b64e02021c5130d52047ca668110802f355420a8d62802b00542998017006f13e40be4017802a14cc00b892f006d005e00a800b002e010c0f68533018e27e42d880a70462081cad0855504c2193c23180070c3a11147e38fd3050e027caca805f02ce145477f84eb1b91010e00a80170a6613b41064017802a002c01b82612b4214cc2d88231002e045c0188c0b000e187409981f3015d00de01b8014807f302c04a4037946a098a00bc5332b2a0504aca84bd0a661554272842700fa05da00ac01500a600dc01f91c900b20c3cae492270e52153c00b403f806e014c3e5800b04860d3c1e983930f321c6c00a80430606018c03a864f08c6001c30e81a30b6205b426d8e5b1f7e3ce401f933a80eb0c0c08b87cb00ea05b40b380c70bc501d601880a500df1f0c66d40638f96013c18195c9025a04ec36980b3142a0f6a021c0370016090c1a7805307a60e4c3c990830f2a1f2400a80630f96010c327846308a604ec3e586b104860d3c003861d143e050c7e384851f96113c32581d7046205847c08aed044e0b5c7d44043825a04ec3e580b3142a010c11a86d30ab6045c03a806f014a05b408940a5846a00c493f80a5050501be61c806e80eb00c4207841f01de006a037c6530bee44d43c1847280c7005401b80530f96002c027812d02761b4c11a80b3142a05841ed403780a6005401b806323920c3cae487cb00b218cc08d86570891018e8e4806300b30c3cae480310da608d431486170cee0cc4144807d043a285401a9588806f014c3e5800b04860d3c1e983930f261cd400a8059060601bc2f581ed022a001c30e864f08c6068c772803702ae3bfc0a68f3880df57243e5804f0da608d41988185097609bc0a240598016014c3e58243069e0f4c1c987950f920054018806f08a6156c2f580c1022a001c30e864f08c611147e389a5090a103c90d83ef00b101be029801500161f2c02786d3046a0cc40b0854f039e061400b4063861e572405f85790bd1017e09d864b13f208c416f405380be1cec03a806f00be00540588729001650c43548031276e215c6dd885d204a18d4096811700c6153c25d86610f1a111c01a8d9125b252a421c81f300a502c600580750f96013a03ac01500de04b42be801500de08d4082854f041a05a40ad406f934a01bc03a805f016217ac207805f060e50c400a80310016481c0b7817903e64edc1b34179860e068c31a861282df10840b7817904fe164a0bcc4bb0ab60a0c0b5815b85520dba03ac05f00de02c4a1880150062002c9db89a50d5220ec40483070c6a103c15081f3234617e403a40b1860e18d436982350c2e0cc4142927f0e9a01fc2f5955880df017c39d801500de00c400587cb276e001c4cf86a900eb49e46c6406f8016032400a8031276e1b4c11a83310d621aa425d9207134a103c2fe883b101201bc0f98d91299a17e405882870c5601d2052c5f903e6530c0a48c4c80bf0294281805e814b017c00580150149050604f85b0822342c408840a58f960292088cc4d03fa044460140a5822a050408b803114ca))))) (q (q (q (ReplayFast.packedGroup 6 0x9481586f9120e01e6a618d7080bf00943ef86a90e1621a48648d5c80a70094027c005008700ac54e4033a98635ea015c1f903f62e9200bc9d71c55005600a818b121a389200ac259048e097c7184007905e21a40214005800a013c0638005800a0244045802b003a00b404680310016001c00a95a124ae163c4548941043a06240838146802b001400383e301960244045802f003a0054a18902b0d9e4134257842908e6005c181854503e6047a003c0072b420052003c0152056001400a94310016001c4f08033139203fc4de40338f960056002800b13cd001e15c89e6800b00c400580052b42001c00a858f009500560058031000a56844e18007800a0054019805f00a641240034053806214b427c8654800f0054002803300be56840058031000e014c6b44063846a05840ae852d07c9017e11a816101d9014e6288d751b1a547425980ee8067014c03f83070c6a017c01985f9017500ce03f805f00a60014ad0801500160254019836900c500ce2968033014e0c1c31a84bf053a05cc1664063800a002c00a805f00c656840188078812b002c00a800500a6017c03f80632b4218d401886a91a32314466d8d8d1aea21d41dc83230b36060c2598d5b107a115c434929680ff017c00295a1017d01f6320927080f31aa493c80751901017e0298005046a01e431a83070c2e017c09681a3053a01fc06a81590cf650f203cc00b000a568434186a91a32336c6ba8d9307721b040bd40758d52404442e833f100e1f944ed4063ab4235a202fc617046a12fc50b815906de071c2444053800a5684018800b18a2002c00295a119b6002c00295a11a322f841dc8d9106460812022d2a3295d00160028045009f163c0188906809759445d883a51855011600290490016090c1a7800507a60e4c3c987bb002a00c402284e72056012c6b48053009e14640b1404f8d52215c4078007009e104c6c680950b36263c87d40538016014a025c005008a002c815815d09ce090c1a783d307261e6438d879321061cd43dd801500621aa42de82352b9a50f40b083b507ca14646b488572172314466d804b219a45349b6841725c6418403c8ee71c1e10f42ea4053a056364a022c0050b1e002c121834f000a0f4c1c987930e6a0054018805300be01d497b90370bf2146409386a900c6215c42e8dbb0fda201c08a8d6f09660ddc3608563008a4322031cd8b0b36018c62740759afe36346c981131ae9017e0188d6925ee17e4354805f18ce318c6348ced18c1017e6af8d630b36017c0898d5c80bf01645f54053802a00140058243069e0f4c1c987930e6a1aa49c291c71ad2215c42e8dbb0fda1f946bf8d7521922a7c25985630d82011696f84f4802f017c005803f270a0114354835d082a005ca708ced1a9d0116029804480bf002c01f90370a3200c403a805f188501d61ae80751abd017e005803f25ee17e49c286a924f252145f4403f8952108c29c803e800b002c018805f000a50c44e14077898e190a02fc00500be0414a1880150062002c35481330c6a0c1c68c8c511afe01dc1b480d315b2048437687490f164ed404982d303e6043203bc00b000a50c402f80771b1a35fc0188c511a32005409983070c6a041403e80d315b2048435486ed06161d240f99405276901f62cd800b014e1aa46ad8183107617e440485b903e60c1414591a300fa0372099c0052862017c03b81050062002c3548d8d0b3631445f086bf03fa1bb43c5810d0d52514203bc15d046a185c46f85e500fa087c03b412d8c2e49fa082c01500160014a188d6880bf0014a18805e81f71aa404f4005800a031e01893e0800b03ec815800480c72f7c02cc1fd03c100160318059000a00540188105018e03fc05881279af235ac623811b89661b1407740ff8d5203fc41d88570bf6044c3868dbb00863432063c4531ac635744dd8c43136e031a082c6a9020a00546b341159466044ca6340ff9a2603fc6b741138d5233b2088c563086904166b98d7d1a2e03fe28d809e81f7018c05f40ef8b360b82063c5fb0b361b140f0804903ea0cdc95584b5031d0306259945306ed02fe00586a91b26001c68c8d8d014b1afc320883b098649c204ac6412501018e15c8235000a002c02f953d29d60c7c34b80630c6e0662031c3b50d520f3c66d405f802a002c35491c71a3235fc04f8d7480b3025481580a5002a025401880590572017c031859b0bf6197440588050fd202fc06084711df9030669883a918d902fe32e880b0fd200c405f94cf241102fe77e84d7067a3112031c03100c5029604a902b012a029415c80bf0182138c6bc40c18d52138c42087e9018212cc6b740c189a2146c6b740bf802a025415c804480b7158c36c90c880a700c427180bf00b6146454b8052817f138c54b9010816317ec6bc40a5802a02940588d668167200c4028dbb105e010e32080428163138c6b140af8bf6358a052c2b90129027e360856329724fea04ac00b012a00c44e140958016025404f84e31b19027e00a800b1ad20054018800b0d5220ec42e88090fca027c9e88c50813f146412791c6812b002c6c9404b8d52485c19f8292800b0054018800500960d7415c93e1002e17ec35480fb1076215c3868dbb15b6025420a849f1a11025639c8d4c80eb1aa46a68d5d0ac64aa2025c0050062012c15c80592056) (ReplayFast.packedGroup 6 0x7cc0fd833f066e1d243d18b4d167a4ed4a268fda809f001400a801b0016013c58f8bb103f230fc1768c2b10663132027c01b000a0054005804f289611a203fcb4d06c22cf203cc3851a31013e5838385179d006e0118015000a002c00d91c9163e2ec40fc804b0afd006e0118015000a002c00d83ed23920ba4a8d804b0d52530c3768149180a1ddc08b82b701264bba017c3692021006e0118015000a002c8e4801a805704840d3401b8036013ca8d94c3029201fc57a401b809e546c00d89730291008e0058023002a3142011c023005600bc0058015000a01e45cf8d0703f60e8c8088149279e057a03cc079074600540058cda80f3002c0028015008e07ec8088149022e1f841b440478d522ddc59e83a30c9a1bb403a882f0f16103c20a8b690aca16543f0402f894e59d405184bb026e0054002800b2c6a189c8a280ad09524eec771833f1eb100ae023802b000a005400593b7005e01460fd8b5e8057001400a8047168e002c9ed801500164edc35486ed0f461c2c434805103f600aa028c015000a002c5a68b3d00f20c8c1b08fdb17362d1414680510a52055410684550b61022e0908376808f00540058047000a01bc0458b9f15ee07ec0a4408b802a002c0238ad9002a002c354806f1076202403981fb250e052403fc1211b6901ce00a800b000a2d7a023c0150016011c037802a808f00541e9800500160d3c0fd833b173e0e4c3ca87c90d5220ec410870b105e07ec5ce89492999008e00a800b004632140238187002a002c5d88005163e0d3c06a804b03f21aa4acc883b20221dcc0464047802a002c0118005163e2ec40fc8a9326ba15fa011c0150016001410b951b004601ca017c14912e231ac1c2812114c5008e01780150016008c025800b002a0f4c002951b069e01fcacc94c3030e1aa40a4883b03c2404402387730b3e16842cd808b1bd60236417876b05de52ac33382b71e16390439181e904d9022e1c988e311ca2ddc3ca811d0e0101fe00a800b17c1008e017800b002a0f4c002834f0045013e9ae94708047546c354804b0292008ca61883b0ee6013c57b94ab2476026a027cbed024229e2017c0150016001410b802f190a2c7c5d882ef03f201fc18b804e80ff002c00a8005005e2c7c5d881f9190a31f410b834f07a60e3c3c9879901aa420c38d807f201a157409b84a718ea067c2b186270fa63d740de857880ff2ec40fc82ef0d522a4c9ae92af2022484c7f7876b2cb24b741364073862e0824027c6271ea100be005801500960014a8d802b829225cc8084023aa360e4c47188e5160e298c3ca94850292078402381190b3e16843804017851e0c8c1d786a903de56a422d40158d9e40a400a8023004a1b3c81d816910521f7200ac02301960074016800504e6005c015802f204e020411d801514720c52017c005002e008c13983452b42013c03f402b804640ac00288cf0046005c00288bd0f96232c45983e30056409c04688d68057005c002802304e65684065831d068a56dc945807e802f1f2c002802304e656841f180d101960244045802f003a00b497b902b010210a446280732526409c11d80150cea11cc0158579002e2864590880b0fd227244e089bd29b626d2039d5a10046001403984010dde44b2039c023000a01cc1f64023ab42008a060c6af1fe900ce3679027205205a406040238d9e40a401980232306150c01a903b027204ac367800502d2097406040d3818205a431086e6818f304c1ec8aea81830ca428e40bf8a36037204ac41500e902361d4811a80f31aa404a40238066001401180792392031a03cc6cf2052146481586a900f202fc0608107011a0374616408d8d9e1b8c2fc81fb070a4f8404640c1817e01e43e580ee817f008c8e48032817707eca6140798d9e008c814851920561f2c01980050d524724076800516262d0c5b583a901f5008e81587cb000a008c0638079017e041405d80c101a6487a060c0c1020f31141c28d0c81831aa406e8c2d03f61aa406e898d185a26442b186c127c232ec80893fb018240f41bb9093216a0f0c20b841301d21684249811d0c8e41fa082c07901df310c1c28d0a80f3001403c80ef0a362d4a077c6a901db2d4c06e8b3e80f300145a840238f9600cc0118d7d25ee17e462386a91ad63344360864d0fee35ea011c0ed01de008c6278d730d5203fa011d0370a324bdc2fc86a900f2311460c8b3300a6241408b80230fc2516203cd2f70bf21aa40fd80ff00f20e8c66740ff80a60cf459940ef98861aa46ae805307463332076c00516a21aa45a98b3300a60cf458740dd813e0f5454a40d58c121afc32082511062199412c84a0812b0ea405240678d7e190403380288047480c62680230fed019e12882592981014e2b186c1086d00ce01986cf20520ca4367809d073d00ce019804f00fe40ac81386cf0dc617e48148519000a019c04a86a90a26014c1c2809f1889019e3f9806716a901fe00286cf205601fc81440d3870a482203fc07f018f2d5404acd0f070a311a03fc51900fe025405fc6090177313c1c28d16812b02541c28ba5075656643fd886900b6311204ac513011b530c68a407f8fe6019e3548b3f013e2d4a02fc4b90b8a1d72029c1e51a2500ce36792f7206e17e428c904d07da0fa44298053076a0094837805f00ce00ca02fd02b00be)) (q (ReplayFast.packedGroup 6 0x13c8648dc0806f40d442c804f0f7d00762a8896a800300dc002800128621c92000c037003a0004295803880030144002891d00a2001400e8055201a012c0c380190486004c18183eb076a361436b924d0d4e4b14424800118ee193467a4001809e0f4c14f92c52036414c42885670ad2191c3ff858b258a213c38680010cce27b44f7906880ab014400280190dae0074016805480970144009800500be012c48e405f800a014400c801d014e1cbc36b8055a49a1894ab64001892a1adc36f901b1092213c42885670f9a1c343ff800080a300146c3902b003b001400e9431006e1c92023d1c9002500fe35f843a80730014392401d803a00e4009401d803a00141a7804700a200fc6e88dc1146e36646f287c11b5a006435b86df09661efca4588651092406c80c839b05ce120c3f18497035a03f4848403f80a2011c00e8005238e00fc00c8d6d1aee013c1ca4051800a36140028d6d000a35dc009858f008e007402a8619290e146402840558ac6001400e804f008e36046b0851b0029014636080050ac6013c2988585076a1ff424387f1025e25f2027c4951aa5011e00987cb000a163c3924039800a00e200ec0050026007401cc58f2b421c9200ec0051b0a00140098047007200743924039815218dc16a93d50fc2081c0948130803b00146b680051aee004c023804b00720ae4229800500161b046888c49139e272c6c08d610c8252dc28d84b3018e01dc434811d02460ce400e404b815218dc1819080808f001401b8725006e1f2c0028d771ada34446b09357018d00f6ab68d86806f163c009c005007a2474009804704ea00da023c013006e1c0c0538063008e195201bc005007a004c01b85a7098208b2023c5550eb900f600995a1007500de29980368043112c5ab4013802600146bb4013800a004c62486b717b20ebc00c933f1ac200844f58d6c8027004c01dc0051b0d00b6358854f005900be01e8de30b461924939402d80be4252011cb57161a344200ec50b1079006e35586ad188500562c28af12761004e815800500261f2c6bb8005001635846b680bf1a21004e0028013206e1b3c260904d00164e14813902b0b7a146497b85f9069e00540c383e9076a006c6d08db91ba207dc5c28bf509661c2c376920d0eee023200dc00b0035005681b86cf000a1304826800b2056146400a8da118ee2b9c0458db880371c2c43490c91ad9004e009860b07d1005e1c687be802700141f483b50d9e413400584c110ae36ec009902b002b014c6b640139ba24e3c6e6400b8d561ab463240058016001400a8017003600b400e83e31316460c0f98219148a004c51881bf135a0e84a6140138016001400a80170036460c0f983e3005a007410c8023148a3b5c402882f100636ec369898b0652004c5239293135a20a41b0837302ba2882009c3e30c7e053c33289f705d218dc0094023800a006c0168015001628fc00b801d230608640f9898b11ce0f8c06a8a47252626b41d094c31489006e00b801b0046460c0bf85f28047005c81f801b002a1acc005903b027a460c012802f03b607cc05586a9004500be0028015002e002c012903f230607cc05587b108c1008e1b4832b021e1674204401b802e008c017903b2306084c105801b0212150c0ae91f70be610f481c91f88037005c01791830416084c81d801b0256097200dc0172076045c0118015000a002c00d813d009e17fc4788d471bae031c6d8401b802e460c81d8117002a008c005903f027a07cc00d402f802e031400b903f0096008c01d81f300d6005400580e5000a1aa402380512b321bb401788690eee0ac41338055171901ae55a801680ab01fc5c1404b802e03140254047802a002c0728005008d012e00a8017207e012a023d59910d2011a028cbcf14f22fe45f98bed22ce2f0a027cb8d169a2ddc0638b82803702ac00d404b8046001400580e5007607ccacc88692986011e04784791a9100ee8c18016805f33ec14b8cc9013e33ca011c025002d006e35481e110ba1a242cd87e51b620c042694017801600544f38015001631440398017002a00140058023239227c41f68309005e1ec4313803b00360b14035403ba39207ec0238b9e805f005c01183e9078e0054005800500de0fb44f891c90f62189c028801b01ce429c1628055005d006e6f88fe90035008e00b83d30af60054002800b042e546c01183ed10a628d44fa81870f62189c18c8f29003641bc06b80a1016e114c7168ea70e9e00ecb2d4023802e0054002800b009e09d4011951b0095013e00a80050f62005c0028275000a002c00a951b002e012e025817d298601d2011c5f92a36013c03a859d00f202f41b485b90046203203cc023104901d62048d0515ea37242b78db4809f1c9c131401b86d2108c7ab4017802a002c6288005002a005c005804f16bd005e0058015003600143d891c917c2336c00b8d9080e701cc027c015001601e2011c7a30f161ddc56c8be11b22030c66d401b80160054628804f003601d401140918676215a03ac005002a11a42ce800b0d524f740498b45201a02446358075012a530c42b840f0bb207cc40d87ee8127002c00a93dd000a2d1c35486c10ac6024c1c295871679024e002801500164f74234809181762d32011c005002a006c5a3800b0eda4edc011804f0c6a1aa423494c30dda) (q (ReplayFast.packedGroup 6 0x17e40008039008e35e4320804e808f520c814869b2456042c246807b01ea07143aa402b8072001400d802906f600ac5a8858f008d00ae01c8005003600a41bd85f900a235e45ac858f09f22f6c12b8ad300563602028c039003600a43648641000a006c2fc8039009f56fc86886f6805317e4000894f12a6328c02780291941013e9d894b70ac2327c29b8214805319042cd86c50d5a21a4435886d100a204c3868a3321f6172c332833703ea08042188017107a57b43b0401b800a1b8c36680350d6a1ba428c8f69004a000401c94951752006c0148c0d1896310c62386410966158ca5b950710d20d4c41e859b1891012e0008c9b06f62d42023c0011ac2358c0578c9b17a600fc0fe89b080530014012949500362ea437186cd006a3da401c80471ac2358c6af80290676014a023c025292a006c5d486e30d9a00d47b4803b806603fc6bb40338966000407f8c9f016235e419080078b360122002c039000a00cc025803b000e34447b8803527c2012c0008c911752343c1bd8b3f0d8626344c886ad0ac6011c685851b0966424c85a931321f21a4c3228647289d011e5d48d0f0192044c6894007806600041bc8ca1000200cc1bc804b00762ea464f83a90d5a011c6518a892b32001a025c0012a6e0004648837d1a3100ee2fc80330d5a000401d8c9106f62cfc30c8d111a2600fc4018091146500fe32086c31b76203c01f938e8093190436188170e9621ac1aa938e807f0d54132403b8bf21ab400083a906f20e145928619014a328a019c001185a249c4958c0d06fe0e045878c5107761b0c6248033007617e430c8c4b0c824c842cd95c3033a02cc980804510d621b4438803f0092204c386835106b20764112820321f6199440b875907e211fc1f082f70f761f1c37e84330ada040c0dd403b800230341bf8b0f070231441dd8ba9188e00ec29a852f0096310a01dd0052876312c01a86410b3617ecae18563066600fc0f9843e800b000400280310a7632a46488b250076327c01c8ca10d520354027849d1945013e00085350a5e326c025c0bf0069011e80288350a32027c01a403b80020014018853b008e32a2002c001006214ec01d837f16be00145aa80478a6e4a9402786e8800b00ec1bf8031008e2d6401c932110da1c34435881310d21e7c402864107761b1c45f800116ae0014124859b260207cc0ce82650cca0bac87d83f1009254ec24980eb06a207645968a5311fe173a023c031000214ec01d837f16be1b2c81480310a6a14bc5a880350d5602fa01dc001006214ec01c8b3f1a32344406a8d130d964a9468780391a221aa40188b3f00020354689803b03e61b0c30488992582345201dc001006214ec68c86cb0d86264c1a683472a7621fc65d889902721a8c4fe89a7216a00d42b0843d01bd00e6000803b194e313c01c80251a2d00ee01d8d930002218201dc047009635f48158035219221a46c286a90076345c0128c4f0c9a3362025cd8500962b5c01d8d17004a00046278ca706420ec4361853720564a9424e86e9006a1a6c6c585f90c42163c5ef81fd00da2c84259880d1ace1e2ca2d84fa809f1b2c310404b8002329c02580391a2d012e29b84f8808f000465383bf19b100f6297884c80770004653803980720de46274039806200945ae8d1700020dfc653403780020f2a01ac037006a311201bc001193a0de46868ccf077e00dc5a983a3007221d46b786ad209201f46b94039806a311401c8b53000232741be93851ae900e601a8c45006f00041bd8c9c806b00040188b53004a34341bf8c9c80671aa43568c48805f00bc011c001004500be1c480010e0d00b60008c0c804732a45af837b18a1008612a826b1c6500660709100802f0b5c122932680271ab41d8883a8017033c18e400596ae2d745928b3f16b20eecae14001800200144e840018016000419486b300264fcc0a885430139004e00583970001002e000800b00260ca40c680010062002c0098017283a0ca41a4813d022e00dc451809c802f0004019812b0272004c00b8543006a097200bc005000200c4019813d022e005c00c800b062e004c1948627013a0084a1e4017800200cc00986d30652008c00b943c804702740004013800240fc009402182ce426a00bc1692051004e00080310016004c0118017004240ec08b88a3006d008600b80010026002c01880050066045c00c802d000a004c00b800b00ae0d8c0178dde80332e5400c8020806f001401b8039005b006401640399b86350c6d780c71ba500de5a48b7b170a031c5b74033a0760002011c0010026002c01880050c0640ec08b813d0042008c016c38b1a66559c6934023800240ec09e83630062180c0028aef1bbe350c6f283ad014900865bd80f91729005e55a8000802700040098031207600cc8c1401380021b3c018903b01a6460a005c02500030014000800b2b420082005c00b000200148158020801700040028023002e002c0008013000a008400286af204e40dc28c83e9076a3fd46bb8d6d120214c200bc001000a008c0008013000a005c010c0211b0d005e97b91c90c41002e00080050046011c0058001000a00b481587b1249a0014312803c8017000400280210076001400080230d9e004c00292f7206e17e428c904d0016189400e8d770e1621a401b83ed07d20ba41da8017207a) (ReplayFast.packedGroup 6 0x478c8f2405780ae009449f4057810a021c8ce898880ab166c2ff81aa80830ebc020401f8dd2001430d920b206e0fa43d783ed01e6007a021c5fb007101062cd8058805f0eac8e7401b8d7e28b200cc01916aa00bc5878b2d0746010401a86ad01723f440298b3e8033010400d80192b4220ac29b8043247e14dcad0855903421f4c03d404380822a6c300402f800a006c5968043004a2cfc1d0804f005e2d3c01581f300ae2d42021c52704ed00be00c947f003500ae01d8039003600648c18025167e00ac0178b5b2bb618d457f83ab22b2409c5ac403b8cb20012017c6a9009d006e00d80011649006e0218a5300762d540178b3f0036006405c852306f214641fb8b0e808700d4020d02b003100ee0178b3f00325684592803b06f22c3a01dc0190a6e006c1fb402f803200bc29b802f003200ec297803480772d545298025161e00ec5a88121166500ee0178535003100be0128b0f003240dc59283210d8640ac24e86e9006a2d642fc8005009e00bc8e4804300da12cc2478b50805f006424e8b590dd20014027859b0bf240ac01a9037164a1b0c0128b0f14a60ec435680b9216a07841da91d91539006e002801b0002015200dc00100322d44372801b0c2a2d642fc802f042e4dfc0278a53161e0ec40f98b25064200ec02e837906862cfc08b8041224a476202ec59b0f12202414a85b6807700ec00c401b805e085c00c8b0f0dc64724367801a80ab2c940178b0f14a607cc1d8812106420d0c3c58019204e40ac5ac803509660b94027402f80022c94012800514a62cfc1d681f3009e00ac3618055005e18cc5a78057a82e2d6a02ac01916a200ec574402f804a2cfc35483ad24e21c2c42e863b0f56201c02a802f281e19e202ac0190bf218544a8402f804a2cfc00c81c917522d5200cc019004a00bc58740218042392c1298f6a809f01440278c4880a300046508031004a2d5c1bf8d10809f0004650800506f20dec0668d10808b1b1c32083bb008901362ff9277246e06da020c53502e1009ea5686628033009c5af400b826a0f2c027804d16563d9c00c8e4902ce014479a805d1de22c8c52681c902562c9c02081850016228c87140419e3a497c88182bb1f1100661e5804f009a2cac7b3806500823e6c16b80e32a623cd459188bb00ba0d6c8d08f1d0352006438a871b0e3a1f1c3a9878103a60bfc2b3849325f1010603883cb009e01345958f67066a3cd402080550dae1f6c0ba91a124bd01560268b2b07960cd40278f671e6a010476080d90e361e6402a805d0721015659583cb1d82468492f8057012e482c14f90e322d101068538c391ea60a7c02087ce80a30f2c02781672a620174591404d8796013c026889900bd0136026912b00c60f2c027816700ba252c4a38c87009a045c19a805502a63fdc03383c1078601ac7b18f771e563ba4075813d192601a423e847f09063dcc0288f6e80d701540a9894b128e045c19a824d1e623bbc7d080e9027a324c034847d08fe120c7cf8f9d00a317d4028406994ea1f1cab38793071d019e7b3824d1f35018e1e5953121a60f2c027805f07b23cac1298e2280bf3d9c1298e4880af0f2c3ed8c8f24bd015613382551ec5007e9058081003e0134892817080a33df41268fa6809f20fc24e823e808f00040278cad00d2011a027c05f1a49011e5b6805700a234949c2804717ca47240278da080a32db4018805518c5011e0008047074a3392023ccad00d6318c03786ad00c636941bd804700a2368202bcda7000232b41be838300ad018e0318d252092019a037c37d1b4d019e03380011959019e5b6806700d7018c0128d2480d30094033c37b18c5018e000805f995a0de41bf805798c600c45b6405580025182027cda31b4a01540278be480ab1aa40f58b6d0062318c1d7805183fa5992027cda30bf6013c0338b6c809f190435486bf006246f463183b524e20e8c672404b8096310a024c7b90e65011e5b693851b4500fe1bd8033800232a2015c3bb164900a600082a2804f000429d401b967e0de45924005800a001e0008068800b001401280010072006c2fc8007181a009c365849d0a321b0c815904d254a00d46218c470966158c0158029106220b43f88dbb09ea0d5c864402b804a00049c28b0f205600d436592a5188e158c60686c318920964a6f8c4c8053199431f8c4c804f0014003801b007200940008c0d189617e46248641007e20b4a824007800e00568158034800f00140039385093a14dc29a801500961ab407f40158002327c1bd8b54800f00e4002801b0d5a00a4190802b002a009c00d85f9007214dc29a8d5f0966001c6bb40278a6e35e200ac0290d5a15ec00a85351b0200cc6b1401587a614642fc8027002a14d46b0403b8a6a2d4200ac641296e21b438681dd10de1ffc43587f110d21f8c01385630d920c8435684b3153e3bf402484f50b0e0054091812107ea052c074841b03961d4c3da402b807200ac002801b00521ab401280470076358ca4181d5134e335201dc57b0d5a00ea023c01b005615ec002803900521ab42fc8047009e00ec6b0404f80721ab4a418ad1076233b2023c3d3004f166c364837b06421ab42b194b70c8200fc0888049203a21ac401882d0966125424c88130cba28cc332826503fa08041128026805700e400d80290d92139c01580050036)))) (q (q (ReplayFast.packedGroup 6 0x40ac65189af006a17fc2cd8803020236ec407801b19490046016800d87120032005c00b0691003e919904c801b00fc1218335001e0014006902b204e007c28c837b0002013c0258ca3006a17fc2cd804102022ecc00e8c98801f0e14000837b1921003629a801e80130ecc02a40038002003c01580030012003400088ec801b0024001800d11d200c41bf88aa801b000c004800106f223b2004c00d13ca02140418087001200c40088013005e1dc43ba87771b761d1c41c91b9188e174402380c913aa190499094af12be17e4a484013801200c4495800913ca00440148379002500a6000800d23721d143b98087010628bc1bc8962802728aca18895e802300244f280110026020c043802f0eee20e429b8ba9290e17e44ea80158c8252ba009c3792b42078c4b440118002002401889e5123e00c429b94870dd23b3c4ea85f9008a24ea004c00d075a279404180870002004400981c911a200243a2877311a628bc15a88b103e60902004c9e50a6e00341d68003001200540428083032e045c0bb817107962cac3af91a11d11004e00683ad010a020c0ca8011010e000445b874121723f7445c4011800200440fc837f12c50046176800d075a020c04382af002200343ba8747075a021404181948023003417683ad0106021c15787750e8e46e400089e50026020c1bf895f12d22ea4813801112c5004e00682ed075a020c04382af0eea1d1c8dc87711b7600044f2837f07b2257c9c792a50d962752008c9d50bf2166c0f3400d80122212001c9e5001200a40158037007a000c513854d228602d401895a111b20dfc4b240038012022404391e5104a208c41087490fa221b4a598053110a00440068003010a02240418087075a117c90e80132472065c20e80490249014e4f289e92b42255a01ec05300b200f44444053913e46d44f94037805627940048037113e29041d696770a9a153c5138a0923721aac8ee4037806e27940048089010e014cb3b854d112e0eb491c8a2280a7022404388a5075a48e451b403d8112021c1d691b90e8a1d244108070806f00dc8db804e806f0024412874923722212015c015132100a62a8896b13c90026004805d002a00244d5802b127e00c401488e48057005400483791355002600a802b000200240298089079600dc01e88ef12860eac1dd8df70112021c4bf919b130100f60298009006e0f2c04483b91bee021404391fd0f460e843764037810a23cc4b789a312960e941df879d0f4621c4817865b0ac2552c4ce400980a602140048561000200dc479896f12960e943ce90d90ca100de00083cb006e002429f8085010600f4018805f07723a2423595da807b0004004856100a602140438513007a2484032891e807b014c0048561000200f40428083010e0de41c2806d128622dc1ce95450f421ad43b99425005e25a201ec085010e019c4774037801214fc01b800112de021404383cb12960efc7884037801214fc0428087006e00041e5894307763c4201bc085010e0ee401b8f108013021c0358063001225bc00083cb12860eec7c5400980c6021c035808500121b04aa28001010e01ba004c08700c601ac00480831d66066c034899d007a01be1e5894b077e3e2a034c063010e01ac1dc80371f15018e0298085010e01a44ea806311e623bc8fe87a1104201bc813891680df022404391e51225018e03489d500de0224041808700c625bc8138985005e1dc46dd881b29122602031c06f010a021c1d2839d0f4220840398063144d01ce035806913aa01bc04180870002409c1e58ead242a3cb42c08f8680e318c434086ec80d340ac034406f80de0004036406f877643aa036c94b0772250a034c05300d201b404280870ac61afc4bd91c3133901a6035800900e200dc37980871e5a37cc0378f870b0201a2038c083010e1bcc86a8eac80d7014c14c400980a60a64004406980a601aa004c085010e3c64034800880d7021404389a3027e334438991fc8013021c0428f1b0012289c379863f0c923c4451589d5283a0f2a004c085010e176c029800900d63c5a034c085010e3c64029806880df119c07884aa80db021404180871346334448491c323fa1afc3d089d50ee6409c0178a2a80d318ec2ed8085010e002478b806900d716047814069810a022404389a319a2289c8fe927d0c5d014e06085532cee271c4d989d900b200e2015c6af002a021404480870ab201a49fb802b05920b040298f15033601b2029c5592cee597c415402b8056176c03587f8805714dc2ac859101060224015880127ee0afc75082bd1d6e0a7c0298ebf1002070404180890ab215ec0c3806f1d523a5c2cb81d111fa096c07a8e0680df15ec0c38089010609140e88e9680a71abc29e83c90d9e03da015d3f7057e0af4042808300d63a1c740908b1d0609140298031005501b61a6805280d714fc91f4069802a4fdc03580690a6e46a423685c080d314dc0298031154601a2035c13500a501a60418087132223ec00c89bb07560bb443d921c80cf23b4032c6c32a89017e4b7894306fe22e200ac01513ca015e29b801e80a702d49fb401580ae271c01286af002a017c6088884802b02d4a78892b0d5a0ec400a902b00a627ea00ac085010604842e887430fca2a7c00a4063a36e288a02fc02501690176000896c80b3022404180872376) (ReplayFast.packedGroup 4 0x7c5d48c9e803f001c2b18f710069005600d8031174a01843fd882f10d2007c01c80430029007e01880071d9e40ac29b8519006a016c623401b8012006c00c90490009007602180408037001c5e2804f0d52166c00d8513185a01543768857008207f400c878b00860caca188c91064222841a184cd0132342a00dc04f178a00c400c849b00a9005e2cd86410d7e005c21a85c90902009a00bc47f09164072009c0070076409c01c401180620032007c6bf0c8217ec2cd8809102a28cc00b85ca801b002400c400b98960de4689400380061cb2004c005001a0094008838306fe346400680090d3a002c374967f204e002c1218001047e0f2c44c802080170024370800d0d3a1b34007801106fe090c0008d0b0026343c90f800a8027004c813801106fe344c2cd80090d9a00d4006800f1a1612cc2fc869d0692045c06d895b1a11004e028800c80130034028902700220dfc68990290a5e00d4008800d001e0dfc685859b002240a428c800d0dc617e41bf81011a1251fc55c80090c1e2f12006c011001a0dfc616800d0022004c02791c9189a2e940268c4a802700441c18243204e008a008c01300660e2c0008c91004a0042009c0010022004c002947f1532409c651804f0012183c5d940138022000400780051932013c64d9027082a)) (q (ReplayFast.packedGroup 2 0x1afc0018009003200c48e482fb286218ec44c93e124e1000e006804f003a23dc00a801b07a600c428986a9000e1c2c41d882f10d20de45d994310072010c00b86410cca4e3c17582f7001e0ef48328002803b013c00a801b000e0184020801d10d217e41bc9431003e1924652401f800e50c41bc86bf0dea) (q (ReplayFast.packedGroup 1 0x15c00980030012000465140098006002a002c0010026013c35480031af2328c0038009000a0064a12902b0dd633544d3803480070014003804f0d52) (ReplayFast.packedGroup 0 0x88007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34046 : (runProg 6 (evenMask 217) (s34046,get4 s34046 0) p34046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h63 h64 h76 h80 h87 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z884,Z4563,Z884,Z884⟩,⟨(R u65 Z1695 65),Z5305,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2671,Z6714,Z2671,Z2671⟩⟩,⟨⟨(R Z190 u100 100),Z4072,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1015,(R (R Z4940 u36 36) u100 100),Z1015,Z1015⟩,⟨(R u7 Z1986 7),Z5410,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2935 57),Z6918,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4215,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1208,Z5063,Z1208,Z1208⟩,⟨Z2224,(R (R Z5575 u93 93) u114 114),Z2224,Z2224⟩,⟨Z3319,(R Z7293 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4407 u93 93) u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1401 28),Z5162,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2463,(R (R (R Z5693 u36 36) u100 100) u114 114),Z2463,Z2463⟩,⟨Z3550,Z7632,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z4616,Z917,Z917⟩,⟨Z1756,(R Z5333 u93 93),Z1756,Z1756⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6780 u80 80),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨Z288,(R Z4108 u117 117),Z288,Z288⟩,⟨Z1077,Z4961,Z1077,Z1077⟩,⟨Z2070,(R (R (R Z5448 u36 36) u100 100) u114 114),Z2070,Z2070⟩,⟨(R u121 Z2962 121),Z6953,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R Z4259 u93 93),Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5088 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z5606,Z2254,Z2254⟩,⟨Z3373,Z7393,Z3373,Z3373⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4441,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u62 Z1504 62),(R Z5194 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2516 57),(R Z5768 u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3594,Z7723,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u87 87),(R Z4711 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5352 u36 36) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z2830 63),Z6823,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4142 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1112,(R Z4985 u114 114),Z1112,Z1112⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5512 u93 93),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7005,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z484,Z4308,Z484,Z484⟩,⟨Z1305,Z5116,Z1305,Z1305⟩,⟨(R u109 Z2339 109),Z5636,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3451,Z7498,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4480 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1568 63),(R (R Z5231 u93 93) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2619,(R Z5804 u114 114),Z2619,Z2619⟩,⟨Z3647,Z7827,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z985 28),Z4918,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5373,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2897,(R Z6886 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z339 7),Z4180,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5023 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R Z5539 u93 93),Z2186,Z2186⟩,⟨Z3105,Z7158,Z3105,Z3105⟩⟩,⟨⟨Z535,(R Z4346 u114 114),Z535,Z535⟩,⟨Z1378,Z5141,Z1378,Z1378⟩,⟨Z2401,(R (R (R Z5666 u36 36) u100 100) u114 114),Z2401,Z2401⟩,⟨Z3500,Z7576,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4504 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1623 28),(R (R Z5256 u36 36) u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2652,(R (R Z5857 u114 114) u117 117),Z2652,Z2652⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z892,(R Z4575 u117 117),Z892,Z892⟩,⟨(R u65 Z1703 65),(R Z5313 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2679,Z6748,Z2679,Z2679⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1021 u92 92),Z4945,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1993 7),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6923,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4227,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,Z5073,Z1222,Z1222⟩,⟨Z2233,(R (R Z5587 u36 36) u100 100),Z2233,Z2233⟩,⟨Z3326,Z7307,Z3326,Z3326⟩⟩,⟨⟨Z653,(R Z4415 u93 93),Z653,Z653⟩,⟨(R u28 Z1409 28),(R Z5174 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z5698 u36 36) u100 100) u117 117),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,Z7656,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z4660 u117 117),Z940,Z940⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5337 u93 93),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2735,Z6798,Z2735,Z2735⟩⟩,⟨⟨Z293,Z4116,Z293,Z293⟩,⟨Z1082,(R Z4968 u93 93),Z1082,Z1082⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5452 u36 36) u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6965,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4266 u36 36) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1265 121),Z5100,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2272 76),Z5612,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3385,(R Z7409 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),(R Z4456 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1513 62),Z5199,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 Z2547 121),(R Z5774 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7732,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,Z4904,Z973,Z973⟩,⟨(R Z1893 u45 45),(R (R (R Z5357 u36 36) u100 100) u114 114),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u63 Z2836 63),Z6852,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4150,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R (R Z4991 u36 36) u100 100),Z1121,Z1121⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5519 u93 93),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3034 57),Z7036,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,Z4318,Z493,Z493⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5121 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5648 u117 117),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3458,Z7508,Z3458,Z3458⟩⟩,⟨⟨Z774,(R (R Z4488 u36 36) u100 100),Z774,Z774⟩,⟨(R (R Z1600 u87 87) u93 93),Z5240,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2634,(R Z5812 u117 117),Z2634,Z2634⟩,⟨Z3663,Z7838,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z4924,Z989,Z989⟩,⟨Z1956,Z5379,Z1956,Z1956⟩,⟨Z2908,Z6890,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z343 7),Z4191,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5039,Z1182,Z1182⟩,⟨Z2194,(R Z5548 u93 93),Z2194,Z2194⟩,⟨(R (R Z3123 u92 92) u128 128),Z7223,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4359,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1385,Z5146,Z1385,Z1385⟩,⟨(R u63 Z2411 63),(R (R Z5670 u36 36) u100 100),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3506,Z7602,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),Z4527,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5272,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2658,Z5866,Z2658,Z2658⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z904,Z4596,Z904,Z904⟩,⟨Z1717,Z5318,Z1717,Z1717⟩,⟨(R Z2691 u36 36),Z6761,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4083,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z4949,Z1044,Z1044⟩,⟨Z2030,(R (R Z5431 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R Z6933 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4232 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1227,Z5077,Z1227,Z1227⟩,⟨Z2238,(R (R (R Z5592 u36 36) u100 100) u114 114),Z2238,Z2238⟩,⟨Z3339,Z7334,Z3339,Z3339⟩⟩,⟨⟨Z664,(R (R Z4423 u36 36) u100 100),Z664,Z664⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R Z5179 u114 114) u117 117),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R (R Z5703 u36 36) u100 100) u117 117),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3579,Z7673,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,Z4668,Z945,Z945⟩,⟨Z1779,Z5342,Z1779,Z1779⟩,⟨(R (R Z2744 u54 54) u61 61),Z6807,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z297,Z4127,Z297,Z297⟩,⟨(R Z1098 u54 54),(R (R Z4973 u93 93) u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2083,Z5470,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6978,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z476,Z4276,Z476,Z476⟩,⟨(R u121 Z1277 121),(R Z5105 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z5618,Z2280,Z2280⟩,⟨Z3418,(R Z7440 u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4470 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1519 62),Z5206,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2576,Z5781,Z2576,Z2576⟩,⟨Z3632,Z7781,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,Z4908,Z977,Z977⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5361 u36 36) u100 100),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6869,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4163,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z4996 u36 36) u100 100) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2157 u46 46),(R (R (R Z5525 u36 36) u93 93) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3058 121),Z7062,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4322 u36 36) u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1343 28),(R (R Z5128 u36 36) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z5656 u36 36) u100 100),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3471,Z7520,Z3471,Z3471⟩⟩,⟨⟨Z782,(R (R (R Z4492 u36 36) u100 100) u114 114),Z782,Z782⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5247 u36 36) u100 100),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2642,(R Z5840 u114 114),Z2642,Z2642⟩,⟨Z3677,Z7850,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z999,Z4930,Z999,Z999⟩,⟨Z1971,Z5385,Z1971,Z1971⟩,⟨Z2917,Z6895,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z364 71),(R Z4200 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1196,(R Z5047 u117 117),Z1196,Z1196⟩,⟨Z2207,(R Z5556 u93 93),Z2207,Z2207⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7261,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4372 u93 93),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1389 u92 92),Z5152,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u109 Z2428 109),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3527,Z7615,Z3527,Z3527⟩⟩,⟨⟨Z859,(R Z4532 u114 114),Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z5281 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z6394,Z2662,Z2662⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u114 114),Z4604,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1734 u36 36),(R (R (R Z5328 u36 36) u93 93) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2701,Z6767,Z2701,Z2701⟩⟩,⟨⟨Z269,Z4096,Z269,Z269⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z4954 u36 36) u100 100),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2050,(R (R Z5443 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u121 Z2955 121),(R Z6941 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z446,Z4244,Z446,Z446⟩,⟨(R Z1231 u87 87),Z5083,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2242,(R (R Z5596 u36 36) u100 100),Z2242,Z2242⟩,⟨Z3353,Z7340,Z3353,Z3353⟩⟩,⟨⟨(R Z678 u46 46),Z4428,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1469 u61 61),Z5184,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2507,(R Z5740 u114 114),Z2507,Z2507⟩,⟨Z3585,Z7687,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨(R Z964 u87 87),(R Z4684 u114 114),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1790 u36 36),Z5347,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6813,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4135 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z4979 u36 36) u100 100),Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z5501,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z6987,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4300 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1291 28),(R Z5110 u93 93),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2289 u100 100),Z5622,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3427,(R Z7488 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4474 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1557 63),(R Z5225 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2585 u54 54),(R Z5796 u114 114),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3641,Z7808,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z981 28),Z4912,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,(R Z5367 u114 114),Z1931,Z1931⟩,⟨Z2878,Z6879,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),(R Z4175 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R (R Z5000 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,(R (R (R Z5529 u36 36) u93 93) u100 100),Z2164,Z2164⟩,⟨(R u28 Z3080 28),(R Z7074 u80 80),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u76 Z525 76),Z4328,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1349 28),(R (R Z5133 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2390 126),(R (R Z5660 u36 36) u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3488,Z7559,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4499 u36 36) u100 100) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1612 28),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2646,(R Z5848 u117 117),Z2646,Z2646⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4060,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1006,Z4935,Z1006,Z1006⟩,⟨Z1975,Z5398,Z1975,Z1975⟩,⟨(R Z2926 u128 128),Z6899,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4206 u36 36) u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1203,Z5057,Z1203,Z1203⟩,⟨Z2217,(R Z5569 u93 93),Z2217,Z2217⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7287,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z4382 u93 93),Z599,Z599⟩,⟨(R u28 Z1395 28),Z5158,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R Z5688 u36 36) u100 100),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3545,Z7627,Z3545,Z3545⟩⟩,⟨⟨Z877,Z4554,Z877,Z877⟩,⟨(R u1 Z1675 1),Z5296,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2666,Z6581,Z2666,Z2666⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z885,Z4564,Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z5307 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z6715,Z2673,Z2673⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4074 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1017 u92 92),Z4941,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1987 7),(R Z5413 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6919,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4216,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1219,Z5064,Z1219,Z1219⟩,⟨Z2226,(R Z5579 u93 93),Z2226,Z2226⟩,⟨Z3321,(R Z7295 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4408 u93 93) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1403 28),Z5163,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2472,(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),Z2472,Z2472⟩,⟨Z3551,Z7639,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z4651 u114 114),Z926,Z926⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5334 u93 93) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z6789 u80 80),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨Z290,Z4110,Z290,Z290⟩,⟨Z1078,Z4964,Z1078,Z1078⟩,⟨Z2071,(R (R Z5449 u36 36) u100 100),Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z6954,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z460,(R Z4260 u93 93),Z460,Z460⟩,⟨(R u57 Z1242 57),Z5089,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5608,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3375,Z7397,Z3375,Z3375⟩⟩,⟨⟨(R Z703 u94 94),Z4443,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1507 62),Z5195,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2518 57),Z5769,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7725,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R Z4712 u117 117),Z970,Z970⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5353 u36 36) u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2832,Z6824,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4143 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R Z5514 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7008,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z485,(R Z4315 u93 93),Z485,Z485⟩,⟨Z1313,Z5117,Z1313,Z1313⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5641 u114 114),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3454,Z7499,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4485 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1569 63),(R Z5233 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2620,(R Z5805 u114 114),Z2620,Z2620⟩,⟨Z3649,Z7828,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z4919,Z986,Z986⟩,⟨Z1951,Z5375,Z1951,Z1951⟩,⟨(R (R Z2899 u54 54) u64 64),Z6887,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4181,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5024,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z5542 u93 93),Z2187,Z2187⟩,⟨(R (R Z3119 u92 92) u128 128),Z7165,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z538,(R Z4347 u114 114),Z538,Z538⟩,⟨Z1379,Z5143,Z1379,Z1379⟩,⟨(R u63 Z2407 63),(R (R Z5667 u36 36) u100 100),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4506 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1630 u64 64),(R Z5262 u114 114),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2655,(R (R Z5858 u114 114) u117 117),Z2655,Z2655⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z895,Z4580,Z895,Z895⟩,⟨(R u65 Z1704 65),Z5314,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2681,(R Z6749 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4080,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1022 u92 92),(R Z4946 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1995 7),(R (R Z5425 u93 93) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6924,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4228,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,(R Z5074 u93 93),Z1223,Z1223⟩,⟨Z2235,(R (R Z5588 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3331,Z7308,Z3331,Z3331⟩⟩,⟨⟨Z654,(R Z4416 u93 93),Z654,Z654⟩,⟨(R u28 Z1412 28),Z5175,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5699 u36 36) u100 100),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3570,Z7657,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,Z4663,Z941,Z941⟩,⟨(R Z1763 u114 114),(R Z5338 u93 93),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6803,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4123,Z294,Z294⟩,⟨Z1087,(R Z4969 u93 93),Z1087,Z1087⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5458 u114 114),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6971,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4267 u36 36) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),(R Z5102 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,(R Z5613 u117 117),Z2274,Z2274⟩,⟨Z3386,(R Z7419 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4463,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1515 62),Z5201,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2548 121),(R (R Z5775 u114 114) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z7772,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z974,Z4905,Z974,Z974⟩,⟨(R Z1895 u45 45),(R (R Z5358 u36 36) u100 100),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2848,Z6854,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),Z4152,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R (R Z4992 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,(R (R (R Z5521 u36 36) u93 93) u100 100),Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z7054,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z512,Z4319,Z512,Z512⟩,⟨(R Z1339 u94 94),(R Z5123 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5650,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3467,Z7509,Z3467,Z3467⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4489 u36 36) u100 100) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5241 u114 114),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2635,Z5814,Z2635,Z2635⟩,⟨Z3671,Z7842,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z990 28),(R (R Z4925 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1960,Z5380,Z1960,Z1960⟩,⟨Z2910,Z6892,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z344 7),Z4192,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1191,(R Z5042 u114 114),Z1191,Z1191⟩,⟨Z2198,(R Z5549 u93 93),Z2198,Z2198⟩,⟨(R u62 Z3190 62),Z7224,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z581 76),Z4362,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1386,Z5148,Z1386,Z1386⟩,⟨(R u63 Z2418 63),(R (R Z5673 u36 36) u100 100),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3509,Z7603,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z853 65),Z4528,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5274,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2659,(R Z5869 u117 117),Z2659,Z2659⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R Z4598 u114 114),Z907,Z907⟩,⟨Z1720,Z5322,Z1720,Z1720⟩,⟨(R Z2692 u36 36),(R Z6764 u80 80),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z247,Z4084,Z247,Z247⟩,⟨Z1046,Z4950,Z1046,Z1046⟩,⟨Z2038,Z5433,Z2038,Z2038⟩,⟨(R u121 Z2951 121),(R Z6934 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4239 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z5078,Z1228,Z1228⟩,⟨Z2239,(R (R Z5593 u36 36) u100 100),Z2239,Z2239⟩,⟨Z3341,Z7336,Z3341,Z3341⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4424 u36 36) u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5180 u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z5705 u36 36) u100 100),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3581,Z7675,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,(R (R Z4679 u114 114) u117 117),Z947,Z947⟩,⟨(R Z1787 u36 36),Z5343,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2812 126),Z6809,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z298,Z4128,Z298,Z298⟩,⟨(R Z1100 u54 54),(R (R Z4975 u93 93) u117 117),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2086 57),Z5479,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6979,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4280,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1282 u93 93),(R Z5106 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u76 Z2281 76),(R Z5619 u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3420,(R Z7453 u80 80),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4471 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1520 62),(R (R Z5210 u36 36) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2581 u54 54),(R Z5783 u117 117),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3635,Z7790,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z978 28),(R (R Z4909 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,Z5363,Z1924,Z1924⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6872,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4167 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u94 94),(R (R Z4997 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2159 u46 46),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3059 121),Z7067,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4323 u36 36) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1344 28),(R (R Z5129 u36 36) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3472,Z7535,Z3472,Z3472⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4494 u36 36) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1606,(R (R Z5248 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2643,(R Z5841 u114 114),Z2643,Z2643⟩,⟨Z3679,Z7851,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4052,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1000,(R Z4931 u114 114),Z1000,Z1000⟩,⟨Z1972,Z5387,Z1972,Z1972⟩,⟨Z2920,Z6896,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z366 71),Z4203,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5048,Z1197,Z1197⟩,⟨Z2210,(R Z5557 u93 93),Z2210,Z2210⟩,⟨(R u63 Z3231 63),Z7262,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R (R Z4374 u36 36) u93 93) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1390 u92 92),(R Z5153 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u109 Z2431 109),(R (R Z5677 u36 36) u100 100),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3531,Z7619,Z3531,Z3531⟩⟩,⟨⟨Z864,(R Z4539 u117 117),Z864,Z864⟩,⟨(R u1 Z1666 1),Z5283,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,Z6457,Z2663,Z2663⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z914 u114 114),Z4610,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1735 u36 36),(R Z5329 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2710,Z6772,Z2710,Z2710⟩⟩,⟨⟨Z270,(R Z4099 u114 114),Z270,Z270⟩,⟨(R (R Z1074 u93 93) u117 117),Z4956,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2052 u36 36),(R (R Z5444 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2956 121),Z6946,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z447,Z4248,Z447,Z447⟩,⟨(R Z1232 u87 87),(R Z5084 u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2243,Z5599,Z2243,Z2243⟩,⟨Z3355,Z7342,Z3355,Z3355⟩⟩,⟨⟨Z683,Z4432,Z683,Z683⟩,⟨(R Z1470 u61 61),Z5185,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u57 Z2509 57),(R Z5748 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3586,Z7701,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u87 87),(R Z4688 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1791,(R Z5348 u117 117),Z1791,Z1791⟩,⟨Z2825,Z6815,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z4139,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z4980,Z1105,Z1105⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3021 57),Z6988,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4303,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1299 28),(R Z5112 u93 93),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u109 Z2325 109),Z5623,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3428,Z7490,Z3428,Z3428⟩⟩,⟨⟨Z728,(R (R Z4475 u36 36) u100 100),Z728,Z728⟩,⟨(R u63 Z1560 63),(R Z5226 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2586 u54 54),Z5799,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3642,Z7810,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,Z4914,Z982,Z982⟩,⟨Z1937,Z5368,Z1937,Z1937⟩,⟨Z2884,Z6883,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z336 7),(R Z4176 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5014,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R (R (R Z5530 u36 36) u93 93) u100 100),Z2177,Z2177⟩,⟨(R u28 Z3081 28),(R Z7076 u80 80),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u76 Z526 76),Z4330,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1350 28),(R (R (R Z5134 u36 36) u100 100) u117 117),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u126 Z2391 126),(R (R Z5661 u36 36) u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,Z7562,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4500 u36 36) u100 100) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1614,(R (R Z5253 u36 36) u100 100),Z1614,Z1614⟩,⟨Z2647,Z5850,Z2647,Z2647⟩,Z3692⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4064,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1008,Z4937,Z1008,Z1008⟩,⟨Z1976,Z5400,Z1976,Z1976⟩,⟨(R Z2928 u128 128),Z6900,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z387,(R (R Z4207 u36 36) u100 100),Z387,Z387⟩,⟨Z1205,(R Z5059 u93 93),Z1205,Z1205⟩,⟨Z2220,(R Z5570 u93 93),Z2220,Z2220⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7288,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z602,(R Z4387 u93 93),Z602,Z602⟩,⟨(R u28 Z1396 28),(R Z5159 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2454,(R (R (R Z5689 u36 36) u100 100) u117 117),Z2454,Z2454⟩,⟨Z3546,Z7628,Z3546,Z3546⟩⟩,⟨⟨Z879,Z4555,Z879,Z879⟩,⟨(R u65 Z1689 65),(R Z5300 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z6694,Z2667,Z2667⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R Z4566 u114 114),Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z5308 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z6718,Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4075 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1018 u92 92),Z4942,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1990 7),Z5415,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4218,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1220,Z5066,Z1220,Z1220⟩,⟨Z2230,(R (R Z5582 u93 93) u117 117),Z2230,Z2230⟩,⟨Z3322,(R Z7299 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z646 u93 93),(R Z4411 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u28 Z1405 28),(R Z5172 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z5695 u36 36) u100 100) u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3564,Z7641,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z4656,Z935,Z935⟩,⟨(R Z1760 u100 100),(R Z5335 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2717 u100 100),Z6793,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z291,Z4111,Z291,Z291⟩,⟨Z1079,(R Z4966 u93 93),Z1079,Z1079⟩,⟨Z2072,(R (R (R Z5450 u36 36) u100 100) u117 117),Z2072,Z2072⟩,⟨(R (R u121 Z2964 121) u125 125),Z6955,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z464 u12 12),Z4264,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5090 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,Z5610,Z2269,Z2269⟩,⟨Z3382,(R Z7398 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4444,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u62 Z1509 62),(R (R Z5196 u36 36) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2521 57),Z5771,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3606,Z7728,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R Z4716 u117 117),Z971,Z971⟩,⟨(R Z1817 u103 103),(R (R Z5354 u36 36) u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2833 63),Z6827,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4144 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,Z4988,Z1115,Z1115⟩,⟨(R u121 Z2125 121),(R (R Z5515 u93 93) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z7029,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z486,(R Z4316 u93 93),Z486,Z486⟩,⟨Z1322,Z5118,Z1322,Z1322⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5643 u117 117),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3455,Z7506,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4486 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,(R (R Z5235 u36 36) u100 100),Z1574,Z1574⟩,⟨Z2623,Z5808,Z2623,Z2623⟩,⟨Z3651,Z7831,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),Z4921,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1952,(R Z5376 u114 114),Z1952,Z1952⟩,⟨(R (R Z2900 u54 54) u64 64),Z6888,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4183,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5026,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R Z5544 u93 93),Z2188,Z2188⟩,⟨(R (R Z3120 u92 92) u128 128),Z7172,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z545,(R Z4355 u117 117),Z545,Z545⟩,⟨Z1381,(R Z5144 u117 117),Z1381,Z1381⟩,⟨Z2408,(R (R (R Z5668 u36 36) u100 100) u117 117),Z2408,Z2408⟩,⟨Z3503,Z7586,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4507 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5270,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2656,(R Z5860 u114 114),Z2656,Z2656⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z901,Z4582,Z901,Z901⟩,⟨Z1706,(R (R Z5315 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2684,Z6750,Z2684,Z2684⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4081,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z4947,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5428 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4230 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1225,Z5075,Z1225,Z1225⟩,⟨Z2236,(R (R Z5589 u36 36) u100 100),Z2236,Z2236⟩,⟨Z3335,Z7320,Z3335,Z3335⟩⟩,⟨⟨Z657,(R (R Z4421 u36 36) u100 100),Z657,Z657⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5176,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2485,(R (R Z5700 u36 36) u100 100),Z2485,Z2485⟩,⟨Z3574,Z7659,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,Z4666,Z942,Z942⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5340 u36 36) u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6804,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4124,Z295,Z295⟩,⟨Z1088,(R Z4970 u93 93),Z1088,Z1088⟩,⟨(R (R Z2079 u100 100) u103 103),Z5466,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6973,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4268 u36 36) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),(R (R (R Z5103 u36 36) u93 93) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2275 76),Z5614,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3388,(R Z7425 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4464,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1516 62),(R Z5202 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z5776 u114 114),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3619,Z7774,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z975 28),Z4906,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1897 u45 45),(R (R (R Z5359 u36 36) u100 100) u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6855,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4154,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),(R (R Z4993 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,(R (R (R Z5522 u36 36) u93 93) u100 100),Z2145,Z2145⟩,⟨(R u121 Z3047 121),Z7056,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4320,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5125,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z5653 u36 36) u100 100),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3469,Z7510,Z3469,Z3469⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4490 u36 36) u100 100) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5242,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2637,(R Z5838 u114 114),Z2637,Z2637⟩,⟨Z3672,Z7844,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z993,Z4927,Z993,Z993⟩,⟨Z1966,Z5383,Z1966,Z1966⟩,⟨Z2911,Z6893,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z361 71),Z4195,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1193,(R Z5044 u114 114),Z1193,Z1193⟩,⟨Z2200,(R Z5552 u93 93),Z2200,Z2200⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7226,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4363,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1387,Z5150,Z1387,Z1387⟩,⟨(R u63 Z2420 63),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3517,Z7607,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z4529 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5275,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2660,Z6029,Z2660,Z2660⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,(R Z4600 u114 114),Z911,Z911⟩,⟨Z1729,Z5325,Z1729,Z1729⟩,⟨Z2697,Z6765,Z2697,Z2697⟩⟩,⟨⟨Z267,Z4086,Z267,Z267⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4952 u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2044,(R Z5437 u114 114),Z2044,Z2044⟩,⟨(R u121 Z2952 121),(R Z6938 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,(R Z4240 u117 117),Z436,Z436⟩,⟨(R Z1229 u87 87),Z5079,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2240,(R (R (R Z5594 u36 36) u100 100) u117 117),Z2240,Z2240⟩,⟨Z3351,Z7337,Z3351,Z3351⟩⟩,⟨⟨(R Z676 u46 46),Z4425,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5181 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5711 u114 114),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3582,Z7680,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,(R (R Z4680 u114 114) u117 117),Z952,Z952⟩,⟨(R Z1788 u36 36),Z5345,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2813 126),Z6811,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4130,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1101 u54 54),(R Z4976 u93 93),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2097 57),(R Z5488 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z478 76),Z4288,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1288,(R Z5108 u93 93),Z1288,Z1288⟩,⟨(R u76 Z2284 76),Z5620,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3422,(R Z7457 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4472 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R Z5222 u93 93),Z1553,Z1553⟩,⟨(R Z2582 u54 54),(R Z5784 u117 117),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3637,Z7792,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z979 28),Z4910,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1925,Z5364,Z1925,Z1925⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6877,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4168 u114 114),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u7 Z1132 7),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3060 121),(R Z7068 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R (R Z4324 u36 36) u100 100),Z519,Z519⟩,⟨(R u28 Z1346 28),(R (R Z5131 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2386 126),(R (R Z5658 u36 36) u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3473,Z7538,Z3473,Z3473⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4495 u36 36) u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u28 Z1607 28),(R (R Z5249 u36 36) u100 100),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2644,Z5844,Z2644,Z2644⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4056,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1002,Z4932,Z1002,Z1002⟩,⟨Z1973,Z5388,Z1973,Z1973⟩,⟨Z2923,Z6897,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z367 71),Z4204,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1200,(R Z5052 u117 117),Z1200,Z1200⟩,⟨Z2212,(R (R Z5566 u93 93) u114 114),Z2212,Z2212⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7264,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R Z4376 u36 36) u93 93) u100 100),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R Z1391 u92 92),Z5154,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2434,(R (R Z5678 u36 36) u100 100),Z2434,Z2434⟩,⟨Z3533,Z7621,Z3533,Z3533⟩⟩,⟨⟨Z873,(R Z4540 u117 117),Z873,Z873⟩,⟨(R u1 Z1669 1),(R Z5292 u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2664,Z6489,Z2664,Z2664⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),Z4614,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1736 u36 36),(R Z5330 u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6776,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z271,(R Z4100 u114 114),Z271,Z271⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4957,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2053 u36 36),(R (R Z5445 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2957 121),Z6947,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,Z4254,Z450,Z450⟩,⟨(R Z1233 u87 87),Z5085,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2245,Z5603,Z2245,Z2245⟩,⟨Z3357,Z7366,Z3357,Z3357⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4435,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1471 u61 61),(R Z5188 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u57 Z2512 57),Z5750,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z7714,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,Z4702,Z967,Z967⟩,⟨Z1805,Z5349,Z1805,Z1805⟩,⟨Z2826,Z6816,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),Z4140,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1106,Z4981,Z1106,Z1106⟩,⟨(R u121 Z2117 121),(R Z5510 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6990,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4304,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1300 28),(R Z5113 u93 93),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u109 Z2334 109),(R Z5634 u117 117),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3430,Z7493,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4476 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1563 63),(R Z5228 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2613,(R Z5802 u114 114),Z2613,Z2613⟩,⟨Z3644,Z7813,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,(R Z4915 u114 114),Z983,Z983⟩,⟨(R (R Z1948 u46 46) u54 54),Z5370,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2885,Z6884,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z337 7),Z4177,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z5533 u93 93),Z2183,Z2183⟩,⟨(R u28 Z3091 28),(R Z7081 u80 80),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u76 Z529 76),Z4334,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1358,(R (R Z5135 u36 36) u100 100),Z1358,Z1358⟩,⟨(R u126 Z2393 126),(R (R Z5663 u36 36) u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3495,Z7564,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4502 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u28 Z1617 28),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2649,(R Z5854 u114 114),Z2649,Z2649⟩,Z3694⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4065 u93 93),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1009,(R Z4938 u93 93),Z1009,Z1009⟩,⟨(R u7 Z1981 7),Z5401,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2929 u128 128),(R Z6902 u80 80),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4208 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1206,Z5060,Z1206,Z1206⟩,⟨Z2222,(R (R Z5572 u93 93) u114 114),Z2222,Z2222⟩,⟨Z3317,Z7291,Z3317,Z3317⟩⟩,⟨⟨Z605,(R Z4396 u93 93),Z605,Z605⟩,⟨(R u28 Z1398 28),Z5160,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2459,(R (R Z5690 u36 36) u100 100),Z2459,Z2459⟩,⟨Z3547,Z7629,Z3547,Z3547⟩⟩,⟨⟨Z882,Z4556,Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z5301 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6709,Z2668,Z2668⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z891,(R Z4568 u114 114),Z891,Z891⟩,⟨(R u65 Z1701 65),Z5310,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2677,Z6725,Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4076 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1020 u92 92),Z4943,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1992 7),(R Z5418 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6921,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4220,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,Z5071,Z1221,Z1221⟩,⟨Z2232,(R Z5584 u93 93),Z2232,Z2232⟩,⟨Z3323,(R Z7301 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z652,(R Z4412 u93 93),Z652,Z652⟩,⟨(R u28 Z1407 28),Z5173,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5696 u36 36) u100 100) u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,Z7655,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z4659 u117 117),Z938,Z938⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5336 u93 93) u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6795,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z292,Z4112,Z292,Z292⟩,⟨Z1081,(R (R (R Z4967 u36 36) u93 93) u100 100),Z1081,Z1081⟩,⟨Z2076,(R (R Z5451 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6957,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4265 u36 36) u100 100),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u57 Z1253 57),Z5095,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2271,(R Z5611 u114 114),Z2271,Z2271⟩,⟨Z3384,(R Z7399 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z705,(R Z4448 u114 114),Z705,Z705⟩,⟨(R u62 Z1510 62),Z5198,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2522 57),Z5772,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3610,Z7729,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z972 28),Z4724,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,(R (R Z5356 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u63 Z2834 63),Z6837,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4148,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,Z4989,Z1118,Z1118⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5518 u93 93),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3033 57),Z7032,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z491,Z4317,Z491,Z491⟩,⟨(R (R Z1336 u92 92) u94 94),Z5120,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5645,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3456,Z7507,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4487 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z5238,Z1585,Z1585⟩,⟨Z2632,Z5809,Z2632,Z2632⟩,⟨Z3661,Z7832,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z988 28),(R Z4923 u93 93),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1954,Z5377,Z1954,Z1954⟩,⟨(R (R Z2904 u54 54) u64 64),Z6889,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4184,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5036 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R (R Z5545 u93 93) u114 114),Z2189,Z2189⟩,⟨(R Z3121 u92 92),Z7220,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4356 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1384,Z5145,Z1384,Z1384⟩,⟨(R u63 Z2409 63),(R (R Z5669 u36 36) u100 100),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3505,Z7601,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4508 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5271 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2657,(R Z5864 u117 117),Z2657,Z2657⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z902,Z4594,Z902,Z902⟩,⟨Z1712,Z5317,Z1712,Z1712⟩,⟨(R Z2689 u36 36),Z6751,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4082,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z4948 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5429 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6932 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4231 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1226,(R (R Z5076 u36 36) u100 100),Z1226,Z1226⟩,⟨Z2237,(R (R Z5591 u36 36) u100 100),Z2237,Z2237⟩,⟨Z3337,Z7332,Z3337,Z3337⟩⟩,⟨⟨Z663,(R (R Z4422 u36 36) u100 100),Z663,Z663⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5178 u114 114),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2491,(R (R (R Z5702 u36 36) u100 100) u117 117),Z2491,Z2491⟩,⟨Z3577,Z7662,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,Z4667,Z943,Z943⟩,⟨Z1765,Z5341,Z1765,Z1765⟩,⟨(R (R Z2743 u54 54) u61 61),Z6806,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4126,Z296,Z296⟩,⟨Z1097,(R Z4972 u93 93),Z1097,Z1097⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5467 u114 114),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z472,Z4274,Z472,Z472⟩,⟨(R u121 Z1276 121),(R Z5104 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2278 76),Z5615,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3390,(R Z7428 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4469 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1518 62),Z5203,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2563,(R Z5777 u114 114),Z2563,Z2563⟩,⟨Z3620,Z7775,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R Z4907 u93 93),Z976,Z976⟩,⟨(R u109 Z1902 109),(R (R Z5360 u36 36) u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6866,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4156,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),(R (R Z4995 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,(R (R (R Z5523 u36 36) u93 93) u100 100),Z2151,Z2151⟩,⟨(R u121 Z3048 121),Z7060,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4321 u36 36) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R (R Z5127 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z5654 u36 36) u100 100),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3470,Z7518,Z3470,Z3470⟩⟩,⟨⟨(R Z781 u12 12),(R (R (R Z4491 u36 36) u100 100) u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5245,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2640,(R (R Z5839 u114 114) u117 117),Z2640,Z2640⟩,⟨Z3675,Z7848,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z997,Z4928,Z997,Z997⟩,⟨Z1969,(R Z5384 u114 114),Z1969,Z1969⟩,⟨Z2914,Z6894,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z363 71),(R Z4199 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,(R Z5045 u114 114),Z1195,Z1195⟩,⟨Z2204,(R (R Z5553 u93 93) u114 114),Z2204,Z2204⟩,⟨(R u126 Z3207 126),Z7244,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z4371 u93 93),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1388 u92 92),(R Z5151 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2423 u45 45),(R (R Z5675 u36 36) u100 100),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3524,Z7614,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),(R Z4531 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,(R Z5279 u114 114),Z1659,Z1659⟩,⟨Z2661,Z6030,Z2661,Z2661⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3795,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z912 u114 114),Z4602,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1732,(R Z5327 u93 93),Z1732,Z1732⟩,⟨Z2699,Z6766,Z2699,Z2699⟩⟩,⟨⟨Z268,Z4095,Z268,Z268⟩,⟨(R (R Z1072 u87 87) u117 117),Z4953,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2045,Z5441,Z2045,Z2045⟩,⟨(R u121 Z2953 121),(R Z6940 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,Z4243,Z440,Z440⟩,⟨(R Z1230 u87 87),Z5081,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2241,(R (R Z5595 u36 36) u100 100),Z2241,Z2241⟩,⟨Z3352,Z7338,Z3352,Z3352⟩⟩,⟨⟨(R Z677 u46 46),Z4427,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1461,(R Z5183 u117 117),Z1461,Z1461⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z5739 u114 114) u117 117),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3583,Z7683,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z4683 u114 114),Z958,Z958⟩,⟨(R Z1789 u36 36),(R Z5346 u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2818 126),Z6812,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4131,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1102 u54 54),(R Z4977 u93 93),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2099 57),(R Z5496 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6986,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4292 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1290 28),(R (R Z5109 u93 93) u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2287 76),(R Z5621 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3425,(R Z7484 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4473 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1554,Z1554⟩,⟨Z2584,Z5786,Z2584,Z2584⟩,⟨Z3639,Z7796,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z4911,Z980,Z980⟩,⟨Z1928,Z5366,Z1928,Z1928⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6878,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z334,Z4172,Z334,Z334⟩,⟨(R u7 Z1135 7),(R (R Z4999 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u46 46),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3071,(R Z7070 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z522 76),Z4327,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1347 28),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2388 126),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3475,Z7544,Z3475,Z3475⟩⟩,⟨⟨Z811,(R (R (R Z4498 u36 36) u100 100) u117 117),Z811,Z811⟩,⟨(R u28 Z1611 28),(R (R Z5251 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2645,Z5845,Z2645,Z2645⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4058,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1003,(R Z4933 u117 117),Z1003,Z1003⟩,⟨Z1974,(R Z5397 u114 114),Z1974,Z1974⟩,⟨(R Z2925 u128 128),Z6898,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4205 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,Z5054,Z1202,Z1202⟩,⟨Z2213,(R Z5567 u93 93),Z2213,Z2213⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7267,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4380 u93 93),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R Z1392 u92 92),Z5155,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u109 Z2440 109),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3534,Z7623,Z3534,Z3534⟩⟩,⟨⟨Z875,Z4548,Z875,Z875⟩,⟨(R u1 Z1672 1),(R Z5294 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z6577,Z2665,Z2665⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u114 114),Z4615,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1743,(R Z5331 u93 93),Z1743,Z1743⟩,⟨(R Z2714 u114 114),Z6778,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨Z287,(R Z4107 u117 117),Z287,Z287⟩,⟨Z1076,Z4959,Z1076,Z1076⟩,⟨(R Z2055 u36 36),(R (R Z5447 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2961 121),Z6951,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z458,Z4255,Z458,Z458⟩,⟨Z1235,Z5086,Z1235,Z1235⟩,⟨Z2248,Z5605,Z2248,Z2248⟩,⟨Z3359,Z7372,Z3359,Z3359⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4436,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1472 u61 61),Z5190,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2515 57),Z5758,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,Z7719,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u87 87),Z4704,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5350,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z2827 63),Z6817,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4141 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1109,Z4982,Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R Z5511 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7003,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z483,Z4307,Z483,Z483⟩,⟨(R u28 Z1302 28),(R (R Z5115 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u109 Z2336 109),Z5635,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3446,Z7496,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4478 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1566 63),(R (R Z5229 u93 93) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2616,(R (R Z5803 u114 114) u117 117),Z2616,Z2616⟩,⟨Z3645,Z7817,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨(R u28 Z984 28),Z4916,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5371,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,Z6885,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),Z4179,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5018,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R (R Z5536 u93 93) u114 114),Z2185,Z2185⟩,⟨(R Z3092 u64 64),Z7112,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z531,Z4343,Z531,Z531⟩,⟨Z1367,(R (R Z5136 u36 36) u100 100),Z1367,Z1367⟩,⟨(R u126 Z2394 126),(R (R Z5665 u36 36) u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,Z7566,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4503 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u28 Z1618 28),(R (R Z5255 u36 36) u100 100),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2651,(R Z5855 u114 114),Z2651,Z2651⟩,Z3696⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4068 u93 93),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1012,Z4939,Z1012,Z1012⟩,⟨(R u7 Z1984 7),(R Z5405 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2930 u128 128),(R Z6917 u80 80),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4214,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1207,(R (R Z5061 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2223,(R (R Z5574 u93 93) u114 114),Z2223,Z2223⟩,⟨Z3318,Z7292,Z3318,Z3318⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4399 u93 93) u114 114),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1399 28),(R Z5161 u117 117),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2461,(R (R Z5691 u36 36) u100 100),Z2461,Z2461⟩,⟨Z3548,Z7631,Z3548,Z3548⟩⟩,⟨⟨Z883,Z4562,Z883,Z883⟩,⟨(R u65 Z1694 65),(R Z5303 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,Z6713,Z2670,Z2670⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34046 ok34046)
