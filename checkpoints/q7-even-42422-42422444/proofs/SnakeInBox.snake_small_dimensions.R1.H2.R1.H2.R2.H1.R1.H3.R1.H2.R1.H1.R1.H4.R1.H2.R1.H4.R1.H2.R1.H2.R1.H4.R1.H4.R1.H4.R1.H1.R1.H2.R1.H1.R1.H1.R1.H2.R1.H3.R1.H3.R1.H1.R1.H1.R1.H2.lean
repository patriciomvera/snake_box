import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900881242652716) (lf 155653) (lf 155653)) (node (lf 11879653513) (lf 1130534361507938372) (lf 11879653513) (lf 11879653513)) (lf 69825364451359) (lf 123156577706080)) (node (node (lf 1269899) (lf 105560230543424) (lf 1269899) (lf 1269899)) (lf 1466419) (lf 131957436235950) (lf 1035951068658057312)) (node (node (lf 46732801187861) (lf 126450683117658) (lf 46732801187861) (lf 46732801187861)) (lf 56630687899719) (lf 3277083) (lf 85768618442780)) (node (node (lf 4228112411) (lf 1130488178931875862) (lf 4228112411) (lf 4228112411)) (lf 53331750395977) (lf 3440993) (lf 131952670539848))) (node (node (node (lf 1597575) (lf 954862083089530932) (lf 1597575) (lf 1597575)) (node (lf 3288703019) (lf 7674512142180183867400) (lf 3288703019) (lf 3288703019)) (lf 6913040483) (lf 1080958477897957420)) (node (node (lf 139275) (lf 7114276936) (lf 139275) (lf 139275)) (lf 99517749035156) (lf 2056419) (lf 92369177870360)) (node (node (lf 10256524826167014998022) (lf 126450951569508) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 58829979607107) (lf 3244337) (lf 94569274867756)) (node (node (lf 123158188458128) (lf 137999044624410) (lf 123158188458128) (lf 123158188458128)) (lf 1080987069898653840) (lf 3252619) (lf 1035945573314510934))) (node (node (node (lf 9463472261) (lf 1080962875072053300) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 6272568601973985820684) (lf 12819243183) (lf 12819243183)) (lf 16040911015) (lf 102263642112058)) (node (node (lf 927837190414745734) (lf 8855446073854818779212) (lf 927837190414745734) (lf 927837190414745734)) (lf 105015911276715) (lf 1720444884563509310) (lf 8855247886883911794712)) (node (node (lf 10268876937) (lf 1130500272620437512) (lf 10268876937) (lf 10268876937)) (lf 44535388872717) (lf 3227975) (lf 98967321526324)) (node (node (lf 55528894275589) (lf 1130500274633703462) (lf 55528894275589) (lf 55528894275589)) (lf 52232641372183) (lf 810731505138958360) (lf 11275157604))) (node (node (node (lf 1368199) (lf 102261695660090) (lf 1368199) (lf 1368199)) (node (lf 11216124835161333661712) (lf 999881586957139990) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 925773) (lf 116557561495636)) (node (node (lf 1712273) (lf 1080980466318524500) (lf 1712273) (lf 1712273)) (lf 12953575601) (lf 3178765) (lf 1008889886126374936)) (node (node (lf 85232590957989897410068490) (lf 137998105100300) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 7449747535) (lf 3391829) (lf 105564391145536)) (node (node (lf 161635054706694) (lf 1130507971886301232) (lf 161635054706694) (lf 161635054706694)) (lf 52232909840411) (lf 954848892238331932) (lf 837764097147093036)))) (node (node (node (node (lf 286739) (lf 1080958476085919788) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 138004682096710) (lf 58827831861283) (lf 58827831861283)) (lf 123160269340878) (lf 126455112318987)) (node (node (lf 42334217805837) (lf 1080969471202197568) (lf 42334217805837) (lf 42334217805837)) (lf 12148170915) (lf 1974385) (lf 9329000548)) (node (node (lf 117110136283283) (lf 1080990361923141722) (lf 117110136283283) (lf 117110136283283)) (lf 98531217821735768226848774) (lf 3178789) (lf 1035913683048103964)) (node (node (lf 6375858207) (lf 1130507970141470742) (lf 6375858207) (lf 6375858207)) (lf 53331750363153) (lf 3457381) (lf 1080976072030158924))) (node (node (node (lf 1335443) (lf 963869284760207412) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 7674521149379438624776) (lf 3288703013) (lf 3288703013)) (lf 15504007363) (lf 954862086377865268)) (node (node (lf 253959) (lf 123153758814280) (lf 253959) (lf 253959)) (lf 12752142502) (lf 1859763) (lf 1008898685709058072)) (node (node (lf 14429642899) (lf 131949851967588) (lf 14429642899) (lf 14429642899)) (lf 99740291233317385788735498) (lf 3522869) (lf 1008900885806055468)) (node (node (lf 2886000675) (lf 1130534358689366042) (lf 2886000675) (lf 2886000675)) (lf 6107619411) (lf 3416479) (lf 123156577386586))) (node (node (node (lf 10000375941) (lf 102261695512634) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 882786895523250196) (lf 16040452267) (lf 16040452267)) (lf 1892521) (lf 1080969472745799744)) (node (node (lf 5435957261) (lf 1035940071595622476) (lf 5435957261) (lf 5435957261)) (lf 1564735) (lf 3219847) (lf 918817893578801176)) (node (node (lf 1269787) (lf 1130514566271811592) (lf 1269787) (lf 1269787)) (lf 121509793849485) (lf 3457353) (lf 98967321657396)) (node (node (lf 99517413531813) (lf 1130514568285077542) (lf 99517413531813) (lf 99517413531813)) (lf 14430134423) (lf 954846693215076376) (lf 1080990365681320038))) (node (node (node (lf 9740205138888510980100) (lf 102261695742010) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 132503030849705) (lf 999913472794427462) (lf 132503030849705) (lf 132503030849705)) (lf 630829) (lf 117657073123414)) (node (node (lf 1812127763) (lf 1080981565830021206) (lf 1812127763) (lf 1812127763)) (lf 5033730115) (lf 3211535) (lf 1080947480969642008)) (node (node (lf 102264984453258) (lf 1130534357749841932) (lf 102264984453258) (lf 102264984453258)) (lf 6375989319) (lf 3539285) (lf 1008911880922333248)) (node (node (lf 15503532199) (lf 1130517867491098672) (lf 15503532199) (lf 15503532199)) (lf 15101305037) (lf 98967321894964) (lf 94564711465004)))) (node (node (node (node (lf 1106053) (lf 1035922480751755308) (lf 1106053) (lf 1106053)) (node (lf 10994736881380117200906) (lf 1130525566220091472) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 23623114846) (lf 11275427946)) (node (node (lf 81000834017453136398098442) (lf 116554944118856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 1466515) (lf 16175194289) (lf 1080990363466727526)) (node (node (lf 117108525670533) (lf 131949851967578) (lf 117108525670533) (lf 117108525670533)) (lf 44535120453641) (lf 3227943) (lf 1035913683316555804)) (node (node (lf 12953297041) (lf 1130525562327777302) (lf 12953297041) (lf 12953297041)) (lf 101553901350691461298454544) (lf 3424615) (lf 116559507652692))) (node (node (node (lf 1089541) (lf 1008905279289163828) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 6494019600652427411464) (lf 97318390243469) (lf 97318390243469)) (lf 1603336999258325028) (lf 98965375451188)) (node (node (lf 1187975) (lf 1080990361923141704) (lf 1187975) (lf 1187975)) (lf 104465551376534) (lf 8523800663) (lf 1080956279747117080)) (node (node (lf 1677910037) (lf 131949851967594) (lf 1677910037) (lf 1677910037)) (lf 113263389532298) (lf 3391803) (lf 1080958479844114476)) (node (node (lf 15235063971) (lf 1130507971080994852) (lf 15235063971) (lf 15235063971)) (lf 186922681647124) (lf 3441023) (lf 131952670539866))) (node (node (node (lf 13221666949) (lf 918836585679126586) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 936830091722801172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449960491) (lf 6711476231)) (node (node (lf 9731940489) (lf 8855446078252865290324) (lf 9731940489) (lf 9731940489)) (lf 11732696719620923932702) (lf 3318163) (lf 954846690597830680)) (node (node (lf 50031738724379) (lf 1130484879725854732) (lf 50031738724379) (lf 50031738724379)) (lf 936861435992506508) (lf 3260747) (lf 954865386858905658)) (node (node (lf 810742502202319010) (lf 1130500274902138922) (lf 810742502202319010) (lf 810742502202319010)) (lf 1761493) (lf 83572212662296) (lf 131952670654576))) (node (node (node (lf 756683911430455428) (lf 1035930177333149754) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751766673) (lf 69826572574823) (lf 126450683035659)) (node (node (lf 14161191059) (lf 1080981565830103126) (lf 14161191059) (lf 14161191059)) (lf 1613893) (lf 3326223) (lf 1080947481909264408)) (node (node (lf 10537361557) (lf 1130494775867523092) (lf 10537361557) (lf 10537361557)) (lf 14966989007) (lf 3473751) (lf 105564391587904)) (node (node (lf 97318121824421) (lf 138001460543550) (lf 97318121824421) (lf 97318121824421)) (lf 14832738461) (lf 105564391694400) (lf 954857685714108460)))) (node (node (node (node (lf 1597573) (lf 837768493851426868) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 6272523563778688778248) (lf 837765199679471754) (lf 837765199679471754)) (lf 1843423) (lf 94567060422700)) (node (node (lf 6346382602072256233604) (lf 1035945568885194824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 3557072917) (lf 974931) (lf 702645111464624152)) (node (node (lf 7822230220957885309074) (lf 123153758847072) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1663051) (lf 3195179) (lf 1080949680932519964)) (node (node (lf 15101075601) (lf 1130496975293464602) (lf 15101075601) (lf 15101075601)) (lf 132505178579089) (lf 3482023) (lf 116559507865684))) (node (node (node (lf 4630585349) (lf 98963160858676) (lf 4630585349) (lf 4630585349)) (node (lf 95119165653132) (lf 7231790286609372577804) (lf 95119165653132) (lf 95119165653132)) (lf 13208400238163494748198) (lf 102263910252602)) (node (node (lf 1695883) (lf 954875277900152908) (lf 1695883) (lf 1695883)) (lf 20938489880) (lf 2048220) (lf 8855211858086892765208)) (node (node (lf 10268893333) (lf 1130488177992351752) (lf 10268893333) (lf 10268893333)) (lf 44535388921925) (lf 3547567) (lf 98967321378868)) (node (node (lf 12013887651) (lf 1130517866685792292) (lf 12013887651) (lf 12013887651)) (lf 14295802005) (lf 702645114081869848) (lf 123156577468512))) (node (node (node (lf 319495) (lf 963872583295090746) (lf 319495) (lf 319495)) (node (lf 62126769446929) (lf 6494019608349008805910) (lf 62126769446929) (lf 62126769446929)) (lf 876645) (lf 131950455947336)) (node (node (lf 1187977) (lf 116556689080404) (lf 1187977) (lf 1187977)) (lf 12953575599) (lf 3211529) (lf 1008889885857890328)) (node (node (lf 85231410240267290920763402) (lf 1130494775330652172) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1695823) (lf 3244369) (lf 1035930180151722042)) (node (node (lf 810742502202318980) (lf 1130514568553513002) (lf 810742502202318980) (lf 810742502202318980)) (lf 1843413) (lf 810733703893778460) (lf 810742499382820908))) (node (node (node (lf 221195) (lf 918839883811356736) (lf 221195) (lf 221195)) (lf 132504104607889) (lf 13503584177088541573198) (lf 131950724382810)) (node (node (lf 46732801122323) (lf 1080981565830152278) (lf 46732801122323) (lf 46732801122323)) (lf 117111747289283) (lf 3277079) (lf 8486276978811053899804)) (node (node (lf 14832345237) (lf 137998641971220) (lf 14832345237) (lf 14832345237)) (lf 16040845519) (lf 3211615) (lf 123156577386568)) (node (node (lf 11879653543) (lf 1130534361105285182) (lf 11879653543) (lf 11879653543)) (lf 69825498701911) (lf 116559507972180) (lf 963864886713696300))))) (node (node (node (node (node (lf 286725) (lf 8855446056262632734764) (lf 286725) (lf 286725)) (node (lf 792726454291169416) (lf 138002265882694) (lf 792726454291169416) (lf 792726454291169416)) (lf 105784551419033653416149022) (lf 11275395172)) (node (node (lf 1400971) (lf 105561572720704) (lf 1400971) (lf 1400971)) (lf 3959857203) (lf 131957436039342) (lf 1080987064931844192)) (node (node (lf 46732801122309) (lf 7114358874) (lf 46732801122309) (lf 46732801122309)) (lf 98530627489893313900199942) (lf 3391773) (lf 954848888949997596)) (node (node (lf 6375596059) (lf 1130493676490096662) (lf 6375596059) (lf 6375596059)) (lf 62127843418185) (lf 3490145) (lf 11275321416))) (node (node (node (lf 1204363) (lf 954862083760619572) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8191020976244990836744) (lf 24741897609229) (lf 24741897609229)) (lf 7181492323) (lf 94567329153068)) (node (node (lf 253969) (lf 8456454216) (lf 253969) (lf 253969)) (lf 12148048020) (lf 2056403) (lf 954855490180513816)) (node (node (lf 84023517438318590189256710) (lf 1080990361923141732) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 99739700883462732043010058) (lf 3309873) (lf 918828893258481708)) (node (node (lf 1335331) (lf 1130514567479771162) (lf 1335331) (lf 1335331)) (lf 1728595) (lf 3449251) (lf 117659019329622))) (node (node (node (lf 10000343173) (lf 864793389076840506) (lf 10000343173) (lf 10000343173)) (node (lf 16040468655) (lf 6493929530858903093260) (lf 16040468655) (lf 16040468655)) (lf 130857387704486) (lf 102263910547514)) (node (node (lf 1187857) (lf 1035940071327170636) (lf 1187857) (lf 1187857)) (lf 1126004372998078634) (lf 3162371) (lf 810731504266543128)) (node (node (lf 1253525) (lf 1130507969201946632) (lf 1253525) (lf 1253525)) (lf 114912724082885) (lf 3293511) (lf 1008905283852566580)) (node (node (lf 10773132750418740527108) (lf 1130507971215212582) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12618104422856248672326) (lf 83571943997464) (lf 131952670539876))) (node (node (node (lf 1122313) (lf 1080966172667232314) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154960) (lf 8191291199919214952470) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 925741) (lf 1080980467862077524)) (node (node (lf 14027202705) (lf 116556689129556) (lf 14027202705) (lf 14027202705)) (lf 12953567408) (lf 3195149) (lf 1008889887871205400)) (node (node (lf 85772310036618) (lf 1130514566540247052) (lf 85772310036618) (lf 85772310036618)) (lf 5302214727) (lf 3424597) (lf 954868685393788992)) (node (node (lf 1324114368157466630) (lf 1130511270421233712) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1558297154224275530) (lf 94569274638343) (lf 864785693166534700)))) (node (node (node (node (lf 548883) (lf 94566456524844) (lf 548883) (lf 548883)) (node (lf 10994520700901422022666) (lf 1130517869235929162) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 14967029966) (lf 11275157511)) (node (node (lf 80999653353768227677749252) (lf 105561572802624) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12148170899) (lf 7584210993) (lf 131950455947364)) (node (node (lf 99516071190661) (lf 126452293746778) (lf 99516071190661) (lf 99516071190661)) (lf 98531217821735768159698950) (lf 3227941) (lf 85769021325340)) (node (node (lf 10537345169) (lf 137998776188950) (lf 10537345169) (lf 10537345169)) (lf 101553310987325458780586000) (lf 3506533) (lf 963886879764824148))) (node (node (node (lf 1597587) (lf 1008905279020679220) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 8191029983444245594120) (lf 97318390292645) (lf 97318390292645)) (lf 15504007331) (lf 963869285364187188)) (node (node (lf 647199) (lf 126450683117640) (lf 647199) (lf 647199)) (lf 12752142486) (lf 1728691) (lf 92369178099736)) (node (node (lf 963853893275631750) (lf 1080990361923174502) (lf 963853893275631750) (lf 963853893275631750)) (lf 113813212455107) (lf 3178809) (lf 94569275097132)) (node (node (lf 11208532131) (lf 1130494776941264932) (lf 11208532131) (lf 11208532131)) (lf 14430134467) (lf 3359103) (lf 11275108442))) (node (node (node (lf 11074117765) (lf 102263037689914) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 7453367392674450538516) (lf 12819226791) (lf 12819226791)) (lf 1974441) (lf 116557292929096)) (node (node (lf 3288473609) (lf 1080976068272013388) (lf 3288473609) (lf 3288473609)) (lf 69823350956091) (lf 3227907) (lf 918817893981454360)) (node (node (lf 32437673631771) (lf 1130517864806744072) (lf 32437673631771) (lf 32437673631771)) (lf 114912724033677) (lf 3162443) (lf 98967321821236)) (node (node (lf 99517145063557) (lf 1130517866820010022) (lf 99517145063557) (lf 99517145063557)) (lf 14967038103) (lf 963853892201398296) (lf 126455112515686))) (node (node (node (lf 9740205143286557491204) (lf 102263037919290) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132504104607919) (lf 8781650092559614853200) (lf 132504104607919) (lf 132504104607919)) (lf 1957999) (lf 1080981567373705302)) (node (node (lf 10134659219) (lf 1008923970986836054) (lf 10134659219) (lf 10134659219)) (lf 5033746499) (lf 3244303) (lf 83571340247064)) (node (node (lf 1286173) (lf 1130485979774369812) (lf 1286173) (lf 1286173)) (lf 7449731143) (lf 3359063) (lf 105564391374912)) (node (node (lf 15503515811) (lf 1130525564072607792) (lf 15503515811) (lf 15503515811)) (lf 15101304989) (lf 98967321927732) (lf 1080958476085690412)))) (node (node (node (node (lf 1138821) (lf 1080958476085968940) (lf 1138821) (lf 1138821)) (node (lf 837765199746654370) (lf 1130534362313244752) (lf 837765199746654370) (lf 837765199746654370)) (lf 193520556818512) (lf 131952670728304)) (node (node (lf 95118293082253) (lf 1080980466318344264) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 132507191877809) (lf 126452897923174)) (node (node (lf 117110136348821) (lf 1035951066443448416) (lf 117110136348821) (lf 117110136348821)) (lf 44535120437257) (lf 3260711) (lf 8855473069064303984668)) (node (node (lf 15101075613) (lf 1130534358420930582) (lf 15101075613) (lf 15101075613)) (lf 132505178595533) (lf 3457383) (lf 1035944473802883156))) (node (node (node (lf 872488965) (lf 8855446060660679245876) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 8191237149027105013768) (lf 792728653582860428) (lf 792728653582860428)) (lf 1892455) (lf 1035926879402246196)) (node (node (lf 1433745) (lf 131948912394312) (lf 1433745) (lf 1433745)) (lf 4362510361) (lf 7986798679) (lf 92369178312728)) (node (node (lf 1677910025) (lf 1130480481410842632) (lf 1677910025) (lf 1677910025)) (lf 112163810721930) (lf 3244351) (lf 94569275310124)) (node (node (lf 11476983971) (lf 1130511269615927332) (lf 11476983971) (lf 11476983971)) (lf 186922681532436) (lf 3473791) (lf 11275321434))) (node (node (node (lf 13221798021) (lf 918836587021303866) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 7674755343157132083220) (lf 1450033) (lf 1450033)) (lf 7181262891) (lf 9060515912)) (node (node (lf 1187981) (lf 1035944469373681748) (lf 1187981) (lf 1187981)) (lf 1432213955031851038) (lf 3350935) (lf 963853889181499416)) (node (node (lf 50029859659795) (lf 1130485979237498892) (lf 50029859659795) (lf 50029859659795)) (lf 990906280989769868) (lf 3293515) (lf 102265856409658)) (node (node (lf 774711505958748292) (lf 1130507971483648042) (lf 774711505958748292) (lf 774711505958748292)) (lf 1843415) (lf 1035911486239457304) (lf 810742497637990444))) (node (node (node (lf 756688309476966532) (lf 1080966172667363386) (lf 756688309476966532) (lf 756688309476966532)) (lf 132504104607917) (lf 69826438324327) (lf 126453166162010)) (node (node (lf 10403111059) (lf 117656200708182) (lf 10403111059) (lf 10403111059)) (lf 46734412161093) (lf 3162391) (lf 774711505353801756)) (node (node (lf 10537361549) (lf 1130496974890811412) (lf 10537361549) (lf 10537361549)) (lf 16040730831) (lf 3490135) (lf 116559507521608)) (node (node (lf 92919941079177) (lf 1130514569895690302) (lf 92919941079177) (lf 92919941079177)) (lf 1826911) (lf 11275395144) (lf 963864884297777196)))) (node (node (node (node (lf 1138823) (lf 98962757976116) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 6493884492663606050824) (lf 1417261) (lf 1417261)) (lf 15101321425) (lf 94567328940076)) (node (node (lf 7526974222789667537028) (lf 1080981565829988424) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1387137825643986964) (lf 811091) (lf 774711505085366296)) (node (node (lf 7822230218758660702340) (lf 8855473106447699329120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 58829174317131) (lf 3244331) (lf 810742502201393196)) (node (node (lf 105563586494608) (lf 1130500273828397082) (lf 105563586494608) (lf 105563586494608)) (lf 1080987069898670284) (lf 3391859) (lf 117659019198550))) (node (node (node (lf 1409392645) (lf 1080962874132430900) (lf 1409392645) (lf 1409392645)) (node (lf 96768634421388) (lf 7453151215494289850380) (lf 96768634421388) (lf 96768634421388)) (lf 13208400242012120989734) (lf 102261695397895)) (node (node (lf 1433735) (lf 963882477154910284) (lf 1433735) (lf 1433735)) (lf 34638576050203) (lf 69826438225983) (lf 810731501850624024)) (node (node (lf 10268893321) (lf 1130493675550572552) (lf 10268893321) (lf 10268893321)) (lf 5436448843) (lf 3178821) (lf 918833291304992820)) (node (node (lf 15235113123) (lf 1130525563267301412) (lf 15235113123) (lf 15235113123)) (lf 990909030104334484) (lf 92369178386456) (lf 1080987067146436704))) (node (node (node (lf 581639) (lf 1008908577555562554) (lf 581639) (lf 581639)) (node (lf 1369129474381414416) (lf 882787995034877974) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 876621) (lf 9060728904)) (node (node (lf 11879456905) (lf 1035944469642133588) (lf 11879456905) (lf 11879456905)) (lf 105565935583406) (lf 3227913) (lf 83569595334680)) (node (node (lf 85232590831888008332066826) (lf 1130496974353940492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 5436465227) (lf 3293521) (lf 102265856540730)) (node (node (lf 1368103) (lf 1130517867088445482) (lf 1368103) (lf 1368103)) (lf 1745049) (lf 810733704162213916) (lf 837764094731173932))) (node (node (node (lf 352267) (lf 8855355995265201438784) (lf 352267) (lf 352267)) (lf 7084346957107568115856) (lf 13503584177088541540430) (lf 9060728922)) (node (node (lf 29139004497941) (lf 1080981566769725526) (lf 29139004497941) (lf 29139004497941)) (lf 116561924366530) (lf 3293463) (lf 7527082315773431414812)) (node (node (lf 121506572181645) (lf 1130514567077117972) (lf 121506572181645) (lf 121506572181645)) (lf 1071978771065200842) (lf 3318163) (lf 11275108424)) (node (node (lf 11342766217) (lf 138001863196740) (lf 11342766217) (lf 11342766217)) (lf 53332690001951) (lf 117659019567190) (lf 1035922479141044268))))) (node (node (node (node (node (lf 548869) (lf 1035922479141126188) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 138002668585030) (lf 1400875) (lf 1400875)) (lf 15034212566) (lf 11275427940)) (node (node (lf 1663115) (lf 1008911876358930496) (lf 1663115) (lf 1663115)) (lf 1482931) (lf 1080995317645164718) (lf 123154363039840)) (node (node (lf 99516071190675) (lf 8456536154) (lf 99516071190675) (lf 99516071190675)) (lf 98531217785703672605851654) (lf 3440925) (lf 954848889621086236)) (node (node (lf 4228112407) (lf 1130496975025029142) (lf 4228112407) (lf 4228112407)) (lf 62128917192781) (lf 3514795) (lf 112161461141580))) (node (node (node (lf 1335435) (lf 963869282344288308) (lf 1335435) (lf 1335435)) (node (lf 3020251173) (lf 7231799291609604079624) (lf 3020251173) (lf 3020251173)) (lf 6913024067) (lf 98965106786356)) (node (node (lf 647185) (lf 123152013983816) (lf 647185) (lf 647185)) (lf 12819259559) (lf 2056371) (lf 963862689435271192)) (node (node (lf 10256777031044682629126) (lf 131948912394340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 99740291179273090748661770) (lf 3326257) (lf 963864889532268588)) (node (node (lf 2617548835) (lf 1130517866014703642) (lf 2617548835) (lf 2617548835)) (lf 5839167571) (lf 3187075) (lf 1080981569588297814))) (node (node (node (lf 11074084997) (lf 864793390150582330) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 7231799298206673846292) (lf 11745452199) (lf 11745452199)) (lf 1974503) (lf 1008911878707740736)) (node (node (lf 1140957193) (lf 112157300392012) (lf 1140957193) (lf 1140957193)) (lf 1126004372998078618) (lf 3187075) (lf 837753100688637976)) (node (node (lf 10268876937) (lf 1130511267736879112) (lf 10268876937) (lf 10268876937)) (lf 114912724082829) (lf 3342663) (lf 98967321608244)) (node (node (lf 99517145063587) (lf 1130511269750145062) (lf 99517145063587) (lf 99517145063587)) (lf 12618104422856248672278) (lf 918817895927611416) (lf 11275321444))) (node (node (node (lf 9739988966106397196292) (lf 102263037837370) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124835161333661712) (lf 8191291208715307974694) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 827469) (lf 117656804606038)) (node (node (lf 1204243) (lf 1080980467258097748) (lf 1204243) (lf 1204243)) (lf 1597507) (lf 3244301) (lf 1035911484024848408)) (node (node (lf 102265051635850) (lf 1130517865075179532) (lf 102265051635850) (lf 102265051635850)) (lf 6375989323) (lf 3473749) (lf 963875884648546368)) (node (node (lf 11342766243) (lf 138000521019440) (lf 11342766243) (lf 11342766243)) (lf 1558297154224275482) (lf 94569274638347) (lf 864785693569187884)))) (node (node (node (node (lf 548899) (lf 1035922479409578028) (lf 548899) (lf 548899)) (node (lf 10994736873683535806474) (lf 1130525565817438282) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1843297) (lf 11275395178)) (node (node (lf 81000833945388945089052676) (lf 1080969471202246720) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1532083) (lf 62129856716849) (lf 131950724382820)) (node (node (lf 117110136316053) (lf 131948912394330) (lf 117110136316053) (lf 117110136316053)) (lf 44535120453701) (lf 3162407) (lf 1080949679992897564)) (node (node (lf 12953297049) (lf 1130514567211335702) (lf 12953297049) (lf 12953297049)) (lf 101553901283135817486237712) (lf 3359079) (lf 116559507570772))) (node (node (node (lf 1597603) (lf 98962758123572) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 6272631650169745866760) (lf 97318390292621) (lf 97318390292621)) (lf 126459072495778) (lf 1008905281637974068)) (node (node (lf 9961593097067841011718) (lf 131948912345160) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 11946737814) (lf 137454121795762) (lf 1035920283473330200)) (node (node (lf 1253401) (lf 126452293779558) (lf 1253401) (lf 1253401)) (lf 113263389532354) (lf 3277113) (lf 1035922483570327596)) (node (node (lf 11476967587) (lf 1130496975964553252) (lf 11476967587) (lf 11476967587)) (lf 46734814781461) (lf 3383707) (lf 126455112319066))) (node (node (node (lf 13221601413) (lf 918836584605384762) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 7674728321559367811092) (lf 16040452263) (lf 16040452263)) (lf 16108011688) (lf 117656804573256)) (node (node (lf 5435957257) (lf 8855401042256591503444) (lf 5435957257) (lf 5435957257)) (lf 69823216705567) (lf 3252619) (lf 8855355973274968883224)) (node (node (lf 50029859676187) (lf 1130525561388253192) (lf 50029859676187) (lf 50029859676187)) (lf 121509793800333) (lf 3195211) (lf 864793394311331898)) (node (node (lf 99517413499013) (lf 1130525563401519142) (lf 99517413499013) (lf 99517413499013)) (lf 122060220809366) (lf 1008889888475185176) (lf 131952670539882))) (node (node (node (lf 6198790635083801870468) (lf 1035930175990972474) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751766697) (lf 62129856929895) (lf 117656804900950)) (node (node (lf 10403094675) (lf 8855446079352376918102) (lf 10403094675) (lf 10403094675)) (lf 13624713411) (lf 3260687) (lf 8855473066865280729112)) (node (node (lf 15944730714125) (lf 1130488178797658132) (lf 15944730714125) (lf 15944730714125)) (lf 7449862223) (lf 3408215) (lf 1035933478686605376)) (node (node (lf 15503581351) (lf 1130534360165761072) (lf 15503581351) (lf 15503581351)) (lf 14832804045) (lf 102265856778298) (lf 918828888695078956)))) (node (node (node (node (lf 1204357) (lf 94566456573996) (lf 1204357) (lf 1204357)) (node (lf 837765199746654346) (lf 1130534363252768862) (lf 837765199746654346) (lf 837765199746654346)) (lf 23623114832) (lf 837764098019508268)) (node (node (lf 112711552868493) (lf 117653784674376) (lf 112711552868493) (lf 112711552868493)) (lf 3557187621) (lf 16174948529) (lf 126452293746699)) (node (node (lf 117110136283269) (lf 123152416669792) (lf 117110136283269) (lf 117110136283269)) (lf 1477224663142154308) (lf 3309863) (lf 1035913684658733084)) (node (node (lf 12953264273) (lf 1130493676758532122) (lf 12953264273) (lf 12953264273)) (lf 132506252353741) (lf 3285391) (lf 116559507701844))) (node (node (node (lf 1409359877) (lf 1008905281033994292) (lf 1409359877) (lf 1409359877)) (node (lf 96768634470564) (lf 999873890375745544) (lf 96768634470564) (lf 96768634470564)) (lf 61029808136231) (lf 1080962875676033076)) (node (node (lf 1695889) (lf 8456585288) (lf 1695889) (lf 1695889)) (lf 171528109326360) (lf 2056379) (lf 774702705502683160)) (node (node (lf 1677893641) (lf 1130484879457419272) (lf 1677893641) (lf 1677893641)) (lf 113263322349706) (lf 3277119) (lf 837768498012176436)) (node (node (lf 12013854883) (lf 137999715713060) (lf 12013854883) (lf 12013854883)) (lf 14295916693) (lf 3506559) (lf 123156577419360))) (node (node (node (lf 73735) (lf 963872580879171642) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 6272631657866327261206) (lf 62126769446957) (lf 62126769446957)) (lf 61030076604459) (lf 6711476235)) (node (node (lf 11879456909) (lf 116555346903124) (lf 11879456909) (lf 11879456909)) (lf 1432213954964701214) (lf 3383707) (lf 8265105198911463276568)) (node (node (lf 50031738740763) (lf 1130488178260787212) (lf 50031738740763) (lf 50031738740763)) (lf 990904631520952460) (lf 3178833) (lf 1008908582387449914)) (node (node (lf 810740302977712260) (lf 1130511270018580522) (lf 810740302977712260) (lf 810740302977712260)) (lf 15101255833) (lf 1080947482513244184) (lf 8486313016404165951532))) (node (node (node (lf 756688309946753158) (lf 102263037968442) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030833297) (lf 61030076833871) (lf 7114276871)) (node (node (lf 7748434236364146507923) (lf 8855473100950141190230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 55531042054213) (lf 3211543) (lf 837761900137103388)) (node (node (lf 86322065875085) (lf 1130500273425743892) (lf 86322065875085) (lf 86322065875085)) (lf 14966972619) (lf 3359067) (lf 117659019165768)) (node (node (lf 11342766245) (lf 1130517868430622782) (lf 11342766245) (lf 11342766245)) (lf 53332690034775) (lf 11275427912) (lf 963864884968865836)))) (node (node (node (node (lf 1204359) (lf 1080962874132201524) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 7231790284410349322248) (lf 26941055131685) (lf 26941055131685)) (lf 1843421) (lf 1035922481624170540)) (node (node (lf 7527046280383705464964) (lf 117656200593480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12148162724) (lf 679987) (lf 810740302104395800)) (node (node (lf 7822230220957885309060) (lf 1080987063388291168) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 50032947060803) (lf 3178801) (lf 837764099965665324)) (node (node (lf 123155772539024) (lf 1130507970409906202) (lf 123155772539024) (lf 123155772539024)) (lf 1008921229322190992) (lf 3473779) (lf 1008923975550238806))) (node (node (node (lf 2483134469) (lf 98964503035956) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 7674512144379207122956) (lf 11879702699) (lf 11879702699)) (lf 16040911075) (lf 102261695397899)) (node (node (lf 1695879) (lf 112156897656908) (lf 1695879) (lf 1695879)) (lf 1414164371814629418) (lf 1720444884563640414) (lf 810731502521712664)) (node (node (lf 1253527) (lf 1130494775062216712) (lf 1253527) (lf 1253527)) (lf 44535388921869) (lf 3162439) (lf 954862088324022324)) (node (node (lf 55528894275619) (lf 1130534359360454692) (lf 55528894275619) (lf 55528894275619)) (lf 1761367) (lf 92369178419224) (lf 123156577632352))) (node (node (node (lf 1122439) (lf 102261293006906) (lf 1122439) (lf 1122439)) (node (lf 1369155863667154988) (lf 7674728322658879438870) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 876589) (lf 112159514984524)) (node (node (lf 14026940553) (lf 8855473099850629562452) (lf 14026940553) (lf 14026940553)) (lf 1581121) (lf 3260681) (lf 83569997987864)) (node (node (lf 85232590957989897477251082) (lf 1130500272888872972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 5436465223) (lf 3342673) (lf 1080966176425508922)) (node (node (lf 161630826807302) (lf 1130525563669954602) (lf 161630826807302) (lf 161630826807302)) (lf 1843353) (lf 85770967253020) (lf 8486340038001930223660))) (node (node (node (lf 614411) (lf 954868680830386240) (lf 614411) (lf 614411)) (lf 8855234388183685070992) (lf 13503584176538450182222) (lf 9329164378)) (node (node (lf 46731190542357) (lf 123152013983834) (lf 46731190542357) (lf 46731190542357)) (lf 116561454579844) (lf 3326231) (lf 810733700873879580)) (node (node (lf 990878240020267148) (lf 1130517865612050452) (lf 990878240020267148) (lf 990878240020267148)) (lf 1712209) (lf 3375457) (lf 126455112319048)) (node (node (lf 11879653541) (lf 1130517868833275972) (lf 11879653541) (lf 11879653541)) (lf 69825364451415) (lf 117659019599958) (lf 94565114265644))))) (node (node (node (node (node (lf 286731) (lf 94565114347564) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 138003608223814) (lf 58827831877675) (lf 58827831877675)) (lf 15034212558) (lf 126455112589414)) (node (node (lf 1155085) (lf 105560230625344) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 131407076245678) (lf 126453166162020)) (node (node (lf 99516339626131) (lf 126450951569498) (lf 99516339626131) (lf 99516339626131)) (lf 98531217821732469624815622) (lf 3522845) (lf 85769021243420)) (node (node (lf 6375596055) (lf 1130500273559961622) (lf 6375596055) (lf 6375596055)) (lf 62128917192777) (lf 3391845) (lf 112161461190732))) (node (node (node (lf 1597579) (lf 8265105214304626065460) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 675614715594063880) (lf 26941055082509) (lf 26941055082509)) (lf 6913024035) (lf 954862086109429812)) (node (node (lf 253963) (lf 1080987063388209224) (lf 253963) (lf 253963)) (lf 12819161239) (lf 1859795) (lf 92369178017816)) (node (node (lf 14429659287) (lf 8456585316) (lf 14429659287) (lf 14429659287)) (lf 99740291233317385855918090) (lf 3391797) (lf 94569275015212)) (node (node (lf 2885984291) (lf 1130525562596212762) (lf 2885984291) (lf 2885984291)) (lf 6107603027) (lf 3219847) (lf 117659019493462))) (node (node (node (lf 13221568645) (lf 102260621770810) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 675621312663830548) (lf 12819226795) (lf 12819226795)) (lf 16175128745) (lf 105562445217856)) (node (node (lf 3288473613) (lf 1080976068271964236) (lf 3288473613) (lf 3288473613)) (lf 1126002723126591642) (lf 3195139) (lf 83568924098584)) (node (node (lf 1253513) (lf 137997836664840) (lf 1253513) (lf 1253513)) (lf 112713566560397) (lf 3408201) (lf 1035926881616838708)) (node (node (lf 99517413499043) (lf 137999849930790) (lf 99517413499043) (lf 99517413499043)) (lf 12618104419007622332438) (lf 954846692946640920) (lf 126455112351846))) (node (node (node (lf 79791760533807327459983364) (lf 1008908577824047162) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 106114751783085) (lf 8191291225207982391364) (lf 106114751783085) (lf 106114751783085)) (lf 827437) (lf 1008923973335646294)) (node (node (lf 1812111379) (lf 117654455795798) (lf 1812111379) (lf 1812111379)) (lf 4765294659) (lf 3162383) (lf 83569998069784)) (node (node (lf 837755303000948874) (lf 1130525561656688652) (lf 837755303000948874) (lf 837755303000948874)) (lf 7449731147) (lf 3490133) (lf 105564391292992)) (node (node (lf 11745435815) (lf 1130514568956166192) (lf 11745435815) (lf 11745435815)) (lf 15101305045) (lf 94569275416620) (lf 8855301941074556616748)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855473077860397006892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380184383498) (lf 1130534361910591562) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 193520556818512) (lf 11275157515)) (node (node (lf 81000834017446539126980612) (lf 112156897542216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1466531) (lf 16175194321) (lf 9329164388)) (node (node (lf 99516339626117) (lf 8456585306) (lf 99516339626117) (lf 99516339626117)) (lf 40136939708425) (lf 3211559) (lf 85770363502620)) (node (node (lf 15100780697) (lf 1130517865746268182) (lf 15100780697) (lf 15100780697)) (lf 101553901350691461298487312) (lf 3408231) (lf 1008922876038611028))) (node (node (node (lf 7158066364012550996100) (lf 98964502954036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 6493992579054663139336) (lf 95119232770189) (lf 95119232770189)) (lf 6778560549) (lf 98965107015732)) (node (node (lf 1187979) (lf 8456536136) (lf 1187979) (lf 1187979)) (lf 12752044182) (lf 8523800679) (lf 92369178148888)) (node (node (lf 13745439023113) (lf 1080990362862747750) (lf 13745439023113) (lf 13745439023113)) (lf 927853687049044106) (lf 3309881) (lf 94569275146284)) (node (node (lf 12013838499) (lf 1130500274499485732) (lf 12013838499) (lf 12013838499)) (lf 186922681647172) (lf 3408255) (lf 11275157594))) (node (node (node (lf 11074183301) (lf 8486421110491804434490) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 8191237155624174780436) (lf 16040583343) (lf 16040583343)) (lf 7449960523) (lf 123154362794056)) (node (node (lf 5436219409) (lf 1008922871475208276) (lf 5436219409) (lf 5436219409)) (lf 1432179870104240158) (lf 3285391) (lf 954846689926742040)) (node (node (lf 50029725442067) (lf 1130534357481406472) (lf 50029725442067) (lf 50029725442067)) (lf 990906280989769924) (lf 3244363) (lf 102265856262202)) (node (node (lf 6641602578041397330052) (lf 1130534359494672422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15101255893) (lf 83571944226840) (lf 11275321450))) (node (node (node (lf 684626317392527492) (lf 8855473085556978401338) (lf 684626317392527492) (lf 684626317392527492)) (lf 132503030833321) (lf 69826572574827) (lf 126452897726554)) (node (node (lf 12013707411) (lf 117654858530902) (lf 12013707411) (lf 12013707411)) (lf 1017928978064244931) (lf 3293455) (lf 1080947480969691160)) (node (node (lf 156132597514260) (lf 1130493676355878932) (lf 156132597514260) (lf 156132597514260)) (lf 14027448523) (lf 3424599) (lf 105564391424064)) (node (node (lf 8486285992611741450374) (lf 1130511271360757822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832803997) (lf 105564391661632) (lf 918828889097732140)))) (node (node (node (node (lf 1335429) (lf 1080958477025542188) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 6051162634893771505672) (lf 837764100167843978) (lf 837764100167843978)) (lf 15101321425) (lf 94564040146951)) (node (node (lf 112711552966797) (lf 1008923970718318664) (lf 112711552966797) (lf 112711552966797)) (lf 3557187605) (lf 132507124760752) (lf 702645110793535512)) (node (node (lf 7822122132367603810436) (lf 1080987063388242016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1477220814650114056) (lf 3162411) (lf 85770363551772)) (node (node (lf 15101075609) (lf 1130494776270176282) (lf 15101075609) (lf 15101075609)) (lf 123709085556881) (lf 3309935) (lf 1080980470076670036))) (node (node (node (lf 2483101701) (lf 1035926877187637300) (lf 2483101701) (lf 2483101701)) (node (lf 96768634470540) (lf 8191291192222633558024) (lf 96768634470540) (lf 96768634470540)) (lf 13208400242012121219142) (lf 102263641817146)) (node (node (lf 1433739) (lf 131949851967560) (lf 1433739) (lf 1433739)) (lf 20938489908) (lf 2056413) (lf 774702705905336344)) (node (node (lf 10268893333) (lf 1130485978969063432) (lf 10268893333) (lf 10268893333)) (lf 1679437) (lf 3350935) (lf 864790095776448564)) (node (node (lf 15235080355) (lf 1130514568150859812) (lf 15235080355) (lf 15235080355)) (lf 14832803989) (lf 702645113813434392) (lf 1035951070872649824))) (node (node (node (lf 188423) (lf 963872581550260282) (lf 188423) (lf 188423)) (node (lf 62125695672337) (lf 6493992586751244533782) (lf 62125695672337) (lf 62125695672337)) (lf 925803) (lf 9328951368)) (node (node (lf 14026940557) (lf 1080980466318475348) (lf 14026940557) (lf 14026940557)) (lf 12953575611) (lf 3178761) (lf 963853891597418520)) (node (node (lf 50031738707987) (lf 1130493675819008012) (lf 50031738707987) (lf 50031738707987)) (lf 990906280989720716) (lf 3211601) (lf 102265856491578)) (node (node (lf 810742502000967812) (lf 138000118366250) (lf 810742502000967812) (lf 810742502000967812)) (lf 1761433) (lf 83571944439832) (lf 810742498040643628))) (node (node (node (lf 106507) (lf 1080966173606936634) (lf 106507) (lf 106507)) (lf 132504104607913) (lf 69826438324303) (lf 9329000538)) (node (node (lf 1220629) (lf 1035945570495938646) (lf 1220629) (lf 1220629)) (lf 97926681079912863791333380) (lf 3227927) (lf 92369446535196)) (node (node (lf 10537312397) (lf 1130507970007253012) (lf 10537312397) (lf 10537312397)) (lf 16040714443) (lf 3391835) (lf 11275026504)) (node (node (lf 97318121824393) (lf 1130525565012131902) (lf 97318121824393) (lf 97318121824393)) (lf 69825498701915) (lf 116559507939412) (lf 963864885371519020)))) (node (node (node (node (lf 1335431) (lf 918833286741590068) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 666607516339306504) (lf 26941055131661) (lf 26941055131661)) (lf 1843409) (lf 94567328989228)) (node (node (lf 7527046286980976582794) (lf 123151745499208) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12148162708) (lf 1666396739890462770) (lf 837761899868667928)) (node (node (lf 1237015) (lf 1080987064327864416) (lf 1237015) (lf 1237015)) (lf 58829979623499) (lf 3211569) (lf 864785697729937452)) (node (node (lf 123158188490904) (lf 1130511268944838682) (lf 123158188490904) (lf 123158188490904)) (lf 1080987069898670224) (lf 3506547) (lf 117659019280470))) (node (node (node (lf 4630618117) (lf 1080962874132480052) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 6051207673089068548108) (lf 11879702695) (lf 11879702695)) (lf 15504007335) (lf 102263910383674)) (node (node (lf 1695919) (lf 1008918473428697164) (lf 1695919) (lf 1695919)) (lf 1414164371814629402) (lf 1720444884563640382) (lf 810731502924365848)) (node (node (lf 10268893321) (lf 1130496974085505032) (lf 10268893321) (lf 10268893321)) (lf 42336231399437) (lf 3211591) (lf 963869287578779700)) (node (node (lf 55528894341157) (lf 1130496976098770982) (lf 55528894341157) (lf 55528894341157)) (lf 52232641470487) (lf 810731504870522904) (lf 126455112319076))) (node (node (node (lf 1237127) (lf 1035930175722438714) (lf 1237127) (lf 1237127)) (node (lf 1369155862660481040) (lf 936831191234428950) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 925797) (lf 1008922873824018516)) (node (node (lf 1450129) (lf 1035944470984310868) (lf 1450129) (lf 1450129)) (lf 4362592305) (lf 3293449) (lf 83571340165144)) (node (node (lf 85232590957988797898440714) (lf 1130507969470382092) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 6376005711) (lf 3375445) (lf 102265856704570)) (node (node (lf 1324114368157466630) (lf 1130534359763107882) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 123159665344664) (lf 954848891969896476) (lf 837764095804915756))) (node (node (node (lf 1155211) (lf 105559827890240) (lf 1155211) (lf 1155211)) (lf 8855301943827497287824) (lf 131957436235982) (lf 123154362826848)) (node (node (lf 46732801155093) (lf 1080987063388209242) (lf 46732801155093) (lf 46732801155093)) (lf 116561924366468) (lf 3195163) (lf 810733701544968220)) (node (node (lf 2080595991) (lf 1130534358286712852) (lf 2080595991) (lf 2080595991)) (lf 53331750412361) (lf 3408225) (lf 11275157576)) (node (node (lf 11342749833) (lf 1130525565414785092) (lf 11342749833) (lf 11342749833)) (lf 69825364451407) (lf 11275427930) (lf 94566456442924))))))
set_option maxRecDepth 524288 in
private def p22393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87c4b4807f043a26f402587f3013205dc4bf817313522bac0b5815e95d7012c096813500de253a0afc0a70bca277c57a89ed043e25a403f821d137a012c04c817712fe027403d80e715e6057c4c9805702fe048427a84f70992133427f84eb02b602b42a88a7b95b2283c36eca150d8f0d6c109415f95e6029c2f289df15ea27b410f896900fe08744de804b0132027403d815f0aa2283c1f08a15079612d42058405017e064c16d4551866e0d1c1a28a091402284c02d835d05ce0c340c78a1506ea101c205840d077a29ea280c5a50a79063e1ae805b030602b427384eb098a13342aa854107160fd4181415f93da087c4b4817712fe039c03d815f141e0d1c1a28a091402284c02d835d061a063c50a818302b602b427f85a709d1063e1ba8407031e1b1a0afc9ed043e25a40bb897f01ce0cdc03d8aeb1426125c1ad8aef0aa2133c280815f040e1b74486818d04aa2202577c07b15de0c8a575c33708360d2c50a8a0115b2060c5754af395ea029c2f28af313bd2bd625a824105c20b6a579c9ed043a087c06589bd12d2253c0258a7c95d70ba40ad83230a0216542a84ae795ce13ba574c04100e12b7625a808102c91fce252805f00c20ab23edc4c509ae019230cc4f90b2a144a30bc0cb037b048403284f30b4a135a053c0a70bca277c03d84b5037a185c3fe87db04122b7416d80b3017e092c12089cf13da077428884cd09d62bac30c87f3024e0f4c0d046198c32185c1de840b142a2b6457480ac95d72b7425a8aaa95bb2b742f28aeb13bd2b764c982dd0bca277c0de8617014e01ec25182e113da2b74509841b142a28241e683c10fe52aae16d824b159106f62f289df037a2aac22c88148bcb12d415bc0830bc906f615b81bd15d70b7415389cf00b206a40ee850d098a147417089ed04b6030c02f89ed15d3031c0658969129e2b4e0208a93827601ba379c34506610ade0de8aab096a0b6c1538247139e277c02c81a903ba01ec28784c90a32116410641bd814e12d44c986f3142a06f416d80bf048e102c4ef83bd15d2096607280e915a506f63798a151326015c05382dd037a090412389ed13be01ec56e82138836284a0dec2dd0de628544c98259014e2aac25a84a5055a079410989df15d626a407482b7037a0b945778a0f010a2a4a0dec4f50992131c27984c509c203a403d8057037a00c400781a7137a013c02581f312fe25a44a780c502da022a15bc057038304941de8419080906f616e805709e613d426284c90a56131c57981d7056e07044de81bd001d2bce16e84a505260a7415a81f30266253a0e0c1d7056e07044de4aef85d62822575c057096a12940408169002a0394076897f053e04c40eb8121137a13cc14c84c50a560ad2574c057096a0b6c1258125139e13ec0d48ae783ba134428a46f387fa0fcc55584a3079a11643fb425984b212d425286f315970b6c38ec24b05591bce57485e7096a1c7439386f302ca2b2a12cc5e70e3e09644d447298a2a02b426884ee8e3f12d457342598bce1c7c4ef82a704b2273a38fc4b50bcb091c10a42598e4e12d438e81510de6178c2f285e70e66029c0d481dd0a2213342758ae90e3e0b6c05f824113da2bb450a8ad907ee0f840568729141e096406783310e620e545094ae98bc617943938733014e0b74170819313da1ca456e83f71426076620d8a14814f12d457782db05c2029c4f641d183a2005c0ec40a7896a2bbc16d82dd014e028c12d851d0a3e1314264850d09c62bac05c821515d2277c50a837106ea284c50780a9139e0a9c4c9817f135205940b8817312fe25a419e803b011d02a60548af183520772575caeb135205fc0c18993142a0f2c2054aeb81022bac574840714292bbe05b80bf15d22854576c419080d2bae25a819302c92ba625a81870306264c4d48ae781e605a2572c25b15c702b4570c51d15bf16942734add819e096c28e84c509ce02b41ae8a0895b7012404c4ad986d228221eac7330e4e1a6c1fe83f70e4a0f54394407380ba01ca56bc3b902352b56030824b035607ba569cacf13512b4606c806c959f12d4566c08102d12b2e0a889a89593129415641b7896a093c16d41b5836a06dc2564ac7824e0ab2562c15102dd149e2d48526958712cc18083c295830a1414f4aab9556202422b8806957f16ac26a8aba957b2acc2084abb8afa104255cc1af005d2ade20883a50b02158c1d84ab5850e0a7a559c5610b5215fa558c3a70761141628285638b46158a557c371155b03840604aab88961caa554c55f0b5a15d2553c3c30ad7157c216c5ad0ad509e613c826b01810e86014802b08590e6e1cd80b507412a961d283ae954701740ff807287d30fa40ce4aa184be2a7e28685a50a390b1e25a82c6953b02d40ce4a9b80ba03640a0806e9533165427c4a97850e0a720d8c0b9017a00ba0d7c1af036212b254ac085129a2a4e1ba8334951301740708a889523036409d819a951f0d6c1c7441387ee104a546c0d902760672545c0d900ba2a260a3806e950f106c53a4a85826e2a0e075811695030fa41ab4a7f896a21d253ec05d03fe01c253dc303071629e629e85a50aa929de08281c7005d29d64a483e112990cbe04282ed065d29ce02e80dd00e1106e20d8371080d0cbe1a1836f065d29c61f884b88b0f16a42c34a6f8b5a16aa536c3010629) (ReplayFast.packedGroup 6 0x12dc25a82db054e2614584818715ba05c44ee818d032625cc20d84070262125c4ed8375091a0d4c4ec833d0d99050607a8aef0bca092c03080a7096a12940a089d112b601dc06382db054e26142f187d507aa2c245678add02e2070400a8029053e089c0e789ac87ab015c39880ad127e13ac06c84cd07aa13dc09047d586c20db44ed875d883627722f1c0e501d22b3c4cc43d5825a04c4036804312e5075e07481d682830504053807b01ea2bbc1258061096a0b6c15383d512a6178c10e89570faa125c4b2848d0f9a081c3ae47d58836259c1b681870e6224cc0228a728e63015c0658133015a139c27584c5099a135c27b86b180ca000409045e380ae0b7403d85e30d36259407085e70e5e030422a836f12c51a6e06783610fa9098613080ac8bc705fc0c3895512ce2b740b8841b031a254424b89650262123435c43d585ba01ec030821f018e0f542f3872f0e4e1ccc2f1846f08021cc44c88aaf092d178e39787330bc611dc57243d5843e01ec063806103820b742f3872f0e6611bc23b87310c2e125c55786c283830b742528acf15ba05c400a802902d6063414f81cf007a25bc098869a807b031c01e808b04b6056e27185a70a3d0506053807b01ea2bbc1258061096a12944ae82db054e261c0e089eb02b60db41118141135e266c0d58acf15ba05c400a829f039d07064c3805700f6106c24b89e901920d841ea899b161603a405684eb099a13dc0e043d595ba05c40c6897502621ac20adc98700f627ac1b6814113362b740b8897502620f520a0c18700ae03a43ec84f702b613340b684eb12ea02b406180c512820504021806c8fb3061c02b8121025a04c40998975128213d6021807282b713d427b84c9099a13fc275815b015a0f8406180c913ce27a4042836f0181075e0eb80ac8d631abc358846f0d651f5e27b82b58b4213aa0ebc4ed1532048207ac24b01a603d4025807f04b2018405384b505b6030416e82a702e6075c10d82b48fab02b4246826189de098438dc4d10a450ad625a82b516122c2c361841b06ea125c38d817f131e2634246845510e60554486471b934a268c246845503ea1f32361c52b134e061c4c0452b82fe060c4c842b58d86266c4c380e903ea0ad2002c00506090ad602b81ab00c201c44a08133024213cc262852b056a0a4c0ea46c387260d6430b80cb0d8629f449f46c383ea032c0308071127207941b78a87129211543d7461795ca015c02d898a872701e403d899883cb033c065894a83af06ac02584a50d820a7c0eb40f5849601fc12c8061014e12d4252823503ca0b6c16e82a7053a034c06081730d820e4c30b871b0532129425180f512ea25ac4b6817f0d851c6e38d87d90fae07a423987d48d8701e41ac805701d22b9406780cb0d7e01fc25184a1126a25f4020836f013a06c41a582ee8c2f265457b8ada872708d436082dd00fe2c344d98617092e0e4c04e86c3130626540748ade8d8708744cc89850d8625ca586caf716120874585c99b02fe261a584c99902fe261257bc98302fe265230bc2350d82129414e82dd1366185c4ca8adb80f22bda4d9c99b135e261c4ba86c381d21afa360c07f02ee2b6a35fc057053204c415a8121136614aa30bc07f043a26644c2805701d21afc04c8031009201044b98617127d1afe0bb818d12e60a6409886bf0d8211bc3614af786b208d403f84a5094626bc4c18995135a015c0748adf013a026419b817701ea25bc0d8813105ca0cac09089b709ea1154264854d06492b7e02b8031009201044b7893b0c2f04c430b49b38b4a13ca3bfc065015a1a7656f84d683d70f0409241e583ca005c125807f04b208d403080a7096a129415381eb053a2bdc3bf8b07135a2614069809905b605dc0c68973053204c434e477f95ee005c03f87c70f9e1d2423887cd092e035c04e834b00e21dfc4d981bf0f8126ce4d9893b061e26d2583c4b5040e1d7c239875895ef1cbc39984730e59096625a8b06814f12d40538af700fe0964575824b15ea08d4583c1b304312bae12c89bd139e069402c80a7043612d457580a315ea27b411a824705b62c1616e8afa95d72bac57a89ec95d709644de89cf034a2bdc03f80a7096a094c11a82470432005c0148acf135201e45758afd019e032c5098a89129d2bae25a824715ee01fc10c801f15d60d640604afd80b22b9e57380ac959714440ee4259960a04b457b817313522bf44a78055014e08bc4ef8acb098a13cc2868af1139e0a9c4c98259160305fc0904acb960a2bdc053823113da2bf44a780cb043612d425284d70a3a2c0412d82dd15952c1657b80a7046227b457e894f00aa08bc4ef8aeb043612d458382db0496273c578850d098a2c12583caf702e626a4053823113da2bf44a780cb00aa08bc4ef807b00fe2bac10d82dd05b21fcc58280c1098a0d642868ae515e205fc4e782a7132505ce0b98adc960b032c02a84d70a3a096c16e819b02ee25fc581c035026a0192580c055025a04dc032803512fd2bfe02e806e95fb2bdc0258afd00ba2bac2528a9305592bf657b804b00ba2bac0f9807095f7096c54f81dc95f301740364af7814e2bce57a8aef896a08dc11d8083048e057a575c0a7096a02bc05982db04e2034c11b823b02bf06b410c40a78bca277c0538af513da087c4b480d30bca277c57a89ed014e)) (q (ReplayFast.packedGroup 6 0x25844aa8965091a0c44389880f1265188e406881108de188a3eac07b0a3e05c420d8673043e254c12b467380f625644aa89670faa03d212bc4b50ff61f74406881108de133a06ec03b0a3e12842218171014e028406e822f137e26644eb893f06d6032c12b895b0fee0c4418789db13aa0cbc4ec80e10836254c3ec89dd07c219ca4a9c13d083e0b640d0471b89ce1694270425784ae037401d822f127e275c03f871b06220c3c4ed89d501ae0d2c4a8c04d0139095e05080dd007608bc49f80cb014e275c1b589bf0a3e2bbc03f871b06220c3c4ed89d501ae0d2c3ec80bf083e0e72117c4b50106091c10a822f15dd037602f84b501ba020c123821504322bbc00b813f81a22a4a06ec03b0a3e12842218171014e02841c989bf1332275c1b5813f01ba203c12b81ff046a26b40d281df0a1a131428e895112b6031c113825e92a301fc020809884af07fc11a89ad034a077c28884cd09d6205c12b871108de1c5212bc14b02a202b412b87fa902f12d4438846f10d91c4e25a890910de0544389480f80be2a4c0e0c4b70082010c0be413f814e275c1b58171072600ec28f84a10886017c05084b5092e276c067848d121221bc45884cf061a02cc4ea813f03811fde019800500d2077c26b800d098a14f4182451386de144a269c36706d6280a268c545015a134c27840058a1a145426284d109ae150c002471b807608bc03f851f0942110c0b880a7014226fc4eb893f06d6032c38d80d70fb202fc28989d905d60c1429e8543098a134426b851500d2000c0ef47d982e226641c9805f01820dc40f089dd0fab14440c1871f899a13ac056471b892e1bca117c07f096a091c10a822f04051bce0f284b5072626644eb89db127e0dac246890910de0554378c0ad09ce13ac26284cd09ae1504002c00500d1133e0b884b505b60b74131851d098a139c28680ad03c2133a365c22f0429187603d851f0942110c24b83270c3a03d42868511098a133428e84eb0d36123450289a514220dac0c180ac8d3712d4495886f040e097a30ec07b096a272c4cb89cd06c212340c1892b10de02b410384ef0e36097a28fc05900b6271a193c07b096a0c9c1b0848d12562424437820704be147426284e70a1a02b407a84cf82aa265a193c9cb140a03d41b5851509a2150c182830905d60ef45058375081507ce0d1821881eb06a40ef40a18076029c07a869b0186133c02f8ad313821bc44e881a902e2266c06180a100b2250406689e90836080c4f5804b03e61324287861c83e701fc28f85190a9a07cc28989e708aa0f84106832704360cdc04e451380fe1bca267c69b014603d401d89c100b2261c37889d103521b2c4a08173133607740748513099e13e4376c13302411b2e01d89c101ea1bc44e881a9130e1a6c06180a300b20174020817303ba266c28980e9099e13e4090812d00dd1a6e07a807f0076270405386ed0de2274438f80bf0faa1a6c36547d58352016430e81711336147c02c8511099a13ac056818315da27aa38fc03b1382029c07a86f113a206a403f86ed0a3e016425a84a509421fcc06982ad03ba03040b885111336133427580ad030627ac1ba844313ca279c21a845510da055448346f180fe12d42528247042a08bc10c8017003e034c1568a9304051bb625a807900f6266c4e88acf048e1b3601482188d97147c02c80ad09d6133428886bf80b212d40ee8af10346274412382188d3705cc585461d83be10d44f243d58942110a0e0c04700dd03d601d80a701ea27a44e08aef0bca27440d4805903ba144426684eb0a1e13242a684a503820f54156451f86d627921eac1711336017c57785e513a2257403b841b01c227ac1b680ad018a25040f983d505b203040098a8887ab05c425b8a910c2e05f20f9c36d06de279c4f2845505d60f8419441c1959205c44cd8183083627aa07ac9c115de17944e881a900b2077428884cd09d6257403b80c906c202b456481711336060c07a89ea82e3020438f40f580ee0d8428784c90a9a2bb41ba89e713ca115419e803d85d60c9201dc0a7096e12d412580f515de05040e081f305b60a9c0f4803b12ba261c585818715ba05c44f5818d032625d420d8407026227a41ba89e706a6115419e86ca80770b74051807b00c20f5410f861d04b6147428f84c50992145c271803d0836038436180c115ba05c41b7816b0116000c01d820d08aa25ea01ec4970c4612344c7817f03ea26944dc8add02d600f2311c80f0d9a204a1eac95302fe061c4aa896715ba05c420d818d12a2125c4b28131091a1bb437884730ddd07ce05381c100f6050407a8aef0496018425a82db05ba0a9c0f486bf07aa254c311821d12ae07cc499873106c20db44b2841b12cd188e4a9805700f6128c30e869b12ca106c070896701820dbc4b18961079a11541e087f687ab0b7410f83d506b20d841b6861d018203840cc840714211876311861f08e6187235fc07b12ba261c35f841b13d20d843ea81fb12811b3623988168d7f261c03d89eb06da1f544a081f30d9a26bc5678add02e2039435f89748fab015c01980c502661dfa366c1f31366185e0218a9a87ab01ec10f80c70c2d07060a080f515de179405389d112b607040638077049612d43ea82db05ba0a9c4c286170e62089c49f81f31359070607a8aef0bca256c4e8824b014e) (q (ReplayFast.packedGroup 6 0x2bc428a857b0aa60b8410d85e5072626643f988110142266c10f895500fe012c069809d01820cdc1ac8377134600f44d0434b894a07d415642e985d222cc4ce42e992560b2425282e902e20aaa174c21b096a266417480830346085a174c21b096a26640418217042a005c01681ad036602cc05f823d04920cd44ca8997133626a44d1822700b2077403e836712aa145404e857b066e13bc2a9832505d2267c1a589a5092e033c24680ad059a24c2495c2c91256254c25281f50551254e2528995043a266c49ec1f9055124ae0b888c985922282459c17111431294155417587ee269a0b3c081096a00cc01a895f12ee03b40ba81669023093c12080a08c4311c405345e382e625722adc171094a0ab40b981f50419147e06986c08a17093c265c3730803123c241426580de1cbc22c872a84bb266422a89a283cb036409d806c834f29d449c40a582aa10044d3406f8bca06dc12980a1049e1fcc25284b5055a0b6c16e81710726147c03780c3014a031c06781a703fe02e41bb837306f207944e58965134a28445058a0515e2010404e82eb07c2145419b857b0aa60c8a0ffc487088e120a0d3c95b13b601fc1b980c080df147c0b8825b0a421684285851104ba04ec1328af101b207fc4d581a700de185c01889710532070a132c51f137e07740d281ff1359097612d85210b42144426d851f072609740f08af103ba10cc49f89d700061204034848f0622276a12ec25b0a4615ec2ad851f132e271c49e825d0912120c1ac837915ca060c4e6425d84ba272c070848f06e61884060425d86ba0c442d58391030610344e68379080d06de12980a1049e06dc16e81e9054e12042438489091e0de40fa81fb03ca097413285210b42132c27b881103d7015c4ee89d70bc6061c0f5481180ae093c243837906ee01ec13086c3030e2b3c503894d1376283407281a7006e203e175800e84bb079412e898f131614844c189370622016c2d0803709b601a2406c369138d1a6e0768ace84c31204243848906b20982106c69b041a256a3ffc04515451ff602c85788ff7020c12384b504321f760d18afc8df30cc41a28337006602320f1c1a9086a078a12bc05915e2095c0f0469b844e087c4d6461d8b42136a09fc059027d11d602b80ad0fae0492201c0e1083e06821a2c085066225841a28a04856b06a402c850e841b08744ab40a1814200ec564413f806a0192050c03b096a04fc05040dd939210d450140a181ba05c405380a100760e4c15a8403099211d44e480850a3e271c1b5861d041a11b42398623092e144c1b7832f12b20cc44e2821f007e0cdc12f815b82b6023a33ac5a709c5188e25a891110ee081c0aa85ab95c6097a106c03b0142187405385ab0419187606780c7098b272c2898958841b029c01d89c706d6147c050861d04be1474262820d0ffa24345778513092d18764e3821d043e26ac4ac81ff0a2624f424b89cb062222ca2d5c48d08e2272c2898aef12b2087c40a4475814e00ec0b880dd0806132415a8393014e10d40d48059140616ac28780a7086a028425a847508da11cc311851315de25843ff87e1018e1872311c0a1096a125c502891110ee033c30ec15515f916ae0538435014212d410e821f136a25840ff8513092e28140f28361091a16ac239820710ed16ae02c84b5121a21cc0aa8579815a152e27584cd899a1444578440382e2037401d80a7080613264cb84351341100e05382b508aa0d9c0b8839301ba028401d85ab0806273428f89c705d6088424584c904be1474262854b041a0ca2264c0cf0836272a201c36703060f844e388a10cea0bac18083290a9a13242748579015a100c06180cb081a24f44078a8c841b139c28b820d041e069c0aa89ab015a07fc065893c8b57029c15a817107260284110861c89ab13542d584c08c3b06a402c84550a1f0834267c5190992143c57842b581ba029c01d89bf04af10d44eb422f8096026209fc083048e08541178aef00be010409f4209856a144206ec0a101ba088412b80dd00f600ec28f84a1088605c405380a10412265c0d480f50a1a143c26284c90a3a146410684551346144c24b89a5019e123434d420981ba0814104823504ae01ec01d851f0942110c05380a10c3a125c37c8623099e123440b89cb140a06a407a836b03fe143c0f284c915fa14640aa820d0fb311bc48544cf80fe05c425a871312562424437892f0126203c04b847703ca0cc405f84ce8c4701ec25a8a0b09a62724067848d03522bf4484815510dd187606e8205041208d412b807b0076147c250844302e2029c05080d70a26134c31186f9139206a407a850f09921464106820b0fb21c4c407861c8fb311bc48581ff02aa25240658afc8df31154495845f1241188e1028235096a12240ff861d08aa21b4483892102a21c4404b8465119118764e4894901ea032c550420984ae037403d803b0942110c0b880a1014e12d43fd87dd101a2044311820908aa11dc24b80d70a2627244d1815502a22bf437c80cb101e2a1a12bc0a1014e187412b836106da0dac3eaca050ce7106c503461d82e2030c06780cb018e2594499880f083e2a3212bcaef01ba01ec01d851f0942110c0b880a7014212d430e80b3016a0b6c12b8199043e101c339461d95de037401d84a1088605c405080a70faa125c30e8623043e) (ReplayFast.packedGroup 6 0xd5a542ca0b06be2a1a3eec98300be26241f081550fba275c1af89af1415260e02f898907c205440aa807900aa0da4542837d06e6142c31d898313e52a160aa83e100be26241b48a8500f212dc543808506ee0cc419a833705ca0bb41ab80871512093c4b6863a951301e40aa83e106d22a1c0428377066212dc19a82ed06ae017c53e4a8780aa27cc50580cd054e15e44e44a8580be1f741b9840113b2274c0428331049e120c53fc39901811f7602f84b70fba02141bb8331135e0cd44e982ed049e0d5c53ec0d301811f7603c84b513b227cc5058083048e076c06682190fba272253dcaf513cd26261f082bb1312275c4d78a0294e7120c06084931367035c11d49af896a020c1248219005a0ddc19a4995886618324c4c2bb07c205440aa807900aa0da44b7837d06e610044ec88591307021419880c500660cdc287808c92df0da41f08079096e25ac042837706620cd419b82e505da0d5c069896d018209244ed496b80aa12d44ec8a0b01060924066896a88030dcc124840092db01e40c7c0cd0622063a4b5c219062206b44db8953815a00dc49ec4eb0c3a01a249bc48313ca124c502492b942a0f044c948c992ce144c508469d896a1a72434c9690a26284a31dc9f713ea257c1f0863a90b327744ad89db07c2144c4ec48458576058240cc2bb064b11541908324902b26441f0898c90230cd436282ed13dd1f9619b83308fbf0c4409780668edf0cdc1c542cf825e048a13dc27b05ba0b3a018c055006201a23a4c3c113191ca601e825d13511c6e4b1896907c21bc622a83288d8b139c2d284d700aa1ade01c830f00d11ac619a89d8864b083c234832486430aec005800d02c20c84108469d878212ec42c469b80aa1bc231ec3c108e9134e2698a7a8c77144c4f946118c2202b2310c3931332187e0d4860c8c232b84131460f86d227c2306c72903bd178e2f181e08c1711544e945e3953e098a2cdc5a90b36127a2bbc3bd081a10122bac433090d15864ef822b137906f602a84fb0af614540ee8009000606f227dc05509be13ec358436d86da2b62104c20903c1154e248848082bf12d44d789d10106057a298c531135108ae0d6822a8a630aec4ef45218a6e1512116c07f096a08b410a450f8e3602b2267c9d10576278224cc08303b508ae25a80830456085a1f2c055018a022c03383cf8c3a1392174c0e90241076e25a81da857f16a4298422f80fe0354118822e84b32bd44cd41db8366091410c41cf862205d6056869d00cd0596249848282832bd4252869b159e05cc14f8029002a2bbc0e740cf8b5215da01ec0cf023e129415584b5007a033c08f8aaa807b05040b280cf007a18343578133026209620a0c17502ca267401e8af5094a033c08f82ad02820b643d787cf0c1a18440cb81950f7203041fb8379134d05960ba803d0f5e1f3c30884b502ca064c3dc83f708220fdc2bf85830b5216142bb85b507ca12642604175819e047c46440cf807a1ebc3e7860d094a05d43a4829f053a013c0ed80cf11660aac09b80eb02560f2c4d383f70f72064c1e78a84819f076c01e81750e92129414f829d009e03dc25a875b0f5e1f3c307860d0c16184457a82250d3604dc07581e5133604ac49c82d9054e032c4cb80cf079614544d380a50af60ffc27780ac83b700f40ba8749094a0a7c07b84b50eb61f3c3b782cb056a2bd411282db0d3604dc15380b3048e266c4cb819b1332076c0bb821f12a90ad64ce8171131105d614984b5007a1d6c3e7861102ea26040b9816902ca00a400a80ed12d60a644c181cf056a1abc0c6876f05962bcc4c442b592d604d4545893682eb0a4c01e87af0f9e05c409e86af05660ad43b7855f0b5a05d42ba879501fe0e9c4b683e501d604641fb81930f710ad601e87af02ea1e5407f8ab082eb00f43d787cf07b20f443dc840502e909664b6893900862b42112c9810d3625aa0f3c5a90ac101be14182be807b01bc459803d00de12940f382a883e7123443941db80b226641c981a90a1d00f60378225007a07cc0ed899683e7267415a84b504b207cc3ef881505960b8c3f241f383ea08d20edc1db03e50ad6041807f046e187a0f9c06f036f129415440cf80b212d457881dd03e62662037c4b510220b6c112803d05d2266c0db899700b201bc577807f0142204425a82dd0fe6034c060837706e6268c4d2807d019e0ad412d89990a4208642d081a3159506de0378aef00fe204412c81b685d3204425284b5010205c434d8acf02ca0b6c01482ad043205cc0c681b7046e1adc4c3813112e9089657a82e8807b129425a803d14fe08942f18811099e05c416d82ad04ee07a4439886d09021882267c5e30436179411284b5007a18f431d89990aa6265c0d484cf0421154e25284b503e2265414e85531031178e11282e9894a24f2112c03d044a22cc1744553837e21a2174c03d044a12d44ce899b05c60b7c42242258436179417489991336087410f899512aa012c40884b505b612d431f80d30132063411286c485d3204410d85e5096a18fc0b8869b0ab6059416d898712ea04c40c686c4807b086c25282e90bca00f40b8855b055a2bd42f189d1044607d44d742258a3e25b409a8a8b127100f610d82e90bca2664112803c869712c41fc84c0807b086c17485e51332204425a899506960b6c153899700b2)))) (q (q (ReplayFast.packedGroup 6 0x8844e445ed8bda082a30ec055096a020c0ed82191392068c06e860c8997006c1bd422180aa2bc2049c2bb0306022625d82d4803701e402a801b0112024c0428377066226bc19a8a07066e277417282ed13fe00e418782211422144c4b380c5088e090c12689eb139a087c0d4820b00d2187428d4447810a0ddc19a80211312120a110c07900aa03341ae8153049e27dc0c0893c82a70d740668483090e1224219838d14f20ffa049c08900f20154506809302a6090c126824f049227ac4e689f713ba032c0d48181140e0dcc1b18a850c19054e26580938112283403c8055142203341ad8093017e090c126824f049227ac4e689f713ba06a40c0860d086611fc24482210b55024e0448a0d14220d6c0668055096a054c24184890126277422381810a5627dc16d8af5054e0b744f589cd0af3098c54f8af0888f121c2198089141a15e4503814d86b60154175814c87ff01540a6c3110609024e2418489090e022450880cd003601e402a84b50106085410c821b003e06b4060827513d608ec2d584470126053437a415381122834508835b019a015425a80b9016a281c175831112a227dc16d82dd02a627741ff852b054e273457a89eb150f2bc428680050a1f1694219851d0a1e12021ffc31101122834175835b019a006c03c80550af20c14219848109120d6c05684e709d216942d385550a320ffa2bcca0d06b6033403c805509a1054e25a8a11019a01e402a81db043227340d181ad137600dc03484d70b4a130c00781530af125460448a0706220bac05a80b906b6033400d807900aa06040c789dd015a139c27484eb0b4a169c2d085550a3215041828433090212241ffc38d066e0c7c19c833d041e27fc4b38343843625420c7c055096a08640d689531375022603c818307c2022405b80bf048609341278249031e0ffc4e989f113e627841988343066a032c1728a7f150b10cc30ac48f08fd0ffe0c7837d011209241268243017e02dc1f08183003601e430a83310a260d0c19a82e50d6226cc247805508fe10cc53f89c707fe279253fc05506d21c7c4b749b3819603144ae496f80aa15042888305061e03d44e246b1830601e402a885913ae2754062803306d226ca30ac249049a090c05f805513b2279c4e480cb091e0ffa299c22104150ffe0d484b508fe10cc0ef860d0a220ffc2d088770a3614cc105825505a113ee1988335066e13ea0c7c089049a090c05f80b707c2060c00d807900aa063c30a8331066a0cdc17282ed0d6210cc23f848912de27a450289fd01960da401c89b3861e24f649e80ac92df060c03c8055019a0d7c4b680ad13f6139c18985a5102b15541c646b1830601e435889e9140a27f40658369101f0c3c34d46b1830601e402a80cd06be25b430f89c68c2b015450589e7139203341af81a9015a183427384e9086616942d3847f0a3a1464244825f0bdb1174108418f8112092405d8183031d13ee172896c8113132c044449386e6120c2498159096a038427d80c103fe17b227dc9e7096a18520acc4b50106086400f896e811312dc044808506ee2a14198408989f61ac41f08183003601e402a8815141603a4066835f015a139c27484eb0b4a169c2d084d70aaa13fc28c854102b2203c50580cd017202d45018311013e022410544fb87c2060c03c815709f602141bb802106691ac61f0801b096a017c35883730906124c4b7898913b2279c07080c10c2b01fc4b18237043e18524c4c08514fe0cc24b7c4b50106085410c80c1035a26ca358c05f003612dc27d8a8707c2060c03c8055141603341af80ad09ce13ac2d285a10aaa1504358880f8906121c244843314061f761af80cd00aa0c441c883f506111ac603c83e1141603340c1805506be02b427585a10a8213a42d3851909fe139c2d2855509ae017c05c80b514060c4404f820b01120564072800b0002183e18180670a470ef4096812a813f01540018068811305ac25b821b0112026404f804d069d0226505835f096e12d41a989630112214c1fb838a89f70f840c1807902ae26bc0c7c96f13ad055e505835f12d6280a00dc15502ae1f740c7801b0176093c40789f68037264403c84b5003627dc16d82dd15ea27ac065813309f61cc42bd83590a46120c287c48904c5006e25a82bb101e277400f801b0431063e0a8815500f20154358818f06fa2624121824f049218ec4e9860f13c20314019821f0a1e022a545c08506620cd41cc8a89804203024c4c4cb031f1ac403c84b7131202141bb8331066a0cdc17282ed06ae021c544824f0c76063c4f84a89931202141bb8331096e2a1619a82ed06ae008453e4a73843a09924c4c6b107c21f740aa8079102a27cc505835f15ea1cc44f346b187c212d415d8989003e006c01080bb017a086435847dd82ae055402a84b500be1f7440789f7049e0b6c15382dd139a29cc1b98483090e12242498433150a27aa539c24f00aa12dc50880cd0af22a1c5064579942201e41ad8a730af22772539ca1106b601e43fd498395ea27aa407c079096a0aec4ee8083049208544d78219141a068c0d689bb006e203c508837314e5203e02a80cd06b602b427485a7098e203c50347dd80be26244c189f10a161f72542c0cb0bc51f7602f8989130627c412783e102aa01e425b87dd150a2a1e042837706620cd406082ed01a6) (ReplayFast.packedGroup 6 0x284c12b82d484a300dc034424186221a6a110c0910126006c1cb825104d2032c06280cd0c76090411042698036024c048839704a2132c04280bf066a0bb4172836d030601e402a80ad09ce169426b885914fe10d435b89c484a3021405f833505da0b942508443040a0db40c1807900aa12d416482bb04a209a405680c5019a0d1443484bb10e210d426242698942110c0c184b508fa12ec438887508da21dc134875e88fb13b42ca853509d616842a0836d00aa282450082d5061e0ff41814397812618741cb80cb018a033431d8af504410e5e048801b0c3a132c049808506da060c03c8055015a139c27585a50b421554288871f10b20e5c23e871306de0cd40108aac88fb0db403c81830996015405684ef0af6165c27585a10a82139c2d285550c4610d43ee845708f9188e1be8497099601e402a89c1091a188c49843978a22150404283f704ae1c4c197836f0df20cc419a802105ca03044b7839708e611c448e48598ffa271a38fc01b06da01e40c180910c3a132c02a80ad09d61684288854109ce16942aa809309f6216449e871e901f10d4407471f80f2060c02a80ad0e3e203a49ec2570d6121663898a048e3f1c7c358480f95ea270a38fc4ef0af6165c21a847a89f7021427d471380aa078c4e546b195ea27c230ec01b012612842218091030601e425a82bb0c3a12ec438887508da21dc37c8713019a1ac2389c4bb06da015405684ed0e23165429a82d48df30dbc545464385da03541ab461d8c3a031406688688c3b273c0d4808506da015405684e709d213ac27685a50b4e16842ca84d70aaa14642a08535041618744f68551043e0bb44b4834706651876504808506da0b5412b8a1309f70dbc0718a890669095e02a8311010a0ff41fb830307160b9419b83328123006c0488257093226244e94257803602442658093010a0db40c1807904ae13ec05f8247047a0cd44f889c313c20bb421a80cb101e27ba27dc257003602442658093003e021425a8219005a0ccc19b833506de085410d84a108860db40c1807900aa02b427385a509c2155438b861d068e08b404b84970c860fdc27d8713071e1ac64e58435140913ee2378471102e054438844cb814e27e212bc09300360db40c1807900aa277c4df84cb003e1c7c12b44cb93ae024c04280bf06620cd419b82e505da25b435842578a22095a048c093010a006c1b6818300f2015426580bf066a0bb40488499047e275c4ea89d100720c3c065893c8123024c04284cb017e0cd401684b509f608f410b80910d8b032c06682219366144c4f440918436006c04984a10886021419a82ed06620db40c1807900aa02b427384ed0b4a165426b85350aa212ec321837d0a260b5403c8055015a139c2d284e1010a0cc419b815101221be44ac895d086a0882321c4b7096a0d5c24b80970c86054443a887108da21da2a8c05514121adc50044fb8126021426580bf066a0b9419883370036275c4ef896d0aa2031442c44cb8126006c1b6818300f2015400f84cb0932275c05684fb065e1b144ea44fb893202144ed8715016a13ea496c4b510951c5624c89db06220db403c818300aa02b4277857b0b2e13b42ca853509ce16942aa89df097611ec2198715092e274424689310e33116c1c6471580c202140fc81ef005a0b4c19982dd066e09fc244838c88f711ec23e401f810a12d406180cb018a033442c8219003e03041b789e9045a2592265c01b01261284221808506da060c03c8055096a02b427385a509c2132c25d8551042a086410d802d066a0ccc1b783370e2a054443a887108da21dc24b822d0c3a1c5e019808e8e2b0cdc10d8055015a139c2d284e10942110c048861d045a025c24b86438e321c5c23687148c3b25944ac8961062210d434d45518976006c1b680790306015405684ef0af6165c250844313ae26fc21a892d08f7115c23d44cb810a01e425a89df042a086410d802d035a0ccc4de83370aa200dc047896881270f8400d836d030601e404984cb13b218744f9824b0c862a3230ec3e109962764049801b141e0db40c1807900aa0aec25d861d047e279c06580ad09da165429a864185be0b4230ec2c9036d132e00d836d00f2060c049805507c208f44f380cb016e076c507824713e612ec06e8221815a13bc2bd8597091611ea049c09300360f84507836d030601e402a84cb13b2187432089f30c8602b427585a10a220882321c0cb14f519064ec84b5057612ec32186411559187600d83e1141e132c4ec836d030601e402a84b512a202b406589e715ea27cc15d84bb0c3a258e0fc875e92a3006c1f084cb13b2024c27585a10a2225444f98221844226244e4495189da165429a8a0f03060aec25d82d105ba254416f89e692a3187405a849503f209fa30eca0f094212d454244cb80360f84507836d030601e430e80cb018a279c11689628127006c1f0836d030601e402a8a0b019a132c05684ed0b2a14d44a889d9012627cc1258a8d8ffa2722049c3e10126283a542c44301ba21c24a8c36d00f2060c50580cd00aa02b4277857b0b2e283c123823d13e6279c25d848d08f211742d544cb87c2282c066801b141e0db40c1807900aa132c30e89d9015a13ac2d085110dea01844a889f313132bd401d49519416283c25a82bb0976190c06080df092e279c24688768deb)) (q (ReplayFast.packedGroup 6 0xcbc14989c6865f0154181830b061e10d44e2425b86ea021419a82e500aa275c268825a8123006c197809106c20d9c263c41b141502461978181003601e402a80ad09ce13ac27685a50b4216542aa85410a6a024424c89d913ae0b4e24c805505d6096c1b882d313b627442468311072215dc181425b80aa102c20383bd06060c4412d42d3847e0bac24c8055016a0dc44ed8311029a0c0c1de840503f210341c8848908e209fc16e82d281230cbc0c0801b0a36022c048801b030201e44e38055015a0a4e04184eb0b42144427385a50a3a015425a89e50456086c10b81a303b908ae12f848d03c3106c502409180f2060402a80ad09d616842888037139203740f0403780f2015405684eb0b4215041758091006e02fc2058407077a0c0c18881c3882e272a01bc08309d2169c26384e70b4a142426b807900aa12d410a82190436005c01481a3035a26ac01b800f00ca070c03480e7025a0a4c187897115ae2712048c2eb0106015405684eb0b42150425a843506160ef420580bf0432068c306408b810601e402a80ad096a08f4115814f042a086410d81a301160244501409381be0302048c4e90b4e131c27385a509c201e402a89b512c200dc049408b80f2015405684e90b4e131c27385a509c2024401b831d13922564175808a863b015418e409189d2169c26384e70b4a138403c8055136e255c175803301170244045451b80f2060402a80ad09d616842a089d9137e275c02a82eb086a0c2c0a683bd13b60dc4205432f80360cbc50786c713be060403c8055015a139c27585a50b42135c2a08a09098b0bac2628311042513160418055096a0c0c03483bd006600dc2058969137a02fc365447989d6168428889df0106076c4e780550ac206940ee432f830201e402a84790932275c24584d1065d11e623c848b8916280c4eb835b08022812245c36306ba27642008a0a88f30de40c0807900aa02b427585a10a821444197847593ae0e5c1248574872f015425a89c713ae020c12482190346077a197c37908160ef4203805504520bac185830308660c44243824904b7105c4ed422993b210044b540a5848602262488482803f03a423a401b894212d400d8089142a0294503801f04b608844fb822902aa2bd401d80a1139a110c21a875884532854114836b00f201540d4831d886a1832110c25b00f2060415d822084b7031406688c88443285412d8a0706d6021402a80ad09ce1694270822113d61a6c16a8a110a260dbc134896685ab12d41be848d092e21dc23988728443096c50a8a0706d6015405684e70b4a13ac2d085410a22088403084ed0b2a14d427485a70a32155411f84fb14220c741ff843303f207bc0d1821108e60b5218ec08505ca00341998211066e24b4237838c84432854503805503c6273200fc01b011228540528a0706d6021403c89dd03b6273421a801f044227dc0c0831c803f02244ee80a50196007c11e89ea863b096c34d8a0684b7281c187831113fe0cbc50840a58036022450a8079141a029406580c513d6259c57a89f7029e277422a82bb04b60b4625a81f90eb5096e25a8875019627ac0628967029e27740668a11142a27340d482110a361684288825b08e21254439425b80aa03d2116c443086a21b20a7c23d0459029600d8089142a28341b3814f13ee08844ee8455014a08a64c489cc814b006c044822113ba01e40a484b515ea02843e787fd014a1d6a110c055096a020c0ed82470bca273410c82db0436068c16e81dd0a1a169428e825b1305053e00d8089142a0d9c03c8055030202b427485a709fe14642a6814f093220644ee414f8036022450a836700f2060402a80ad09d2169c28c89cd029e277422a82bb035208420a7c089003628541b3807903020154056814f13d6122c04184b50b56086c10b81ad045226ea0a7c08309d2169c26384e70b4a1384044807900aa12d411e822d042a08644b3821b034600cc049c71701160c74048c14f001d022600d80930122088404482d1018a03344c4863a85a3024400d809304420224265808506da060c03c8055015a139c27584ef0b4a16842bd84e10aaa15042cb82d1007627844f8825713ea0e5c31d4269843e09a212bc257091a131423c42d180360db404880930442022416884ca898b021402a831108f611b430e447b8622021402a84c485a308fc27d8079030609543588055015a139c2d2855509d616842a0823f05a20214188847b08fa18761c8838d07ea0cdc18182e5066511f623688b488f7015405684e70b4a155427585a10a820b44277857b0b2e11ea168c4fb127a095657a89f48113060c03c82bb011208fc3628089047e0db402a80ad08fa13b425d87108113018404280890186032c06280cd018221a41b784bb13d212d44b14089840a0db402a84b5015a139c27584ed0b4a16842ca85550a8214d4044847d09760b4430e86230a260cbc37c823710ee1f8412a89e310960c3c4f2462385be27a230ec4b510ea02141b6805506fa125c43b846d091a279418884c587fe0c2417283f50ede0cca23ec36d00aa02b427685950a6a13ac2d0854109ce16942aa84e1141227b423e82570c8111f6042886914260e5e10f836f04d31f9438b408986da015405684ed0b2a14d404484fb06da015405684ed0b2a14d427585a10a82139c2d285551412) (q (ReplayFast.packedGroup 6 0xef4203840d06220d7403c84b505d60c0c29e85410b4a16842aa84eb07160c7c05681551091155e1ae8483090e1224284c4330a110c9e006801b064e095620d825483870dac20583bd080e01540e182e505d6146c06e827b0611146e042833488fb1fcc06041c386d6102c1de840700aa0c2c21a81c2864f003404580a50996203c02a808b0036102c1de8407081a003405284cb06220c9c196836b0942110c03c847d0a2f0dac40b8509861229e41c8432d86d6139c27585a50b4215542a0838b06060c2419b82e5065a0372193c311001a022c05284cb06d61284221801b080e103420583bd00f2015417583030a7a15042d285a10aaa13ac1c8838b063e0c9c23ec15501590c9e24484b510ea11c40a8408b801a006c250837106f2132c04589f107960c9c4f284970076028419dc48d08861f243e684730fa10c9e00686b10117003400d837909960dc4250808b13ea0c9c24b803b0142272c22184350f8e1f2423787ca864f003400d837104aa022e006801b06f2132c1ba837106b201e402a84b50622022c23e8497064e00ec4f989e108aa12344398155015a139c2d2855506760e32193c01b06f20dc423e8497001a132c045831106ea0d6403c814900aa128425a8443064e115426380ad02aa054443a847110e50c9e02a89e701ba0c9a263c4eb0b42150427385a50aaa0c4402a82eb029a0c0c21a83bd13821014246850888fb003400d837509ca11f4006801b06f2132c0458311098d11f600d8375001a11f4272caf513e511f61ac8079001a006c1bc84cb00aa055405684eb0b42150427385a50aaa0c44175814d06060ef4202840d072211c423e44c7896a1154424408b80360de4006808b098e126401d89d2898f006c1bc83710116125c188800d09960dd41ac80bf0172052425084b50886018c10a821b006e05540a8815b886a0b544e04151896a205c437403780f2015401b89e7091a16aa031c05500c627444df84350de5022e006808b0932131a045c00d00360de4265837506e202fc05c84a10886022c0ad815109ca003457a895e82a312dc043833d06a605420adc4b513b203744f98215102e0b6c139886e82a312d4428885308e6213a045c00d00360d6403c815502a2056c00f808b09cb053c263caf513a5022e006801b06f2132c1ba83590116256a0adc00d00360de4265837506b2022c4ec401f80660bac19e808d09ca138c2d085a70a82155c0ad400d80360034066801f03c10f2e1b88a04803f006c00f8aec864b018411f80c0803f006c1ba801e85a3106c4f4422d8836083e4b2814f13b502464ef814f12d1007e00680cd018a032c00d837106f2085c50589e912ca053c4ed82bb08aa007c06580cd05a227a200fc4a1096a08b44e5400d8036024415d800d06ea007c107832503c20cbe1b0832114110c96042801b06ea0cd417689fb00f2271c0f081a900720154189806909ae169428b85ec84271174105420f803e006c006837501220dac1ae820f064208460428375066a0bb420d8055139627f401c830f00d2135c2d2850d15e1083e109801a81ab021419a82ed00420cc411f84fb01820354540401f801a021400d8375066a0bb42038331066e0b9420583bd00f2060402a80ad09ce16942aa84eb0b421504107801f0796262a107c05502b60c0c187841713f9003600d800d041e280c00d800d041e0d6c0f0420f86c60d74263400d8122060403c8055015a13a42d384ff0a321534006820f064a280a107c00d0036027c50483211406006c04f8407081a024403c818100aa02b427485a70a32139c2d285550576271c0d48211063e2824107847f09122a3c20b8a04841f01544ca401f830201e400f409f86f22822006c09100f2060402a80ad09d616842a084e90b4e153428c84ff0576006c1078325013e102c20383bd04f60034181427b8622105c505400d8a3201e400684510421027e04880790302015405684e90b4e13fc28c854d041e0c9419784e70b4a155426b82bb00360dc45058311013e0844105821b04f6279c246871884f702d405f80790302015405684ed0b2a14d40fc827a8a1310341c8432f841e024403c818100aa02b427485a70a9a146427f83251392037430f43258576060403c8324841f006c197820f141e0f3e1bc8321849a08ae2208486841f024403c818100aa02b427585a10a8213a42d3851909fe006c190820f017e09342058407077a0c0c188822a865f024403c818100aa02b427585a10a220cbc57889c8865f024403c818100aa02b427585a10a8213a42d3851909fe139c2d285550576006c190832f042e2bb2107c09100f2060402a80ad09d616842a084e90b4e146427f84e70b4a155426b82bb003612d4190825b0622056c1818337063e0cf41de80310c7e083c205821b016a0de404e8968865f0154188815b06060c7c1de8211081606a41bc89ce84b7015410b840b080e0ef41858433090e08ae20b8a12842f0dc41bc8a1282b7015418883030aee0e2a048c181003601e425a8091010a0dd41988335066e00b4176825b052626bc10c8217047a086c1978a0913ca27ec1b08039068a056c115432f86d60d7450088690aa200e41e7808e8527275c1ae841b13b5096e1ba840b077a021419a82ed05ca00b402a84b504b6076c4d78219047a02b427384eb0b4a168426b85410aa2) (ReplayFast.packedGroup 6 0x15dc11f8499001a01e402a8157011202b427484eb0b4e16842a68541089e0cb429e8221080e0354128827b05d6136c12d432d80f201542bb823f0296055c04480ad00c2003425a832d05a70aec4328639097603040718a1282af052c03c805502ae02b416989f506e227da169c4e90b4e15340a582130aee1264006807905a608841b88375042e136c505421386f20dcc5084157829615dc11f8499001a01e402a8157015a13a42d3854d0426113e4e989f5099613ec26d89f2842701e402a80ad09d2169c28c84ff001a12d419682bb10c205840048212865b052c2bb823f0932003423c89db097613ec487844f13b1055e25a837706e6282c4fa855913b5052e2bb823f00c2003403c84b502ae0cb40c08af501be09bc060807f010a18e44f8895f13e6052c00f432d95ea0cb22b0c56113e5153e24c800d096a281c2038a0901aa275c15d88610a6b1154501432d865a055c2bb823f0932018400684b513e2275c15d863901250cb60ab85770932003403c8055062214d419680ad09d2169c2a6853d13a6132c4fb84db080e03544f9453d89d616842a084e90b4e153427f85770932003403c80550442102c20383bd01aa0c0c128800b108908860068079142a277411084db14190cb6188857709320cb429e89f6865b0c4402a840b080e0ef4206832c8a7b003425a8417882e277229ac1570aee1264006807900aa14d405684e90b4e153429e89d30996136c4f98085102114f60ab8577047e1264030800d029212d406f80c10c7219f425d85308a6b15dc11f8157090e10cc030807900aa037c0608085003602b20abcaf502ad136e17586f0824b0c0c00582eb024a2632191c4b510ca216c1fc8854848306044f84157848227c42bb849902ae090400684b514120c8c4eb82bb10c21154503837514050c8e24c84b50976219415d89d68483055c2bb8499001a01e402a84b5062209040c0826f13a6132c1ba89f305d6115419188610a9e052c2d0801f0e0e136c4af817712ee00d409a80668483055c006807900aa02b412084e90b4e153429a89f709960dd44f982eb064514d62bb815700f2015405684e90b4e13fc27385a509ae0904188800d0a7a0b4e24c89dd06ea094627685950a6a13ac2d0854109ce16942aa849908f20b4c4ec42418622055c2bb823f00c201e402a80ad09ce169426b85ed048210cc0fc81ef035609444d845ed86fa0fcc1bd8311016a003425a841706fa15dc11f871482af15dc24c800d096a0de41bb826f02ae178e4f889d70ab2280a137c181030627da0abc07900aa02b4188837706f215dc11f8499001a01e402a84e709d2006c2d285a70866135c2aa84ff090200c4244838d0722055c4fb853d13b9055e19b8377003610cc24084eb0b42150418880b50172003402a815707fe27cc175833d0606257c1fc826e87ff003425a808b05760fe44324157866e0ddc00d843309020c4405a80b906fa003403c89d302ae022c19e83f912b609be3d9826f0139006e27585a10a8213a42d384ff029a0ffc00d89f28aef2bd40db4209841202b22b0c0830c1619da0b2c24302c9157621a8907121611bc24a89088aaf28444ee80e30aad156615d845310c1155e041823d018115160428330860f0154188830686bf0d7c503453d857614de0b0800100d109d625084b5140e282422184bb12162194487867b08da0aec48889d7047a09d2292c055015a139c2d284d700d2000c3064275896a020c10a82750181145e06f819c86471bc419189d3067a053c4af44f1817e02e400684a1096a281c504844309762194487890b057611b44eb8911042a09bc3d944e5937e053c4ac44178576211a184c4bb12150c1e181830905ca0bac28d80dd141d08a64af814f13a5055621985528117015427484eb0b4e168427f85410606006e0c0800d00f2002c1758161057608a2006c01b001a022c06580cd05aa2bd4168408b811605540f0801a8117022c183832109ca00ec20b44e595ea105a183c155001a0c1c265841715ea0cee050837d092e128419d89e4882f055400689f0864f02b43eb8122860f003404580a502aa27c40adc055096a093c16d8483090e0b74244843313ca178c4e341558036022c006832702b60554190803b05a905560ad83270116003400d807900aa0c1c265836b038615042d084eb015a055420d84a10886272c24b843502a10c1e0ad801b0116101c006852506c60c1c187827b082e021419a824f05da120c54589fc860f022c193815b0036102c1de800d09ca015425a8483090e1224219848f13ea27a427882db060e0b7428b452582b60c9c00d808b08160ef4203800d00aa12d420b824f05b6120c24382dd091210cc24784f113d20c2c28bc54504c614dc29244f185ca0bac28d8a0a882f105c4fa44e5849e0b5620d89f482b70c9c00d808b080e103420583bd001a01e402a835d0622056c19684cb0076278424683910ab215742d085370a8213c418480ad02aa0b52196c24d0aad056e188835d064e006c0458407081a102c1de800d00f201541c584cb02b6055405684c70659056e250844302b6145a1c5c31106ba01542ab824f0492274c4e181a907160c0c17282eb0a3627ca1c5c53d0a8616942bd85550a2a0e440ef8489086611fa193c01b001a0954193801b0116101c06a800d09ca0154045801b0816))))) (q (q (q (ReplayFast.packedGroup 6 0x6c24b8003001a12d450489d7091a0aec431403780620df4044801b092e000c0068036824b123425d8910806f12845048443006d00c6044800313c9006e001808900f2052400d89e500620c8415383790d861cc44c540318112056c03c805506f2271c50381830ff602b42a589d68037000c00684b50036126419083770bc5006e0018241000627c4001801b001a01e402a80ad09d2169c27f851900620aec0b080090a6500c603c80550006006c05684eb0b42144423a807900aa12d405c80bf06f209bc4e380ad09d6168428880310866120424485ab0436085457889d68063271c02a80f5072d006e04489e480070df4044800d0942006c24b800300762bac221803702be270421a87d9120d000e1be80890036125c0188311001a01540018499024a063c0c0826f0996102c203848d006e0ef42068508831f006c0018499001a02241be8497024a00c4188807900aa02b427384e90b4a169c2aa854d031e132c4e9848d09b619e41c687e513e5063e00d8003093201e402a80ad09d2169c27f84e70b4a155426b800d01120df424b812500620c440d282bb031d06964ef848d12220e4425d840d080e2772001c37d0112006c24b8031001a01e402a84a10886000c0568181099600dc4f040038942110c1be84970622139c27585a50b42135c2a08511060e0ef42058033000600de246815e8007015400189ce8067128422189e1138227b44f584bb086a242a00dc0310622003400d824f03fe1dda00dc0310642006c0c0826f0816101c1de840d0715006e188807900aa006c05684eb0b42144401982bb15e2270a019c00d096a211a000c07900aa022405684eb0b42150427485a709fe139c2d284d7040a003425a84cf0c6e0584072800b000203a418180670a46261a00dc031062201e402a80ad006626bc1248575003500ce03c8055015a13ac2d0851109ce169426b89bf000701a400181dc80630df4044800d00661264018803b092e049401b818104de132c4e98375091a27cc22a890c806f00340448033093200c401d837d092e0494188807900aa02b427384e909d616942d385a109ae13fc2a08037031e0aec265848d08a224320c7c00d00f2015429b4125896a133c4f6886110ca03762378862806f0df424b89d313a2277c2468911121a12ec23989dd029a0dd44ec403180660de4018826f054e14aa018c37706f200cc24c80bf0622015425a803105b60b7415380370622022403c8055015a13ac2d0854109ee049404580dd0e62264206ec25f0e91022e4f583c1130d00de4ee89d9130a0bac0f583c109fa1484181403186ee0de405a80bf01720c44006807900aa00dc05684e709d2006c2d285a70866135c2aa84ff090200c42448391071a0cdc0458a0d13ee0cf415d896702ba05ac04d408b89d616842a08311001a01541ff89f305d6094c181403786ee0de40198499017e0c44006807900aa274c04589dc80670c441be8089001a12840198497088600dc0c084cb02be123406e89e082bf244448684731211037602a89c1031e10d40024037811200cc1be8497001a01e402a80ad006e13ac2d0851101ba2bac05081e3138212343d840dd811200cc01b820500f2015405684a108860df424b8311034a057c4e689c3139e0dd415d84c701ba05420d2c205001a057c4e1825b139d057e03c8055015a13a42d384ff09ce169426b800d0292149403484350002132c298816080c7278412d89ec806f022405f80b9096a05241be83110066018c10a8219035a08ec10d802d00f2015405684e709d616942d084d70aaa15040af81a506f600dc2628a0e834b0c441998337068e0e34246855080c71284221849700c6277a0afc9c102be27b40d2831c806702fc188808900aa12d41bc8033030609bc4e689eb05b60b7412a8a8713b9095605f80b9096a086410a814b8346086c57d403386f2022403c8055006609544e680ad0a96052a12ac255017e12d401982db05ba0ddc044807900aa02b427585a10a22063c37a825f80f2015405684eb0b42150427485a70a9a139c2d2855506220034175814d06520c0c21983bd0902098424482070722103419142558066022403c814b817e02e425a831105b60b740a582150436015405684eb0b421444572818f81721afc4e0414b80aa27444df80ad0a4a143c273403386f202fc05c8311001a01e425a803313ee063c20b403386ee02fc05c831100f2015425a814b006608640d6825512a626c212ac311001a01e402a808b815a139c00d808b0b4a10cc2aa848109120e44129c3f91145052e1bb80b5017e02e4188808900f2015405684e7003616942198555090212241c8838d07fe0cdc4f989e1067a0ce42d5895f068627ba019c0b5017e022403c805513a226fc056852509ce10cc2d2848109ae1474244806904be00cc01a821b12b61b044b9408984a615dc11f808906b2052c12a893706da1f5212ac14b06b208fc1b1836901aa13ec0b284d281ab284450580d5080d052e1ac835d06b60d7c20380d5140502260a5808903022bd412a826e81132bd4044814b0aee08fc24c806104a600341968937089e153c16983ca889f27d426580e309f6158406042d3896a0b4a1e5c9df13a6276c25d80e30cfa0302196c3cb13ae09444f88a0704b712d415d84bb10c90946504815786e62812044caf50296) (ReplayFast.packedGroup 6 0x2960c28993131a024e22a8984811305cc4b44063800200f44d48063093211444cc4063800226a418880cd06b200f42508443132e10d4031825d06ea269c028830880c7000402a814f0fee2552028c0011352265c21a84a1088603341be835900aa002c1bd89a709761a5405684e709d616942d085550a8211ea01bc001096a090c01b80d700c626744fa808102d200740498001056a267425a808102d203b44bb812f02ce01541ac837706f227cc4fb89f105d60142031c0a5006e035c00084b501720d641bb83790016052c04489a50426282c0b8816900fa018c4c7414b80020de40058359017200dc06b824301870154019807b015a139c2d284d7018505261e082ce811300041bc800b06ee0d6405c803701ae090c25a81490062268c506807b01110526000837900160d6401b80d70486055400140dd810205a400e809281af000406280cd12ca05cc4d240d587820b3c4be40c38002015425a89a102e205a44c580ed12f2024601a812f00c902260b88169131a018e072863c80a30c441e080670606140426b403786e60592006c001096a26744e98081001900ce00084b5134200344eb4031800212d44d189d9001b1b340b4400b830a06244c88171134d002603e831100aa000c056843309ce12042d284891029000e02a807d09a20532000c00d0002030c06580cd000600244d989e900fe00dc127837308f9002657a800380020334065800d001200c400182d100c627aa001c031001a000406580c5019a002400581b7047e13ec00184cb13e611540fc87ae800700c415d800d036e12d40014031801a000406580cd001200c44d982d113a201fc0ed803313c900c60068001018a03340048091045a08a4018849913ba12ec0fc87b28063000406284e5019a08b40048091001a00c413a84a1086a110c337890b0976155a018c00d0002032c06280cd0012002c25084430aba13c2005c4a1096a27a44fa8a13041e0aec12d886110ca284422a84731416217c1ba80d508850026005837302ca000406680cb0012278415d84b5001a030c4d9807f0c6e030412681b68017000406680c50196003425a89e913ea083c15d81b7000707e43a94001801a022406e8001014e00ec05080308003037400083590006022400684b5049e0b6c243848305ba1224005814b088e035c20d805101ce20344e640e780aa15e2028c9e706ca27aa005c24f06b20024028800b088e27641b2875c81bb000400684b501ba055c1b6814901ce0aec430886508ee0762073c00102ae0db400184cb01ce27da0abc0dd0002052c0db8061049a111c0ab89f106c627ca0abc3590906111c00684b50576124c4308639063603041cc884c829703740018a0500020d64190800306c60da450582111421037600080dd06da05240ec836b0ce50526000836d0006284c50880e786d6078206ec00100a2275c1b4829313b901464d7848a801327a44e8824902b100060448009000200ec05080a7001a00c625087b30f5e11cc018401b80aa0952005c9db048e002a000c00900060034127801b00a20dcc243800101af01840f485ff15590006004824f000612d4000801b00a20dcc241848905b60b7403c8055083627340c1861080a301e44e582a70642263c0ab821301d205fc31e401b8002006c00484b5049e0b6c16e800300f2015457885150a1a15ec2d284ef0a3a02b413181830912084c241401b8012093c00080030a16002e25a82db05ba01544ed808303b6179410c814b1395002600080030112003403c8055003606dc24c80ad09d2169c27f851901ae052400589f1065a006c03c84b50576218431c816102ba037400480e702d6082c10d821f043a0d1429a80508017052406b8003003601e402a8001015a13a42d3854d09ce1694270800d001627d426584db13e60214289836f04d2257a005c14901ae000c00d807900aa000404481b7093202b427585a10a8213a42d3854d0a3213fc00684b505762184432863902c20574005800901ce05ac105821b043e087406e815b00a2096c239822106160ef4205405192fe25a44de804f00a1056e25a800d057618e44328079016a0dc41b782210e3612ec04c897f009e26f206ec4b510ca218424b80dd1425052606b8003003601e402a8001011206dc24c80ad09ce169428e800d13be274c17182df1102220c237826281af000c00d807900aa00040db80ad09d2169c28c84ff049a05240ad80d713e9056e1268003001a01e425a82bb0c7205840ae800901ce05ac105821b043e087406b897d12ca26e4190804f016a02620a4c24d0932276c06bc3730455014606b80988037060416a826e800302240068001003600de4f2803b138202844f684a1086a00c622187ac8037000400180890a1627a2000c08913ca02244f0818100f2015400080ad09d616842a084e90b4e153400189e9001a006c24c89d100c6106c110401b93da27a401983710385000604489e1030201e402a80ad09d2169c27f89e5011227840c0800313d2003403c840113a2133c000816102ba0c3c07280e701d205ac4f18975130e04e402883b9022d000e044800306b20d741b08a09065e056c1b0835d06b628241af8359001a12d44f88a03010a0cd44d7829305da0aec4fd8313108d000e0018089003600c401d833b15d500c60188003006e27c424c837d0112)) (q (ReplayFast.packedGroup 6 0xcc06b8167007a01f400389c30932274c22a84cb001600dc0c383cf13ed00de02a877e80170d8c4f8400780fa000400182b5133a12d4040816901da25dc0978add02d600cc06b8167027e13642d384e3000e061c4fb82d502e6257c19e808c800f00cc0018001056a267425a808102d203b44bb812f01ae04fc26b85a509e6139c03e80e500aa02b4091835906ca0ef420589f6800700cc0008003000e018424c801f001602140008055096a128c01b8a0913ca26844eb80cb02e205a403d802b066a0ccc1ac836f06ea0cdc0568a05092e281c1e684e7091a049425d85a511f615541fa838e806f021402a84b50946014401b8add02d2035c01580e501da0cd4199835906de0dd419b83cd00ce01a404480ad00f601dc0ab408980aa139c27585a50b42155427b8089131e03545084089862212341c6406980aa277c4c9897f142601ec01a812f039d019e0b58001007a27ac4c3808b12ea27444f689e909761a7401a812f00f60c4410383e50ff2025c4ae4037800201544cd8981072626a4065836b015a139c27584ef0b4a16842bd85550a82165c01b851b05ca0bb44cf830f06060ef41e0840b134d0146000805502e2266c1c989a901960dac05684e709d613bc2d285a10af6135c2aa85410b2e00dc28d802b05ca0bb44cf8039061e183a01bc00113520dac4cd80cb06de0dd44d28497134e095c092401f86ee0c82003c0030002001c005c00b06ea0372003c0330006021400084b5000e27944d089c7019605c407140078066000c252809f0012000402a89a91336265c264836b0196188400f851b05da267c1878525000a001c0ef401f800226a41b584c9132e1284221836f06ea02744d280510ce10026000805506ee26bc28d802b05da2b3c4cf899b1342265c1c9899900720c3c065806909ae1694273850d015a03d41ae84330c2a2692001c001007a000c033849900c605c4052800300ce126403184b5010205a4076803301ae05c40048055003e26344bd89d9006a04bc03d8037015a0d64197836d1416106c506403780aa00da00fc00300ce126403184b5010205a4076803301ae05c402a807d0112007c0564089800200f424c809300aa139c2d284d70112115404889728113139c2d284d700aa02444bf40678012052c0aa401f86ca0d9c36e4009800600cc000803d029e1264031817101ae029403184b5010205a4076817109a601540a4800913b226344bd807b006a04bc05684e70b4a135c033831104f6030c203400995da015403e80ad09ce169426b8001007a05c425a808102d203b456e816b06e2030c004801f08aa02220a4c063096a02040b480ed01ca05c42698001007a01540a8807d015a13ac2d084f70126052422a892b059e25fa0a4c05512e605244ee40938126264a0a8c05513b226344bd8a0d00f604bc1e08326829f000c019814b0942110c26980011352266c4d18997086a053c005841b092e26940a8848d059a24ba0a7c43500fa00044cd80cb00aa082204ec0830002015425a80bf0432068c30681df0016001418880c28007000c190809c81c705a407680e2813b00cc001809d02aa02040b880d7096a05a407689c701ba038e4c580e312f104864cc845300790276001832102960272071c12f037903760008aed0015035e0b989b2813b000c00089a3064200cc000899b15da0272062c41b134902760008997013a09244cc81a906c601f4065805500162b9a04ec2eb000200f424181ff091e26941888153063e1dda01bc7db09cd000e01988b30005002606b805512e626144ed80350fbd000e000837900160dcc06b8359016a02fc05c80551336268c4d289a100fa0024001833706720cf4219899f12aa013404e821b05be0982019c001007a015425a80370066267415a84cb010205a40b3802b01da25dc09780c500f611544f9833513e20d641b7837501ae27d44fb8311030e05d2062c033001a08f44e94033806e12dc01980c5093208fc06e814f00c60df40428331066a190c19240c58066000425a80e3018a021419a89a1005605a2062c0e3006e00cc000803d02aa037411e8a090a6a05c44ec8985030a12d4040816901da03940b88001007a015403e836708aa25cc4c2812f024213e42ca84ed015a03140abc17312b5038e0198aed006e128422180330002015400580e3010a0cd401582e505da2b3c4cf89a9134e1324187836b09760c1434a85410b4213ac05680c501ae144c4aa40e3806e00cc2528157013e12842218001134a26a44cb89a700c6038c25d8435010608f434980c082af00dc000800b094a027c06684d3000226a44cb89a3086a000a06ec4b501b9018e0008728806700cc03180bf006e1264459814f800200f44d289a909f60972031c0010066030c05f80b9007a12d40318251134205a4014821913ae115450184fb1409030e05f80b9000200f425a8371042e0dd44d28a0b02d21154014821913b5018e01b84a1088600cc05f80010946018c27d8a13134a272c508843502e212ec4c783cd078223da031c001001600dc2528063013f05c4158406386b202fc05c8001007a12d44d489971346097403e814f043225540d180c5063900ce00080630066002c0614033817e02e4000803d013e0dd429a8032818703341ac80bf0172030a0aac0011341018e01b88b300c5052e0b884a50561) (q (ReplayFast.packedGroup 6 0x15c20f1c65908be194a095c4b302562b0a0f0c3a51586103c216857c83bf02d40598486826f04dc04641dd88b6116446341db83b6077434c80ff0e09077607d81010da1076e35e86ff01fa208a0ecc5b70b8e04042df41cf839e176407f85de839f03f407d86268387017c04680230181070625a84b883770fdc1f141b9812e08da0dbc1c9046506a60c683de834f02a406583ae834b0fc41a941a3834606942e081010b91069607e80fb0c51068e2dc85db01fe1782071c0e30ad1066e03f808304e608da0c7c46108be1972055c0ab09bd062612281b3013d061e11f81ab03e2027a0c2c1b9037612b20c1c4af097d011606c804515f1060619e8339147105e621484ac82eb29bc25e4173874a0ec20b1c3a502c505b61d283f902d72af41d8416987f2059e55f834a82cb035c2da416386960ec42b185b0823b0f9c25c4119823a005408c40e581ca15fa0b0c2fb00320bfa0afc3f70821057614382c682b70e940f383ae82b30a1409382aa82af079c1fc857f081d05560e4814a82a709cc24b415184da0b8a06dc57f0821032603f8a7c809b013404940478cea14fa002c0db008e001203bc1d103a60a2414f403f819200fc1a08076829f0fbc25c414d82f212e2002c2010009052e142829c829306840cd814187d612e209fc3f1069d04ee1f684b8825f045c08e80ef0539016e173805a814b0a0c15e400980121864052412b81aa02a2068c0d10009049606b840e824703841ce4121808a2bfa07ac04315fd03b60858a76811f0fc41f44065800229d202ac05500c901ae02a806a80ef01dc047405b80b60c0a074c5a30b21039e2d1856e81cb16a4281400f8b4a003a071c5390a51037629c850681af16142c140d58b0a15ca065c5850acd031e2cc8592818b16642a440c38b321622056c5ad0b1902ae2bd852e8153167c24f40a78b3a127a007c4c3001d029607480571601028e0428332813f01840f7409d8106086204dc0830429026625a82c480eb017403a409380fe026a048c07f0131023602f812a811712d416140898102058a03ec319000d01ee000894e80e300044a6406d8002252a034c0011291019e000894680c700044a2405980022502028c001127d00f6000893a806f000449a4033800224ca018c0011271007e0008942803701040688afe801b165429682b880130164578400795ea000e4598002800b01740384003836e126400181b7000200144a181fb000a06dc00380011286018425282e30011001e0008031128500160db800703f60012003c1b700c21294002800700130aac54881c103c9001e00682e2800b001415d800d036e126400084b51282001c171800905be210a004c001079e069a003c001128225244a780070836125c0044005836e1264000893f03f600040db8499127e03640308ae9036e126400689d105be0b8c4ec84b712b6031c00d89df000a277420d849713b60d4c246833d10f5006e00681b709320b8c000893f03020e4c25289d70916016c05684eb0b4213dc00d81c115220aaa00dc001093224fc06c806103ca01b44c2812d05d100360db800d0036007c018c1f701be018425282ab027601d200fc2bb000225240fc8001129e115425a875a803706dc24c80610002129449f81f7003e010400d401f836e12644ad8001127e276425b84a5003e26b414e803100860704023897313aa0d540b68299067e1bea018c1f700c2129400d400d801a06da00fc1f700c21294022801b83ca0aaa006c23f0882154a005c1ab03a500161f080048013000425a893f12960aec22a81f2800f000449f81a704b62532002c4bb1105000e09089a28003000c57a80050002007c00140058006000424c8005000e05cc577800904ca156c0a0820c80130004001800700760014040824b00c22b7425a82db032203041bc82a70012261c0c389ea800b000c00082a70932002436183cf00c50006019800b010a001c00480a30006000425a8997133600144cc824705b6086416e802d00360cd2002c0070002266c4cb800b1342002405580a3000600f402a84a1001a029c050844309922c1c39680f515de001428983111349003600480a3000612d4127837705b6120c16e848901cd002e01980070012028c001800100aa12d44cb899b0016020c2f282470432086c16d81a31609002e00089a30012028c00184b500c6266412782db05ba039c05484890a2a120c240857b06e610cc2a189a5029a2682004c003001600340048007003f007c01d400d801a000a004c0330016001c001800100aa12844cb89a10012029c050844306d610d431086090ff5002e001800b001b00dc57a80d68017000c00584b504960b6c0308055001a020456e816901ca0644060835900a202b403d807d0061014602a84e709d616942d084d709ee1bb400182a7000201545818224801b000c00582a7093200044d183931302001c4cd800d0e61002e252800b006e05c415640378196000c00082588017002c019c1711591002e00089a3132e002c006c36506b603144d3400b8002268c03e800300aa02b43fd84eb099a2662003caf50007000402a84b50066000c4ce89e1056a02040b8816901ae00ac07280ed000e27cc19a833313e202fc1ac837706de0dd419b800d099627dc03d8187011202b2003c00100060ad44ce84b5010205a40768977025e) (ReplayFast.packedGroup 6 0x19fc32783cd0842199c2598301077e029c063807d0d09008603485cd0c0202f4058805f00ba0084008844b0156193c1cf8a5f144e0c4c52d83db05f901a630080bd0162017c02e844b0c9e0e7c0558a5f144e0c4c09a8a5b00d2291a055c601089602f4058839f0c9e11243408021002202ac18082fd07a2199a192cac103a904de0758136864709c413380c08643072414e431f83922a5a18ec3a701fa0ec42828ac4863708ec11c826701390c5609482ac862312a4155430b87560bba184c1ab158d05e6142817884cb0164132803283430bdc0d0423d810a0c2204dc23d013509962f28265043e0142184c2ed005d0ade123809c80d70adc03543078a36000a182c3bb09560a7a181c08d0559049e0938ac70556092e125809e85ff0a1425642fb8416151217bc0b305b50bae083802e85d30a24145802e85cb0a3c17242e7879212b2172c291005d0b7e342867b07ea19b216ec3a907fa2b0a0d2c09703490b561fb874085a70acc3a5426984d21b641fe86d485a31b7c1fa86d6859f0fe41fb879a859b03bc07884ac858f02d40d042c585220aa2161c2cb04010af602f82db055d0ae61d383a511d10ad61d2879a838b071414e4149885205220e2c1c5039600ba153c3ab02f10a660df8732852729c4120427b957e130213ac04f00150946128845708ba1164404417582ea1042137c3f707f223a2134c3f707f21b4a131c87f05661b6a130c88b05661baa12fc2b30dd109761ba854482af055c552425b87f2084a12cc4af1131003e007853b05ed094e129835684af0234157425584aa20bc1fa882884ab0fe41fb882484a70cac1cf41d7815e068202bc05703ad06ee1d381ba84a30944231845f100d09464928467102508ae1fb822a849f06fc393424d87fa23aa124c4b5051a12b2121c0ff076108361fc84bc840f108c239820681af09dc17140d581ae035406584b1074a0fe41064217842e0a6a120c2410485091614682d70131090e121846708ca1fba121c80708d22312120c45b08b211743f6404b8096024a105c36f041508fe1d383a511cd08b61b7839e84570fe4473422988e62402112c01903a908861d5802e84330fc40e0408981e6022210bc49d07610856070839e842712bc23884bc8423238423888da841f11bc23988dc841b0ebc1e1830d081d06ee0dd8aa9075d082e1bb8496841311b446f4207860210da102c3f9082105ce17a8aa4818b04040628172840311c40c141ff84e60b8a0d9c1b3048a02720fdc45708b21c320f9c45708b2245a0f1c45708b2235a0a3c1471072115c41d414788be116441f407d895e01f203ac14700e900e61f880388003000454a40d1887e078a020c04101a107c625582ac83bb07740f8846108be23120f8c1dd124a119446541dd88ae07720f7c81b1122040438041638202058a0a4c42b005d01d606c807481bf037c0a441e988fe02fc24041e38942129c0fc81b5047e027a055c05f01560c3c1888a5c83b30fb41dd4131874e0eba062c1e70afe1052055c05f00ba28941868a2880fb11c421b406b94e60142034c3b903c9015603e80688073025c1ab400d80720034055806b089603140f5805503f60acc31a83870c5901561eb83db00d61124055806100be0ab40f1828100aa197c333867f0d020e94098405587ae0f6c01c80ab00d6112c22483870cc61a2c34881d900aa0bd4210858b019b0a6421840c58c8a0e1c324406b801a033406283db00d5078e1eb83db015600e4030805f03d60ab431686270c560a041c383a50c6a111431786330263108409540cd825a03160f581e880d702ac01c85bb0c0217dc1eb806b0c0617ec30382f5074a07c456140ab8be6112c0f1400d826200e402e800d07a20f6c2e685c3070203142e283ed088a07bc0f9400d807204c40ff8143001900d61d28ac2801b003401c8021002200d417e81f680ab1a4433583a5158615ac0b94035801a04c42e1864f0c960f5c55b864c801b04c416e8039015600d40668055001a13720ffc5bb03f7112c06285c2815704c405585c30c9606342ee810103d61892055c131007207ec05580c483f70f5c0fd80bd00ba0084008840905fa28ca0fdc039017a01741868409146904c605e806100be0ab42558131080e0f320fbc1f706220c4c52441f780ba287c1868a1c826304b41ef805f00c20abc1648039017a0f4420481310c9e19340b3865a83b3035c208413183b2017c02e8311061a28ac51981310772288a0f9c067097101ae224844500d50796010801105f9076602f805d146a04cc53040c58b9a0e1c2ea406b8be60e1c3094039807202f4203403980ba01c401c812d00be01ac05880bd073a023c25c406b94c604cc51b4039807201ac1eb85cd0bae12bc207857d14de12f423885d50157112c2dd406b807202f4204806b089610cc06283db0b7501ae21980bd017602c4030839f090a2994534843514d500e601c85d3088a079201cc0bd017602c4030805f00ba008400883db07ae10240ec839f146e29a415782ad051a0bf416d8a6705ba00e418782b9015601aa0ecc44b088a181a0bac1750af9049626081250b69073e0e781d883e315ac1d741ef8ba6170c18085ca83d7018402f8285055907a62dd85ef056617a20f2c5d508be173a062c5f30c0e031418085fa818b17ec2fb8603074a0bd45618315018a)))) (q (q (ReplayFast.packedGroup 6 0x8dc5798047056d012e117802115820edc25c8af3000500860cb804b0042112c22280b105c5012e010844b050e02cc01082730336071c0e681ff032a050c082829f0956129425481b70972012c07a823706920bba059cac1050a04d409c82ac81170d5c2a240198056006408b404381660672010c043053a1294045802107bd022e021828680bb022c1a383631151010e021805d05460f7c20e81ab039a0a2c21e844105b204dc08b8ac905990a2e02e82a3032e0a2a16cc29f0583129425c428b85c60a2c1ef841d07aa12e2145c43f00762b041668048832f0a8c1ef82e1083a12e425281d306d104be22b82c081eb058425c834d046d0176226804385b206640cb82e901ea112416c819705d206640218019002a004c173805c8087010c0488117025e0a2c07883a103fa12b418fc26505c50ba616c829f05cf129401042d987be0a8e0a18ac0850f050c151412180da018c1868066822b048457f81150545011e0408287156a0ba40234279863e0b9a0d5c14b050a09e2058c14b050a0b640d580b085d312a421482e885cf23b448f83fd05cd0c7e137833305cd0b0622c87c283a70a7414f804f1505072614281270296074c0fa80b0808f0ed4256404384da011c18f81c9008604ba14dc1f5087e092a020c45f1119001602080050475091e3e0845f0f99073e01c81cf0349087e1c388be84070e5454041b78582091a024c285043d006e0238115063e09b400d40438092010c14d82028037072411a81b306420724101801b15fe06dc059835285d310ac1744331873e0d42191c3a90b35093622b8920845708ac126430f90ba0fd442b404b80960d2a0e2c29d0546043c0e2401d838a007414f42f3809608d2175c1c505d300bc14f42e585e6231a079c0f305c506ae0d5809e85630b3408b404b809608da111c02d0032074a0dac2230369093612688fc85030a140a58135055109e609a80b084ab1164397424f849e1d020adc15b0b5d02c61568285011a03ac14f402f822a00ba04cc28d01620262017c109005d053e16583f904f503b61428ac101da0a72045c34707ee0ff444b4089851a053c045809903120224158423d85661a82086c10d158105f6566817c837f1ce40df8720801b00341a24239801a0b92110c00d066907de006833c83e300341104149801a05220f5c00d066107960068322820b003408241cf801a08f20e2c00d05d1032600680c881e7003413c40ed801a03b2060c00d018100be006802e81c7292452783c1148902c607982aa80fb0e9c07f80e3048501a6034845f08ce1faa034c2811159017e04b823880bb00340e2401d801a043c175401181d60232006c05d03d6095400683d3003a0044326400d801a017c03e405d80ba0ef403e405d8fe6008620e84b8803b1fcc0a0401183ca0044010801d0236073c058805c804301a400683d7004102c6058841f0339017e1f9805e80bb01740fb8a51149a0c3c5104069832e01a2030c0970475017e030805f03e20f32034c05f00c207c4034425587b20f4403e400f884a003a123c24706a501e612a83651055015e03c805686d30a14155436781aa16d412d425f922e23c41fc892880b720ec12f8888808f0724151403f80b6011c01f4365906a0ff4413424d849a24621b1c3f707ea227214cc2990e950d861d483f502550d7e559815e846701fc11942e5816e0b9438e833086730ce436781010d750d763c2845f0f110d661ac876a86b70d6c37484590ddd0d6e22f84570dcd0a6e0fc81b30465038e071829a86b31d1415986aa80df0b2c0374353894a12ac04e420d8962083202dc35d00b509965778264869709cc11a406b896a01aa1a3c89511460fe444f404d81a601321a2c04f157104fe20783e306fa0c6409f412587f20492007c421084e003a122c3dd011908761fe80708227108421b4087810e087452040d1896a0a3416b80d10489039656280e502250d0e063814a82172b040a5810b0015089e165834a810f021c10e8a55044e29621a0c0170052045a0a4c10f020e0522110c0f1044105d61fb8174867f00a400a81d2845324141148902824f049c0a5433d850a0a7415581cd025200ba19dc285158d0ce607e870301f6208207ec0fd01fe1bf219ac08506ea0302199c3f511f50b9e47f826f1221088e25582aa81df0c0421d40d185520aac17180d105ce03ca049c29d054603bc024817b01260fb408b41b5836a027a0c2c13d0119016e186805a813b061404e40df85c2037a10fc29d1582013c08b421d843e088c10e8a42843f28fc10f8a5686630b94155418183022932197c32f14a60cfc51e432f86820ce451d425989620962196c3dd07ae1012194c07f010608e20aec32902ba285c10e8a1a82bb087c1118a2e8103020c040815c86532864516822714610c9e09e82aa85a3117c23088ba84d309a416886e2854b110c15284ac86270c1c176800286132a941d28aa685bf2ac45598412857b2b74018428188c6117c3f44249806e12e2079c0f3011904d60e8800b024f0a14027829e82270fd4208410585d200bc082829e818f0a141848126817b044c56040bb85b20b8a055c0c70b6501a605d806100d2092415e40a7874a0f0a03ec00d0043008416f83f907ee1992034c06100be12a41564021801a0fcc300806100be008422582ad0d06112425582810d02) (q (ReplayFast.packedGroup 6 0x12e04e802f008600fc222804b0ef21d0c3c787b70f7a0bd421084af024e1ea2025c1ff05921114025874b0e8e12bc044c2d504f5012e0ff82c9088a012c3c1877d095e09ec1fb8776809707fc164844500960bd4066857f0b5e10541be815308d611643e7815f03061eb2025c7990f2612bc025827a8083117c3e8402f808202f40174041813a010c01f804101ae04d422283d1021e02fc04482c902a902fe01f83d1088a010406b810f026a02fc39b873f029e1cd205fc03f07a2111408780bf0d4a0acc3b240bf817e0acc3b687610e9a03843b340bf8d5a1a7c35380cb08420a0c1914041888a0f4401f8099008202fc3de404187a207fc164810f02aa1de43a1879d0f6e1d543d4842105060ff40204155859e09ea087c4af09621e8206bc10f0ee10186350876105661ce2021c03f0085017e04b84b900c2017c1338af301ad043e16986b2820f1ab4159874681e70a1408380f305420cfc046c30315aa02341554107850a052c560810f020e002c181414d88be1eea09ac6a90e860acc3b440f386820046008824b01d5004600882aa809b01341cd40bf8ebe1f2c3d987a70e9603843c140a1888a03cc05f80a0825f11643dc409d807e0272050c1b5055d00a6014828f025d01ae0fa81f900d501061d4812a807f112c1288041007e023e22481e903ba09b40a880a10972032404a808e82670a4418a40c9846e08ec0d680c882630b1412b412f830a0aaa020c12f0896015402082b3028d04be225803f06b5049e1d381a702620a542b280c3086100fe1ee803e823b0a3416b83268227056c106403f889600fa05acaa503ce032a01fc3d708be112405a8055007e0bd4458889b114e207445b8421096610bc07a80cb8afe081201fc44907b600fc46840b587ae117c05a844900aa032c476891b10660e942598aa5084202a2065c05507b602d422481130842116408e84af024e207444d83a50195049e47c8125895e0c041fc8308823b108442088fb074a12cc065411391ea04740f3857f040a24ba065caa50153159406580c3015102d61ed80ad88be1164470403f91ca233401f83f9157500fe46e88e5095e02b405a803f022502a621882950151048e1c08156823b23d455288dc81c30a0c070411788b21aba075c2ad01d60c0a085c055021503362c381e7075e0ecc24d80cc820b1e0417a879681e308e416d403b850a01240e980f1055a0aac0f68441087e0a9425a803b05ee09fa060c105065102ee06081e501750066142829d038e2b0400c81d303ee045656a82ac8223041c0e7409985ae0262082c02500260752023c013008d010622c804081eb079c29385870862085c14b83ad0b3501ae041823280b301ac02c402d805a0892070c42106c1037e57a80de818f01540634089896a022202bc17f00ad02ce2588124816302cc05840d9876604c407e83390d2d035e0d983530551034e1f78015022205f2064c2d7056d028613680a0816b23744668301112502ce23284670e4502c639584690f09028e02a8342813b119c12a409383f61c2a033c06708c222fa048c46308be1caa045c3a7056901de03b87c3010f11843c2407788ca0d7202ac44b02aa094200dc055003501b61c1821e80cf245c23288c08037245c2318800802f005c00d406380c6118c233888880c71f9c22f87e280ab119c22f8802802f005c22f86b4809b08b41aa403f807e083c108403f91ca0824471403382ba04cc043402f800e067a00dc6b9002f118c23386e8800f022c25280070c2e0a7a003c04d03260134560814b011601dc0fe800704e60b8414040078296005c026808b158201dc083812703fa00bc10d81c70462001c0d88af5060d001e019801b05da001a00dc06709420ef4031830b007e006c036402f805e088c28d8054811701340a68ac080ef05dc18f401d838a071c0e6801c80bb0b9446b404d802e0134252829f053a0f5c1e8834103a60aac15681f504961104170803a80a712dc00183130115013600b83d707a2052c5608127050a0d0415881d306220a6c156404b8f1e0fdc3c64047804e0bf403f8085015e02e41984043825e091a017c0bf016a09f2010c32f0302292a00bc0170326005c0c680bd07bd006e1cd832b0429005e01083db002e036408a40178042005c1f3801b05820a7200dc0170042010c01780d704ee072c00d81990122012a017c01b004200bc0218017003600841f383050a3e011c171804b84ca0472023c2230406028c02a811c802f005c14e84a5004204ec00d8240802f010c225804300360cfc02380210096101402e8071002d012e0178121002f012c00b81af076a01da025c3db0391011e222802107b612541718a9d030a048c56a8ac90275010e00d8250805f014c1dc8076803700841ec802100360a7414484a509562a5c1ed831b005e08d4021809c805f0a7425283db04e2024c25c401b80420f64017802107b6006c139819d01c2077c24b401b805e00841ed801b089900be01083d9009600840e381cd010a0bac176804704e608bc5608271038e0214017804d07360edc25c806700c601b412e830d00ba01c2026c3ed04a5012e02580b1038e0084023811d05c61294579829f00fe013417c802e8163012c0e3802101620f9c08e82e303822bcc06982b705e6107c1a740b18096011e0e3802107b60b8c0218a9d0192) (ReplayFast.packedGroup 6 0x1e402d807900120144168802500ce112401288af00da118446188b9117a0fd40f0405180120b44012800900ce11241fc80250012015c03d80511155016e48b88f1115a231c02e88d7024624a202bc06d070a223a004c06107ba0022007c1010761002603080250012245c47888ad07b6112403488d68013009402d805700c206341ed8449025a00940078831114a24644678913110a0e94004821910cd0026180847109620b0c16585af0b620afc07380e900de02941e3800901dd003e012806107b6112419b800f08ae249a007c025096201ec40d86550ca222ac448847104b60e940b681130b5e03e40818297001d01ee1fc8025070e01441264057804a01840968079089201ec48b88f111ae22b441d870d12460e9408080c509660c041d8837f0712157c2b4842d01ba0f1c02b816e80f7009403d8081915e246438788f3107a23641c380c480f701f403d805a80fb07cc48a407b80f622440f7816c80f70fe41c3805111a61c24062883680f30f6c0304069925200d4491405b88ae23ba029c02500b61184029406180c2009402d845706b6051c159888680c3023c00bc01700c201a401283dd06b101a603080170326005c1ec83dd004a076c08c8075083a0922032c6d110fa0acc411406188960942021c0ab040d00ae257827a803703542da8226802f005c00d80250ef5005e00d80250f6a018400b801b005600943e1844507ae1e7c39584690085018e41e8823006a20da021c7c50e8a1efc3c287ab00861e44045810f01960c0416e830902da033c07382f10202160409f86f6806b0fe401a406180360242007c00f0b35014620781650425006e00b83d7089600ac00d844b00d2112c012844900a2248c478892904be235c01ac03501ce16041024051804a118c40587f1100a0d9c3fa402b87b6005a00fc2631059005600a802b025203c40f54017804a007c028801680b3098441e40538d92207c159887880a300942258358807b20c444282b30dc1005e0318017056600f2025c10102d9007e012801f088a1124018403d8fa6118c41d403181221f0a00fc01f04a2112c0e8401f80960634128844b009601d400f80df007a0a4a00fc2510096112c01280d10f6a0b8c020849104d606442258075004a29c42528003003e01ec04d82ab044208a4028817100e200c41fb82bb10d5012e02983db07ae09442258025027a0164164804a80b3112c45080a080a70944029844b01a2009437b87570d561e4418e87aa80a7094422580b10896014c09d851700ea00f602c803c80a7145c171403f8e1e00fc41e404b8f8a1d1437b87b50f3e058c3c840438f8a0fdc3d540418f82116c3c2403f8202236201bc22b00f209a438780fb0e1e21ac48c890501ca23ca017c039034a0bc418c81ba804b00fc0178025002602dc01b8041050a010c222809f055a04e419282a0808300fc01784670182179a01bc02f016e008c01b82850102001c02083d3048a0b6c1554041800e075a01bc02f007e004c01380230bd616f415985f100960f4c122819307b217f408c81a30bea0bf42fc82f50832038a017c02f07b20f4c1ee803f0086111401b8011850a03cc5608011038e052a01bc02f07a600fc02184450082022c1ee803700a6018404480d705ea108408783af024e157c39f842d05b900de1ec83dd01a201f41398193033201d420c841d0972046405d82bd006e082c08b806501f901f61e9844507b201f40c9809c80fb06fc3bb86a10e721d3c141807c813b0bd406c85650abe030c216809d084210c423382990e4a0b74127409d88ce1cb2020c3d907a60f7401f80410f1a1cf43b9878b0f2603441d484210ea20a0c09583fd0f3100a606884b9012e017c18f81d505c200a2029c6a70ece0acc3a04041817e1cf2017c03f005e0104560814b013a014c560814b013a04341eb813906d20b24054845f123d02a6070845f11da229c13c8173096213542af409d888a029a029c09d008200bc0a580ed158203dc086803f07ae04e40a2836900a60b24054845f11ca0ae41d881e70afe09e420840a987ae0434196845f04de01c40bc83a302d6059c46640a78272014e142811506d10106017803f00a6010422283d7014e1e3c3db879d0e861de421084b3074a05cc17a80a8814f010401783d7088a014c01f80ad014e1ce43c187750efa0964065842101ea10bc06640a7805e014c020844507ae02b4096803f05ea029c39f874b024a1d1a053c2f5019a151c2b6858f016a1e9c3e583a5060212cc053842114da0c5c1e3843907f60e240de40ad807e02b205ac0db08b21e8a056c4590f29010601783d700a600fc0a6803f015a010422f8105016a1e92070c45f11a1036e1fc82f5019a036a029c3db005f00fc097803f00960274560814b038e073401783df00a6111400c80e108ca041c22c87ce820f03dc22c87af0f0e0b7c1be811081c31e643c9878d0f2a12bc239817480a70274025803f005e0f7c0038ac1029607340e381f1089a00ec0a482ff058e08540bb8af300a50226083876c809700bc01f8043009604d4222803f01c21ce43a380d70e7a119439d82f501121cf410c80d906be1d02044c4af0e6e1cd4165808881c3111401f814f017e038406b414f847a1d82070c2f501c20acc3b68421095e049c3b340e18d5a108425781270d4d02fe3b182b30d45))) (q (ReplayFast.packedGroup 5 0x12d4002800702b20cec0f682da800b0004006814b00120a1414f804f000601540128073000a0f4c22283d10ef600ec00581c7001e100c088400f82c20e6c090400d801200041428003054e003419d80ed021500360048001050a000c153800507a6002c00e819e801700940008055000611140184003801200041428055001a12d414f814b009e031c00283d3089a0f4400a804900060684154400383122b540c3800b000606e417d400d80120004051800900020154012800f07a20044006801914e20102006c00900020a1415683c90266015400b822300190046000800900aa003c1e88189002212e400c814b02f6061c11b40118002015413a80168013002422280110286003a008c00900020a1456080eb03da001400884b505b604dc15540118022050400d40118002006c560805501ee02f401280108037000402a80050012003c01d800507b2067a00bc14b000100463cf87b50f8a05b43c8400f95820002004c0010012015456080a702950026142805500222b04084808d0295001600380018002002401283d30f8a1e7c20e841900ea12e410e87aa8003003c00480250036003c0028009002e00943da83d707a21f143c8801f088a1f0c04380d1004a025c1f884b900be1eac5798003005a1ffc1fb8000803f11340ff82c90f56057c1d383f70afe00ac0f3883704861b92007c00f000a002400b8025003e0d643cf844507b61e4403b87b50ef61f0c1c38359012e0fc43e2815705e200e40c5804c803f00140d48005002e003c004844507b6077404c83ef012e017c06987ff0051003e0048025001e1ed41ac879f0ef61f141ed8791006a1efa007c009002e11340ff82c9005d00160048025000a007c1ac844507b60f5c3bd879f0f221ed43e2800f00c5007e0128009006e0f4400f87b4806f001400b81ff05920024017c0250f6a1e7c0b487c480370f5c1ac4005804a002400287b50036007e01283d703b61e443d5801f0f89006e1e88004801f012c37b4005804a002400287b50f861dec1c3879f06b20f6c040879107f212c405983a5081e0b242c080e7078a047c155828d0ed6006c3ab4005800a04741ed802500fa003c115830f11e61c3c01f80e51209003e208857f0126051c0f3802f047e003a017c1e311a900160048017004a02641ef81dd0276128c202803700e213d4022800503b100262258008803f015c0af400980120f4c028801f00120f5c029401f80a2005c00483d107ae009401e8065033e01641638215005e007a02bcab3156101460ee8017001209b40a88051012e0322028c26d02a20f5c0ce809501910026225800907ba0182004c009004a) (q (ReplayFast.packedGroup 2 0x1812001c007004a00042e880b9015e021403f80270046004c31886050896000c1e983d1073e198408d82fd06a203fc010865c8007000400980af004a17443028aff0cae112c3468687017202dc33481c30966000c09882c90d1e1a240218200800701fc041806b03ea07e4019861a800300040048003001a) (ReplayFast.packedGroup 1 0xc1ee8001004a00142258604800b000c00083db004a1a34023818e8007000401285d1000a191c00184490c090016159863100aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22393 : (runProg 6 (evenMask 217) (s22393,get4 s22393 0) p22393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h46 h54 h64 h79 h80 h91 h94 h99 h100 h109 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u91 Z3048 91) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s22393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5292 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1015 116),Z6628,(R u116 Z1015 116),(R u116 Z1015 116)⟩,Z2417,(R Z4162 u20 20)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5628 u109 109) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1235,(R (R Z2873 u117 117) u127 127),Z4654⟩,⟨⟨Z459,(R (R Z5823 u109 109) u114 114),Z459,Z459⟩,Z1773,Z3446,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R u7 Z719 7),Z6172,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2041,Z3760,(R (R Z5135 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5374 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u54 Z1080 54),Z6743,(R u54 Z1080 54),(R u54 Z1080 54)⟩,(R u57 Z2509 57),Z4244⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R Z1339 u94 94) u122 122),(R u121 Z2958 121),(R (R Z4756 u20 20) u100 100)⟩,⟨⟨(R Z514 u27 27),(R (R Z5853 u114 114) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1888,Z3547,(R (R Z5061 u20 20) u100 100)⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z6268 u99 99),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,(R Z2082 u100 100),Z3854,(R Z5160 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5416 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),Z6905,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u116 Z2646 116),(R Z4418 u127 127)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5735,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,Z1484,(R (R Z3234 u61 61) u64 64),Z4796⟩,⟨⟨(R u80 Z583 80),Z5988,(R u80 Z583 80),(R u80 Z583 80)⟩,Z1937,Z3645,(R (R Z5080 u20 20) u109 109)⟩,⟨⟨Z884,Z6408,Z884,Z884⟩,Z2207,Z3988,(R (R (R Z5179 u20 20) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5562 u109 109) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1206 u23 23),(R Z7275 u99 99),(R Z1206 u23 23),(R Z1206 u23 23)⟩,(R u62 (R u54 Z2786 54) 62),(R Z4568 u114 114)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5783 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u80 Z1640 80),Z3372,(R Z4883 u114 114)⟩,⟨⟨Z625,(R Z6076 u99 99),Z625,Z625⟩,(R u7 Z1987 7),Z3708,(R (R Z5115 u20 20) u100 100)⟩,⟨⟨(R (R (R Z942 u20 20) u23 23) u27 27),Z6500,(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,Z2310,Z4084,(R Z5234 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5300 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1041,(R Z6652 u99 99),Z1041,Z1041⟩,(R (R Z2452 u79 79) u127 127),(R Z4171 u20 20)⟩,⟨⟨Z267,(R Z5640 u114 114),Z267,Z267⟩,(R u121 Z1270 121),Z2878,(R (R Z4680 u114 114) u117 117)⟩,⟨⟨Z476,(R Z5829 u109 109),Z476,Z476⟩,Z1790,Z3488,(R Z5042 u114 114)⟩,⟨⟨(R u7 Z725 7),Z6200,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2048,Z3780,(R Z5145 u20 20)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5389 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u54 Z1089 54),Z6759,(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R u121 Z2547 121),Z4276⟩,⟨⟨(R u7 Z311 7),(R (R Z5692 u100 100) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u121 Z2962 121),(R Z4761 u20 20)⟩,⟨⟨(R u91 Z535 91),(R (R Z5861 u114 114) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1897,Z3570,(R Z5066 u20 20)⟩,⟨⟨(R u1 Z823 1),Z6292,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2095 57),Z3875,(R (R Z5165 u20 20) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5528 u100 100) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),(R Z7145 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u124 (R u116 Z2701 116) 124),Z4458⟩,⟨⟨(R u7 Z338 7),(R Z5743 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1553,Z3320,(R Z4853 u114 114)⟩,⟨⟨Z599,Z6008,Z599,Z599⟩,Z1959,Z3656,(R (R Z5084 u20 20) u117 117)⟩,⟨⟨Z901,Z6428,Z901,Z901⟩,(R u108 Z2219 108),Z4012,(R Z5184 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5573 u114 114) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1215,(R Z7824 u99 99),Z1215,Z1215⟩,(R u62 (R u54 Z2792 54) 62),(R Z4600 u114 114)⟩,⟨⟨(R u1 Z398 1),(R Z5793 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u1 Z1666 1),Z3384,(R Z4891 u114 114)⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z6100,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R u7 Z1995 7),Z3715,(R Z5120 u20 20)⟩,⟨⟨(R u91 Z952 91),Z6516,(R u91 Z952 91),(R u91 Z952 91)⟩,(R u126 Z2388 126),(R Z4126 u20 20),(R (R Z5252 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5306 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u23 23),Z6680,(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R Z4176 u20 20) u117 117)⟩,⟨⟨Z271,(R (R Z5666 u100 100) u114 114),Z271,Z271⟩,(R u121 (R u91 Z1277 91) 121),(R u116 Z2911 116),Z4698⟩,⟨⟨Z484,(R (R Z5836 u109 109) u127 127),Z484,Z484⟩,Z1825,Z3501,(R Z5047 u117 117)⟩,⟨⟨(R u80 Z798 80),Z6224,(R u80 Z798 80),(R u80 Z798 80)⟩,Z2055,Z3787,(R (R Z5151 u20 20) u114 114)⟩⟩,⟨⟨⟨Z35,(R Z5397 u114 114),Z35,Z35⟩,⟨Z1114,Z6818,Z1114,Z1114⟩,(R (R Z2584 u52 52) u58 58),(R Z4292 u114 114)⟩,⟨⟨(R u71 Z319 71),(R Z5699 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R u91 Z1393 91) u123 123),(R u57 Z3030 57),(R Z4765 u20 20)⟩,⟨⟨(R u28 Z549 28),(R (R Z5870 u117 117) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1921 u109 109) u117 117),Z3591,(R Z5070 u20 20)⟩,⟨⟨(R u65 Z847 65),Z6368,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3883,(R (R Z5169 u20 20) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5538 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,(R Z7153 u99 99),Z1177,Z1177⟩,(R u54 Z2723 54),(R (R Z4489 u100 100) u114 114)⟩,⟨⟨(R u71 Z361 71),Z5771,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1577 u23 23),Z3326,(R Z4862 u114 114)⟩,⟨⟨Z609,Z6032,Z609,Z609⟩,(R Z1973 u118 118),Z3666,(R Z5105 u20 20)⟩,⟨⟨(R Z912 u114 114),Z6452,(R Z912 u114 114),(R Z912 u114 114)⟩,(R u124 (R u108 Z2271 108) 124),(R Z4028 u114 114),(R (R Z5191 u20 20) u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5580 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1222,Z2830,(R Z4631 u109 109)⟩,⟨⟨(R u65 Z422 65),(R Z5804 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1712,Z3390,(R Z4902 u127 127)⟩,⟨⟨(R u80 Z679 80),Z6120,(R u80 Z679 80),(R u80 Z679 80)⟩,(R u71 Z2012 71),Z3721,(R (R Z5126 u20 20) u127 127)⟩,⟨⟨Z997,(R Z6576 u99 99),Z997,Z997⟩,(R u126 Z2394 126),(R Z4140 u20 20),(R Z5271 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5336 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1075 u117 117),Z6719,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u108 (R u80 Z2487 80) 108),(R Z4222 u109 109)⟩,⟨⟨Z294,(R Z5675 u100 100),Z294,Z294⟩,(R u28 Z1302 28),(R u57 Z2940 57),(R Z4745 u114 114)⟩,⟨⟨Z489,(R (R Z5842 u114 114) u127 127),Z489,Z489⟩,Z1871,Z3519,(R Z5055 u127 127)⟩,⟨⟨(R u80 Z804 80),Z6248,(R u80 Z804 80),(R u80 Z804 80)⟩,Z2072,Z3830,(R (R Z5156 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5404 u114 114) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6893,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z2637 u52 52),(R Z4392 u109 109)⟩,⟨⟨(R u71 Z326 71),(R Z5711 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u60 60),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z4781⟩,⟨⟨(R u108 Z576 108),Z5968,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1925,Z3620,(R (R Z5076 u20 20) u100 100)⟩,⟨⟨(R u65 Z854 65),Z6384,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u108 Z2177 108),Z3976,(R (R Z5174 u20 20) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5558 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1202,Z7227,Z1202,Z1202⟩,(R u62 (R u54 Z2777 54) 62),(R Z4502 u100 100)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5778 u114 114) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u91 Z1584 91),Z3352,(R Z4876 u109 109)⟩,⟨⟨Z620,Z6052,Z620,Z620⟩,Z1977,Z3691,(R Z5110 u20 20)⟩,⟨⟨(R Z916 u114 114),Z6472,(R Z916 u114 114),(R Z916 u114 114)⟩,(R u124 (R u108 Z2280 108) 124),Z4058,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5602 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1228,(R Z2849 u23 23),(R Z4640 u109 109)⟩,⟨⟨Z450,(R Z5811 u117 117),Z450,Z450⟩,Z1743,Z3427,Z4932⟩,⟨⟨(R u80 Z691 80),(R Z6144 u99 99),(R u80 Z691 80),(R u80 Z691 80)⟩,(R u71 Z2023 71),Z3752,(R (R Z5131 u20 20) u100 100)⟩,⟨⟨(R u116 Z1003 116),Z6600,(R u116 Z1003 116),(R u116 Z1003 116)⟩,Z2407,(R Z4152 u20 20),(R Z5284 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5295,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1017 u92 92),(R Z6632 u99 99),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2423,(R (R Z4166 u20 20) u114 114)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5631 u109 109) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u57 Z1242 57),(R (R Z2875 u117 117) u127 127),Z4662⟩,⟨⟨Z460,(R (R (R Z5824 u109 109) u114 114) u117 117),Z460,Z460⟩,Z1787,Z3452,(R Z5013 u109 109)⟩,⟨⟨(R u7 Z720 7),Z6180,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2042,Z3762,(R (R (R Z5137 u20 20) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5376 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z6745,Z1082,Z1082⟩,(R u57 Z2518 57),(R Z4252 u127 127)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z2959 121),(R Z4758 u20 20)⟩,⟨⟨Z515,(R Z5854 u114 114),Z515,Z515⟩,Z1893,Z3550,(R Z5062 u20 20)⟩,⟨⟨Z811,Z6272,Z811,Z811⟩,Z2083,Z3861,(R (R Z5161 u20 20) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5513 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1165 71),Z6906,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2665 u99 99) u123 123),(R Z4420 u127 127)⟩,⟨⟨Z334,(R Z5738 u114 114),Z334,Z334⟩,(R Z1495 u94 94),Z3317,(R Z4798 u127 127)⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z5996,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,Z1951,Z3649,(R Z5081 u20 20)⟩,⟨⟨(R Z885 u20 20),Z6416,(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z2210 u44 44),(R Z4002 u100 100),(R (R Z5180 u20 20) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5563 u109 109),Z141,Z141⟩,⟨(R (R Z1207 u20 20) u23 23),Z7284,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,(R u62 (R u54 Z2787 54) 62),Z4578⟩,⟨⟨(R u71 Z370 71),(R (R Z5785 u117 117) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3373,(R Z4888 u127 127)⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z6080,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,(R u7 Z1990 7),Z3710,(R Z5117 u20 20)⟩,⟨⟨(R (R Z943 u23 23) u27 27),Z6504,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,(R (R Z2316 u46 46) u61 61),(R Z4121 u20 20),(R Z5241 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5302 u114 114) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u23 23),Z6656,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z4173 u20 20) u117 117)⟩,⟨⟨Z268,(R (R Z5642 u114 114) u127 127),Z268,Z268⟩,(R u121 Z1271 121),(R u54 Z2882 54),(R Z4682 u114 114)⟩,⟨⟨Z480,(R (R Z5831 u109 109) u127 127),Z480,Z480⟩,Z1791,Z3491,(R (R Z5043 u114 114) u117 117)⟩,⟨⟨(R u80 Z795 80),(R Z6208 u99 99),(R u80 Z795 80),(R u80 Z795 80)⟩,Z2052,Z3782,(R Z5148 u20 20)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5390 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z6761,Z1103,Z1103⟩,(R u121 Z2548 121),Z4278⟩,⟨⟨(R u7 Z315 7),(R (R Z5693 u100 100) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u121 Z2963 121),(R (R Z4762 u20 20) u114 114)⟩,⟨⟨(R Z541 u79 79),(R Z5863 u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,Z1898,Z3581,(R (R Z5067 u20 20) u114 114)⟩,⟨⟨(R u65 Z840 65),Z6352,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2123 121),Z3880,(R (R (R Z5166 u20 20) u109 109) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5531 u100 100) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z7146,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u124 (R u116 Z2710 116) 124),(R Z4474 u100 100)⟩,⟨⟨(R u7 Z340 7),(R Z5747 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1557,Z3321,(R Z4855 u117 117)⟩,⟨⟨Z602,Z6012,Z602,Z602⟩,Z1963,Z3661,(R (R Z5087 u20 20) u127 127)⟩,⟨⟨Z904,Z6432,Z904,Z904⟩,(R u108 Z2222 108),Z4014,(R (R Z5186 u20 20) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5576 u114 114) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1217,Z7847,Z1217,Z1217⟩,Z2825,Z4610⟩,⟨⟨(R u65 Z415 65),(R Z5796 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u1 Z1672 1),Z3385,(R (R Z4893 u114 114) u127 127)⟩,⟨⟨Z652,Z6104,Z652,Z652⟩,(R u7 Z1996 7),Z3716,(R (R Z5121 u20 20) u114 114)⟩,⟨⟨(R u91 Z958 91),Z6524,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u126 Z2390 126),(R Z4128 u20 20),(R Z5255 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5307 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1071 u117 117),Z6688,(R Z1071 u117 117),(R Z1071 u117 117)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z4178 u20 20)⟩,⟨⟨Z287,(R Z5669 u100 100),Z287,Z287⟩,Z1288,Z2914,(R Z4706 u127 127)⟩,⟨⟨Z485,(R Z5838 u114 114),Z485,Z485⟩,Z1831,Z3503,Z5048⟩,⟨⟨(R u80 Z800 80),Z6232,(R u80 Z800 80),(R u80 Z800 80)⟩,Z2059,Z3789,(R Z5152 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5400,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),Z6860,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2613,Z4294⟩,⟨⟨(R u71 Z321 71),(R (R Z5702 u100 100) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 Z1406 28),(R u57 Z3032 57),(R (R Z4767 u20 20) u127 127)⟩,⟨⟨(R u28 Z554 28),Z5956,(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R Z1922 u109 109) u117 117),Z3609,(R (R Z5072 u20 20) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6372,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3884,(R (R (R Z5171 u20 20) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5541 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z7158,Z1182,Z1182⟩,(R u54 Z2729 54),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5774 u114 114),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R (R Z1578 u23 23) u27 27),Z3328,(R Z4868 u109 109)⟩,⟨⟨Z612,Z6036,Z612,Z612⟩,(R Z1974 u118 118),Z3668,(R (R Z5107 u20 20) u109 109)⟩,⟨⟨(R Z913 u114 114),Z6460,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u124 (R u108 Z2274 108) 124),Z4030,(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5581 u117 117),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1223,Z2836,(R Z4632 u109 109)⟩,⟨⟨(R u65 Z424 65),(R (R Z5806 u114 114) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1723,Z3422,(R Z4904 u20 20)⟩,⟨⟨(R u80 Z680 80),Z6124,(R u80 Z680 80),(R u80 Z680 80)⟩,(R u71 Z2013 71),Z3722,(R (R Z5128 u20 20) u100 100)⟩,⟨⟨Z999,Z6580,Z999,Z999⟩,Z2401,(R (R Z4142 u20 20) u100 100),(R Z5277 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5357 u100 100) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z6720,Z1076,Z1076⟩,(R u80 Z2489 80),(R Z4232 u114 114)⟩,⟨⟨Z295,(R Z5677 u100 100),Z295,Z295⟩,(R (R Z1313 u30 30) u58 58),(R u57 Z2945 57),(R Z4751 u20 20)⟩,⟨⟨Z490,Z5844,Z490,Z490⟩,Z1874,Z3521,(R Z5057 u20 20)⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z6252,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,(R Z2077 u100 100),Z3835,(R (R Z5157 u20 20) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5405 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6895,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2638 u52 52),(R Z4405 u117 117)⟩,⟨⟨(R u71 Z328 71),(R Z5719 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1461,Z3231,(R Z4791 u109 109)⟩,⟨⟨(R u80 Z577 80),Z5976,(R u80 Z577 80),(R u80 Z577 80)⟩,(R u54 Z1927 54),Z3632,(R Z5077 u20 20)⟩,⟨⟨(R u65 Z856 65),Z6392,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2187 u122 122),(R Z3978 u20 20),(R Z5175 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5559 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z7265 u99 99),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u71 Z366 71),(R Z5779 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1603 u79 79) u127 127),Z3353,(R (R Z4877 u109 109) u114 114)⟩,⟨⟨Z621,Z6056,Z621,Z621⟩,(R u7 Z1981 7),Z3694,(R (R Z5111 u20 20) u117 117)⟩,⟨⟨Z917,Z6476,Z917,Z917⟩,(R u124 (R u108 Z2284 108) 124),Z4060,(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5605,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1229,(R Z2850 u23 23),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨Z452,(R Z5815 u127 127),Z452,Z452⟩,(R (R Z1759 u100 100) u114 114),Z3428,Z4941⟩,⟨⟨Z696,Z6148,Z696,Z696⟩,(R Z2024 u99 99),Z3756,(R (R (R Z5132 u20 20) u100 100) u114 114)⟩,⟨⟨(R u116 Z1006 116),(R Z6604 u99 99),(R u116 Z1006 116),(R u116 Z1006 116)⟩,Z2408,(R Z4154 u20 20),(R Z5287 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5298 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z6636 u99 99),Z1023,Z1023⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z4168 u20 20) u114 114)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5632 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2876 u127 127),(R Z4670 u127 127)⟩,⟨⟨Z469,(R (R (R Z5827 u109 109) u114 114) u127 127),Z469,Z469⟩,Z1788,Z3454,(R Z5015 u114 114)⟩,⟨⟨(R u7 Z722 7),Z6188,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2044,Z3763,(R (R Z5142 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5382 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u54 Z1083 54),Z6756,(R u54 Z1083 54),(R u54 Z1083 54)⟩,(R u57 Z2521 57),(R Z4266 u100 100)⟩,⟨⟨(R u7 Z306 7),(R (R Z5687 u100 100) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 Z1378 91),(R u121 Z2960 121),(R Z4759 u20 20)⟩,⟨⟨(R Z519 u27 27),(R (R Z5857 u114 114) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,Z1894,Z3551,(R Z5064 u20 20)⟩,⟨⟨(R u1 Z814 1),Z6276,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z2086 57),Z3866,(R Z5162 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5517 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),Z7045,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u124 (R u116 Z2697 116) 124),Z4442⟩,⟨⟨(R u7 Z335 7),(R (R Z5739 u114 114) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1496 u94 94),Z3318,(R Z4822 u117 117)⟩,⟨⟨(R u108 Z587 108),Z6000,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1954,Z3651,(R (R Z5082 u20 20) u114 114)⟩,⟨⟨Z892,Z6420,Z892,Z892⟩,(R Z2212 u44 44),Z4006,(R (R (R Z5182 u20 20) u114 114) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5565 u109 109) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1208 u20 20),Z7624,(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4590 u109 109)⟩,⟨⟨Z387,(R Z5787 u127 127),Z387,Z387⟩,Z1659,Z3375,(R Z4889 u114 114)⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z6084,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,(R u7 Z1992 7),Z3712,(R Z5118 u20 20)⟩,⟨⟨(R u91 Z945 91),(R Z6508 u99 99),(R u91 Z945 91),(R u91 Z945 91)⟩,(R (R Z2318 u46 46) u61 61),(R Z4123 u20 20),(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5303 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u23 23),Z6664,(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z2454,(R (R Z4174 u20 20) u117 117)⟩,⟨⟨Z269,(R Z5647 u117 117),Z269,Z269⟩,(R u121 (R u91 Z1274 91) 121),Z2888,(R Z4684 u114 114)⟩,⟨⟨Z482,(R (R Z5832 u109 109) u117 117),Z482,Z482⟩,Z1819,Z3498,(R Z5044 u114 114)⟩,⟨⟨(R u80 Z796 80),Z6212,(R u80 Z796 80),(R u80 Z796 80)⟩,Z2053,Z3784,(R (R Z5149 u20 20) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5391 u109 109) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z6794,Z1105,Z1105⟩,(R (R Z2556 u114 114) u117 117),Z4286⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5695 u100 100) u114 114),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u121 Z2964 121) u122 122) u123 123),(R Z4763 u20 20)⟩,⟨⟨Z546,(R (R Z5865 u117 117) u127 127),Z546,Z546⟩,(R (R Z1918 u109 109) u117 117),Z3585,(R Z5068 u20 20)⟩,⟨⟨(R u65 Z843 65),Z6356,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2145,Z3881,(R (R Z5167 u20 20) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5534 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),Z7147,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R Z4478 u100 100)⟩,⟨⟨(R u7 Z341 7),Z5758,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1569,Z3322,Z4856⟩,⟨⟨Z603,Z6020,Z603,Z603⟩,Z1968,Z3663,(R Z5102 u20 20)⟩,⟨⟨Z907,Z6440,Z907,Z907⟩,(R (R Z2241 u99 99) u123 123),Z4022,(R (R Z5187 u20 20) u117 117)⟩⟩,⟨⟨⟨Z188,(R Z5577 u117 117),Z188,Z188⟩,Z1219,Z2826,(R Z4618 u127 127)⟩,⟨⟨(R u65 Z418 65),Z5799,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1692 65),Z3386,Z4895⟩,⟨⟨Z657,Z6108,Z657,Z657⟩,(R u7 Z1997 7),Z3718,(R Z5122 u20 20)⟩,⟨⟨(R u91 Z961 91),Z6532,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u126 Z2391 126),(R Z4134 u20 20),(R Z5262 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5309 u117 117) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1073 u117 117),Z6708,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z4200⟩,⟨⟨Z289,(R (R Z5672 u100 100) u109 109),Z289,Z289⟩,(R u28 Z1290 28),(R u116 Z2923 116),(R Z4707 u127 127)⟩,⟨⟨Z486,(R (R Z5839 u114 114) u117 117),Z486,Z486⟩,(R (R Z1839 u44 44) u52 52),Z3505,(R Z5050 u127 127)⟩,⟨⟨(R u80 Z801 80),Z6240,(R u80 Z801 80),(R u80 Z801 80)⟩,Z2070,Z3823,(R (R Z5153 u20 20) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5402 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6866 u99 99),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2632,Z4302⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 (R (R Z1415 u20 20) u27 27) 28),(R u126 (R u121 Z3157 121) 126),(R Z4778 u114 114)⟩,⟨⟨(R u28 Z560 28),Z5960,(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R Z1923 u109 109) u117 117),Z3610,(R Z5074 u20 20)⟩,⟨⟨(R u65 Z851 65),(R Z6376 u99 99),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u108 Z2166 108),Z3885,(R (R Z5172 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5551 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,Z7203,Z1197,Z1197⟩,Z2735,(R (R Z4491 u100 100) u114 114)⟩,⟨⟨(R u71 Z363 71),(R (R Z5775 u114 114) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1579 u23 23) u27 27),Z3341,Z4869⟩,⟨⟨Z615,Z6040,Z615,Z615⟩,(R Z1975 u118 118),Z3689,(R Z5108 u20 20)⟩,⟨⟨(R Z914 u114 114),Z6464,(R Z914 u114 114),(R Z914 u114 114)⟩,(R u108 Z2275 108),Z4038,Z5203⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z5583 u117 117) u127 127),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1224,Z2837,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨Z436,Z5808,Z436,Z436⟩,Z1726,Z3424,(R Z4907 u20 20)⟩,⟨⟨Z683,Z6128,Z683,Z683⟩,(R u71 Z2018 71),Z3733,(R (R Z5129 u20 20) u100 100)⟩,⟨⟨(R u116 Z1000 116),Z6584,(R u116 Z1000 116),(R u116 Z1000 116)⟩,Z2402,(R (R Z4144 u20 20) u100 100),(R Z5279 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5360 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z6740,Z1077,Z1077⟩,(R u108 (R u80 Z2493 80) 108),Z4236⟩,⟨⟨Z296,(R (R Z5679 u100 100) u127 127),Z296,Z296⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z2947 57),(R Z4752 u20 20)⟩,⟨⟨Z492,(R Z5847 u117 117),Z492,Z492⟩,Z1876,Z3545,(R Z5059 u20 20)⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z6260,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,(R Z2078 u100 100),Z3839,(R Z5158 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5407 u114 114) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),Z6896,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u116 Z2640 116),(R Z4407 u117 117)⟩,⟨⟨(R u71 Z329 71),(R (R Z5726 u109 109) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1469 u30 30) u61 61),(R (R Z3232 u61 61) u64 64),(R Z4793 u114 114)⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z5980,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,Z1928,Z3642,(R Z5078 u20 20)⟩,⟨⟨Z873,Z6400,Z873,Z873⟩,Z2189,(R Z3980 u20 20),(R (R Z5177 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5560 u109 109) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1204 u20 20) u23 23),Z7267,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4532 u114 114)⟩,⟨⟨(R u71 Z367 71),Z5780,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1606,Z3355,(R (R Z4879 u109 109) u117 117)⟩,⟨⟨Z623,Z6060,Z623,Z623⟩,(R u7 Z1984 7),Z3696,(R Z5112 u20 20)⟩,⟨⟨(R (R (R Z938 u20 20) u23 23) u27 27),Z6484,(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,(R u124 (R u108 Z2287 108) 124),(R Z4074 u100 100),Z5230⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5611 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1231,(R Z2851 u23 23),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨Z453,(R (R Z5817 u109 109) u114 114),Z453,Z453⟩,(R (R Z1762 u100 100) u114 114),Z3430,(R Z4944 u109 109)⟩,⟨⟨(R Z703 u94 94),Z6152,(R Z703 u94 94),(R Z703 u94 94)⟩,Z2030,Z3758,(R (R Z5133 u20 20) u100 100)⟩,⟨⟨(R u116 Z1009 116),Z6612,(R u116 Z1009 116),(R u116 Z1009 116)⟩,Z2413,(R Z4156 u20 20),(R (R Z5288 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5299 u114 114) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R Z6644 u99 99),Z1032,Z1032⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z4170 u20 20)⟩,⟨⟨Z247,(R (R Z5639 u114 114) u117 117),Z247,Z247⟩,(R u121 Z1268 121),(R (R Z2877 u117 117) u127 127),(R Z4676 u114 114)⟩,⟨⟨Z472,(R (R Z5828 u109 109) u117 117),Z472,Z472⟩,Z1789,Z3458,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u7 Z723 7),Z6192,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2047,Z3776,(R (R Z5144 u20 20) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5383,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z6757 u99 99),Z1088,Z1088⟩,(R u57 Z2522 57),Z4274⟩,⟨⟨(R u7 Z308 7),(R Z5690 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u91 Z1384 91),(R u121 Z2961 121),(R (R Z4760 u20 20) u109 109)⟩,⟨⟨(R u91 Z529 91),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u91 Z529 91),(R u91 Z529 91)⟩,Z1895,Z3564,(R (R Z5065 u20 20) u109 109)⟩,⟨⟨(R u1 Z817 1),Z6284,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 Z2089 57),Z3868,(R (R Z5164 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5524 u100 100) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),(R Z7046 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u116 Z2699 116),(R Z4448 u114 114)⟩,⟨⟨(R u7 Z337 7),(R Z5740 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1498 u94 94),Z3319,(R (R Z4841 u100 100) u109 109)⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z6004 u99 99),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,Z1957,Z3653,(R Z5083 u20 20)⟩,⟨⟨Z895,(R Z6424 u99 99),Z895,Z895⟩,(R Z2213 u44 44),Z4010,(R (R Z5183 u20 20) u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5566 u114 114),Z163,Z163⟩,⟨Z1210,Z7809,Z1210,Z1210⟩,(R u62 (R u54 Z2790 54) 62),Z4594⟩,⟨⟨(R u1 Z392 1),(R (R Z5790 u109 109) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u1 Z1663 1),Z3382,(R (R Z4890 u114 114) u117 117)⟩,⟨⟨(R Z650 u109 109),Z6092,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u7 Z1993 7),Z3713,(R (R Z5119 u20 20) u109 109)⟩,⟨⟨(R u91 Z948 91),Z6512,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u126 Z2386 126),(R Z4124 u20 20),Z5244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5304,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1047 u23 23),Z6672,(R Z1047 u23 23),(R Z1047 u23 23)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4175 u20 20) u117 117)⟩,⟨⟨Z270,(R (R Z5657 u100 100) u114 114),Z270,Z270⟩,(R u121 (R u91 Z1276 91) 121),(R u116 Z2910 116),(R (R Z4692 u114 114) u127 127)⟩,⟨⟨Z483,(R (R (R Z5834 u109 109) u117 117) u127 127),Z483,Z483⟩,Z1822,Z3500,(R (R Z5046 u114 114) u127 127)⟩,⟨⟨(R u80 Z797 80),Z6216,(R u80 Z797 80),(R u80 Z797 80)⟩,Z2054,Z3786,(R Z5150 u20 20)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5396 u109 109) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z6795,Z1108,Z1108⟩,(R u54 Z2579 54),(R Z4290 u114 114)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u57 Z3029 57),(R (R Z4764 u20 20) u117 117)⟩,⟨⟨Z548,(R Z5867 u127 127),Z548,Z548⟩,(R Z1919 u109 109),Z3586,(R (R Z5069 u20 20) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6360,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3882,(R (R (R Z5168 u20 20) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5537,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),Z7149,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u54 Z2722 54),(R Z4486 u100 100)⟩,⟨⟨(R u7 Z344 7),(R Z5768 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1574 u23 23) u27 27),Z3324,(R Z4860 u109 109)⟩,⟨⟨Z606,Z6028,Z606,Z606⟩,(R Z1971 u118 118),Z3665,(R (R Z5103 u20 20) u100 100)⟩,⟨⟨Z911,Z6448,Z911,Z911⟩,(R u108 Z2269 108),(R Z4026 u114 114),(R (R (R Z5189 u20 20) u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5578,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1221,Z2827,(R Z4630 u109 109)⟩,⟨⟨(R u65 Z421 65),(R (R Z5803 u114 114) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1706 u99 99),Z3388,(R Z4898 u117 117)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z6116,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R u71 Z2007 71),Z3719,(R (R Z5123 u20 20) u117 117)⟩,⟨⟨Z966,Z6572,Z966,Z966⟩,(R u126 Z2393 126),(R Z4138 u20 20),(R Z5264 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5311 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),Z6717,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u108 Z2485 108),(R Z4221 u109 109)⟩,⟨⟨Z293,(R Z5673 u100 100),Z293,Z293⟩,(R u28 Z1291 28),(R (R Z2928 u118 118) u128 128),(R Z4743 u109 109)⟩,⟨⟨Z488,(R Z5840 u114 114),Z488,Z488⟩,(R (R Z1842 u44 44) u52 52),Z3517,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u80 Z803 80),Z6244,(R u80 Z803 80),(R u80 Z803 80)⟩,Z2071,Z3824,(R Z5154 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5403 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6875,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R Z2634 u52 52),(R Z4390 u109 109)⟩,⟨⟨(R u71 Z325 71),(R (R Z5706 u100 100) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u60 60),(R u126 Z3198 126),(R Z4780 u117 117)⟩,⟨⟨(R u80 Z573 80),Z5964,(R u80 Z573 80),(R u80 Z573 80)⟩,Z1924,Z3613,(R Z5075 u20 20)⟩,⟨⟨(R u65 Z853 65),Z6380,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u108 Z2175 108),Z3974,(R Z5173 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5553 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1198,Z7204,Z1198,Z1198⟩,(R u62 (R u54 Z2774 54) 62),(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R u71 Z364 71),(R Z5776 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u91 Z1580 91),Z3351,(R Z4875 u127 127)⟩,⟨⟨Z618,Z6048,Z618,Z618⟩,(R Z1976 u118 118),Z3690,(R (R Z5109 u20 20) u114 114)⟩,⟨⟨(R Z915 u114 114),(R Z6468 u99 99),(R Z915 u114 114),(R Z915 u114 114)⟩,(R u124 (R u108 Z2278 108) 124),(R Z4046 u127 127),(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5585 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1226,Z2839,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z440,(R Z5810 u127 127),Z440,Z440⟩,Z1735,Z3425,(R (R Z4915 u20 20) u114 114)⟩,⟨⟨(R u80 Z689 80),Z6136,(R u80 Z689 80),(R u80 Z689 80)⟩,(R u71 Z2019 71),Z3735,(R (R (R Z5130 u20 20) u100 100) u109 109)⟩,⟨⟨Z1002,Z6592,Z1002,Z1002⟩,Z2404,(R Z4150 u20 20),(R Z5281 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5367 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R Z6741 u99 99),Z1079,Z1079⟩,(R u108 (R u80 Z2498 80) 108),(R Z4240 u117 117)⟩,⟨⟨Z297,(R (R Z5680 u100 100) u109 109),Z297,Z297⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4754 u20 20)⟩,⟨⟨Z493,(R Z5851 u127 127),Z493,Z493⟩,Z1879,Z3546,(R Z5060 u20 20)⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z6264,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,(R Z2081 u100 100),Z3840,(R (R Z5159 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5412 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),Z6903,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u116 Z2643 116),(R Z4408 u117 117)⟩,⟨⟨(R u71 Z332 71),(R Z5732 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1470 u30 30) u61 61),(R (R Z3233 u61 61) u64 64),(R Z4795 u117 117)⟩,⟨⟨(R u108 Z581 108),Z5984,(R u108 Z581 108),(R u108 Z581 108)⟩,Z1931,Z3644,(R Z5079 u20 20)⟩,⟨⟨Z882,Z6404,Z882,Z882⟩,Z2202,Z3986,(R (R Z5178 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5561 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z7273 u99 99),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R u62 (R u54 Z2783 54) 62),Z4562⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5782 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u28 Z1611 28),Z3357,(R (R Z4882 u109 109) u127 127)⟩,⟨⟨Z624,Z6068,Z624,Z624⟩,(R u7 Z1986 7),Z3707,(R (R Z5114 u20 20) u127 127)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z6492,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,(R u108 (R Z2290 u100 100) 108),Z4082,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5626 u109 109) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1233,(R (R Z2872 u117 117) u127 127),(R Z4650 u114 114)⟩,⟨⟨Z456,(R Z5820 u109 109),Z456,Z456⟩,(R (R Z1764 u100 100) u114 114),Z3443,(R Z4946 u114 114)⟩,⟨⟨(R u7 Z716 7),Z6168,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2035,Z3759,(R (R (R Z5134 u20 20) u100 100) u117 117)⟩,⟨⟨(R u116 Z1012 116),Z6620,(R u116 Z1012 116),(R u116 Z1012 116)⟩,Z2415,(R (R Z4160 u20 20) u109 109),(R (R Z5291 u109 109) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22393 ok22393)
