import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s27315 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 900819986669961270) (lf 12148056227) (lf 12148056227)) (node (lf 6375989323) (lf 137997836664840) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 91270471270436) (lf 2023635) (lf 2023635))) (node (node (lf 13490069641) (lf 1026943869403299936) (lf 13490069641) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 128657491050586) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769431) (lf 1130496975696117792) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 1071978764487606342) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 8486466127796380549144) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 981894678385999944) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123160269340878) (lf 1130522266477199422) (lf 123160269340878) (lf 123160269340878)) (lf 3375413)) (node (node (lf 972865490711117960) (lf 9150666019036560490540) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1613893) (lf 1035945570495938646) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 8781505937789120135176) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481))) (node (node (node (lf 1335431) (lf 1138814) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 9150548930943806783542) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1843401) (lf 1130507969470382092) (lf 1843401) (lf 1843401)) (node (lf 8121147447) (lf 130853024677926) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206988890263601156) (lf 774702704428941336) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (node (lf 103971162662587912732344344) (lf 1130534359360454692) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178765)) (node (node (lf 12147957909) (lf 8855473066865280729112) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 1117002667207360584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 1130525565817438282) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 12684796045) (lf 8855301945472603127860) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821732469624815622) (lf 9150666044325327929434) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 7453232280287582666764) (lf 16175177957) (lf 16175177957)) (lf 900803497418096664))) (node (node (node (lf 4630618117) (lf 1117002667811340360) (lf 4630618117) (lf 4630618117)) (node (lf 11812520072) (lf 123158187999296) (lf 11812520072) (lf 11812520072)) (node (lf 14698569875) (lf 137998641971220) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 8191327243009885143088) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 9150404799263056248856) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 963875879145603136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9150593986187843141784) (lf 1130507971483648042) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3277079)) (node (node (lf 819738705199775878) (lf 119858310889516) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12886466734) (lf 1080987063388209236) (lf 12886466734) (lf 12886466734)) (node (lf 130307497435301) (lf 8191029983444245594120) (lf 130307497435301) (lf 130307497435301)) (lf 3342667)) (node (node (lf 1318945) (lf 8265105214304626065460) (lf 1318945) (lf 1318945)) (node (lf 119310502109321) (lf 8855473108646722584676) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090855) (lf 9932685332) (lf 132507192090855) (lf 132507192090855)) (lf 1035922481624170540))) (node (node (node (lf 73735) (lf 136348502523988) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 14362001492) (lf 1417261) (lf 1417261)) (node (lf 135804653084887) (lf 1130534358420930582) (lf 135804653084887) (lf 135804653084887)) (node (lf 1941693) (lf 122060286967896) (lf 1941693) (lf 1941693))) (node (node (lf 9731940489) (lf 9150449835259330035736) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 963880277192114248) (lf 3691421747) (lf 3691421747)) (node (lf 794715) (lf 1130534360165761072) (lf 794715) (lf 794715)) (lf 3211559)) (node (node (lf 10330573011789929414664) (lf 1116987273641623596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1153027620231151792) (lf 136347898544212) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135255434215590) (lf 8191102041038283653128) (lf 135255434215590) (lf 135255434215590)) (lf 3539301)) (node (node (lf 2885984291) (lf 9150666023434607001652) (lf 2885984291) (lf 2885984291)) (node (lf 129206509461699) (lf 1130485978969063432) (lf 129206509461699) (lf 129206509461699)) (node (lf 17248952559) (lf 7010510430214329516058) (lf 17248952559) (lf 17248952559)) (lf 981884783653765174)))) (node (node (node (node (lf 286731) (lf 15436144742) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 8486403093894271664182) (lf 12148121765) (lf 12148121765)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 7969786163542802956324) (lf 2056371) (lf 2056371))) (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 125359358771296) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882073) (lf 1130507970812559392) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 12013723795) (lf 8855419023669752184856) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 1008916276150272072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338081) (lf 134703328313412) (lf 6510338081) (lf 6510338081)) (lf 3506485)) (node (node (lf 1270064574955216906) (lf 8412535051706494795828) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 97926681115941660810297348) (lf 8412724223781565628506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407546245291) (lf 972852292208869384) (lf 131407546245291) (lf 131407546245291)) (lf 3506553))) (node (node (node (lf 1597579) (lf 1008911878976176192) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 981884782781349942) (lf 12282355879) (lf 12282355879)) (node (lf 1843345) (lf 1130525561656688652) (lf 1843345) (lf 1843345)) (node (lf 7986798679) (lf 8781559997477323096102) (lf 7986798679) (lf 7986798679))) (node (node (lf 11610988677) (lf 8855211858086892765208) (lf 11610988677) (lf 11610988677)) (node (lf 12819226791) (lf 15704506474) (lf 12819226791) (lf 12819226791)) (node (lf 123709622509721) (lf 16845684774) (lf 123709622509721) (lf 123709622509721)) (lf 3293453)) (node (node (lf 1237015) (lf 7379508371979579588652) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1035945568885194836) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 1130534363252768862) (lf 15369789635) (lf 15369789635)) (lf 3342661)) (node (node (lf 103364428988556) (lf 8486403092794760036404) (lf 103364428988556) (lf 103364428988556)) (node (lf 48933166964805) (lf 8855464099248444571744) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 7969786150348663422988) (lf 15906676909) (lf 15906676909)) (lf 1026904284635267079))) (node (node (node (lf 9463472261) (lf 117657073008724) (lf 9463472261) (lf 9463472261)) (node (lf 58826892337187) (lf 131954281152576) (lf 58826892337187) (lf 58826892337187)) (node (lf 5973385237) (lf 1130488178931875862) (lf 5973385237) (lf 5973385237)) (node (lf 136905708437720) (lf 122058542137406) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695883) (lf 117657945423896) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 1080969471202066496) (lf 12953460911) (lf 12953460911)) (node (lf 6376087579) (lf 138000118366250) (lf 6376087579) (lf 6376087579)) (lf 3490073)) (node (node (lf 963870385950048390) (lf 7379562415175108132908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356162593) (lf 1080989262411497556) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 7231817306008113594376) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408215)) (node (node (lf 10625756950164884619280) (lf 8855419039062914973748) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829979639883) (lf 1080989263351119972) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058031) (lf 87970996813846) (lf 132507192058031) (lf 132507192058031)) (lf 12080021515))) (node (node (node (lf 1122439) (lf 1035945568885194759) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 15435874388) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568621101266) (lf 1130496975293464602) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1720444884563640382) (lf 8781532989073698357310) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805715081) (lf 8412616101106624823320) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 1080973869248577608) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 2007110) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 88520954929289) (lf 8265123224305089069100) (lf 88520954929289) (lf 88520954929289)) (node (lf 1153027620096835744) (lf 8634058128869695373398) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 8121016421) (lf 7453250292487068925960) (lf 8121016421) (lf 8121016421)) (lf 3457387)) (node (node (lf 12013838499) (lf 12214501430) (lf 12013838499) (lf 12013838499)) (node (lf 1663173) (lf 1130493675550572552) (lf 1663173) (lf 1663173)) (node (lf 1153054011731837104) (lf 118757591285786) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1116992772475125814)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15704342539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 1008906378532257846) (lf 15369412773) (lf 15369412773)) (node (lf 14966972619) (lf 1130488178260787212) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 96768163708966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155211) (lf 1080990363735162982) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 1130534359092019232) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 8486511163792654336024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 8634112164368642523208) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025179297) (lf 1130534361507938372) (lf 123710025179297) (lf 123710025179297)) (lf 3424567)) (node (node (lf 10805797013) (lf 123157382692916) (lf 10805797013) (lf 10805797013)) (node (lf 15369576645) (lf 1008926171754922074) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234498218) (lf 8191264170624869285896) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 1116998270033264704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 9150593966940080570422) (lf 11879637157) (lf 11879637157)) (node (lf 1080987069697294480) (lf 1130493676355878932) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712130775) (lf 7969786166841337839658) (lf 16712130775) (lf 16712130775))) (node (node (lf 253969) (lf 8264952076524132401176) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 900825484228100160) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 1130514568285077542) (lf 136904298930377) (lf 136904298930377)) (lf 3260687)) (node (node (lf 84023517438318590189256710) (lf 100067101294636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211743) (lf 1008926169741606996) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 666607516339306504) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 4228128799) (lf 981883680853753908) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 8855473106447699329120) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574827) (lf 909804095509413900) (lf 69826572574827) (lf 69826572574827)) (lf 1053925882802143243))) (node (node (node (lf 10000375941) (lf 123154631229524) (lf 10000375941) (lf 10000375941)) (node (lf 96218878664867) (lf 117661166649416) (lf 96218878664867) (lf 96218878664867)) (node (lf 1761367) (lf 1130496975025029142) (lf 1761367) (lf 1761367)) (node (lf 2105595) (lf 122058944790596) (lf 2105595) (lf 2105595))) (node (node (lf 927837190414745734) (lf 126454038577176) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16174686381) (lf 8265123235300205346880) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066907) (lf 1130534359763107882) (lf 122610245066907) (lf 122610245066907)) (lf 3293467)) (node (node (lf 48929945346069) (lf 8633977040986658373676) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691421873) (lf 1080990361923141716) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449927719) (lf 90169080578056) (lf 7449927719) (lf 7449927719)) (lf 3342681)) (node (node (lf 15100813465) (lf 9150593965840568942644) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233317385788735498) (lf 1080990362862747750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317913796782) (lf 104463671476246) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 98965375320116))) (node (node (node (lf 40133852209157) (lf 1008926172358901850) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 1032276) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108007568621101206) (lf 1130511268944838682) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 17249018049) (lf 7969903271426765963326) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319057) (lf 963853888913047576) (lf 1319057) (lf 1319057)) (node (lf 29140480991253) (lf 8265105225299742343240) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364418639) (lf 16443441240) (lf 69825364418639) (lf 69825364418639)) (lf 3375405)) (node (node (lf 119307817394325) (lf 8486511174787770613804) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033746499) (lf 8412724221582542372950) (lf 5033746499) (lf 5033746499)) (node (lf 8121016393) (lf 104462731952136) (lf 8121016393) (lf 8121016393)) (lf 3342703)) (node (node (lf 15235113123) (lf 125356540198966) (lf 15235113123) (lf 15235113123)) (node (lf 15906463885) (lf 1130496974085505032) (lf 15906463885) (lf 15906463885)) (node (lf 1666396739890462770) (lf 1071941381092065306) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 13422362635)))) (node (node (node (node (lf 1335429) (lf 16643981319) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1116992771199762486) (lf 1368103) (lf 1368103)) (node (lf 1843407) (lf 1130496974353940492) (lf 1843407) (lf 1843407)) (node (lf 2023543) (lf 11140644902) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 1117021359777448042) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (node (lf 53332287234073) (lf 16845668388) (lf 53332287234073) (lf 53332287234073)) (lf 3227913)) (node (node (lf 10268876947) (lf 8486529178191163850776) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220161190) (lf 8855491107652069310536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272225) (lf 138003608223814) (lf 15101272225) (lf 15101272225)) (lf 3408193)) (node (node (lf 12684845205) (lf 131953475846196) (lf 12684845205) (lf 12684845205)) (node (lf 1026930679425286276) (lf 1026940570264436826) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177963) (lf 8781343810401557757964) (lf 16175177963) (lf 16175177963)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 981894679258415176) (lf 2483101701) (lf 2483101701)) (node (lf 96768164659336) (lf 109964048269376) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698602707) (lf 16442884116) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 8191327239711350259754) (lf 16577650871) (lf 16577650871))) (node (node (lf 647199) (lf 9150395792063801491480) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 8486403099391829803072) (lf 62126769446957) (lf 62126769446957)) (node (lf 1117015867454570696) (lf 1130534359494672422) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3277077)) (node (node (lf 100615582834835) (lf 105564659515436) (lf 100615582834835) (lf 100615582834835)) (node (lf 11732417495893667069982) (lf 1117012562409111636) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1876069) (lf 82472499068936) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 6375596059) (lf 1080962874132299828) (lf 6375596059) (lf 6375596059)) (node (lf 4899512329) (lf 1053965466563592288) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324303) (lf 87970862596116) (lf 69826438324303) (lf 69826438324303)) (lf 11543863340))) (node (node (node (lf 13221666949) (lf 128649974677515) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 126457259802696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232641372183) (lf 1130507970141470742) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 14898937926) (lf 2105581) (lf 2105581))) (node (node (lf 3288473613) (lf 10201579544) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 8412724209487914467392) (lf 16174817457) (lf 16174817457)) (node (lf 1126021967331868826) (lf 138000521019440) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244321)) (node (node (lf 18143619751945) (lf 1008900880974118956) (lf 18143619751945) (lf 18143619751945)) (node (lf 141300197744801) (lf 1117021358502264916) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805726941351) (lf 7231871349203642138632) (lf 135805726941351) (lf 135805726941351)) (lf 3514795)) (node (node (lf 123708011454609) (lf 9150611980239078457396) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698504387) (lf 1117024657439916144) (lf 14698504387) (lf 14698504387)) (node (lf 1076488969238724782) (lf 122055857782806) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116991671687872523))) (node (node (node (lf 9740205143286557491204) (lf 1053962168901124186) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6936768500368374268044) (lf 14362329174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106603593) (lf 1130525562596212762) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 8781650082664010203198) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 1080947480969510936) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 8265123239698251857992) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245099727) (lf 16443621486) (lf 122610245099727) (lf 122610245099727)) (lf 3178801)) (node (node (lf 7969714099905612644488) (lf 8486529189186280128556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235326147) (lf 1008923972731666518) (lf 15235326147) (lf 15235326147)) (node (lf 8121098313) (lf 118756383326216) (lf 8121098313) (lf 8121098313)) (lf 3359091)) (node (node (lf 55528894341157) (lf 136351656640566) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906414733) (lf 1130507969201946632) (lf 15906414733) (lf 15906414733)) (node (lf 2007251) (lf 91270202834976) (lf 2007251) (lf 2007251)) (lf 14362435670))))) (node (node (node (node (node (lf 286725) (lf 15033524320) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 7896107283534492270646) (lf 15369281699) (lf 15369281699)) (node (lf 7449731147) (lf 1130514566271811592) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 93469494558756) (lf 2023603) (lf 2023603))) (node (node (lf 13490135177) (lf 1026943869671735392) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 131956025983066) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348761) (lf 1130500274231050272) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 8191327257303536304202) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 8855401009271242670104) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319459988) (lf 8486511190180933402696) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610177982670) (lf 1130525565012131902) (lf 122610177982670) (lf 122610177982670)) (lf 3391797)) (node (node (lf 1269787) (lf 1116987274044571692) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 9150666042126304673878) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545428901930) (lf 7969876220142187741192) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408249))) (node (node (node (lf 1597575) (lf 900825487650652224) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 8412697182392592056374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1974473) (lf 134699570216972) (lf 1974473) (lf 1974473)) (node (lf 8523800679) (lf 8191210143922015158310) (lf 8523800679) (lf 8523800679))) (node (node (lf 11611021453) (lf 7895981166252251250712) (lf 11611021453) (lf 11611021453)) (node (lf 11745452199) (lf 15436071014) (lf 11745452199) (lf 11745452199)) (node (lf 103972048106303450790821912) (lf 1130496976098770982) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3195149)) (node (node (lf 99516071190661) (lf 9150620972045170425880) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559221) (lf 981902372551442516) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 1130534361910591562) (lf 7181492323) (lf 7181492323)) (lf 3178821)) (node (node (lf 87971266199692) (lf 900818887158333492) (lf 87971266199692) (lf 87971266199692)) (node (lf 98531217821735768226848774) (lf 1080983765792981082) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974509) (lf 93467883945996) (lf 1974509) (lf 1974509)) (lf 83571944095768))) (node (node (node (lf 2483200005) (lf 1117002668079775816) (lf 2483200005) (lf 2483200005)) (node (lf 11812503688) (lf 125357211287616) (lf 11812503688) (lf 11812503688)) (node (lf 48933972369429) (lf 1130514567077117972) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284696) (lf 8781650074967428808752) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1433745) (lf 105563317338136) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333678096) (lf 1008911876090396736) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1117015867454455960) (lf 1103489672254357546) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3293463)) (node (node (lf 963853893275631750) (lf 123156845821996) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565935550638) (lf 1117015860944044116) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099008066820260036) (lf 6125012661583527231496) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391829)) (node (node (lf 35736342700049) (lf 963869284760207412) (lf 35736342700049) (lf 35736342700049)) (node (lf 14564270217) (lf 9150621013826612281444) (lf 14564270217) (lf 14564270217)) (node (lf 132507192090831) (lf 118757188632596) (lf 132507192090831) (lf 132507192090831)) (lf 1053936880133685292))) (node (node (node (lf 188423) (lf 981902375571374166) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 14630469716) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881943) (lf 1130491477735243802) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153058959936815292) (lf 130856380121176) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10805715085) (lf 900803493995544600) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 1008916274136907848) (lf 12282405043) (lf 12282405043)) (node (lf 745557) (lf 16443228222) (lf 745557) (lf 745557)) (lf 3227943)) (node (node (lf 88520954929301) (lf 94566456393772) (lf 88520954929301) (lf 88520954929301)) (node (lf 1153027620231151776) (lf 8265123247394833252438) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 135255904018598) (lf 8781397851398063046664) (lf 135255904018598) (lf 135255904018598)) (lf 3309929)) (node (node (lf 2886000675) (lf 1080962875072053300) (lf 2886000675) (lf 2886000675)) (node (lf 129207314800843) (lf 1130488177992351752) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194289) (lf 8781415875692177211418) (lf 16175194289) (lf 16175194289)) (lf 1008906381149601846)))) (node (node (node (node (lf 286739) (lf 15435874315) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 9150485880549023481910) (lf 11611185285) (lf 11611185285)) (node (lf 1695947) (lf 1130534357481406472) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 104464611000356) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 123154631475296) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 137999447277600) (lf 53332287332425) (lf 53332287332425)) (lf 3449251)) (node (node (lf 14161207443) (lf 9150566928849641881624) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8486529204579442917448) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018337) (lf 1103500669115629636) (lf 53332690018337) (lf 53332690018337)) (lf 3522869)) (node (node (lf 10404368998033136959498) (lf 8855256909476329340980) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13490495683) (lf 8486511200076538052698) (lf 13490495683) (lf 13490495683)) (node (lf 131407411962027) (lf 999873890375745544) (lf 131407411962027) (lf 131407411962027)) (lf 3539321))) (node (node (node (lf 1335443) (lf 1035933476472012864) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 8412724203990356328502) (lf 15503581351) (lf 15503581351)) (node (lf 1974417) (lf 1130534357749841932) (lf 1974417) (lf 1974417)) (node (lf 7986798647) (lf 8191327237512327004198) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155205) (lf 9150359763266782461976) (lf 1155205) (lf 1155205)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (node (lf 136903762043081) (lf 1130507971215212582) (lf 136903762043081) (lf 136903762043081)) (lf 3162383)) (node (node (lf 47832447000599) (lf 8043591158634331406380) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548469) (lf 1080981565829988436) (lf 1548469) (lf 1548469)) (node (lf 15369789603) (lf 5903588682303826657288) (lf 15369789603) (lf 15369789603)) (lf 3162439)) (node (node (lf 103364831641740) (lf 8855337974269622157364) (lf 103364831641740) (lf 103364831641740)) (node (lf 4899528773) (lf 9150612004428334268512) (lf 4899528773) (lf 4899528773)) (node (lf 1941677) (lf 104463000387596) (lf 1941677) (lf 1941677)) (lf 1026904284635267083))) (node (node (node (lf 10000343173) (lf 119855827861588) (lf 10000343173) (lf 10000343173)) (node (lf 10994466657705893576714) (lf 136352327729216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933972254741) (lf 1130491477466808342) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200461528) (lf 130854635290686) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1433735) (lf 119856968712216) (lf 1433735) (lf 1433735)) (node (lf 16174686383) (lf 1116998268757901376) (lf 16174686383) (lf 16174686383)) (node (lf 6107586635) (lf 1130514568553513002) (lf 6107586635) (lf 6107586635)) (lf 3195163)) (node (node (lf 1253401) (lf 864785692092792876) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 1117018059967332436) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820014244) (lf 8191047997842755108872) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490135)) (node (node (lf 87046201075363972919787536) (lf 981883683269722164) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979607107) (lf 1117018060370149476) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411994831) (lf 7969714098252183502870) (lf 131407411994831) (lf 131407411994831)) (lf 12080734260))) (node (node (node (lf 1237127) (lf 1035945571099918422) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 15704342612) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 999917878962176150) (lf 1130500273828397082) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1720444884563509310) (lf 972881979022819390) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456905) (lf 8486403077401597247512) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1117002666804412488) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 2056262) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 119307817394327) (lf 8412697176895033917484) (lf 119307817394327) (lf 119307817394327)) (node (lf 1597507) (lf 8855419057754612645974) (lf 1597507) (lf 1597507)) (node (lf 6913040457) (lf 8191120055436793167880) (lf 6913040457) (lf 6913040457)) (lf 3539307)) (node (node (lf 15235063971) (lf 117659958689846) (lf 15235063971) (lf 15235063971)) (node (lf 1941707) (lf 1103473177297993736) (lf 1941707) (lf 1941707)) (node (lf 974899) (lf 122056126218266) (lf 974899) (lf 974899)) (lf 12885426187)))) (node (node (node (node (lf 1106053) (lf 15704612970) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 1026920777310175286) (lf 15369281669) (lf 15369281669)) (node (lf 16040714443) (lf 1130491476795719692) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 8781442903887011250214) (lf 2040053) (lf 2040053))) (node (node (lf 1269899) (lf 1117019160754192486) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 15033417824) (lf 7449468971) (lf 7449468971)) (node (lf 48933972287513) (lf 1130494776941264932) (lf 48933972287513) (lf 48933972287513)) (lf 3383707)) (node (node (lf 1220629) (lf 8855446045267516456984) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8855473093253559795784) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821471) (lf 138002265882694) (lf 17248821471) (lf 17248821471)) (lf 3522871)) (node (node (lf 10805797005) (lf 125356405981236) (lf 10805797005) (lf 10805797005)) (node (lf 13490495621) (lf 8486529214475047567450) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 8191327221019652587528) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103))) (node (node (node (lf 1089541) (lf 105562445430848) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 1008906380545622070) (lf 11208532105) (lf 11208532105)) (node (lf 1728595) (lf 1130494775867523092) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 104465013653546) (lf 16712130743) (lf 16712130743))) (node (node (lf 385041) (lf 8412526029114077249560) (lf 385041) (lf 385041)) (node (lf 35737416622125) (lf 7896107289032050409536) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709622395033) (lf 1130522264866586662) (lf 123709622395033) (lf 123709622395033)) (lf 3293455)) (node (node (lf 84023517546404981246148614) (lf 7379517379178834346028) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823350956087) (lf 1026940568519524436) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442819) (lf 7969660047360073564168) (lf 15772442819) (lf 15772442819)) (lf 3293511)) (node (node (lf 6375612447) (lf 1008905279020630068) (lf 6375612447) (lf 6375612447)) (node (lf 4899528713) (lf 9150621011627589025888) (lf 4899528713) (lf 4899528713)) (node (lf 69826572574823) (lf 8191327223218675843084) (lf 69826572574823) (lf 69826572574823)) (lf 1080947482781679640))) (node (node (node (lf 11074117765) (lf 125351037141003) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 119860189937736) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232775721031) (lf 1130500273559961622) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056429) (lf 130855037943876) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 128653061865496) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 8412697187890150195264) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 16443113520) (lf 122610245001371) (lf 122610245001371)) (lf 3326235)) (node (node (lf 18143619768329) (lf 900814491930394668) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691421857) (lf 1117019159478976596) (lf 106115691421857) (lf 106115691421857)) (node (lf 6912794663) (lf 6272640657369000624136) (lf 6912794663) (lf 6912794663)) (lf 3211615)) (node (node (lf 12953329809) (lf 1008905281033994292) (lf 12953329809) (lf 12953329809)) (node (lf 13893198019) (lf 1117019159881777254) (lf 13893198019) (lf 13893198019)) (node (lf 8855513644349823500462) (lf 107762206408726) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1008905279020367883))) (node (node (node (lf 9739988966106397196292) (lf 1008926172627337306) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 119861129461846) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568553951382) (lf 137999044624410) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248952513) (lf 8781560010671462629438) (lf 17248952513) (lf 17248952513))) (node (node (lf 1450129) (lf 1008889885857841176) (lf 1450129) (lf 1450129)) (node (lf 169328347856932) (lf 8855401035659521736776) (lf 169328347856932) (lf 169328347856932)) (node (lf 105784551419033653416149022) (lf 16846094424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391789)) (node (node (lf 119307280490633) (lf 8855446056262632734764) (lf 119307280490633) (lf 119307280490633)) (node (lf 5570650179) (lf 8486511197877514797142) (lf 5570650179) (lf 5570650179)) (node (lf 8121098341) (lf 107761266884616) (lf 8121098341) (lf 8121098341)) (lf 3408241)) (node (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1941701) (lf 1130500272620437512) (lf 1941701) (lf 1941701)) (node (lf 2023669) (lf 8781559990880253329434) (lf 2023669) (lf 2023669)) (lf 1106004)))) (node (node (node (node (lf 1597573) (lf 16643981323) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 100064014532662) (lf 30239724199971) (lf 30239724199971)) (node (lf 1974479) (lf 1130500272888872972) (lf 1974479) (lf 1974479)) (node (lf 8523817079) (lf 111061815083046) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887652990688889487364) (lf 1117024658312331376) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 15301853284) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769369) (lf 1130507971080994852) (lf 66526963769369) (lf 66526963769369)) (lf 3260681)) (node (node (lf 99516071190675) (lf 8855464059666025971736) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 1053952272424058952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248821409) (lf 134706147213382) (lf 17248821409) (lf 17248821409)) (lf 3440961)) (node (node (lf 10805747853) (lf 136351522422836) (lf 10805747853) (lf 10805747853)) (node (lf 56630687899719) (lf 8634112174264247173210) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 90169349013516) (lf 15906726117) (lf 15906726117)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 1008916276754251848) (lf 4630585349) (lf 4630585349)) (node (lf 11812520100) (lf 12885590080) (lf 11812520100) (lf 11812520100)) (node (lf 14430134467) (lf 16845537300) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 104465416306736) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647215) (lf 100065759117336) (lf 647215) (lf 647215)) (node (lf 62125695672337) (lf 8633977051981774651456) (lf 62125695672337) (lf 62125695672337)) (node (lf 1008925627905540248) (lf 1130500274902138922) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162391)) (node (node (lf 118207768879251) (lf 109962706092076) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115691372719) (lf 119855223881812) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778560549) (lf 7231799291609604079624) (lf 6778560549) (lf 6778560549)) (lf 3244363)) (node (node (lf 4228112407) (lf 1116991671688134708) (lf 4228112407) (lf 4228112407)) (node (lf 5973286921) (lf 9150666047623862812768) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324271) (lf 7969714097152671875092) (lf 69826438324271) (lf 69826438324271)) (lf 900814488306286599))) (node (node (node (lf 13221798021) (lf 131948912214023) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981860438154) (lf 131954818023496) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 103367511432038939215151126) (lf 137998776188950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105533) (lf 15972810822) (lf 2105533) (lf 2105533))) (node (node (lf 2214731785) (lf 864774696976515096) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 8855446067257749012544) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331803290) (lf 1130514568956166192) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3277089)) (node (node (lf 48930482233365) (lf 1026915279752036396) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115557105825) (lf 128651317035092) (lf 106115557105825) (lf 106115557105825)) (node (lf 135255904018658) (lf 747672309632122888) (lf 135255904018658) (lf 135255904018658)) (lf 3391845)) (node (node (lf 1008911880453030032) (lf 1026919679543509044) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15772246211) (lf 1103458883646619656) (lf 15772246211) (lf 15772246211)) (node (lf 1974385) (lf 7969849206241004863510) (lf 1974385) (lf 1974385)) (lf 12214255627))) (node (node (node (lf 9740205143287027277830) (lf 1080983766665396314) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709976289488486564) (lf 123159932829786) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882133) (lf 1130534358689366042) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 972885277557702724) (lf 3195139) (lf 3195139))) (node (node (lf 5570207763) (lf 1116976278525345816) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675319574692) (lf 8412697192288196706376) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008928926708973774) (lf 16846274670) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211569)) (node (node (lf 972865490711134356) (lf 9150620983040286703660) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161633475) (lf 9150611998930776129622) (lf 14161633475) (lf 14161633475)) (node (lf 1621361843396968520) (lf 122054918258696) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3391859)) (node (node (lf 55528894275589) (lf 12214845494) (lf 55528894275589) (lf 55528894275589)) (node (lf 129755929673868) (lf 1103489669972656136) (lf 129755929673868) (lf 129755929673868)) (node (lf 2007219) (lf 104464342564896) (lf 2007219) (lf 2007219)) (lf 14630838362))))) (node (node (node (node (node (lf 548869) (lf 15301640203) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 8043681236124437119030) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 1130522262853320712) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 7969759141945038684196) (lf 2056419) (lf 2056419))) (node (node (lf 7379382255801213173892) (lf 1035951068658057312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 136354072559706) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 16442982432) (lf 66526426882121) (lf 66526426882121)) (node (lf 3285391) (lf 8781650096957661364312) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 9150548914451132366872) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8855446071655795523656) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 1103512763341062206) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 1270031589404983306) (lf 7379517383576880857140) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11953868501719538221060) (lf 1080981566769725526) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1630361895557480490) (lf 8191237149027105013768) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424633))) (node (node (node (lf 1204363) (lf 963875882702389312) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 8486484158687564480566) (lf 12282290339) (lf 12282290339)) (node (lf 1646737) (lf 137998105100300) (lf 1646737) (lf 1646737)) (node (lf 8523800663) (lf 909818389160575014) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187981) (lf 8412490000317058220056) (lf 1187981) (lf 1187981)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (node (lf 123709622509769) (lf 1130500274633703462) (lf 123709622509769) (lf 123709622509769)) (lf 3244301)) (node (node (lf 12147925125) (lf 9150638986443679940632) (lf 12147925125) (lf 12147925125)) (node (lf 12953559213) (lf 1008923970718318676) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 1130525566756962392) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 103364831690900) (lf 8043681235024925491252) (lf 103364831690900) (lf 103364831690900)) (node (lf 98531217821735768159698950) (lf 1117012562812010586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 7969759128750899150860) (lf 16175177901) (lf 16175177901)) (lf 963853892201398296))) (node (node (node (lf 4630683653) (lf 109960223506504) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 126456722931776) (lf 1400875) (lf 1400875)) (node (lf 5704933445) (lf 1103512760522489876) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477940) (lf 12751257662) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1695889) (lf 109961363914776) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 1026926274868314176) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 1130511270018580522) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 7896026202252887867526) (lf 136350985551916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819284142) (lf 123153758814292) (lf 12819284142) (lf 12819284142)) (node (lf 1099008066820260004) (lf 6272586614173472079880) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490133)) (node (node (lf 53330676293657) (lf 8265123228703135580212) (lf 53330676293657) (lf 53330676293657)) (node (lf 118760746287240) (lf 1035953267077333092) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507192090799) (lf 972858889278636052) (lf 132507192090799) (lf 132507192090799)) (lf 1080958477897957420))) (node (node (node (lf 319495) (lf 1008923973335646294) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 15033172052) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804250415255) (lf 1130493676758532122) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826438225983) (lf 130856782774366) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 7896107267041817853976) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1026930672914825288) (lf 12148170915) (lf 12148170915)) (node (lf 794709) (lf 16845881406) (lf 794709) (lf 794709)) (lf 3260711)) (node (node (lf 84122774184073) (lf 8043744281021662281772) (lf 84122774184073) (lf 84122774184073)) (node (lf 9445602264933595480224) (lf 8412697199984778100822) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846502) (lf 93467615510536) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359083)) (node (node (lf 11208532131) (lf 105565330604086) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 1130491476527284232) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177905) (lf 104463939911706) (lf 16175177905) (lf 16175177905)) (lf 1035927978913873974)))) (node (node (node (node (lf 548883) (lf 15436177510) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 900819989488533558) (lf 15369347237) (lf 15369347237)) (node (lf 1827023) (lf 1130484879725854732) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 118758262374436) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 1117018061242564708) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 128657893703776) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 1130514567882424352) (lf 66526963769429) (lf 66526963769429)) (lf 3482023)) (node (node (lf 12013756563) (lf 981868290106933272) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8855464086054305038408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288929) (lf 1130522266879852612) (lf 6510288929) (lf 6510288929)) (lf 3359031)) (node (node (lf 14698111123) (lf 105565196386356) (lf 14698111123) (lf 14698111123)) (node (lf 125907571876035) (lf 8855446081551400173658) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411765419) (lf 1071931485487415304) (lf 131407411765419) (lf 131407411765419)) (lf 3187075))) (node (node (node (lf 1597587) (lf 1035933476740448320) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 8486511180285328752694) (lf 15503646887) (lf 15503646887)) (node (lf 16175079625) (lf 1130485979774369812) (lf 16175079625) (lf 16175079625)) (node (lf 7986667575) (lf 8781650069469870669862) (lf 7986667575) (lf 7986667575))) (node (node (lf 11610988677) (lf 7379508360984463310872) (lf 11610988677) (lf 11610988677)) (node (lf 16040583343) (lf 16107159664) (lf 16040583343) (lf 16040583343)) (node (lf 119311441666201) (lf 134701315047462) (lf 119311441666201) (lf 119311441666201)) (lf 3211535)) (node (node (lf 47832447049751) (lf 8412526040109193527340) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548461) (lf 1117010363385823316) (lf 1548461) (lf 1548461)) (node (lf 15772475619) (lf 76974940848136) (lf 15772475619) (lf 15772475619)) (lf 3211591)) (node (node (lf 2214846491) (lf 9150485879449511854132) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 1026943868799320160) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 9395814412) (lf 1957999) (lf 1957999)) (lf 1026904287253135384))) (node (node (node (lf 11074084997) (lf 119856096297044) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 12885934144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704818709) (lf 1130493676490096662) (lf 5704818709) (lf 5704818709)) (node (lf 2056427) (lf 13153910852) (lf 2056427) (lf 2056427))) (node (node (lf 1695879) (lf 123155503644696) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 8043744292016778559552) (lf 12953460909) (lf 12953460909)) (node (lf 6107521051) (lf 1130522265135022122) (lf 6107521051) (lf 6107521051)) (lf 3244315)) (node (node (lf 18143619768341) (lf 8265006130714777223212) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028256) (lf 125352782102612) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 87970057289736) (lf 1892455) (lf 1892455)) (lf 3178841)) (node (node (lf 10805780625) (lf 8486511179185817124916) (lf 10805780625) (lf 10805780625)) (node (lf 12175256455500754599946) (lf 9150639029324633423974) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411994799) (lf 8191075027137100775446) (lf 131407411994799) (lf 131407411994799)) (lf 900818886352863243))) (node (node (node (lf 1368199) (lf 1035945568885194763) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458380) (lf 16107044948) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 9076798002144061571222) (lf 16845586458) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018097) (lf 999903577189695550) (lf 17249018097) (lf 17249018097))) (node (node (lf 1187977) (lf 8855337958876459368472) (lf 1187977) (lf 1187977)) (node (lf 819754100241744018) (lf 109959619182664) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825498701911) (lf 16443326538) (lf 69825498701911) (lf 69825498701911)) (lf 3195179)) (node (node (lf 119307280507017) (lf 981879285223211052) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 9150566962934502342742) (lf 4765294659) (lf 4765294659)) (node (lf 8121098343) (lf 96766150443016) (lf 8121098343) (lf 8121098343)) (lf 3285391)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (node (lf 1663117) (lf 1130494775062216712) (lf 1663117) (lf 1663117)) (node (lf 811059) (lf 855768596293861402) (lf 811059) (lf 811059)) (lf 12886040640)))) (node (node (node (node (lf 1138821) (lf 16107044875) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 1035927976699134006) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040845519) (lf 1130493675819008012) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 104464745218086) (lf 2007269) (lf 2007269))) (node (node (lf 1400971) (lf 126452897923174) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 1130496975964553252) (lf 66526426865689) (lf 66526426865689)) (lf 3178761)) (node (node (lf 46732801155093) (lf 9150593950447406153752) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 9150620998433449492552) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321377) (lf 134704670638150) (lf 15101321377) (lf 15101321377)) (lf 3244351)) (node (node (lf 12684894363) (lf 126455917625396) (lf 12684894363) (lf 12684894363)) (node (lf 125907571875973) (lf 8855464095949909688410) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224435015574619766954) (lf 8781650052977196253192) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3383707))) (node (node (node (lf 872488965) (lf 109960223162440) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 1026920779055136822) (lf 11879637129) (lf 11879637129)) (node (lf 5839167571) (lf 1130496974890811412) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 118758665027626) (lf 16577781975) (lf 16577781975))) (node (node (lf 385031) (lf 8486313005409049673752) (lf 385031) (lf 385031)) (node (lf 62126769446959) (lf 8043681241621995257920) (lf 62126769446959) (lf 62126769446959)) (node (lf 136904298930329) (lf 1130525563401519142) (lf 136904298930329) (lf 136904298930329)) (lf 3195157)) (node (node (lf 84023517546408279848181766) (lf 8043600165833586163756) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956079) (lf 1035947767908483156) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772442787) (lf 5682272789415183171592) (lf 15772442787) (lf 15772442787)) (lf 3342663)) (node (node (lf 2080595991) (lf 1026919677798547508) (lf 2080595991) (lf 2080595991)) (node (lf 5973286981) (lf 1035951068054077536) (lf 5973286981) (lf 5973286981)) (node (lf 69826438324327) (lf 82473304375316) (lf 69826438324327) (lf 69826438324327)) (lf 1116976279532273688))) (node (node (node (lf 13221601413) (lf 125353654517844) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 123158724870216) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775720983) (lf 16442900502) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056381) (lf 13556596806) (lf 2056381) (lf 2056381))) (node (node (lf 1140957193) (lf 131951596797976) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 8486484164185122619456) (lf 132504104607917) (lf 132504104607917)) (node (lf 120410684874907) (lf 16845766704) (lf 120410684874907) (lf 120410684874907)) (lf 3178785)) (node (node (lf 48930482233367) (lf 963864884029325356) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691323553) (lf 126452293746772) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 91268592222216) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 15100813457) (lf 8486529193584326639668) (lf 15100813457) (lf 15100813457)) (node (lf 14698537163) (lf 9150666053121420951658) (lf 14698537163) (lf 14698537163)) (node (lf 1080995317913600174) (lf 10066903062) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1026919677798285323))) (node (node (node (lf 79791760533807327459983364) (lf 1026940571136852058) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 123159664394326) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777753) (lf 1130514567479771162) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 8191327250706466537534) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 1026904284635758616) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 9150548940839411433544) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025195735) (lf 16443490398) (lf 123710025195735) (lf 123710025195735)) (lf 3440941)) (node (node (lf 119307817394313) (lf 9150593961442522431532) (lf 119307817394313) (lf 119307817394313)) (node (lf 13624713411) (lf 8855446079352376918102) (lf 13624713411) (lf 13624713411)) (node (lf 7584129097) (lf 9127378952) (lf 7584129097) (lf 7584129097)) (lf 3457393)) (node (node (lf 1351717) (lf 128655075131446) (lf 1351717) (lf 1351717)) (node (lf 1613965) (lf 16442785800) (lf 1613965) (lf 1613965)) (node (lf 2056437) (lf 8191327230915257237530) (lf 2056437) (lf 2056437)) (lf 688139)))) (node (node (node (node (lf 1138823) (lf 16644137080) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 8043744286519220420662) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15101190345) (lf 16442818572) (lf 15101190345) (lf 15101190345)) (node (lf 8121147495) (lf 118758396592166) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206973497100812292) (lf 136348771008632) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (node (lf 66526426767385) (lf 1103489671851704356) (lf 66526426767385) (lf 66526426767385)) (lf 3293449)) (node (node (lf 12147925139) (lf 9150611964845915668504) (lf 12147925139) (lf 12147925139)) (node (lf 1107986125593821334) (lf 9150666034429723279432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1153045214564909216) (lf 138004682096710) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3473729)) (node (node (lf 12684894357) (lf 7379562419573154644020) (lf 12684894357) (lf 12684894357)) (node (lf 98530627489893313900199942) (lf 8855473103149164445786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941739) (lf 7969732107153134878732) (lf 1941739) (lf 1941739)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 1035937874786959432) (lf 1409392645) (lf 1409392645)) (node (lf 96768164659336) (lf 117660629778496) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430134419) (lf 1130507970007253012) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 118759067680816) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 8412535036313332006936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 9150485886046581620800) (lf 62126769446929) (lf 62126769446929)) (node (lf 1117015867454570648) (lf 16443064362) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3211543)) (node (node (lf 118209782161559) (lf 11543412780) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565935550638) (lf 1026943867054456916) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603336999258325028) (lf 7453160220494521352200) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260747)) (node (node (lf 6375596055) (lf 98964502904884) (lf 6375596055) (lf 6375596055)) (node (lf 14564270277) (lf 1080987064327864416) (lf 14564270277) (lf 14564270277)) (node (lf 110620845065368920025317422) (lf 91269397528596) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 981879282806915079))) (node (node (node (lf 7231862348606289805445) (lf 131948912214027) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053936882281627786) (lf 136352864600136) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 103367511405016791359471638) (lf 1130514567211335702) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007277) (lf 118760812511306) (lf 2007277) (lf 2007277))) (node (node (lf 3288473609) (lf 7896071238244798824472) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 9150593972437638709312) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1126020317460381850) (lf 1130522265537675312) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178789)) (node (node (lf 48929945329673) (lf 1035922479140995116) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197630113) (lf 1117024657037197396) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846502) (lf 7453232278088559411208) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457381)) (node (node (lf 1335331) (lf 8855473082258443518004) (lf 1335331) (lf 1335331)) (node (lf 15772377291) (lf 1130480481410842632) (lf 15772377291) (lf 15772377291)) (node (lf 7584210993) (lf 8781650060673777647638) (lf 7584210993) (lf 7584210993)) (lf 12214951990))) (node (node (node (lf 13490004101) (lf 1117012563684425818) (lf 13490004101) (lf 13490004101)) (node (lf 8707655931444491223180) (lf 125358956118106) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106603545) (lf 1130493677161185312) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 1071967769371164742) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 8043744270026546003992) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675319574676) (lf 8486484168583169130568) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123160269373654) (lf 138001460543550) (lf 123160269373654) (lf 123160269373654)) (lf 3244337)) (node (node (lf 972861642219094152) (lf 1035922480751755308) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235375299) (lf 1026938371241181270) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 130851011411976) (lf 1925227) (lf 1925227)) (lf 3424627)) (node (node (lf 10773132750418740527108) (lf 7379562420672666271798) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695823) (lf 1130511267736879112) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 10737991712) (lf 2056439) (lf 2056439)) (lf 14630469643))))) (node (node (node (node (node (lf 548871) (lf 15301959780) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 8265042165009354391606) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 1130525561388253192) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 96768029491236) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 1080987065200279648) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 14630764634) (lf 3288719403) (lf 3288719403)) (node (lf 48934106505241) (lf 16845635616) (lf 48934106505241) (lf 48934106505241)) (lf 3293443)) (node (node (lf 10403111059) (lf 8265123213309972791320) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 9150593976835685220424) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338137) (lf 1130534361105285182) (lf 6510338137) (lf 6510338137)) (lf 3473717)) (node (node (lf 10404368998033136959498) (lf 8043600170231632674868) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11953940559313576148996) (lf 1117010363788755030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407546245347) (lf 909801896486158344) (lf 131407546245347) (lf 131407546245347)) (lf 3449251))) (node (node (node (lf 1335435) (lf 981890281211904064) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 8855419040162426601526) (lf 15503515811) (lf 15503515811)) (node (lf 1974497) (lf 1130514566540247052) (lf 1974497) (lf 1974497)) (node (lf 8523800631) (lf 999890383050162214) (lf 8523800631) (lf 8523800631))) (node (node (lf 11611021453) (lf 8486276976612030644248) (lf 11611021453) (lf 11611021453)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930391) (lf 16443031590) (lf 136904298930391) (lf 136904298930391)) (lf 3260685)) (node (node (lf 810731505810817156) (lf 9150666008041444212760) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1581245) (lf 1026938369496236116) (lf 1581245) (lf 1581245)) (node (lf 15772459235) (lf 1130534362850115672) (lf 15772459235) (lf 15772459235)) (lf 3227973)) (node (node (lf 103364831690892) (lf 8265042163909842763828) (lf 103364831690892) (lf 103364831690892)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 96766418878476) (lf 1941733) (lf 1941733)) (lf 1008889888475185176))) (node (node (node (lf 4630814725) (lf 117656804573268) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 128655746220096) (lf 58827026571307) (lf 58827026571307)) (node (lf 5704933397) (lf 1130534358286712852) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315284696) (lf 118760007204926) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1433739) (lf 10201235480) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1035933474257272896) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376087627) (lf 134701583482922) (lf 6376087627) (lf 6376087627)) (lf 3408153)) (node (node (lf 963870386017198214) (lf 11543756844) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1581121) (lf 1035953265466703956) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 84671522357256) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359063)) (node (node (lf 10625612834976808763408) (lf 8486484157588052852788) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1663051) (lf 9150666049822886068324) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 999880487445512212) (lf 132507192058063) (lf 132507192058063)) (lf 94567329153068))) (node (node (node (lf 581639) (lf 1008923973604081750) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 15301640276) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804653068439) (lf 1130494776270176282) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884563640414) (lf 7969876249829001691198) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187981) (lf 8265042148516679974936) (lf 1187981) (lf 1187981)) (node (lf 12148170899) (lf 1035937872303784008) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 16443277380) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 119307280507029) (lf 9150548925446248644652) (lf 119307280507029) (lf 119307280507029)) (node (lf 1153027620231053472) (lf 8486484176279750525014) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7584145509) (lf 765686708141637640) (lf 7584145509) (lf 7584145509)) (lf 3391851)) (node (node (lf 11476967587) (lf 109963377180726) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 1103472077786349576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952497) (lf 10335338522) (lf 17248952497) (lf 17248952497)) (lf 1035927979182309430)))) (node (node (node (node (lf 548899) (lf 15704580202) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 981884780365381686) (lf 12148056197) (lf 12148056197)) (node (lf 1958095) (lf 1130485979237498892) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 93469628776486) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 1053968765970890854) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 131956428636256) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 1130525562998865952) (lf 53332287332377) (lf 53332287332377)) (lf 3514795)) (node (node (lf 14161240211) (lf 8412724187497681911832) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 9150611991234194735176) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321433) (lf 1130525565414785092) (lf 15101321433) (lf 15101321433)) (lf 3408183)) (node (node (lf 119857170497674) (lf 12080283700) (lf 119857170497674) (lf 119857170497674)) (node (lf 15369543875) (lf 9150593986731289870426) (lf 15369543875) (lf 15369543875)) (node (lf 9224444023324234498250) (lf 7969903241739952013320) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3219847))) (node (node (node (lf 1597603) (lf 1080969473014235200) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 8855446061760190873654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101141137) (lf 1130491477332590612) (lf 15101141137) (lf 15101141137)) (node (lf 16712130791) (lf 96768432144426) (lf 16712130791) (lf 16712130791))) (node (node (lf 1417357) (lf 810731501447970840) (lf 1417357) (lf 1417357)) (node (lf 8781505959783715651750) (lf 16644030584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136903762043033) (lf 137999849930790) (lf 136903762043033) (lf 136903762043033)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 810742499382820908) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 117656200593492) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 81372987424776) (lf 15504007363) (lf 15504007363)) (lf 3227975)) (node (node (lf 2214846487) (lf 900818889976905780) (lf 2214846487) (lf 2214846487)) (node (lf 5973286983) (lf 8634112177562782056544) (lf 5973286983) (lf 5973286983)) (node (lf 62129856929895) (lf 118756651761676) (lf 62129856929895) (lf 62129856929895)) (lf 1035911486507892760))) (node (node (node (lf 13221568645) (lf 123154362794068) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 13422461000) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544182333624451366932) (lf 1130494776001740822) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056411) (lf 118760409858116) (lf 2056411) (lf 2056411))) (node (node (lf 1695919) (lf 125354526933016) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 9150548936441364922432) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 1130525563669954602) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 13745439023113) (lf 8486403088396713525292) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926222913568) (lf 1053968763756265556) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449927751) (lf 7969714090555602108424) (lf 7449927751) (lf 7449927751)) (lf 3277145)) (node (node (lf 12953329817) (lf 8855446060660679245876) (lf 12953329817) (lf 12953329817)) (node (lf 12175328513094792527882) (lf 9150666050922397696102) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080995317913796814) (lf 91269531746326) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 98961684070411))) (node (node (node (lf 1122313) (lf 1117010364661170262) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 16643981396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1108004270019068054) (lf 1130507970409906202) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249018081) (lf 1071961172301365310) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879587985) (lf 9150485864056349065240) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 8043744296414825070664) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 16845979722) (lf 69825364451415) (lf 69825364451415)) (lf 3309867)) (node (node (lf 88520954912905) (lf 8412724198492798189612) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 981902374967394390) (lf 5033730115) (lf 5033730115)) (node (lf 7584145481) (lf 7010555456314998652936) (lf 7584145481) (lf 7584145481)) (lf 3309935)) (node (node (lf 12013887651) (lf 123157516910646) (lf 12013887651) (lf 12013887651)) (node (lf 13624713357) (lf 1103475376321282056) (lf 13624713357) (lf 13624713357)) (node (lf 679987) (lf 8781505947684724785178) (lf 679987) (lf 679987)) (lf 13422878792)))) (node (node (node (node (lf 1204357) (lf 16107266160) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1080963973643927606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695945) (lf 1130494775330652172) (lf 1695945) (lf 1695945)) (node (lf 2007221) (lf 107763280150566) (lf 2007221) (lf 2007221))) (node (node (lf 1663115) (lf 126452293746699) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 1130500274499485732) (lf 66526963769417) (lf 66526963769417)) (lf 3211529)) (node (node (lf 10182981044251920580612) (lf 1008889887871205400) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855784546461073558) (lf 1035937873914544200) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248821465) (lf 138003205521478) (lf 17248821465) (lf 17248821465)) (lf 3350935)) (node (node (lf 10403094669) (lf 128654940913716) (lf 10403094669) (lf 10403094669)) (node (lf 15369543813) (lf 9150612001129799385178) (lf 15369543813) (lf 15369543813)) (node (lf 9224444022773874507946) (lf 81373255860236) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 109960491597896) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 1035927978309894198) (lf 11879620745) (lf 11879620745)) (node (lf 6107603027) (lf 1130500273425743892) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 7969849217236121141290) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 8855247886883911794712) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 8265042170506912530496) (lf 35737416605713) (lf 35737416605713)) (node (lf 136903761928345) (lf 1103512761730449446) (lf 136903761928345) (lf 136903761928345)) (lf 3227925)) (node (node (lf 84023517546408279781031942) (lf 819749698637578284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956063) (lf 1080983764853276756) (lf 69823350956063) (lf 69823350956063)) (node (lf 8634112179769926238370) (lf 6272568599774962565128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162443)) (node (node (lf 4228112411) (lf 1035926877187506228) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 8855491120846208843872) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833839) (lf 7969669061156398088212) (lf 61030076833839) (lf 61030076833839)) (lf 11543085067))) (node (node (node (lf 11074183301) (lf 126452897726548) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 125357748158536) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106488855) (lf 16845553686) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105589) (lf 14496235590) (lf 2105589) (lf 2105589))) (node (node (lf 2214731789) (lf 136349643374616) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 8855419045659984740416) (lf 12953460881) (lf 12953460881)) (node (lf 1126021967331868874) (lf 1130507971886301232) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211553)) (node (node (lf 48929945346057) (lf 981879282807242796) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197744817) (lf 1080992560946430036) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526567) (lf 7010510420318724866056) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 15101075617) (lf 8855464075059188760628) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 1117021358905032810) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317645164718) (lf 118757322850326) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080962874132037643))) (node (node (node (lf 9740205138888510980100) (lf 1035947770391609434) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 125358687682646) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 1130522264061280282) (lf 53332287348821) (lf 53332287348821)) (node (lf 1157561459784024256) (lf 8781623061066245931070) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1543675923) (lf 1035911484024717336) (lf 1543675923) (lf 1543675923)) (node (lf 169328347742228) (lf 963880279876485192) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195727) (lf 16846143582) (lf 123710025195727) (lf 123710025195727)) (lf 3522861)) (node (node (lf 720660063086346376) (lf 1008900882987483180) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 9150593984532266614870) (lf 14161584323) (lf 14161584323)) (node (lf 8121000009) (lf 111059801817096) (lf 8121000009) (lf 8121000009)) (lf 3482023)) (node (node (lf 55528894275619) (lf 131953610063926) (lf 55528894275619) (lf 55528894275619)) (node (lf 1941645) (lf 16845438984) (lf 1941645) (lf 1941645)) (node (lf 2007267) (lf 8781650062872800903194) (lf 2007267) (lf 2007267)) (lf 1138772)))) (node (node (node (node (lf 1204359) (lf 1032203) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8265105215404137693238) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16175079631) (lf 16845471756) (lf 16175079631) (lf 16175079631)) (node (lf 8121147479) (lf 122056931524646) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 94568200896536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (node (lf 103972048137830297584173128) (lf 134701180829732) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3326217)) (node (node (lf 10268876933) (lf 1026904286380720152) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220062870) (lf 1080973870188331080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6913040483) (lf 1130522267282505802) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 12684894349) (lf 8412580087702768582708) (lf 12684894349) (lf 12684894349)) (node (lf 98531217785703672605851654) (lf 1035947769519194202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 91268860657676) (lf 15906726061) (lf 15906726061)) (lf 10200743947))) (node (node (node (lf 2483134469) (lf 1080973871060746312) (lf 2483134469) (lf 2483134469)) (node (lf 11141415048) (lf 119859653066816) (lf 11141415048) (lf 11141415048)) (node (lf 14698569923) (lf 134700107087892) (lf 14698569923) (lf 14698569923)) (node (lf 8121147481) (lf 130853695766576) (lf 8121147481) (lf 8121147481))) (node (node (lf 1187979) (lf 8486322012608304431128) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 900825487046672448) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117012018962432152) (lf 16845717546) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3227927)) (node (node (lf 118209782145171) (lf 117659287601196) (lf 118209782145171) (lf 118209782145171)) (node (lf 12886466742) (lf 1035951066443415636) (lf 12886466742) (lf 12886466742)) (node (lf 125909316706469) (lf 7969669054559328321544) (lf 125909316706469) (lf 125909316706469)) (lf 3293515)) (node (node (lf 6375858207) (lf 8043744285419708792884) (lf 6375858207) (lf 6375858207)) (node (lf 13490495625) (lf 1117015861346893920) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332299202606) (lf 104463537258516) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1026915282369413164))) (node (node (node (lf 1105927) (lf 131950724382804) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 13422805064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441748119) (lf 1130525562327777302) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007229) (lf 130855440597066) (lf 2007229) (lf 2007229))) (node (node (lf 3288604689) (lf 8412580072309605793816) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1026926276613275712) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1130525564072607792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162407)) (node (node (lf 48930482233353) (lf 1080958476085788716) (lf 48930482233353) (lf 48930482233353)) (node (lf 869299194305052832) (lf 131949851967572) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130857387704486) (lf 7969741112153366380552) (lf 130857387704486) (lf 130857387704486)) (lf 3506533)) (node (node (lf 2617548835) (lf 9150620987438333214772) (lf 2617548835) (lf 2617548835)) (node (lf 120410416439491) (lf 1130484879457419272) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317723713584) (lf 91269800181786) (lf 202317723713584) (lf 202317723713584)) (lf 100064618512438))) (node (node (node (lf 10268844169) (lf 119856096591962) (lf 10268844169) (lf 10268844169)) (node (lf 8707709976289488486540) (lf 126458467762266) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348809) (lf 1130494776672829472) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 999917870841004102) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 8265105198911463276568) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 8855419050058031251528) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269373646) (lf 1130514569895690302) (lf 123160269373646) (lf 123160269373646)) (lf 3309873)) (node (node (lf 972865490711134344) (lf 1053936879261270060) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1017928978064244931) (lf 8855473100950141190230) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61030076604459) (lf 7453340364479616499720) (lf 61030076604459) (lf 61030076604459)) (lf 3252619)) (node (node (lf 11611185315) (lf 8855301946572114755638) (lf 11611185315) (lf 11611185315)) (node (lf 5302214727) (lf 134699301781512) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 118757993938976) (lf 2023651) (lf 2023651)) (lf 14630871130))))))
set_option maxRecDepth 524288 in
private def p27315 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54c0a78c2f032630323c9c7950f2619aa751cc690afe31d25f1cea317c53e4e3278e9e9f230ab42078f8f8c0a17f43268f8d8ac217627c5c40f01a13e2620a84fe8e2708b438985d09f0f10146574f8582023bca618cc31029a31327c1cc8d035e31727b6cf6d189206b46254f77990206b40d78c690f82314260acf77182a3062799c095054a193412d825f04c207747994f81806a02727bfc77f0dc53df66288c3517e23dee0a7812e9ef3037406c8bdc9eef09a41328c949eeb1b6434cc77f0d313dae0328f6a9ee7018c05e8f35026d3dc6327845108b2140c65a4f6f81e214640ed4f6d835e06d46314c1584c630520b7c04b02dd3dae01b80729ecf18242fe831d06893d8e65885551a253cbe7978f631ecd3da63c786a29e033c041604f678cfa33ec7b2c54f195d3d8e67d85511e5d30961f68c249ec30c147834f5f8aa2319a370c08d00ca078c782824d0dc21e3c3764ef79dee1b8a7aec1d706d13d6e0328f049eb31aac3c686a09eaf193455185b115393d5603586551eaa02140b4816503493d5632a8f478092012c0d446898806101c68946798dbe1b9c33c86890d2a1ccc7a34f538d5e02f2340c0bd0d561abc33c86810d2a1cbc7a3cf4700ed3cbe33e8cfb1e5e33527a8c0bd073e1abc7a7c77f0e5d3d2613b825a9e8b033c27f84689e5f17f430285650ca619442f485dd153d3cae10f81dd04bd3c160f1821e9d6f0dc422c83a48f8f00ac12f47c38326320a3e0c0931e0919f667d82a91d6e3cac7a787c306820d14188822d19aa194432a8369068e02c4149808d00da193c60f82650f820afc37c86fb0cf219f437586a31d3e03c47a480d10322102c04d8003007a09342bf8c428f8733ec7a78eb71e560aa40368f2f06820d14188822d19aa307c1a382651e8a0ff43e080f101a11f0632687c70f8616d43e04f2f85523cba7a2c08d04ca03647a24f4f9d6e3cac78a8cbe9e9b01cc000812e9e97026c15f86a30f1e1bea79fc0970816034279bc77f0d7d3cd635f8ef78efe1aba75bc2a91dee3cdc0488f3500da33ec32a865106820d14068834706d20c440c98f3f04c23ada37fc6890dfd3ade3278eb71d3e3d267a48c79037a31227a4c1b50372317a75bceb719a93d1e002839e9d6f3d041fe8f4501ba194c328864f046608b45f18c010bd2102c75b85dd0a9e2e727a2c28d1e06018c7a1c06718b53d06045808d18d13cfe0f280530caa194c30486070c0a17d40cd82fd0222085c0f5838f0a853cde15480911e6a01b467d86550ca218243038f3706820d141a383111dee0da406881930336044479f8cbf18ae33546368293036a022c1fe86070c0a018c78180dd17ee012420581eb07ea0dfa79fccd51e7b32641318cbe9e771e3435d4f3980e63bfe05e8eff0d291b3e3b686ce9e6f0aa411283449def195432880e31ded3cd632681ed04bd3cc618283471e613cce1448065017a3c0c35783470d020cfc371830504393cc615f8ecb04393cbe32a86511ded3cb63c786ca9e571954329864d1e5309fc1418095054a079c12f473d8f1a1caa342c6cb0f1e1ab2003c1870d961b3c33e86850d5a1cf405e800707993c9e14f835506813c9636a81c89e470d04068834707fa071c05e8eff0da93c861a2829f06d13bee30485fd00d601b418e8efa9e3f19e434a80729e3b03fc0a04f1b843a1b043b686e49e3304bc0398f178d761e3434a46b58f1e1ad278ac64d1e1702547854f138d86078c10e8f118d121b9a787c7970ecf1e443b34f0d8dce02f434486b29e0b193c7824f0b854a096a784c0931e093c1e0f1821c9e0b041c0c74f03857e3c0605e86f91dff1e343554efd880a347277dc0cb06893be606183448eeb19442fe85f50c891a3634687749def0da41a04ef584223b32779c64f1de3024c0c74eef8aa634724b7c2ad06811c4e32986510c9a0cec16c85e9081e1762348c6910e251df63be896e8d271a4c3c94eed827a0c72335c61b0cd53bae32082f51dd31e0c381c7910e053b9630b8ee48d271a4c3c086409dcf0cac3314ee585c60bf2771c6330c2619c43234ee18c2619b43224edf8c361902386c6270cd51c163ca870c8d171c141a6868b0e353b763c987950e013b6e17082f492b704ac185477d89ca256a364c77d0be11a3e34786c89db3184c32147478f2a1d1a76bc7870e093b5630285f71d2d3b4e152825683870af40e1834e9da30a8c12c4ecf8c4e0ccc184427583ce09d412b4ecd8c2e0c8c17d464b8cde192a765c6df1d931e3437c416f80d203a40b780849d8f1cc4762c76d0d8107ae06480cd006107a60f481eb0c213b0e03480f102ea0f0c0424ec1882a034275fc40d09f53af6338864a9d7718bc3244eb981d201a40ba83c101093ade2628e9f1d453ad60b884c29d6712c43254eb18c26192a757c5151d5b10342184eab8c9a2aa2754c2a10bad11c6238860108d53a9e28d86629d4b144c3314ea39806133c6034ea18c2e08442a54e9f8a2a3a7620684fe9d3701a407683bf0109081e10a820700613a6619686629d2f0c9c3314e9583da095a3adc7910eb53a4e20e842f01a13a463348e8f8f023a363ca87929d173a2c5a0847b16e93a2e240848d16553a2631086408bd719042f582f29c4739e473685551c453a1e0f682a3045d287e7438a03092e287a743c481090a281a135c2b904d5) (q (ReplayFast.packedGroup 6 0x7740078003060a0c1c12f83a500e631740658451205100e60458061017a1abc3bf872f0c9e0dc47d18039019e140c27f8451073a0ec40fec50f196500e604a86ad0f1e19ec355878d0dba1a5404580610c9a096c12f8261003200ac0ee81e7192600e4008807303fa03e40a582ef024e30ca7d1c371012a018405e86af0efe1cbc327864d0aaa0e942288503019e097c0ee8f0c9a1f01846874f498532022c0db8061017a1abc3bf872f1996328c66480610c9e0dc42aa83a508a210342814ca189923cac691868919a202547d1832f1fca06dc0458061017a1aac357878d0efe1a543978d1d0c9e0dc465083b11a4e103428784fe99430254030864f0c9a0e7403b8451006a00e42818c2b1942033c7a44fd78d5e1dfc37186ab0f1a1a5466880951f4632e41978fe500c219347eb829b03be3f7412f821d029600840158305060e05046304f2b836e022c030864d082a3cac7e082ab0baa3324819902f0e5e1dfc35780bd05164002795d01b1fb23cac819d03120123322818c3ff20593f66145829519493cae20a81b70116018432680bd0d5e1dfc39786e3205e332479582a71fb14036153900c9e5701843268caf199202541538f2aa05f193c20a850308a213fc030864d205a0dc41d2839d0a9a0ec42ec82a7199b143c666502da012332a80dc415200718142fe864d05423e32264c4c919ed343e2aa8f0c9013343c04581b71011343e06a9002901334a41498d19080e018405e86ab0f1a1a844048cdf07da406c61448099a1e34a468c84070526018405e86ab0f1a1a54357877f0e5e1b8c404902b853a404a404cd290526346420380610c0a17f465a856503c615541118809073e0e8c1828307000a114462f80752053052c0a34d0f9a320eb41f48d0ea04f32d469486050bfa193468c8565204b155454e4fc585363f1280dc2651559404e04b864f0c9a102c079901307cd2ab601a809e8d67036c06e901b191916fe35987570ede348c1498efd0cca344c6918aad0bb6153c2df4aad8c9a2aa430285fd155a16bc2ad8aa2a047348c30285fd0aca3d8c5515021812e104c327864d07ce008c807d00f0ba9407e06e83ff0d013b2e1618ecb1e0d306e06e80d51835407606e84050aa61a0280dcf2719b54066207864d0baa178c8069019203603440368f8ea037336c32a865320354036326809504be0084806501b8122309c13f82650f71406666d8ccb065e1954328865301e2039c6468365202f309c13f8feb84ca3faa807c097201d403632a86530c9a025412d825f01a2079c8065015873a01d4228814b0285404e01180d0a023103c30285fd0c9a0ab41a285d906221582807c42b01a140360738282a017025432682a704be00bc327841307cd402620786050bfa193404a8fa3054e3e32803c64d0baa178c66c50059a521164630500387da30a2539c45914e540062f18cba9fff3f0465f4ffd98be133c62e4d079e9a33041498d069ff702f4355878d0d2a01da7fcc14f02613fde030815302613fc60308ff09feb203c7518c7a9fe715fc1e84f4d85223d327f8c0bd0d561e3434a806100760eb403b424f85220034007818b0796093a340c3b300c21a027f7c4cd15013eae0a98faa9f67054c7d946898d1234741ff8d229fdb1aac05e4feb869224e27f4cfd3051633027f3c1e31e193f967f28297053232aa7f2ccb9052a341a786cf0d043d3f8e30285fd0c9a159454e477b8f221dec2f84fcf8c9e3f3c1998a869fc3193c51f4fdd80c23f727efc6990df93f7601c80729fb7054c06d82890d393f662a685d89faf33447de8ca09fab018479c4fd385220a1c66b4f1f80c23c7a60bc035006e305c0cb8c329fa3018401d83b900e93d3614c8cd09e330ecc1cf46c387660e7234ec0610d3a1d5c373821d0016000c78c469d80c21a743618f4c9dfb102477e4ef79dee08827e7c64f13d93c7e78f86aa9f9b335c1838c529f970a7c1a24fc99e6e1b32377c7570ddd3ef60f38fbc9f8f01ac23181428e4f1dfc39347358e2e1cd27e2c0910c9a09cc12d4f599eb202f27e1c6ad01791a1605e868503093f0604a8fa29f7f3e941a74fbd8c9a0254138825c9f773dd40e34fb780c203547db4fb9829e30ea7dbc09b00ea3ed634c86a49f6703f40974fb1853e0d02125c08d04953ebe14d825e9f4719347d14fad8f823e140bb4fab80c2036c0d781c7025e3cdc36c4c0d8caa3bcc08081ab01321f046068c2d02b2312a354c6ef0eae1aa27d4cf2718d53e963c2871a9f4707b4151825e8d0f1d5c3434f9f809206aa7cac5e30ba91e163c387849d9331bc3e08c589d57315c3cdc7c118d91d2e3a587590f351d0e3c88742954b053417a46eb8dd63b2415f49f59f2e0d02407c6090bfa19347558fa3101e3e5c63687c11f3e0d0418e82d9045a2a9454e85d11f29203e7d18c6d1d5618242fe864d0f820c6c4fa880f1f4a291a407c64d101e204c3278a811d561954328836305920b5c06881d7151a13ac7d3c40d19ed3e8e7d18fa718d93ba677482f29f4f1f0475586550c1217f4328864d06c20c6c52389f51f4b0ccc6724fa398da1c4c66a4fa199fe100c6834f9d812619347ce4f9f9f2e0d127cec25d1f3700ac7794f99806a00dc610819718793e5e156829f1e5d3e562d98cfa8e271f0430485fd0c9a0ac479782ad068a0d04389831c981b) (ReplayFast.packedGroup 6 0xc14002840f19f620247d385bb8bfa181c27384730b7520262df81fd053a0d141888fc1000a022c0308c5120260a4c62e80bd19d640f435645bb8116193c32680fd08b22da45b785bb1ee516fe0fe829d0b7e01b4002864f0ffe345a2dfc1fd1f82022c03085bf081e341c05e8809081a340a404c6ad0f1e1ce420781fd1f82103440445bf83fa0a747e08005011601842078d07017a1ab43c787390b7e330467d901319d633fa2dfc08b00c202f4356878f0e721b2c002864f10f22a1c7f8818b0cca344400683e9079a16fa43cc6ad0f1e1ce40fe829d1f820014045901310f2332a77dcfc1000a193c3268d1d20563324540857f1a252026002808b1a52333c4048ceb1a413bde62d8fb3191533ae1b88ff290f30dc41e6424f836e06e468141fd83fa093c1fe9003053e404c344424f83fa0a7c77d80050c9e19341278ceb01e6404c1d180d1196233ec04a88790afe328a675cceb049e07f414f8efb000a193c30285fd200633ec2b2855510ee345e07980d0849f093c6754d019e4e321a127c1fd1e4e093c0d68c86849f103c67d8ca903fa0a7c1a283050116018414b85551dee02f20fec00503fa093c1fe8d00849f07f4002824f1a061034680424f83fa00140dc824f1a030e8c67e8cb399f632ac32786050bfa15542b28a7e874719341508f94849f07f4655808b00c2102c2078cff19fa3f9467d83710aaa02f4357877f0e5e3c620fec00503fa0ff4127900307461b7632781830caa1b7434443a38c9e0ff427f80050d120fa4287842105de294a127c24f1dfa34a42038d00849f0ff480141fd849e10340db808b00c2400c7f280bd0d5e1dfc39783a303fa1aac3c686d50c9e13fc2828e9f0a1e322c68b86ed82be07221d1c64f0a06114427f80611a3a143c65983a2849f06dc0458061049e400c7f280bd0d5a1e3c36581b7000a022c0c4424f881e3f947a480050c9e18142fe8565049e32d465c86650a9e2e7a127c0050c9e093c2aa8a7e849f06dc0458061017a1ab43c787390dda1b2c0028d291fae102c2df824f079940fe396903d8f1e1ce2817c09505360342808c0ef01a13e8e03080bd0d561e3434a807700063c327a4c0051a03193c68c8d1d1827199454343a3873a0e8c1b58371206a3d8c69144c998423f14660400f836e0014045800d03150016264800f000a034c06d80dd01aa3e346418c13053e024420690288d8733ec15683410c9e19543288e9f06d100160028cea807302f479a8130800b13243278fa30a06114427f800f0116018436180391e9233ec33e840719ae34047c6828d076206b40af80bd0d561abc3c6877f0d2a1cbc03a800507393d2632784c909fe140c007808b0bfa193430382ab0bb240dc2a68f932042143c81d846f2022335c7e9901f19fd00e63618fa3001e132404580611e9233ec20381fd00721cbc3bf86af017a06b47978f8d8c9e34327a4cfa31f023d241ff84c90c9e003c0c186551f1e0ab4649cc9319fd3e0630285fd0c9a0a147c64f498992193c7d184ff001e18142fe864d1e920ec468082ad1f1934062878d009e9313243278fa30a06114404580611f0202f435586af0f1a1dfc34a872f1e920e727c0c00f0992193c0d68f8f055a343674f8c888d87193c2648fa309fe140c007808b00c217f43038d0d20560a747c98f8119f61a2481b8293207602f4361902f19fd40ee0c181ad1eda322481cc31106891b0e1b8845100c21abc3bf872f0d8540de7e0864f09fe140c2fe8607198240be2878345062211ba7c0c29d0c9a3e52686cfa3001e13240458061200633ec203902f03fa1cbc3bf86af017a06b46868f93191a322468fc29f202534367d1900319f6101c045902f00c213240fe872f0efe1abc05e81ad0e561e3435083c71a3e3e0468641fd880e193c281845109fe01840fe836b06e240d47b18fe7074540d6327864d2067025c1f3502f850a0a4c14b8fe51946025407990299df603420fec4070c9e140c22884ff00c20e741d283b10aaa07f280dc6050bfa156a80ccf57153d00e614682971949003e264864f001e036c01c84c9001e036c06a8c13012203746418d0d01a63e8c80083ed1a3d4006036829d01a1304e3278e9f1825347e32786050bfa193480185651d3e32346488c7f0afe4092641c64f1d3e320a686c64f1d3e32047e28c128dbb309404c86dc801f1324650800e85df0ec41d68d0c801f003c26482ef0396344c264800f05de072c32783fd09fe0f2480086890556347a800c3fd2002400c3445001865e195432786510c9a336474f8c8b06ca3f761a48a469a3f193421385d48397193c1fe84ff0a0a06dc03083ff0d123f9c74f850f2032323468f82a102be336c1a4807b1eea072a177c2ef001e0a4404581b700c202f4357877f0e5e1ab43c784c90c9e13347d1850309fe11447f38fdd07393f9e1d8850f1a3d3f76365808b001a06127d1c40d09913d2600280769e573d8c7f34ccd8aa63c12659c3b11a4d003e264800f1943193c0c1865519270fb436ece9f034d003e2648f2b0d12328414c81b70992022c03080bd0d5e1dfc397800f1f82332c6648fc106e21034030864f0a0613fc228839d07623332007cca109923d2400782ef899a344a01cce9f1915003e04a8299011606dc03080bd0d5e1dfc371872f0d561e3434a864d007232c47b1821f0442))) (q (q (ReplayFast.packedGroup 6 0xa2c007901d18f132ee7e98fe9197516fe0a78f6a81770014407864f0c9a0e8c2df8c6f19f6024c0c7802d017615fc4fdccff112f102c1f340bb8b7e02ec14d8cc08b7f0e8c2df88971f820a740728d06912f16fc002864f0c9a225c4fd809707ce31cc016818e93f7225c1d18fe50b7e001440780610c9e18242fe8ce101261f040c780e5064203d4080829b13f6140c2288c8119a215fc6588c5d1886078c183814f02661b043b686e50aa2088a668c7c1199631440dd8c2a990301846308cd1197206ec1838f131a0127ee14d87c1000a003c6088c2b1a3232c462e8665060e27ea615c64f0126063c08080f50f8200144078061011e100c2bf8ca3186a31440a78307025e1b043b686b1017a036c06a8c8103263062608c005001e193c049818f020203d43e0806119a234a4680808d1dfa1b043b686b1185602f244bc3a31fca16fc00280610c9e193444b850308a2304404b83e7005e00b41b58ef318f6319c7af8407074a1ccc3ab86e71f5e00140308f0518d130462df864f112e140c22884ff07463f942fe860718221f04632c50f08dd3046344800500c231ec6338c75173615541b88fbd074a319439981df0eae1b9c10f48978bfa0e8c30285651fca16fc00280610c9e19340078d0f012e0f9c016836b06ea3bcc6388c7b18f23d7c1d684070cca0e7c44b872f0efe1abc05e80d507da3042687c5fd074618142b28fe50b7e001440786090c0e1a2468b87c101ca0c84239829b19160234751857f1ec6348462e86651a1d3a8e3278093031e03d43e08005001e31848028cb9060e3dcc615c0db01aa30aa68bc5fd0c0a15940028c7b18ce31e45cd80f30cca155404a829b112a0342072c6550c9e03925cdc0051fe916fe2df80cf019a0e8c7e08d070f82193c064818f0056406c5cd4d1198a23eac6404d07800a203c63d90131d4516fe002840d019e0324407864f0c9a341c2df8c73031e00ac12f8cc90afe404c6894d07819e404c6834d0f88b22e02683c005001e0e8c7f280cf0192203c32786090bfa193468387c1031e0c8401580f50202097c67580db01aa322c615857f191a064c6134c8b8bfa18142b28ccf1926322a683c3fd019e0324002880f0c9a31ec6338c751d46023c7e2825f1822077406a8d0e99d70ff4002880f00c233ac04680bd0d5e1dfc35f8d010afe32c462e8c91188534060308c61188e324465c4ceb87fa033c064806100de06fc6518c51011e0c1c05e8f351ef933860028c72998b06ec6308c5d194315fc6284c91860e3dea615cc91032630aa649ccd10aaa328a645ccd119463144641c665060e28da614c4591ff12e6e30485fd063608ba072c093031e007c08080e501a12a1e01b87fb829e01ca072c0e501de06aa3e3c39d0b771cf434a43a3881e0e8a05dc0050c9e19346378cc1012602ea0dfc0050c9e193463a8ccb01771f1c0c7400f837606fc62f87c118f1001600780d3000a02ec60d80911e5e07f6156840f205102ee002800f01b63402002c00f01ba036c00280bb03fa320c2dd8cde83fb001405d81fd0c9e17d430285fd0ca2194c11885450ab6191453e8a7f0ad22a1239cccab19f6193c30285fd0c9a159467e8555173507f6327800501762a1c3268a810c0a17f42b28a7f0b6a3bbc65c41cb8aa632e205dc40f0746003c06e800519ae195432880bb03130d8436e40bb881e0e8c00780050c9e034c60d80910ff6034415586090bfa0c62007c1fd03963cbc0e5800f07fa07f432685ad055a0d041a285d90baa0d1c18285db0312408411680bb0d861ce46128f87196930960308eca8e73336c2008cde83130ab42d681892042332c20086c3199d1b2e1a48a3e8397072c67e81cb19c207f400286550c9e19443658e9f06ca28fc1a48c8a8d971b2c0e58d188d9700140fe86cb19c2072c39c82450caa193c3298c2507da099413f89408e73003c2008d1283973384365800f0306195432783ff080a072c6498d028397003c20283ff03fa001439c8ca103951ce612286550c9e194c69083ed04fe30a413289408dbb3f3c7f046cb801e1b2c77e8cfb080e1b72365c00f03fa0624664840520623284667418987fa4032007c1fd001e3cbc007864d055a0d1420785d9045a0622127c5db0317103c2ea41899f22003e127808b00c233840fe800f1f823fa40c4400f849e022c030800f1fca0622007c24f03fa062c0074189817a1ab43c786cb000a0622007c24f001e103c0fe900d1991093e0db81ad1f1a093a007c00f03fa062e7e980050116018405e86ad0f1e1b2c0c4400f800a022c030840f20123e0466081b7017a062c35683ad0f1e3314365873907d2003c1e6902c99c307f466a4c138cca15545cf418b8116018405e86ad0f1e1b2c355878d0d2a001403b800103152da666f845918a516ee66b880919c107f60fe8b690b751b7636e8d1896d30ff414e901307461a222ddc1fd053a16ec0db903b1e4e3e4c12745bb83fa0a747e0806d030619542dd8b691e4e0d141828311182603cc0688091034d304e0458061199216fc14980bd0d5e1dfc35f8ef696d316ec0fe829d0562001443c90071df521e620685bf19fa3464404c64f182516fe2078d1c8b7707f414e80050116193c2df832f068a0c141888879074633ec40480fd0b7633dc281903708a20a4c7b948798b7e07f414e83450622) (ReplayFast.packedGroup 6 0x3141fe808d1e4602f461780371e3d039e01c86090bfa039c28887c10f860c747e5451181ba036c01c80051f52318a073c0390c1217f40738285068a0dac3e0831c86d7001463640e78072039c7cb82c18f823d9c01c40e7817600e40028c6b18ea319c073840108061b0c63c40e7800a31d4047803900c202f479986af173631a43bf82ad0dc63d841a240bb8072001430485fd053e0d143cd831c80730014327864d007231bc049818f005a27ec00280391d9231bc3278093031e040461e814f01761f0c7cc808f01ce32ac7e08cbb05823f540de81af1a1a340a160c3ff19f9039e047800500723b24637864f0126063c0808c3d029e02ec3e18f991ed61a5c3c786a301ce06bc6448193013a3082073c0bb0072335c0028ec918de193c049818f020230f40a787c31ed61a543c686bb0d560a2404780f500c202f409883fd080211442818d02807302ec002864f0072039c0368fc119760bbc16081b1001e104427f8c2d0f82145463142c18c9a193c04b800506d60b04639436b8c9a193c04b851105820014030864f18d631247a08c7b01ba101c05e86af0efe1cbc205903506d60dd463883ad073a114422c850318f1144600280610f8231ac7a08c7b01ba101c05e86ab0d5e1e343bf86950e5e102c81a802d06d60dd4638803b075a4052177c06d0c9a104c155900e81cf193c01c800500c2039c05880b9001e10442819035185a11441b583750f82118c6388c7305de00ec3e3807681cf02ec7ec864f0072025c00280e719b231cc65780dd0f82063c080869c81cf02ec01c864d0c9e025c07382c1831e00b444b40e79fb201ec002806118f631ac6338f5f080e0374205903506ea31c41d68fa30cf2002410f407b800a0184209900b206a00b41ba8ef318e231ac6398c6718d200ec1d680dd00ee1a543c686df199900e6002880f00f6039c7e08b9b0f82331401c8d1300f6039c7e08b9b0c9e024c0c7810101761f0c3e08f4d00c2023c160868901790b06002880f1f8216fc03086ab0f1a1a54160857f150e30d2160c6ab0f1a1a540308a87188d039e01c80050c9e33843e080e7037606c40078e9f1895039e05d807b00723f94670864f0126063c08087c30f82334403d8fe5017600e467080e70582100c67d42c19f3a023c3278093031e040407a87c30f82018405e86ab0d5e1e343bf86950d7e340428882c1182e313c3fd8c328583023c03080bd0d5e1dfc37186ab0f1a1be43508261000a203c16085af1e1a088400181df060e027c6268277181d14460308c53186e324465240e78c9e024c0c7810101ea1f046158c80807301ec05d8005101e039c7e08b9b0f821f0c6628b9b0c9e024c0c781010f823d343448061007214446658c5d1886023401b814f017a1aac3c6869500ea3f9c74e45118c9e024c0c780f50f823d34002880f00c217f4303808f0b7e02f4357877f0d7e103428184ff08a211bc2888c0d02611a061a481c680732e6c3278093031e040407a87c10d12001440780610072023c05e86af0efe1afc2df86810afe40147fc8c468d03018461a8c29199d16fe6508c60807301846658c5d18863484046814f08b200e2073c07b017600147f280e70f8216fc007840d185916fe05d807b1fca039c3278093031e040407a802b0bfa1f043e186070d0216fc2818c6509fd16fe03d8fe50176039c04987c10f86193c0c7802b01ea0404340868900c221b405e86af0efe1afc63b807b01763f9407387c110da193c049818f01ea18242fe83210f861a242df872b1f3a09845b4486d8c0e17f423986050aca023c6918c5d1a423d8c22c886c96d317f4302856500c23a8c78085551ead1cae66d8fcd18a62da40478f728b7f039c04987c10f86193c0c7802b01ea0404340868900c216fc6458c11011a3caa340c64d019e097c67540e78d1200143278c7b18ea319c3958555011e001463580dd0d0101ee002864f081e01ec620806d055631cc049818f01a204040734c4180f6103c67087c1185a02ec207807b19c2024c3e087c30c9e063c00f810118820a9c07a8fd900c2343c28184511a0e328c6278c33196202340a781310d821db435880bd0c1217f419080bb000a203c32a864f0ca20f2436e8e9f06c9343e05d840f00f6338404987c10f86193c0c7801f020231041538fd900c2341c6518c17189e30cc65a808d029e3e1c79c4d07817601ec67080930f821f0c327818f02023f6434e4c4181ce034234ecc5b0d3a3102073c65501cd01ee20786550c9e01ec049818f003e040468382ab01a2039e07880e70355341e207807b0f8230b405d87c30c9e024c0c781011fb23e3c15385bf19a332c462e8c430d3b0c1c0a7869c985b001432785fd0c0e06ec0d8800f1896140c27f8c1b8a2211ba3e1c0db01ba1f0c60d45bf86e20ffc0478fd90c9e024c0c7810101ea1f0403080bd0d561ab4357878d0f1e1dfc34a867b0d7e1b8c2df8c2d18ef313c6198f711ff130b63278093031e040407a87c100c2078c0088037185a0c1c78345bf8c9e024c0c781010f8230d462885bf194501ee20780bb000a193c3268c6b18ea0a2c047807b055617642a6901f0e5706c40078e9f18c501ee1b883ff0176001463580dd0c9e334427f807b0a1e31da03dc64f0a061144002806107620e74395878d0d2a3a7c03d815f18c533460028c67011e)) (q (ReplayFast.packedGroup 6 0x1f042fe8607010a0f0c2378cef0c9e108427e824706d50f9e02586551f3d0dae6458cc885df0c1c654418980c6019462740b78306203c0028bed18062f940328295011e06c41d18c0b080615fc5f88f9d1f7a3f141308be917ba035c01f809e807331b405b80391f821954327865303120bbc073823304f633bc74f864f19aa33dc267894104c63262177cfff0071062601c823501cf00145fb40b799ca194432a867906ca00e47e080050ca619340738c0319b632341b58349009203845268a47016e062469185b10bd229220c4c04900da1934155841507ce1752073c0390cf2194432a836501ce062417785f50c9e18242fe86070466144417d81a50d120f0c04184210cfa049a344c655007219e4328836501ce062417780ed034a144420685fd00da193c30380851eaa05cc23785028cfb03fc3444189807219e4328865506ca062407343e781da108c04280ed0caa193c2fe8607034a3d5421381730d110bbe3298049009e0fea0c4c2ab081e03b4036818901220342073cfc1000a19345f98be501ce0bbc1f38349055610542ea8c0108460fd451c83ab17f919e601c80050cf20e8c01c82350cf91a2623784fc8cfb3f04002864f0c9a302c5f8857f1fdd19e611a8c028a2333dc267880919f500e601c8c6c81cb013c74d403999ca33bc01c84cd01c913265e4856917a1087e032821e87cf00143268c0b17e22f942bf8fdc85df1954329827f000a2fc41778bf2816f193c51f8a4d000a300c03486511a4213bc2758a3d148202dc28e436b9996336c32a8653202d0bbe0028be51fd62f720dfc6b10179062632a81a681cf00143278bf317ca2f8c36540e58caa18242fe86510632062205bc4a9094a021201ccc6d0072091405b84c91f7a326c01f8cab00ca0e8c7d08cfb19fe022c7f2864d012a0a6c12f81dd19fa0dc42aa80e518b203f40da80110cf61e3c356872d017a3adc06b8f8d1a0503960028bf90072193404a829b04be008412780e4816f00e432680950536097c010824f0c1217f40df8321074618142b280b7196231746918f631906348205bc0390c9a025414d825b074617f40df860906420bbc05b80e685df17f430285650c9e0bbc65c8caf196a133c2a78a2485df181c2fe84730c9e13345128a1d0aa2401468e41bf8072193404a829b04be00840df824f81e6072e20680d0837f0e8c01c864d012a0a6c12f80e50bfa18142b280050c9e2fb46058c0117c6304c60340e7859a1b72072c02b004218242fe8607063205040a4816d08d1027e7ac809e816f133c7fe8307196900e667285fd074618142b2860900720c8405b8cb118ba348c7b1830713e502de05b83a31fea18242fe80390642193c32684cd150227b42bf8cb9060e316c63085bf0aaa3f8a05bc3a31fea18242fe8039064233046658ca318a20c1c05b40bb992a077c10e40b78c9e18142fe8cc90aca324c2668a24807332fc1d18ff5016e00e203dc2c901a100e601c80eb0c9e01ec67f8cfd1966133c68184ff08423d5203dc5fd0c0a1594075806b00f632c46898d230aaa406440682cb01a101ee2fe86050aca193c326807b09fe140c23180bb0afe2a742a88f64817717f430285651972347469383af0aa6108452c407b8c9a01ec2bf8aa90cca409a03dc5fd0c0a159468e8d29099e01ea05bccbf0746103405b8cff1a42348c3329022816f02dc694857f204d02de2fe86050aca133c43c807b048e1ce203dc64f1012072c53f4039800a18142fe864d17da300c605857f0aca409460040058072039c03d82a906820d141a383050622001405b8f271eda06fc20880e4816f001403d82ef0071001601c836b0e2601ec01c80050cfa0dac04982a900da0d043288655068a0da40e980d1082a0c440738c53037a337a002c36b007201ec154834506220c141a083471f823c9c0728005037e105467d407b8072193c32680b7012e01ec3e0818f005a0f9c0678f6680f701ec05bc0b7017600e41278f2e85831db435c400581ce00144078f770afe3e0a127c0390f820ab47b341bf8c9e024c0c780f50f82039c0df8fab037a323a0dfcc4b0366317a05bc0bb01ce02c405b8039000a01843268c6718d606fc04a8f15054a097c1308341068a077479841bf800a039c05880b7007219345cd8c69055a0d041a28347060a093c61240e78072039c0df82c105df0bbc33e42c18072039c16081bf05520d14188830506820d1c7e080970c9e3c9c1b5818f0cf2039407a84131a220a4c67d42c18072144468f87c2837f039c04b864f0c9a06fc0c7802d07ce033c16041bf81ce01ee05d8039000a319c635828900f63cba073c039000a203c32780e71f820aa41a08345068e0c1418881bf0d661444049818f0f8603d479383a31a22091e2bf8cfa837f00e407382a9068a0c441a08fc10caa19440df86890126091c33e836903a607f2123c64f0d12024c0c780f500723e141a2830506820d1c002880f00de19547938c0d1f5a34440d58247015e227a344c005173631a414383a318d506fe01c80e705520d0403680610caa193c328836b0126063c7c280f50cf20da40e980d107fa1a2405e808d011e06fa344c03905520d1418280610d5e1dfc35f86891f7204ba344c0051d5519e63278093031e03d401c8f8505520d14188830506820d1c7e0806d00c23c9c0728c0d1a22) (ReplayFast.packedGroup 6 0x16ec03a44f989f22da621c84d6955b16ac1fd4aa98a5a175254ec43909ea135a3cdc59b0f352a1e1aa81da950310342804a4d815e069a3c8c5d70f22175210ec5350439292614f82dc8d0b02341488684948f0cac17d435b86ba0d6c3314a3f8bfe1912512c2e305f5287e28a81da943b16742ca49fb8a4e150a2f3c0350f1917962f385e50cc525060db8184912f0a7c12748798b46198a436c5d70baa203e296859490130db41ce45c38b8603421b3c06b06cd1fee0e487c7813a3da436b47c38e8a0e623e0c2ad1d811e6e29385948f2b1adc35247918a5a15823c7cf7503911e3639480728f0f154c6d8477f85e61c0c38c834a8ef304c476280108eef030c1a047718dce3c923b7c11d040200c23b6c44b022d0b0608b82c100211da60f482168ecb17c43804763855a175a3aec02b028509f62cf827a84f309f433082788eb3167433147578056042417e82168eab0e442d38ed50a851d4615680d0849b0994143808d0e4a000c126474f8dc60d323a2c37906ee18423a0c7050e011ce63368eb08e6f0a24397c0d9007e09a4392472b80ae049a394c6971ed2027218fc1430c720c6218bc3170c060c7a003c08f000d0936143824c8e4b02247a5472180ca3c3238fc28918491c5e2008eb68e2b02247db4713835e3fda388c1af1fb51c2e0448aac8dc30a3c37046f78c263aca03bc06100ed01ce030807280f3018403c407580c201d20c2c08b0309028604480a0830f022c0c343a180ce0e821cfc067073d026e044809a879f023c1e7439d80ce0e721d2c0670749088e032822284430194110413780c604da098c063026104ce0318132825f018c09743cd811e0f3204ec08901390f4604783d0817b184c05e46c98f0e1b22379c7870e211bae3c886f28cff1dfc33f46b78efe1ada373c78d1fd91b963c687368dc71c8438f46df8e421c2a36dc7210ded1b2e3ac87448d871ddc3b446c18eee1d722f8c7950be11afe3ca87648d771c5c3b846b98e2e1d42359c7170e511ac63ab876e8d5f1d5c3b146ad8eda1d52355c76d0e9d1a8e3b686da8cf71e3c33d46838f1e1c922f8c7790be1004634180108cff19fc008467b8cf6004219cc0db00c20ce2123c1ad048d1a7604a8ed08d130254769464b8c26192a343c6131d7509d604a82748cfb184c75e467981e23aba2a2c6150a890bfe30b82fe8603185c18045918c9a1642117c06d045d097e04a825e84af025412b4259812a096212dc09504b5192604a8e9484bb025412e44d98c9e13622cac64d0b29136e32784da89bb193c26e44d78c9e135a0a3c06b028d05260358148810b01a4042414580d605120a1c06b0285150e30a85428a9718542a545478c2a151a2a4c6150a91164e32685928b2f19342cb458f8c9a163a17ec61705f90c0e30b830285f7185c17d46458c261912323c6130c91137e32784de8c87013c75c45f580da3a1a2dfc005180d14460028c0487cf001460143cb800a30021e4c00517e10e8e0028bf886d70fdc3314367855a3e2a126c6eb04990d7e2d3866286733eec03942ef80d6058c78e4247811603e40c2421d8a6600c20c7c0ff028301ac0a0418987ee3a9a0c1c06b02d2050205ec4ab0c62190a05dc5151d7d02de27f85010872137204fc29500ca06dc19c8f070dc61dfc38a404386ce196c1af40398e2e1d02007ccef19ca087401c81910326023c0c186090bfa1f0418d880f0ca202dc32a836105de1b741e4800f1f8232ec62b8063037602ec1198c15193230ec60f804301b2027a05dc0b719a9003e01c81830c1217f43e0831b101e194405b865506c21b741e4821d05de193c049818f01ea005c0c9808f0bea194c303818901763f641fd8e9f1d8603941df800f0c8e11b40a581d118ae04bc360876d0d6202f412380d9183d091e66f8cdd08aa287c510421d99ca00e405b80e7011e060c30485fd0f820c6c40786510caa0d8436e83c9043a3f041198cbb048e32ec66a8c870376018c06f83491e7a3c0a123c08f0f823d0c1b5421d807202dc073821d07ce024c32a85f50c9e18243028653031e00ac08081ab05fa02bc10b83f50a850876328865506ca1f0430485fd0642023c0c1880f0dba0f241e587c103123f641b580930c9e063c07a8101048e31fc63e8c2f060e077c021821d00221a1c37342478c9e024c0c7810103763f643e08189048e037c1a480bd1e061aac130878d1f3a1b540e3814d1862098c61a42478312329461b8c971f9a077c78d824686d71f046258c53189a06c406f83491e0609841318f9d18a10bbe047819103261f04002864f17e62f847bc8bdd17be0a2c03181bb007a0bbc04d86a30f1e1ab405e84011d3e301a177c00504c209947ce8bf0848f03dc0a6812e816f001405b823517ed04d6049824e816f00e405b80930c9e063c0c985f50c0a194c07382370a8a0fec0168017077e0e6205dc2ef18ad02de67280390126193405b829b1f36097a05bc5f50ca200e43e086090bfa0c8405b86450746195411b83631fca03ac1b58f85048e052c041817b19de1f040c48183101e16fc0dd82ef1952109c25c8451026a1b043b686e51e0e02ea1b5c0b701d61f047c282470296020c0bd8cef01d63e143e081890306203c04986550c9e16fc0dd82ef195206ac05782dd019e063c21880f50a1e04bc789836a848f0f9c0348183101e)))) (q (q (q (ReplayFast.packedGroup 6 0x379c07e87131d8a1a6c0398035007636b41fa8e4c9d0f066406680c1086201b467480691d0317941204e2d8c6a347a713c3dd0b1d218624b848b10c134760ef8d1c9b7340fc1e64db186e20f322dfc0cd00d2193c27f85be8f2b02743ca81169b4716842a14d2b864a0b541b4484780d601a44234cef8c6633aa3bfc2e10efd2e6e1b68b9a990303340358501190213fa554c683070921ae2b08aa90ac51e9e3d38cef00d611c40368e611cb2376470f84570c8e18bc2a9886a99df0334035850109fe18c4640c43908dd2116422806b00d222566bc81551a71211e41588471a5e01ac0348865829a34e2423c06b105621160348d4c905720ac0a981591b6920ae6dc814f1b91208e64081868fcb03043f1c32703b51f7e06680c10b4610c23d3c7df0f4e052c25d8631019a0304322866d08611f7e3f187a7019a12ac280882300da01a469588650fca1f7c2f182408fcb0334280806b0fc91f8e3d380cd0956140403587e31a5621943f2c7e519de21aa411c06d1c3d1f8e06680cb00da15342eb87df1c4e153c71647df8aa6154474047a78f4e34ac3ef88651a5603342578501096e032c72c87e30686392441588230736211a411c8450666208a415c82b06662252432c0cd019601b431786450ac2158c3368aa88fc7033425785011cb233ac31788470fc60e6c442885789ca215a3f1c4b70fc5211e43284e5108d34ae065806d00d60c5c3198ceb068134a61a58d278dc61e7262bc32d18ad348e38182f49a4301ac0348dd51aea054c6fe45498a920bea3f1c83509ca20ea3d3c7a709ca1e8a3efc7e309ca1f7a68fc06d0a4a1582004c28900113476144872099b3043408181a4990f0db41d4839c81c3012407080848e7f025c04a85ad0afe3364409880d0a5a165a377c5cb0a5a156a367c2a92071134606280c30bb106162688ef080170f3c2de86b10e7d000e1328003030a00040058c8680071b4436786ef0d4e092c001809a990f0a1c64346e188761aee1be861082c7058c0a14223851e088a09bc1bb026d0aee1ea84f8843f1554047857f03c61c8410f86e10dd20aec35d85bc9a3301ac0a1802501a122fe45f85691179345e31c861084eb149c3cd82750b1d344e1ee83fa9a2314942a14d0f8c7211a21cac32d0b5602bc13f438d871a0e540184d0d86660d32407c097012a203a683ce531afa0eb472d4d039aaa385c1d68e189a03383c70d857f1c4130d63178cea8ec330d43b04cff84120c0a3fbc7f71996200a3fbc4e50fed336604b80950b6616d440b8cd9102533f606480c7012e02542ff862f19b921ce1348da2909b21cc272884c99f7025c04984da99ef18bc322488b911621cc276887e911713a4277888a99df04ac6ec4ceb8ce21912670c4a71969337e041817e99ab025c04a879b012200a400a859d19a933762ca85970b32175a66dc2110a8933662cc859299af125408a8eea99ab0fec210839899a3024404981a899970c9c04880931995333e06480970126331428084da999b031c04b8345001d332e0eb81a692b718b44ad4cc9806a2f861ff8be0983f185c60f4cc5812e024c660c43909b932fe30b8ee69977024404981d1034d32e60488093034d32960128141029202440498cb319720bbc652881d196a196c0d34ca599720bbc0488093034e00940a08cb902421f2c3ee862105c2044c094832705ea1fb43808705194a0c2a65cc02502821fdc0488093034607442728802996b18c476c4cb38122024c0b3816b0345313e1928c4e99631fb4657cca50fb932ae27587fe994b0ccc4104ca39e2e04ba0f7c1ef03e21842650c08f08021b9a64dc0d901be34aa64cc1230605325e3118668992b0a6c138878583ce095a2f5c7190e361c0c3c285ea992701340424c918aee15cc5894b0d8ada15c42b48b0c8f271e4c3c04afb89c62bea647c06b08e13236290853c9917016c3e14bf797ee3a22632c63118c9322626783cc990f099404d86a90495320e394807699031b3c63fc6a7013931962538c6498fb3ed404d4c798b4e150a3b6c0450ed931de04a82a501a131c62ce859098df03740394c6d836a06147e4813098d7016c0184c658cde3b62631c0e902ea0212630c52f0c6e184262fc0c50186175262ec4070a9e0e7a62dc10702913166171832b05f9315e05781aa98a7225c1b44c51896a192a627c2cd06d1313609082fc9897082417d4c498ce2198a623c5b10cd1310e309866d10f109d61538274988316643314c3d815e0a0a61bc66d0cc517b62f6853c986b1b7c17945498c1a1522619c3dd1539309630d852707ba135c612858e9863125c3204c2f827a18e42394c2d8c720c6a615c67305b217a2614c083030130962d684e70ccd308617083330615307e1918662982f0c8c17e4c1587ba13722c1c5b10b05304e293858e9823075c1b14c0f87ba135a606c3d909ad302e2958030980f19cc16c8368980b0a941a04c038f061902600c61506bd2ff6339866297f314ac294803097ef3e941a641d583aa0342136c2b904d91b6e36d826e97e7079c12c4585811e02342c24bf1859a0d822c2c5210b092fb61528344801301943998f4f1e223d4c004821e97d3023c20186e697cb024407180d097c73da43964be186e20ecc1cf8bdf8b7601da0e5c0f103952f7601d80dd077201da5e4c52d0b1d2e6e01d83ad073e) (ReplayFast.packedGroup 6 0x13bc5b94c73974a2f4c5908b87073613a473f4c6f89c62e2261bc613186d31b62f9866298d30b4c1414c498c263122633c5af16a91e4e3c98640989b0b3414147a58f4a2c62440c8811d1130962d98c96982708342a24bfd841a0a0a41ac17b078205da151c009106905e6041817883db07b4151825e9787122c246847715e92c56245847711c92c4624088f0961f0b3c1414b0d891612344d6400b8806002a10fc287043d000e145800296171674612476f841e1dba342c1b70d091d5e07f87568e4b0364392405f81ae017a376c0db0dd9093606c824c8e3f037438f46298c3e18a2543c0ef150d045e07c81168ac70ecc2b142758cc209d2444c5691921221607e8c6c84970a4412541fd81e207f238ac0350e291f661958c4c8f6b00f43da47d78ce634aa3eac3330e191bde33786f68aab022c0478c7518e602346348fc118ce402c63d86050bfa15523e9c59b18251dae0908c588c930a8c32446db80a6085a2b2c415054e03422aac5550aca202a2c2c58503f21b6c3b547cd8fa61f342d187d70b4e15d43ea47d38cb2168c3eb87d30fb2169c2b987d48fa71bdc3e984e50f9d21c6256847090c7005c016839890c318342b048578a4e166c2a2484f86da0e82425c413054e16342e9422383c6088a423c5730ada2a52314c47b086a1172312c6290c3e18945e947e58aea15bc2bc8bc28fbf1e9458b85af16351e962d985b116211e36477856d11d51c5e2b385750ae62c5234ecb0f161a2c2a2e7c0350b9d061608781848d2705b41e180e08cff14c401845d183da1a722e7c0d518fa01ca28bc41109a613fa138c59d0a660f6c2c7421b806e31ba0efc1e5045d04be2e780cf0ba1039e23e848309122d0a066c5f90be611ca036c6930ccd017e01e87fa8043145c3314009801201a4010805f00da053c0a88d7880db017c3c6806b00d234e41d88dd680bf00240898021108e052c03480e7074e01ac0368c5500bd01b603480210012053c1d380e70296044c4238bf500bf033406087170a321f94218402180d2212c3c6884f001201a4035884b1a7203dc0368d5517ea039c3c683a7019a030402f83f51a5a00f41f48d7707fe0dc43d28431025e353401086bd043606d46a381951d010086044806d00d23554065805f004240f47b4867b0fbe0f3c0ef8d650afa354412c826104e2026c06c8d6c8437212c034800900d634e41d3878d0f4a03dc098845108ae116474d8d78825f00f404480f7035e1ed406b86a50d423cdc33f86e7043604ba3d2c00900d2212c1fa8d2d007a01ac69c80f70f4a353442b81af0f6a11443528f3702611e96425878d0012044c03580690a3214546bc817d191e35ec22987a490af01a4035884b1a721e34004811302ee353443087a51af2116442b484b87661e323d3c1bd08b204c23c6c7a71d2a1e9c004806b1baa053c01b83f51b5a03543c64339835e0ce23c7c1af01b61e3a422c3b91a111f7e04681e30cf51ed606b809c822f00f408b47958d6e1b32389c03d01ae1e52004c713001201a44278d7486d7145c1b5471387721c4a3c7c1530f1e01ca38bc5190fbd1c4e0048e868bcf1684688451380d6182c2ff8472802716cc1998c9680130e9c00987b50a260334060806d00d2039c1f483f5001237046d685e708621c4c0cc8e808e2739542738de709b6133c42584e510e1179e0348d7501aa146469085e680130e9c1f483f300d2039c00987b50a26139c03583b31a5e34e46bb84590012145c3318713033212a46a384db099e218a004c06907d235dc1fa8013019a0304218837100d201ac69c81bd00da355420280e700be154c38b872d207a0f342678d47033217940c88d6d193600223dacea300d235d41d78d788ac70ee41dd8e7a8a27144c1d985628b7f078c39045638b7e158c72b47a3851e3d6a2b1c3bb0a27158c2df888900d601a428985151aea34e46bc8d4d02fe21144308ce10f6a12443d14023910a3622009c023002618541cc488980d2364c1d78d8a8b7f158c03485bf10af143c6bd47138e2632023d3c0691ae916fe2b1850f0b7d1c4e01180130b4e0e622dfc3b31cb1158e2b187130f4e16fa427c3ab1ae516fe44483a710ae12e22b1c5bf0e261e9c4448069109e12445fe8563110b0eac6c145638e261e9c444884f092201a45fe8d930b7e01a41f48d8f00da01a46af85630aa622125fec3b30b7d215e2b88eb28b7f1c4c3d3888910ae0e9c034884f09222ff425c8eb51aea34842df4bfd8f4e22245fe8571110922063c187031db5215e389885700d234c46e380cd0776371428787a7111215c42bb8885110238b428048578766215a759c577110a38b4440486182aa115c3d2485780d234ba389c5050e2601a46ba87a710c20e9c03487131af201b46aa87a70046004c1d585531ae612e41cc8e2d10ad3abe29285449d57182c2ff846e9903007c0098cbf024d2ff60668e7f0a0218d464047e58fca2ff40ed4db98e060bda2b1c37107fe03342a6850109fe11442628db90749157e2b185ff0abd1c4e38983b31b811c4e3898ea302e23aaa751c3bb1d453aae1d387a709851c4e1d387a700d61c4c0a584990986375c0a98dfe8e271e9c03580690e2605fc3da84971d470ecc72b47138e260e9c74dc7a709713a561dc8e8787663932389c3a7076616fe22885bf00d637546fe80db1d0e)) (q (ReplayFast.packedGroup 6 0xd0418b4ac188821362470c61d170123764708aca8927124c23d8493092a23724b0c1d1027a337a46dc48911f1124e560848911b511e64b08479092611f457a4acf96ba249c23e8b8291c32b3c23e88e09fb3124424e88f092ab00947ec48a1914211ec24a88a29143255424488a09fe72ac42428ac092cf0fac3314961965a23ec2438aea88f323bc23c8904915725844b3847d11553fc60a0846e9fdf0eb40b04fed8c36187c5c24feb98b606927f4c5690ae627727f3c5210b013f961208c9304753f8e2b58bce9fc304ac6eb4fdd92da0bea7edc33306953f6600a812719a13f5e31383330b620ae4334474f86661d3c6c74fd58c5e3b6633784b11db110a633784b51db11066214841901a13f4e24d88f49f9f1204593496389d61e4a21bc43712c53f361f781a89f9318d4308867f8a5e19fa113c531044d3cae79580309f8b138c48347938c361e4a7e0c4e516693bde3398ef68ec31d84646476583f20b843b2496d8402083c01849378c6e08b4497c52f0ac110de4b68437125e3c4c49b4eed8c723bb27dfc43b18c13ef65d584e516953eee04183c49f731b943504fb78b460fea5b1c4e316c53c4e3108f129f6b125423d88fe86cb0d940684eef9712138c59e46ad866616c477741bf837e1ab42794f05971a138c5a049699e0a2d124acc96909c625623b2c62d0eca1aea7bdc0ab0355325e64b8f7b17793ece764895e9f5f0b8408a82f48d930b8431686c89f5b13945ad4301822607d41804fa98956191a7d3c4eb09da2daa7d2c4e109ca255a7d1c7d51dba1aea47ec4eb09da23f2566c4eb1599390e2d882b91c8534860fc8d2104dd2cce2728b329e3f139478f4f6589ca3d927d0c0190056049a599c4e11665371e20b8dc69f2306940d38051024d120e7c88ae10906238a7c9cf9315e211f44734f9f818a1402748ce910c813e6e24c8aea9f3308442a34f97887618427cac6b50e593e4e23c849311fd3e4623f849911e13e3e3228eb10c6212ea02ac05503513e361c685429f0f16c46c74f8389c23e062728b3a9efb180426e4f7b8b5e2ed27bcc5b10c4e199a113c2270ac13dde2b08f7384660f127b8c2e106153db631b85609ed716847574f678b423b027afc2130a95100e72e8e6308063d7a561cac31ec53c362468491092a239a59ccf0d16712c361c885429587123c2498b0693a32d1424b8aec936728c42458a0a86130b843108308935b3d9c56149a7934e26b44e8848b1375269e4d38b0d092e268a4d3c9a7092226ca7b3c497156128465088491140d3d8e48a88ef091623ea7b0c4110a013d6e05f80c90861323e7b18f0709c226c25e1cf611786323c7ad4f6589c22cda7a5cf6117863d2c47d80e716593d867b38f651ec13d9e5928b43090a2b8a7b2c47b09222bc27b1cf0713653d86583847916ed3d7e7308e631bae395c70e8e3d1c6a39740de821e9eb72cb423f8aea946f186c310861d146d242e48584e311f53d660a18316907720ec27282a29eaf08441804f558ac2156c11585d493873d544e584e913853d5627684eb137d144e27f85129e9b269c2bc89ce9e97126c240849711c932e605f81db1971038e0d281a901c6076a743ce8707f53d2615c834a9e870a6c12c4f418426151a79ec61b1dd50d960e983649a5318dc11685250ab92b362768acc8cd334a43344d118b4e344279ccd8f066634a2690cd210de93cd625786869e670ae40fc877e9e6305042394b6589d62d92795c6370a621842793c4ef09d62dda792c08504853c8e1708eea96e313bc5b8470d8a56080c2a2450d844e14c40f9450786663c8c2868507069a349c3864f2386663a2472a87810a123a343864d8b8b42362a78fc95709c2256278dcf1b16753c76199877e869f0ac41a74b39967213845a14f1b89c22d1278ccb3309c22cf2787cebd1e1e3c52358c6b10e653c5e02d83989e2b16d431186669e270b843bd8c029e1b13942718b8e9e0f138c27289c49e0b138c2728b909e07138c4e54efd8be617dc2ad4efb886a17c2605c54b0a8a0e5c6054ef785b20d82777cd291b1d3ba631b831c996b12bc65a46c18a4a17b631b8eba889b139456e44458a420b8431386bb0e0e1c0436085f1088a323217bc75b0e060bdc179844d0bd93b9e0fc8ea39d463a22769c66d1d950d3e0e0834e9da312447444ecb8c661912764c1f90d770b84179437b86f61aea760c1f51d5d3afe23d848d16e13af629185b50b013ade1708eb69d7708b42b04eb986fa14da75bc1f505e53ace31a855a8e9f1d3c3ce483b801220ea751c2e11dd13a6e20584309d2b0bd417089f0989b0c946264c8199021902743c40b20652d962768b649cf70c9462448418012210272ac33317ed38b6015802d04be033c8194de7805a006c0934dc7884a03426e2c6130cde198a6e0c43b006136e67df864090e304f44384dad85a20a0a6c7c627066619a23afc6cb0ebd362e1be83750a85362621e80309b0712a42344d73891a12445824d6d8c1617fc2344d11872234426afc0f10861354620985d49a6314946964bfd859a2ff2695cd2b16ad34b6317855a9a5716cc5a74d219dae0bda670c99d0666261264dc5b10b6a2c4a64bc5b10b6a2ec2648c5b10b6a2d42591c4eb09da2c8a58ac48f1629323e240849715c132066dc878298f710f43084c7588e611a409d84c296e7) (ReplayFast.packedGroup 6 0x5ea065c5a10e1a402c12e81fd0c2a15140658093012e27942f2865b03ea207432181131b6e199c640861b12d1199e78387d08c8736dc06484ff012e024c32186671cc239746f484cf0ffd199e06384b91966282c31c860f08e5190e06484ff018e0d0404b809303ea32944d6861b1dbe1e04746864308e2199c11b817c8ccf17a4332c5ad162a199a321c4b9029611444ba81f51ec619946f288851ba11796049809713ca031c1a0800f012200940a58ff513a2069c2f2816f012220746db893f15b91136591844d1ffe39d20cac5c71d65002e71c8e7f1d0a38ac741855306e2002a065d02b0b421c341c780310a8a07f430a80cb032a100e220818d07d213720cac0f507d2100c25c8bc309fa0654235ce611cba37a420081b9099e061c3698039079a0dc472b41958232041c0ca817a88070fa432d81f508060fd408c813b185a10f40d1841b085611bc06886430596090415585e8880710f432a865b021a3764308841b0856186406882cb137a17a481685ad1ec62ce2065d02b0b421c341c780310232032c220818d1f9a1372065d02b0b421c341c7803102321514805825d03fa185423584b9178613f46c5898d027217b40be8233046e032c201498d82320cfc0078663131a0fd40d4468588021a12617d003185d30b630086030221263608c810702fa05ec1198237032640ca235d02b0b421c341c780310a8a07f430a813b206211ac46e8c2d13ea3762235c031027610f408c81f5067e003c1fa841b035206ac27f810d038211ac30884750c3240b459c86410f161b8c4c6900f069940ce0d5841b0bc20abc0e65031a016362a816c9ad155d40ae2d083971ebd402e2d085270a863fce2a283e9201507f62d08615064e19cc6158ed50cc6150c1fa83e91e3e003c0e7895503f93e5e19381d7180d000e06c80029417130c50584b89ec73d8c4c64f27862e08c42a28e318c1a17fc18d41f3844a07ca717c085047d3826796869698eb15643084a1b89ce1472505c13d068230b24dec9a70916241c2958fa30e82139c0948c7489f313e406849ad937a3a8c50d452b941626b2102c52b040a1512702c1ab034e04043954b8f80b2049a591cf2716462e3a470c43b06fd189631c8f96842b18944704207842a081a701c51708e1369619581ab034e04746d24dbb85c63182559c5c50b2121967f9847b09222aca415c82b1a9a21946974da98b82164263dc63518f5369604980309b3b19242af494b8cb606aa02ec11f00b921ce71788731c0524fe71a8e3d04ca36ba335cedf0f023a344a58931127e19aa529c0971b75144e30585ff0a56294c2398ca50a25362e6c5841b20652536327894c84d309a47188da904ce3822134cd9d04c609a46d24d9d9b3a09947024931866624c24a6c8dd1a2d252e4a584e5129927966608a8109b526364c68ea313c940a609081daa04f18042b04ac1831a2b0268bc4391a2d40966c5903294a7294c687502385360a842c850218536095a80fce3b1b5609a4705501d80b6150a7c2c10702811e8669987a09e3f069c7c281aa9b770dd40184db79b6e29542488a649b6f123478f4d3f855a0d12699cd3f1b7634cc0a98db69b9703dc0984d4f85aa0a0a69fcd4f1a7e05646e54d4f829a053c6a74a1b9452138c50d501b854a097a80cd035001d28460a1831c9417284424b8a0a8d171a2c17942078656081a80bc32b0c1a3aac3ec82fd023a05027b0cf6109b9405615685d8927f250c276893e9843189c6104c7588ea11c45e145138bfe182c63a8512a0273bc40d2500f866640364f684e113dd402e29385a10fa616540f38af4a0131dac171831f863e0c5a289c1eb0a2600c27c1ce471cc2199473147418d761d046104c2f89fa30ba388cdd71af238f470e87111bfd282e5008a07091a282a103c20712fa3e0a803c63711ba1842802cfff1495400e4d78ea314193e6e14e855c9f07047417e444d889a2b2a7b1c61b0c8201b43c084e71d1a2da458a4f039cc638d472b8e5d06e2153c005c57f001526f678189bc9e3f125c52749699f0625a2748c31d021618426f5ce3d1c1a098c71a4dd98c7231ea5a1c5450c1a0bea57ac5950b8a095a4c1c11d006125fe5a18415031a13fa4bec2e505ce00c246ec2e91d21119646e8ef088bf119422f861092eb37ac4428dd88a473c7c4ba4437930625fc4be8523086d237609d81768197032c2ec81eb02722bd2065c0cb055a23740184e9185d600c2639c197016d239e47388e309362b8a473c495091a239a5b6c61b1d212d0e20a80b680db186c0364b2389da2db247fcb2311fd2b0e5618f631f362d0a598c18d09b9237609c83168927124c46e4acd8c7210f417586108ccf2b343334b159662199a4e8cef10351241e58a890713a130be6398bbe9663363c4f784eb13d92c8609e831695bb35e42e78dae957b04841814ab78c1e0c62529c4c3185e12e24f5ca5309de29424d9c33313d526b64d98a18891726b455e8acb09162b724d6c9ad0922123455b4b1596422d842458bbe920f12442468b088693391c71e83491bfd23fe59284ef166123f647e890709de23fa241cb1509053ffe19989f88de71bcc3cc4ffd8c663fda081c103020a18427fcc0c503b53fde1758318839b07340684ff583521cac0b8c1a702e206a266fc1db03452b365668a409827149c2cf8c1295eb))) (q (q (ReplayFast.packedGroup 6 0xa1c1614b0d8c66191a57ac32d0b3e371256ec10702852b6602581268d6303a40ed45bd8d6216f2561c5a118551cde2cd873680c7018c032830c957b03fc0a24aad822a348a53fc13d02fd29ce15581de947f073c1938c06946f24bc46e8eec9417016c10b45c78b8e15724f5c6311f5126f610889bd05f6198432d8a3f0a8926f6301860d0c8a19642a249ad92fa00c408d82fc934f084429282fb0cc21512455c64f186d228645088aa931b185c6dd497f8c9a167462449758a860fa457a49078646289247ec323110b084451243e587ca135a43fc22d047521e616c86731ed617a42a2840f0a4e1764155823a90830ab41c345f58bea08ea41dc05b14a51d06313874090032b642728ac48fff072c234401186de011c00847f380c23fea3e8c03701f2036c0c38e0900e91e8e2028c868ddb0ffc1b8839c84b703e40d6818683e3096c12b81f10b1d0d6628581b30dd90d4e1ac83530cc51e861b683a908960e1239bc5270b211c8670e83071c8d1ace06e80768d0b200427287f2838f036c0e38f7500e919ae33988788ccf149c2cd8b0c8ccb18342ff831c8c87169433982d50bd1187e0f7825e8bcf0c945fe4513829a144a2f2c5991b51158e0578aac8ab30cac55e453f8646301a295c59d1a2508162d4820482c703fc0b144298c6610a2289c1af1b950b4e16982c701a1122e025808488d70ca462544378a861c341c644038c3e300a1c3c0f11f150c5615090108547149466d417d810604f4256817c83fb0bac17486371a3e149449b838d1e822372069cdc31af2053c6eb40a3814631a2065ce3d1c1a36bc39b8e1c80171684005832b04222d0a005c5a100160cb4057820d1b59002e213800a8183024404b83fa8017032c0fe902b0986002c00f806900d6030409381db054621040048f0d0f41002e06581fd20561684386853901a6152c2a181f50c1614a40058315070e00c45408ac0870f024c04b84dc862b17fc30584c3198a11a4755803109ce03fc09f810701ea0cfc18a8e4f1cae37a46e18e4706da0eac4a08045070d002e2d080d30bce150c294870d0a4e032c81585391d0e024405280310806002c21b84c301c22f0c01184fd01ea393c6bc8e571cc239746f4803b06da133c0dc8187070f0e1c35986d28047158c01144378b42150c2938d8a801707f406584c30bce16842a581f50a8614a42938e8701c22f0c21b84fd0e1a09742ff860d0bb6041c0808193063634cc1a0896f019e08a4812800b089b23f44b4443789fa393c6bc8e61077227ac61744038e1a150c29485271d0e024401885ff0c16152c2618f450a26119c0ef824f1fc9034e06584c303fa40ac2d0870d071e10dc069860b0a4a14fc201844d1582063426e83d50a02119e09f8eaa889b100c2ff860b086e130c226846707d213f45e180f5098611aa005ce391c560a3c00544678bfe1834083864306421ddc1a08085059608f2201c40301860b2c792444d9e8a100c09f846e880708bc71782db0475034e06580d30b421c3481581fd071e100c21b4315934e122c4838fa30a5504de73f83b31b25034e065810f0b421c34226825d01a6151481581fd01960e3c21b80f50986185409b854d062a13f42f6833f1bd238d47308e4712821b347bf87a31c3a08c41198d8b1c7a35e472e806101ba1a1218ac43d0c6a0c540848664862b10f423741378b421c34069902b03fa032c1c784370986185409b84fd08ce042c07f810907d2199c07186550c220c546f48e611cae397470e84cf0aa629fa233c137089a034c06584c309fa362c6f48dd71cc2395c72e84cf14e504de2d0870d089a034c81581fd01960e3c21b80f50986185421e8137027e04241f4833f001e39746f48e470c22250423386d31cc2395c01c8401099e36c209bc43d08a203d409b863908dd04de2d0870d04ba176c19f8de91c6a375c723829112821b3479b8137060e38741178d8b05563c0a0f1c8dd1bb1034e06580d3021f36dc56140d38b421c34226825d205607f4065838f086e0404087810d020e00942ed85e5098625a427e85a10e1a097430a866b0a9a17b419f8e351c8e375c7308cf31f06023414881bb0c2217242ac85c71cae3874068840503c6034c390466b89fa16842a2866b1f061ddc1a082a905963f92335c5ad09a2324c0ed8d3311fa01b446b46678c76199667986108bcb043c08384c308de17f431c833f1c0638d4723829108e225fc781444d8b423fca21bc031171e024c04880bf19bd032e41d902b0b421c3406585430c1618143068529086e19ac01881eb0126025c05b8cfa886f168406585430a521834305870d201607f48158e87012200c408c8667086e044409c813b097225a427e833f0bce113451b8edf0f023a343328f82886f04642d085430a523a1c815810703261794294841b09fe144a065d02b0b421c341c780cb0c16183421b866b14a600c404984dc8cd70464560818d0222137409d83d50a0110de0658525071e402c0fe902b086e031c06483410bb213fc28984b91786025c0498f831cba37a473084cf10fd10de065853f071e168460584370ccf17fc3058475178604ec23744378b42032c29f838f181614942ff860d0e1a402c12e81fd20560fd420d842b01a213fc1658513097209a421b82290a4704e418e4437886e19ac2914643863608a41a045e58972) (ReplayFast.packedGroup 6 0x38a406480c7012e024404a8093102621bc32c865b0cde19b413f80b7100620842ea88170f72136c6558e4290df1f9c3ee80c7004e1914410862f066608bc689880c8fcf1fdc3f642238fce088a435c2b91c751f9e3f3881c90c3031c1a248438c0621823f3c7e70cda024400a80931086020c7588c6302e6068a421c7e7002a02fc042866d07863ac2412c09701263df23f3c7e70c963ac432c80c1077e3d6a3f3c0bf002a1f9c25a86f701091f9e1e18f5a8f2319cc60f44df818e0d02111c223101a137c403856b0ace359c769881689bf088c6ba84df0ea7031c013822f068a355c3fb8cb08e7f138c41b46e9904a1d4a266c0c9018e025c04a8cdc860f32940638027045e032404a857d0bb20c1c26684df8aa62032266cd530afe358a183c0c7004e08bc04b8d7f1a7a357441f83070fcd088e063873f044618dc1a242238446137c188c0c9018e21aa111c6e90622088c094873f1aea031c3c8860b08e60d147698097012621f443784591b2213346a547918ac2137e39f80c709bd1ba639f80c7012e024c26e86010c16158426fc22d0689088e39f80c9012e024c1118311198a140426e86010c16156c2138cd51b150c4606484ff11162234213889b0aea108442142238e7e025c04a8093044635146b48d371ad6133c18842239a6a088c04b8d768623031c1a280c9018e025c04986370622157c7b687910c16137c770887c844735d41b883ff0e7e15340128d3b0dd20f3439d8f4f1efe0e941cf845107560524182831104463562374c37107fe153401280931a8605246a086e90e6a0e7c1d58d49099e36126a1c37107fe1534063809308a235841d24d3b9aea0dc41ff873f0a9a031c0498d3b1a860e9c1cf8d618e663c446a083449a8700a400a83989a830c1418882231a86133c6b04d3b86e20ffc0148015079a1cec7a7839f074e0e6269ac54d1aea025c0148015012634d46a08d3d099e10141b883cd0e763d3c1cf83a707560e6469d473f8e7e3c92445c0c909fe3194281473f9e8a1cfa412d03d07991cfe31780c9005240640638097012a024c3228ceb0cb2196c337866d10da02dc696855f09b6329430584731ec608c439f8d811ade177440b473f9aca208404b88251116364439f8d94904b26cc4124d65812a35927b1c0c7017e024404a824305020b727a2c62f1b193c9644e8f251e8318dc6c64f258fd23adc781c7f710613ade1998d7097e30c945f84d8d845a158430683189b0f22342b585671acf210c211889a9ab736342a88d5a913338a404a8d67012e361c6c6857f113234c44474c0b8b4e302a73ec02f005a0bb272ec2090ab130de2d28c3686cb0cb41b244f787aa13dc26b4e29812a025c3cd427b8652082413d4c29895a30a2074c0e91925275e2fb85f31d7527567f489d50ada275a61ed0010ab904ce07b81328e9b1cf43a6436585a60d925a5c0790b7716ec3764b2785a207d461e4ae583ae1472559cf690f69248e32e838107f511a60dd8dca843317dc32e8ab282fb05f410c8db708d108660be8427043111a623483af19d111a6309844915d5086623484490c2a184c10c44698c2a112423485770af22d22234c61515ca15cc574421996962d742ba8aea82fb11d459386150c26185c0be82190886108c48784691245243e30a8613137501ae0358e92888718547148495121e10b422189191caf15b448d490f892a12346048569121d38a630a8e4f085a38942b48fd31679389659f849b11ed11a623489d90ace2782604c48d092a2442221ce4f0ae615a42214beb891a125448949bb96962d742b38b5288d318543098923022a249c2b3891c88871254490421980d617dc2f985f90ab61584237822d055638920bec5f70be638a40be822b0ac105f6309817d043211245a9421988461124727417d82262c9c0be861308d208642248a188433184c30b8219089226ea10cc0830c5638a472b85670a3e184c1708e7d04322fac2a88c091cba1c042f8844314dd08660a583a7006e01e434d86ab0946110c10c4e7d8cae184c32e82ab053a17a42248b5c861b073c0c0421985c218ac7148b271cae147c23a85f30bf217c43bd87010e1e0864186812908dd086610c85530aa2346c72ec2a11d6e08ea72bc6130c2a2a62234c11308ea020c2f985f90ad2395c24684691cba14540c04e5d8c2a2a2272bc4231c9d38a67148b269c9f18547278b478ada15cc5a34e4f8c2a38be5a4856916a138a623a806b0be617e4237813d1c4b32946e34e138be617e4206846880d717cc2fc806b08dd2c9e3098b2708922cb2701c2cb04520902593c4490c2a2c9c2b985771656108c57049238c26185c491811513bd1e8602287a09bcb040c0184dd9841a16a42a241e383c600c218ac4150629104620a84111791373601a87f29b7706d40d681b91b9936b6149828f050e384a6d4c661034d364e32786629b17105462545e58a5a1792699c5a70a95348e2e08bc89a3f025415383869a2739142a98e1499e70f641bf4ab78c022ada66fc635044e24bc0184cdb81aa01da659c2a704bd20fe41f8e250a9e38a241fc5530aa239f241ec83f107a15b44214c6986460da2625c2ad0ba9225644a815f02a6375a07ec0fd026130be07e8186985b0c9c0d34c0383de095a5fec265050e0afa5a1c37107fe0e7a58ac03500e909362bf824c8587)) (q (ReplayFast.packedGroup 6 0x11ec21a8411151a148478987d913210c0631a8a650ece21ec53a8435060218d47da8edf0f021d1c31486190c022334208812b151a116c2bb84e714aa135c1e38fe7084616c4547487b8c6a2d8c18086351f6a3b7c314887b09de29ea43dc4350f021d1c30c845b02563f1243ccf6109b121de30187d88eb7138c53d46298c6e18a451585730aee28bc2118a068c5318dc3178d11140e002c2bc8a2e8823167431a86010822303a201cfeb02ed0c0620189d306560c0431a8b7910ee18dc51986190c0619043c187810f121d0c3a3868f1eae044c0908917168a04ac21a862902c2113c1d68d111611100e18085a70c6a18dc51982e10c322de443b83010c821e0c3818ec105e50c0631a8b7910ee100c31b8a330c6a2de45d6830113a625a443b8ee712ee1d6c43d4411882214023adc32d168a2eb443c85a5164e1d6a180c63516f221dc31b8a331d122eb44b4863516f221dc3c1830110f715cc5de43018e860cac31a8b79168a10d45d6860310f2113c180875a90f32eb41c1842316111d6e3ad8c8d1772168c1ee8d2290ef11ec5a2487587ba2872436c60d0bfe0c62433c5a9041a3aba430c8bb11b20ccc461485f8542178c16e471786463b9234ec69d11121c5c58e4855825e175c209859490a305ac0a1484d8366328241ec0f3107921262c68cb289f7103428784fa907f16745e445578aae31d241ec2a11f1520e606d815f00e920de0b58f6e9067178c218433d80d20cf2418c40f0a1e1402417c16b1f8d20b63a28c6a905305b4413c46315b920960b680e48b7f02342df4821983611ca40ec8e71e1a127424b88f284f71694168827a902f290c19989f09027291419989f2901b24e4498894683bf077c12148079bfe35340ab8dc89007401455747f99d1228d23f6c8bf11811fa61b68c5c8fcf1f9c2a885531a351f9e65b854f19590036006839c8fc32a941a647dd89ca2eb23e5c33313dd1f16076848a8f7f112c1d488e28f730ccc4f3473f8b32408c2e285e8867b03ac068401d85b2090a002c01d000a138c270873e800b00143f44269845a0902002c0050fba0072002c01d000a15e42718307084220da0b8c12119a100763fb801d067a1f8200ec269000a0244014801d0f9621ec71485a70af23a1c1c88838803b00743dc86610b4e05c42728cbb0fce00123dcc093012e136c3278617000a18f419586631d4a19da134c0050192031c05f80970122005404a802701261ee46d487c5034e30b466084dd065a182c2ca833d05ba03043fc87ed060e10c410b87bf077a09a23fcc093012e13743058601000a18f406480c7084217542ad883d0ae215e444847b98f721f123f6c7ed08f6123443347ed9092120442847e7910e15cc44147c58f8a1f86213884c8f8b00143e5887b0af215b441c8d1110ed0a8e2d382a282e3001442f857310a900760b88091012600740d1473f884e21420b8c7b902e21f840b887b9000a15cc2bc873f0f8a1f2a39fc7e70e7e20e23f3c5a70fcd1f2e002887b0ae621d22f3c5a90bcd05c63e580bf084e05c40ed47cb817e1fdc0ed84270f7200143e580bf0fee0cac0ed86170192031c01485a70682406475347e9800a201c2b988168f971f2c2b987e190f61f76271885e8f9721d43e2c4e310a91efe00287c50ae61efa3dcccfb0a2a333a19ec427199d007600e80910052009400a80271b4a049a111c65b197102de16885e8810f16ac74c4005810e02dc00287f7044500167818087016e00141a382231126361c04380b706230b8c1088a4684470b8c06480c7017e18cc7658ed3161a137c18d865b0cde3b940b38d1913d63d6a05bc005018e009c11787f7067a1fb440688210f96344a002c0870446001403780c9018e025c049881d0fee18bc1888645045a196432d866f0cda329440780b71ec617547aa82090462182c23988130fda1fe44108803102e1ee42768e428a07180c306855a810f088c043881c8853053c6df4171864e2552043c7f70fda1fdc043862f0c8a05c432d866f1971021e3fb80c7010e0d0c2148027012608bc4068caf0a051f2e19987dc8a0737b42a98de0810f10a43fb80050192031c04b8095012618cc7658ed309be363432c866f10da02dc26d8503102e20342b78821012e02440438095012616cc6f18def1be236646f98291066e0ffc06a8dcc8a07024c419882f105a20a441385b309d637da214c7f70fda1f2c3f4806f0a063b4c5868429096e3d6a281c0c70fee0d040648097004e05c4317863119fa209411785d90a06090411f82b103ea203441f8cb10efe388c26787e082e3024404986470c8a196c0b847e98122009400a80930fd2049c0d147e98fee02fc0ed8f6f0c950c463178ee106210c1e2d387e884470c1c111881d1d963b4c32c866f0fd33d6c3f3c39101811d4e2d08878860f088c71480c9018e1f9c1838753046e08d47b587e88ea71fdc3a947e98baa157a3a9c0c7067a21f43f488311d6e2272183c86104461f9c4458e290192031c2ec8753060e2262445c091012a222c2d48dd9041a17fc140865b0c8a2072445c237018e02fc3fb82dd0b4215142ff8ee11039151e30685468fcf21843f382228ea7031c1118e2901921764013822f0ea6356a43ece290192031c69885d50cda33da183c2231c520c1c44787538aa61d4a437c5a71d5d1f9e40e87e7199a) (ReplayFast.packedGroup 6 0x28da4a3c009128d255600489548b8700242e14d6580123cfa416c009105920ee004883a907b002441e436580120d926b1c009200d2fe60048bf880f7002403d4cdf8012337a68fc0091a3d0b4e00482d2870f00241c347ff80121ffa4d6c00913590c560048314886f002421b41cd8012073227cc00909f1294e0048a52929b00244a64d6180123692103c009040d25f6004897c8833002420c48dd801223726aec0091b8d25b6004896c98170024605438d80120e326adc009205d3566004901098ef002463b4be580122f920eac00903a9072e00481ca8edf00243b747c180121f0244bc009112d04d60048134849f002412740d1801203426abc0091d2500c600480309aa713945824a5589ca29526a7cdb714b925fe193897e9a9b16ac73d4d4b94ae15cc52d4d498b5602bc1404d45815e06a205bc5a5016d2bbe2678aee8d5318d426043e5801234641f28030843b002410e424b80123f7204dc03f04ce078404d86a90495260e00481251305350e07f81429a83180c3224d3d8cea0c9c7ae47918b461e423f7c2b10d0b0cb405785ab050502c6058807480130024342417f83a205fa390c7211bad002621080090fdd34ee49c860b181d34e62448ede80ab016402a4c038b1e16541538c029a6f0e4463c4d3583ea2c9a698c5ad113512be2578d2f8c62191a00fc02d003e31643b78a24938b2aac2ba8a5c9387024c06849c1938627044e2426384c6366a312cb8b09c62cfa303c63908de3aac303860f03c718940f14477891e11da22acd2f08b211547354d2f9cda115c73a440780ce101c7a84d23889612821c4c44b008a0e2268dc64f0c2234662208d18926324c421d8d889a3310fc0184d178a4e344e65688e499ff096c704807299bb167c29a82550b2110a62148d7080ef01dc61b80371b2d0ca61948cfe99b7325c5db48db88f6236a5d6c4410221159604a856493a7115407e49c193a613bc4e04b7196e22eb2666c4eb09d22bda4c0ce891d1e363a034c06900963792236c43908d925ee4c0856712f52f4e5e98bd90ace2f2a65bc0d9013901ce01b80db02b201ca2d7cae30b5d32d6620903f0dd91576301860d0ab907ce12a853503e532c61ee883e8f731ee452f4caf827e0442656c5cd179132ae0ff820b0061286e0e08a1a994329b42b68a68991b13945de4c898c1a0bac7c64c759b7e37ec0a68dd0852b03dc3894291852a0a447074817902e2a6a635c6030bf61824307861e821304240a44c638c1a180c304860f03de07b4659855c98a72c8c5d24bd7835a2f5a498c6351261151e10885468fa306b43e84bfd81b22ff2051c327014506de3059026800706dc0014c4187fe36c2419c0f310652b9633a8ae4912718d4449485f81e6217a57ac64d15e9243e727890e962b035458a4c37806a336a358c1690d6124be31a892e8f47114c3d142158c7a0852471c5a511c5239e1e188e693f7166c4fd4c1b8c9a17f43028561025d30461758e909813195478f421f880e087a5f0c0dd17c11d5e00b875697e7193c68b42158c360852471c3251a9d11e6471847895f32bbc58084ed15f1077e0ef824097af035c0e440fd836a03f2385c2650e152f56196902086af0d441ab86628b1b0a9c2c68bf28fd30eac3f44bcf864e0b5c0e983688ea31d443214bcd865a30da5e3c675064e314c3ad4bc1882a1752592c4891fc10b56192867305a92b8e5718bcf0b6a2f52571c5b10b662f322d7cbd317b216bc5eb4833881e20ca570c4f907c603423a8c40f064a3bdc60380f10ea123ce293800b0722368a472c5950b1e0a9c2eb48e391c612147ec48e391c6122424a8ae091c7238c23d88e48907120c7c98ae311e6121c5924bbf80b20e62077c0ef03b52e1623780ff1fe1054e6fc8dcf02a635525bcc2a9045d02f665a80bd11892d9e16b8368952729c42728a92952329bc2728a9096c72d742728bba968b06bc0e4433982a60ce2596c15b0ed91f460ac87d0816f19b405b4b27872234ca590c0591bce0e6258ec09904ca21ca588c02b005e302c1cc4aa580b21f0a3a6c169062d1286202850b08a60e743a684a0838b29540e28a3889e7100428584f2875b0eb44f94a4588023222519c1a700a206924f9cbdf0dd926360828dc092ef08a419d8b208a87150c4fd85291d0d2556171898d1e55251e30b897d20321842498c4ad08dd1f965918bbe8d3b1a743f289310aee15c45e049318fca24c45e349398b3a389a498c5390fca3f8a48bc02f04ae097415382709047010406b882291cf05cc3e248c1895a3eea45fc64d188110de21b870d17f20e347af489d896e2c3244dc6bb1dba363a2e1c5c50b85151e2a38ef491330c8c48380571dc92256116855e912714bc2ad489185c63bb2447c4911675223619482091449123e073848f092a126c592488b98123892444c6590cc20d82247c0e716ee039c2478b2c910f13a45c2488396ce13b45c5487d971a3e9c5d1487b976213ac5e8447790f6245447d84771209034e069887d1b6a057469c487d82ae0544697487b891a3ed4479448d891a2c42403c6010c1e0c6a3adc675064e30422dfc28d0e5d0b5616a8360851f0a3c2df4619912a201a180c301151218bc688800b14aa15e454743018c6a0c043c1861914e918a606f8f008c331864320847b14c90c0653283010eb618a431a860314ea))))) (q (q (q (ReplayFast.packedGroup 6 0x190c101807f136e0d5c2b88421062226aa1abc31113b901fe02389b706ae15b42bc820300fe17bc24a86048bdf01fc1ab85790ada080c02389b70bde18162108ae68bdf011c4db85ef08422c5a2f7c1150c363b7c79e8c810f0617bc263c1f50e861e2203fc047136e18141ab8579040601fc31e84210f190d5e10180470c0a01fc32189b7000a2a7c2b88357098e12542108ae8898f23e447684e31212169c27a8ac1086d0d5e3218047136e181403f8a9f0c3a0d5c0fa88d51902045465043578406011c302807f0c8626dc54f85710e8e0d5c24a8b2715d10d5e30e86410f061e043b38e8d10f62d7c5ab8ebd1e2a0f1c263835690f719043c18743022a3bac2f78789889e0e046994747964e23b21abca9d166d080e0238643136e1d1c108820308ce15b43b44203808e1d1c10181f506ae181403f89b70c72001443d856d11161e2430d85a7191210dc09f831b065e21fc6408b6d022a16c45a7487f91ee1394488487b8c86011c302807f0c0e1d1c10181f506ae26dc00285a7191210dc09f84f70c3a1d446408113022a2d045d68f648ea3244c27288f88e8f0d5c59380468c0f2fac5a0849b11f1181631c8615000a1934293859b10ae27ec43f8dd90e1a25dc41d8377180501fe09e80470c2a001403f82130406181425686068c0b011c03f8203042604f430a800506ae12a430345238ae22a7a1abc643008e26dc1ab856d0af21d1c581435789ee15c46cb407f80fe020c291823f04521d4203fc0470b4e04f402385451c620cbc32189b71d5612a423a807f139a0d5c2b88b05163e258c57f435797a22e7443d879280ff011c2a2860d1dda08a409e8e310c0a185400282bb01a201fc12183571f6127362b685790fbe2db458b49b78c7224024bbc213040600c24b0ceaf0e1a084c018451d86c6225c28e49018a4a3aea321c4230c8522564c18c5890ff18543268527159921c631e800a8faf35e46e181591bfd152e002854b071e302a321c63d0016011a10fcdf51cfe3a0c7158e411c723a146dd821e85ab1f5c002864310820b52436c42b08360342423c6c1008d01360268b29091223da026c49508f62402023c04d084e011a3afc4e11f8101360268a89009a36d229ec75f0a7901360268423008d1e265da84e516a91da64e684e5136d1d4631c813d095a0d04403846e809b01342bb856914b11d1e2728ae68d1f2dc45c441f183e2164a0dbc1b70639171e7e78b3c836f0b8c0a180ff05f9060627184e514f5013631b8047000a08b40c0892f036e0b646cc8751047609a40268227042d060602381b7045a18dc00282d90ea221fc134804d0e8e060434780e90a7e085a0c0c2d904d221fc026822d0c6e00140c08f4100fe19fc19d85c701a11d1e026822d0c6e24dc0418d99042e1a3e01582e91421159611686371fee3d62291c005095a020c4bb8a7f039621c222dc4e5176104a62728912808f18f4023869d0842116a023c1b708b6011c2bb863d000a04a42b244f7976213945a84467864226e222dc047066f15cc19ac2df14d90c8627289ce85bf1394547423d9592139456d41d9894a2582023ca97108e15e452b804710da129431c8005045a24dc2f68895044e14b42338d6d00622f0403e82a1078a016c11e41c383b20b5c02141b79b363d020c0c2eb0a45011e023863d0d3a10844364047808e2a5a0b0c4b315c904a619381d70cea04a41b1404794ce21b431e80050302052c0238ae50eb612fc094c33b1aad011e5218db7045a18dc54d84951dbe1e2c37187890d1e1e043a387830e86186c2bc8805132629dc08a8aad086a36940e18c81089e0b7c1978335066e011c190812908b6058427887f2830315e4436800503021d6c69e829f036e355c47441b790da1d6c69e829f000a0b5c0688db7045a15e43b48afb036e13da0c0c8cf0af221b452b81d1045a18dc00289370966020c0c0811f11ba36c418c486d98962ea42b6886d174d2eb60c68bac9b6f18dc3b5832b05c6001462c801f144a08b46db876e9897312c2728b489b6f24bc5084c4b908e21b611685ed112a14b4436840f18951da61168637064e073c0418269047e0b342f6860b0c0a17dc29887690db6047c0d545eb8bd60d2a6dac4e514cd36c60418fb104d1369676f878b0dc62db42ee834a9b4719fc68d4d9b86820ab444a4d9985c61c5c6cc80ff063913b66088a10890313b4240806c9b3325b44834d97960a1394574443b8876359a4d1c9a309c626925b3c1d916cd365655a84e315612c1e58384e515d530ae2d18c2a9b2317046154d8d86463bda236c4f508d9307e69e8fcb0eb5281e2d18c1e940328042728a0695e32be427584ef15e1362e3818ec894ab1594527842714a92f1e23a8ae583ae332c5e38ae49b1307440d28f0902f5361e50084e3140936162e585cd01a136063dc8a389aff0b1416780d09adf32ac6a447ef9d4618840fa87ef1b710d3e35d8edb03ea044c62b834f0d0935ae58184e115f935261968d489ad308fc11d8d4b81d602122b2cd4b14b90cf611d833d047d01ee16b807a801300242b249c38012270a303c0090c0d346e0048d1a9a33002468c41e38012078a498c009126132ae0048caa991300246444ae180122b82420c00910812f1e0048bc68ea300243a84b1180122c424c6c009131919fe004867e9acf00247e44a378012) (q (ReplayFast.packedGroup 6 0x8441c682ff05f6046c3a3406d8bea0b7c44186070602204c5a48b410ad22d447b2806d137222047518ee7022607d44af8685065a02bc6a48c57059a0a6c16781a91ff2270a036c607008e1d4431a85410c7e16b4273806d16bd1d4631e88f9097a2cac02380050b722c9401681448603220c2fa80470ea20b7c44188c10bea00142dc84e509c621c41808b8d0a5e0aec7aa48c1910617d402388c10ea320d43a8861b0641230644180470bea1d4441a85f5110618f425e8047000a16e4016814509ca2c945ba42df9182220c16f48c18bea220c3038215008e285c44589b91a6a3a8a16fc5f505bd0e3630682e505ce0e347cc488b842a084459348838842085243fcd11042921ee46d8b2b092a240a438cba90ad22ec2432c635000a2304113838b072600c409d893090bb18043058f5490b7247c45e833311bd211e6e881571ae1204e0238a170ae6284a2e3ce8b0ae6171a3c6c6bb13e11e262678cfe8eab2184723464390262a8a2e3cebf0b8d13ae44184eb16e516e62f5820f040216e231fc43915823cc22fac423042917be30782e71fe117ae1958a47060604944be45418c6a089c2a045b9865616e22a0c32b000a224c28185408b93172477b45b992fa15064c182fc896729d424488cc892f09ec10482d10be90d5e1068684842b150424b821506ad125e2a0849686af0d5c25945418af20854259863d001615c42bb82151529125e31e800b14a911b650a84e5145911261088558872f2e642748b7c842b17bc4338397042a293a1cbc5ef05460854321857916ae257c0238a1710ba216c2f789b9072e2b2422485050eaa07d435d8ea30e06127438c8b5f1e3a3e8c44d8d0d056e0acc0d985b90ee111265a084970f190e5e32182150af226e40238a170c4217bc43781f50d761b7c3c58397178e3a8a1cbcc311681085610a85ef04221d5210ac643008e150443d85eb0c7e08544cb8929133a26144d582b9135e0ccc7ed8d27188d08562f5847b0c7e17bc321854110f6011c29284e308920e5c3c4846d05c20bd438087031d1a1c6410a884712a2254c1998c46908f0ae46c0834a842b14940028865156a169c10a84f510e111b66c38a03153a0fa463c439789c6125423d84750a4a18546b98af311da2bfc31a85a718f20e5c327846d08722a74757813b03d2294a2f5c6430a8221ec02385eb125226744c289ab05723a243c586e31fb626ba2f5c5ef0a8221ec423878d008e24cc4fe82b90b4e3abc0fa8d810bd521ee43d80470bde190c2a085790a4a00144c589a11da21e042718e8d1392169c10a8eaf12ee2b0427387d513c521ee2488579108f190c42385ee90e33abc5608976908f211c3c6c78d1d45211e02389f6906b1394517478d83ea21ba2a0c5410bde1494248878903ae18542d38c7907ea302410147898c7a353a2a0c7550c8617bc29286150f121e3463c854109c62694327820309ca3d323c6c1f50c2a011c7518c790a82138c502864f040628023c4c6430af2011c3aa81f50bde18543c684e31392193c2728789139d1e3630a8ea309c6289c32784e5145e1e262d382028eab21bc2f747438e021c14767464390e217be31e864314aa15dc2f746438a96299c2728427151118a6744878b0dc626042048e551fb606cc314461b8c420b8466b46059db630840a68e548bdf18f452a8579152d172619f83450b9230aa2a5c63d0aee2952294c49d092223d2291c1151d2913de31e8a54898f15e424884971692109c59e44b3953e15c452d44818a520852188cfa512b108561c78c788427014c02b81aa80ff222c2b68606809b169c2a5404780fe011c02682e30422269c59385ee809b013403f856d108e2652094c6750ea901fe0238311008e190c02686c113ba15c44d5842108cd013610981290af215b403f8643008e211c650814b009a085408a8c8103ea2c9c52c4213842604a42bc856d008e12044fd86c107222b9a240c213025215b4423857915ce2d545a785b100fe011c1c8856d11ee15e457380831652120459f84b30789084e09488470426108403f8129108e084c2b68047000a169c21b84e5082e138c2808ac11715084e2b68579008e001447584e315fa169c109870d072e0e3c46e84c70061084e02380051a6631e4109860d09c62fe457e84c7827205fe08c8bac825301fc32180471fda04a442b81f502fe29b408a8495190105fe023812913f6190c423817f16a215c41c88ae882ff011c094859b00fe190c00284c709ee11d423d849115e6240c21b8083027205fa27bc12909ee15c402389fb0722186a27bc4c70252211c02389fb10ae07d42cd807f0c863fb400289211902044c0e884f7106a04e421b44f78c86148c58944c7808e04a44fd884709ee15c432183911aa504a6094864314d904a6423812900fe190c7f68047022a125426387431a6a3202263c495022a3fb45e88b7f1a7210d464084c70f0504a6423860502511d1e33084368c0b181421087438ae2186e3218a5a8c0b190c54f42038cea3a5a094c8470c8601fc0948b4116be2d5c64882028253190c646812900fe211c27b861b0c09187668c84d68c37011c00285a707221c34644843718f204e42ff831d04523572302c5710c862c145798b190b6a120227bc64309ed080e2408b2a80ff011c4db820300fe10842f7c57906af15b452c407f808e) (ReplayFast.packedGroup 6 0x3d6c27745498b3a2152277c0530046241c09f8cef0d390eb63d28e3f1cb635f47298e5f01ba0eb2029c05308cb34f43ad829f0877332c20c40538046014c30487d909de081e261814880a71fdc0298207064608442a44307805a18d447540538f220c8c02982fd0876008c27789630cf20c1a029c43b0fee008c1918821039e04842ac830d02ee0da44a5846300a606944be846507b22da2410c2e70c06183c01184ef11d511ce30686030c1e238423983d909fd165e32489cd0556165a21dc2d90fee208419182fd024a047401186170b7210ec277869c90431fdc41088ee885310a46e8482185f20b9c301802306460b2416b8ceb1042073c06882bb202523be52386030646008c2ac8303023a33ac410c6030c1e23aa2a3c92f0d391446177882089df18c467542a985520d12241c3190462010a1c7cecd047e0b94117430785de3ad42384149821e1442084c64d0a5a31ec21d803080470c8c011810912da241209bc0e912e90426011810915ca34f411b8559097d042601184b9021204843e2410980460c8c38b830305fa08dc173810906d2252c0a4817b01c104260e780e8804704dc6778023026e19c40848c1f097504de01184b90cea042425f40238cfa120c0118ae5026e0e3c1838206826f008c1868ae51e9614442a3805b09060e64014802d06ee04dc3a8869c826f0c3424484ef026e034a277c0230a8e016c1cc837506ee0c345728f4b13ba23ba09bc54700460c345728f4b0912016c1cc837506ee120c30c819109ba295427e813709de15e443e49dd950204dc26b844c8a8f0c8c011805909e60c0c08e8a53148e183c1868ae508f2144430b83f507e62a0426b8ef1034e0d6c12140238a8e277433a8bc3004613dc5834a01814a10c2186c1210619278e3908a1909ca28c24eec10908f2008c52a4483890619cc0848f970975120e339810915ca120c2888a068213073c0908108939f34fc2cb44ef89de04dc1d78e58939b1e142ca834511110f7e1ef80d0836f08b40db47df924e15d448e47a58fbe1e924e1c235108526e62ce8c02936f025c1ed824a935b18041bf41579c3a055c6e749ab8b3a09c429989910b29258e4b1804291df13dc4774551935615442a98e5a935738642a78e20934b08ac1f080d1121222224d0ca53143922fe33988be87c336141158bc907c2034242ac8550b2126561f0858e93230a9c12b498f8b22164c04b821c93170c8c338836892eb05bc18148418ce60c8c11b836906c21fdc4208c2a82130c8c0848362920b19c46758f8f0c06241464982fa92db0c8c33e8ceb02e6180c17e496392123be421845498b4e0e3c2a4495587a603420dbc32305c618dc0db491595e22be46668b0882130bf408481768fbf1f7c4aa44ef922a15d45bd8b9709de2f2a48acb83174213bc5ec49058cea2d9a1f5c3eb06fd221e443849908fe2412443c915090e2dda43ec88710f92566306837e92ab326c58f4947882a140243ecb75177a13bc43e48879f4e221c43e49319a820bf2488c5011213033c1a248c18b5e23023d2c7a51635240e2b7891891f3318433f8d6285371a146a4829b0c3d23de1ec818d00610cc678c8b3318dd0c2e4c784e5132104b6198812d061523b605f80c705b923ae2618ff091b7051441548cd94d6139454648c1825e398a2f7c6030bdd21fe43f845c91170a7411748838b423a8243fcfef089d1d1e067874690e3193c3ac401f8656007a3ffc5fb18c51c2e06a870a89e7009c27947ef8902302a187c67117e103c60788a1e82130c3c0844655802e19543278049009627423eec5a112e91da631c8a368ea3185c4aa474781921ffa1d6c03b075917d61588b1c89e700645884495836613ca035c4a500d500460478010840f081c2f54489957a05141738c1688f7122423d849511911226463848914c1171e2d580a7161d097e141825f0501150e6a4868504bf0b1412f45419966157a242c38b0726251a0bcc08302f111b62368af708f62bb218ec64f198a10e46b3413f85c618dc116831d0c2e04fc7df896c88db12142488b2e886f3eb45dc44038fba2d3202cc20f00b20c0a190c083024205e20c0c18114c61384532430187160f12125c97d04950bfe1e98f54842b0834166824282ff08ac03fcbc11e6101b610a842100da15b403f804708da21fc0bf42df94561394509407f80fe05fe0368573110604ee09d8a6682f30c9c0e7840282771394544411b8a5e0e2c21f8cf280ff0854688821500fe020c036856d1106222c08d839108ea0f1203fc88b042a17d4036856d110601fc08dcb2703ea3a8c3b4406d8bea011c0368883022328bc2728a1680db08542fa806d1106044408d82df0bea04ec17f821500da220c088811b0c4219040bf87830f020704432870302f213944dc8ac916921fbc7d942ff80da073c10a85f51106044408d817f05bf21942e3417f842a17d40368883022204ec08d86210c821e0c3c088650e0605e427289b916923c8c764811318ae257a0bccbb717522d044e78b750a420b8477d413b910617d410a806d000a16e43ec860d0c1e2a3c7b2838b19e5046e43884e51c5d044610a806d110617d4002811b08ea3a2c1c885a718f210dc305860d023204ec0bc817f0222064c2a1411b8236085444185f5164e07d45368ea30641092e4d6802b0495046e10a806d000a))) (q (q (ReplayFast.packedGroup 6 0x26cc51e423b96be319c5ad4069847601a2125c4b70c8d048e24289b719aa048c1258201135513ae7178b5c899329c451d833313d112161078c9885ff14bc17f42fb8486222c11f41238c9a0c0c17d81230c1e180c30684848913167450e89910b1d121630b89b71371120e3ab8144872f04bc1cb425784ae2f4a239c8471c8d118677085fd1885117e23b8e468893159c493443b9bf605546e843e187a601b21c6c38d0fbd0f7e7388e370afe39da1e9c64d0eb10f1640183978b5e392a1c6c5790aee246a1aec3011b010c8e31786a88643030c117431b8976130c3188ee0855325f448b82a8861b17942e08d9c8603190c2b588168553183410f897c803b00743b5801d0046020c154830c855f16cc5d742a9803a008c25683210045095e264856d0ae62f12040c08110f909366c2855e82ff325410f405384ae215200ec01d0046014c3ad8ccb0635014e60f801d8046108c011832300a60bf4173801d0e2e1fdc107897d0c1a1824307861702fe09344888c0d1de206944e8835307160e32126c0530e2e05fc244802306460bf43018ceb003a08243fb820f12fa0844100824d097a0aa4444835d04ba04bc6ae82af04660c021aec3db08750aa611882a8849b1834301824d0a06103c7aa42a9846e034c23b87210fd905fe191805305fa0b9c00e87170fee083c4be80230bde05fc48482a91f9605041f0847282ff008c191801d0402082410780530e2e0bf43fb897d05ce17bc301860d0c1e05fc0678141090a11ca0bfc17f045e0f1416b835d072e27421e2c04307c2074c4aa88e0872f0e2c1f688e0871f095c10f417f8ac209340bf8eb2849b158408dc649043d014e01184230046014c677801d049a12f423b8005008e046c18dc33b1ab906de27e83d2823706dc08e8cef05f20824100831b0236230218dc2292011046e12b811b0bfe1522126c02300a6093419d80051ab909360298639023a007417c8323063208c411983610ca20c6c002824c86370c8c00e80530c720be418c823106c219444448209045a08a4324831b023a083c10882010c2e117c1bd85370e8a11221bdc533131e07ac2eb424d8402008c30b882d0789087e1ed8a1c8237120c0b1831a80a7008c211811b003a1fdc100898300a60e3c17c820f0c2e087c3278d1910f20644021898b122218ec1bd84d6843f046c244811d003a08243fb82011306014c1c782f90422008c19183470c2e13f41ef867d08ee18ec1cb838b122e11245bc89091de21d8c797837b043e066c0408e411d0636cc742824d1c71087e27e8081043d11261b084490ca20dea21dc53308750e5e33e847709fa0e5a224c8890086066c1fd43df8236122400e87f70402260c029838f04220c8c25e867106c224243b1827108920f7c19885670ebd0f7e1ef8eee889313f443e8f65145e244c66d8b75025637721efc5670c49046e08d801d0fee08044c18023071e112480b83d907bd1126327820f0fee08044c6898305f20c8c30b83d91982135c0cb819108c20da43a2865907f5046e224867d02362ce2224c0230236112226cc4e5176511262558b388877163c2ca82a71399046e08d806c87c30f0412043df8716238208dc01d041e1fdc100898d023a08743b7802300a60e3c104811b12121a243b18c708237010c44482ef023611c427f8f891329046e21d83c11076165c1204053803a1fdc3b780230236008c61a8617003a083c10082f90fee04743b7810908ee12f4244867f071e082427e83e100da2d8c0298d251c820f7c2ee86011d0a155c69f89e287c319341ef83e10d12112441d89ce8893180421dc3db06fd0f86021888903a636141f0855e87bf1d147bb4109931a337c31a810902fe224a1e9c0531cc10e5e43e8e60871f008c16487f71ab90e361f8837e86bb0f7c27c433d86ba30b2040c0810476159c5b28396847713ac5cf84e91701020603485670d1d01a62758bb4803b0c8c4838ecd05ca007416c8d8d047617245bc405396461f9462984e9170d007600e833d0d09007619e861706460c0c76686090c06183417289070fee007403480230c1e0e3c11d8053023608bc5bc80cf008614040c884d880a70cf411d864900463b343018ceb071e241c00e807d0fee0e3417282e7010208bc5bc8053055622244c740818476185c19183031d9a1824301860d05ca241c3fb806900460204307822b0a0626946a8843a871f3b3448383230606007447385ee867b3b3400e8603138633ac1c7833d097a11dc03688c080a711dc25e812f09fa014a19ec0231d9a007430b832306061824301860d05ca241c3fb8069059208d430785ef07820dfc1e9833c871f3b3400e860d05ca270c16482cd04ae1522029c06d0b5e2f4c5918e84803b007412180231d9a241c3fb82e7059217ac029838e88770e2c1bf405385ae0b243018ceb0c1e140c02984bd0601014e6c2807e8047014c011420799260214025830280a71824328805306463b3417e823702de31a209bc2790506167c30f402380a6008c1918207026e241c38b8899046e08cc0b7898b1122021444280bf027e1a7209bc20700a6008c3fb85b9026e25b42ac84490466151a09bc7f70b72006c0298323026e021406182d7068a010a103c53f00a60c8c0b788410605014e02982070eb60cec21d420780a61dac2778cef040d13be3c8805311fa) (ReplayFast.packedGroup 6 0x26ec01384e517762eac2b38bb2804f0844013832b001e289444289bb04020b8c172861704460b9a013c00f111a087c01342e58656084400e800f18b22214512812504020b9421380590b722ce417ccd1907b20dda173c4e315090b965508a990ace2aaa115c23304560212154c6330cde1912151c2411f620c7a13dc2250452014a125c85700d908ae3bb831884472fcc75c8a9c843f109c104421d85c6291a013c2e3148e080462c8125023a08242ce8cd5004e087c44a4211808e003a107c41511c90826195801d00b20dfa103ca4109ca28ea0f5c75f0c4907567b28f0482ff0aec1ee88e482ef030c1bd81f0828b139c2d68d3a824707b42a0412192e613944af411b90f62b3a084c04f0109003e195800e818f14d401340bfa0460b7204bc52d195a1e142ca407f9d360fea013c21d018e02544c7400f801e109c03f800f003a0cfc04b806d025e009c37b83c4804f003c08d85b9004e00540488d61194a32ec05f8097003a01b419f807f040e04844de835d02121464239412190060cfc1cb411b803a025c036800f02361bdc401833f00fe0e5a08dc00f0246046c21f86170cde364c0bb86448237048c007811b024212d46c4411b801e048c3378931001e048c3378c65137a007419f807f02261f140a28a4703ea046c1d18dc50c8a18040bbc5ff07e60faa0a2c00f024619bc6a0412380fe025c097801d00da0cfc1e24097801e193404b859d1b89046e26488171b020e0c17f41098f661ebc2b387ac812f003c2108097148e084403f869c812f003c04b8e5d0245025e03f860d099a16e400d8109001e01fc30684cd0b720b9400d8421012d042610482a8812f0bec6b48321040d01fe13d801d001e05c4084806d1006025c523846b00520bf403f89a70fb2120c08d8177028a05fc1158d5682ff200c19f88d702fe075424988a110d62b3a0eacddb0e42145422a8a2082ff0cfc21d81d482ef007404b846b148e04240a2807f001e05c43ec82fd134e120c03688030236239c0148241045635720a2c2310abe317c25b411b867e295425f838d0f8a11ca084c52f012e11ac5238201021208cc2af85cd071d042604b852f08d6291c08d852f02fe090204bc00f00fe025c090855903a2069462d81770466210a04bc27b028a0c0c194860f001e05c403f850310860aac11980971782354426b8108828b140c42182ab028a35441118c5f05ca0be40f5838b040d07ae00e8c5f0486092c25b41d5867e0d243aa833f1c8e200c40b84850ae62c944ff414580fe0b9c42182f9001e05c428182ab0052172c0ea8d57028905c63378cf6828b215c0a28a55097e0e3430c80ed040d042600e806d10060b9c0a2833f0852242a04bc01b00520aa203fc00f0c2e01fc52387d905fa0804107811d063a025c2dc81eb1de202440d386350a22335442e40978052042203fc635001e183c0b8809700fe09ee00285b880ff003c31a860f05ce224c2f7892f055601fc30486170b3a00820b8c4f51b0618fa04bc12109523622007c01d012e05c42118171001e09c4151846b04f61ffc24b42a3803a05c41ed800b14aa003c138806d100600bc19f825d05460dd41bc83011f7a15ac26c8a6e860300b4449855f0a06156c52387d9064608cc443814508e60f7c49242a3803a01b419f888307b629544018fbd06020a8c44983d30ad61362151cbc309720a8c73343db8e723b8443b831a87a72d645a985b516c10c0673482a3870629ba0b8c00f04e205c400e830107a608ec240833f05460df404084fd1cf10a8e1d3827100da0cfc4f582a287a7120409d827107a61e942b58575153d0f4e00e833f1c950c06007827102e208ec00e800f02e209c4036880309020c046c089eb055e0df61ec843f06ef2a0426b42af810213f4732423b8476139466d8c97055e10da151c2710b5e39bc22883f11ce632d42628b38847708ec6488d2a849708242a14171801e14bc151838b049634b40b842a3801e0a8c138806d06ee29545b185751f790dde2978d2c85ff1324242886108fa113a125c52f135a156a111c60f12b105c61ba837d0abe140c7598a470fb212f47b940978b7201660b88cb8801f007419f8097001e01642d185e1197d016604b801d05fe26f41e9812f19ee18bc32c83db00b20ddc2dc83990496088a1bbc09705fe0f4c097862f19ee19641ed8687137a007419f802d06ee0de41c58f55019e105426b83f91e6a104c724891510fa15d419844138992139427189690f962b421fcc07f09750f6e09780c10b72103c2978f5487a726f400e861707a60f6c02c83f90b720e641118cfd04950fe601783790716122410488330d090f6e2ce80c10ac60dfe2dc83078a66087e48b821e85ff007419f8097001e185c33b83d3197e01b40978c5f10060bfc1fc83070fb2048430786030c1a0b9c4e884d7082a3d52183c097003a32e40ed85b9034e00b41bb838b1de20c1c27742ff85fe1f64090860f0c1a33441bf85b885ff007465c85b90a5e238425e845e812f0bfc23080970b720f6c03683f187b22ce217fc01d012e16e41ed83d9005a104c2ea812f18be0aac1f884f90c5e0bfa27cc01d0cee306c65f43f19de20fc46d4902913a113be4a384d6889f205c2648643090a10d428f853d089d0dee06180c50bad031e097821d0b16161c063837a896f0a8416e448594f2)) (q (ReplayFast.packedGroup 6 0x33bc0238477097a0864460408b89fa070c7304043819633bc1d380430c6e08b413482e7059a08fc02b809e8087032c67783a7068e0c1402182cd011611dc25e8d79013e034c1aa8d431bfe0ce46eb40d3864e0c5c56e81630455027e23b84bd1af20d1c6e18037013e0d546ff87d7034a071a04fce1d060a0c5c7238add1bd2027c71a875d2041022e02182d9059a33bc1188477097a38340238fbd12f607e418e4043819633bc1d3830500860cec0dd823908ee12f471e8d7901a6350c39587111bae00ac04540d39af238f419d834701a6370c189803705ce1acc7ef82be837b180419041bb80860cec0658cef068e0c1411286cf08ee12f471e8d791bae034c04583391bfd022e06e8cf1074e06440cd81d31bd236bc0688353011606d401a83fd0fe60a341438e631c6a162465940d39c7a375c06981bd15023982021c2410086032c67783a7045207c423b84bd1c8e38f46bc8dd701ba0a2c0dd80d303a606446f480d10336022c1fe8dcd1b5d034e6eb8d79060a034c6e1821b01ee328a0f8c04319de2b740b18143021621e427e8477097a39846e181c3889a270408a88ff1e35032e065867503e2070c69e835106f21472110c4270d3907c60eb80ca8387159406581c319de08840428017028607c418b4221819633bc11082d90d39088633a8bf1038607c418b8239028600ac00b821683e308a4068841f0d3903a670c84051c3d032e67784c11e960c9c1c381f10d3a153431b822d05ce032c07480e106923ba41758ad9035503a66ff81a51c3a35e407480db059a408403d8e3507fa0a3a0d2c1af035a375c56e8de881d30c9c18281a50e21032e70e833b068e0c141aa8e3d051208847bf86fd057e038407480ca857f387471e82891af208e406e82bf04c21e1436d893e83e30cec19383470ce60b646038bcf1c7a03441618d7901c203a46d78e0d11c61cbc0f882871c690b0e1fe8e3d0ce6176c6788347058638d404381f18ce607c478542c381ba0184182808d0e3e0a1c1618e1d0df61be43678f690dce375c38581b51b5e064c6f443878aca3bdc34e437f980a3ec413f4125928e04920d2cadd03490ce67d5800106710c961f489e4814f0c940218f290676029a060c2eb01810de667784be83fb18540fe411d884604720fec63703fa08b42928d29183613b208ec6c102390dde2d0870d20561204018411d8b421c3416c8ac3081e0ddc2ec84d1202a08a4701811d1fc90dde29387dc86d3240c47443638c6624020d2cd4303490d7619688aa814f029c06841f1864e0da41b081d3067607c21a4cd4303550d161ca80af0d0a158c0f381a9041623da19bcc1100610ba619383171112010c0f6819304fd07c62cc80d10b86102c0f841f385d207ca194c60b0cca0c8e56e8878860734f416484188433003c59c81790432108c171821102fe180421c82e71a3105fe2ce817f06460c02171c393015614aa10cc307064e0ca41cc852b06060b8c21588bf180e3bdc63b821917c90ca6183832707ba006405584890a56182c15282e50cf2303a0bfc59d02fe0c8e60a818d018d0c86305860f09d90c7e774831712de157218ec9e10ace277a08fc325045a073c08f8768860714ac1718a0083e707fc0f94301981e24e443a8f9f00110bfe27288b080af015c10b40278c9e009a17ec25502c10be62128398818310f46574029a03607b418c4015802a00a406042e780560ba41128a1084e309c429c84230a950b961cc8bbf1ef509c61388421066d09c629c854a841f083c2c74201801e04420b0cac10401044608885770a72108427b4111822201b4002853902c205e6057859d189a0c9c1388e0482c304440b0806d0aee15a42118209103a253c5048ee71351058608885730c0e04442b984670ae614e40b08835102505862b98ee71102257c08a88a8822315dc29c811102c213da088ca3f0ad215dc2b9853909ee0444745886508b638ba088c5730a7215dc27b81cf02f2044c088888108cd0b8e2ce80cf07ae103c0f84179985205e2157cf2106c505fe2ce817e84e3074c2d580af059a31341ca825301a20f5c2b18417070e09c478b42ad8032097a152c5a30ce63b52151c5fd18d9047e08f8f7a847716741ee89391b0a2392115c0ff1f21088e4a184e51279087e1a282a5055a31c210ec673064a08720a2cd8f028a1f5210ec8710bee24e42e2886c815b02b41c9852a842314b42f642098b3236420f1c59b03c5080667d83e483c7033c68b4149835a208a09fc3271b250496529861c80bb02a402e411d8e9a010a02cc2cd1e5d00b62428d810736190a013cd190ea100961c58eac803f12cc24d848c803b27ec036400f804e007c31a801d001e0b8c116831909be009c171801d0c6a08b418c89f5027e087200fc00f0ed6009c007863705c608b45088025003d009e013800f161a009c08e86311dc23194007888d041200744de832b144a316402c85b90ed60b8c00d802d08a2185c255822b024a3b2c151865104621b8409783ad025e08ec6834125954a1944322411d804e26f400e832b001e22347698c59144a049410082a900b208242dc812f05f208ec15740c187320302013c01d0c2e0cac172800f05c61dac62c8a250c72049408e8201004e168c2138059112a108c261822b0292078c41686e11ada0fec20d8c72804f0cac00788850422) (ReplayFast.packedGroup 6 0x30d42b381ea804f003c01380531672016c0f5886f0051016e0298b39004e15a419887530ada075202cc57d00d9014e1938052804f0c9c0138b3900a719c41518cea804f003c01380298662011c08840278c7a07d40078c8f064e0014036804711e627ec80681d507223a8c2bc856d021e35ac0e78096804b01fc02c8025008e2ce2012c02700a6088c66780250bf2195c05785ab064e00a416382d305760f5409a887880533ca41b04025999e009c03f80530c9e088c05785ab01160c9c6c980250c1618342ff829b03d200a41ca82c7067a0d6c09a818d042623e475c402580a6088c2d583271b26333c0138673004a033c06283d51aba158c756805c804b014c111807f0c9e333c013802507b2016c0518639129a082c14d40a3999e16ac05182d3014d028e32781cf06a60d6c19182e910f1016e2d583270c9e02bc21c84d5149a06a41a98163100d0096667802700fe088c02980250c02183c220805b05a61a1202dc2230ac6193c029882d03ce0b4c1ca40258ac616ac1938d930ce6333c32784d70a020b4c31c8bf3072a1a140f78c6b00b6030c01280a8804f01fc029864f044602bc2d5808b064e0f7402a852b199e0874086840f0206048443a88e50146095402d8027024a047c0bc410387ba0c9c086840f043a16ac2fc86570bee303c68981cb189d01fe11185ab00a60c9c081807f07ba333c10e810d081e048c32b85f71a26087c1b2412387ba0c9c667810d081e0874057852b00aa193c2d5812110ea239412a84110146016c41680a905da0e2c01140a38b560874051823a824318342ff85350b1620b46a4410d815e14ac02a83dd0c9e16ac49c8cdd0b26182c30685f70bfe094c60a8135105a04da081c0530446022c02c8b3904020cc203fc05900a601fc1008a9080ff014c111808b00b201b47de405980b2014c30983270ce20a3c090807f05020c44327835f0ace1df203fcc3500a50166029897f1a9a30d416a830f025e0162029c05300fe088a077c00f061502b600789b480ff01fc54840a99a322cc4018407f80fe081440085730aee08f42118a5480ff011c102827105be100c2838a8880a7014c1114055831a110460a4053830209a402980ad00aa333c20b8d5d1afe0e54342825100fe0c941c5818d195501fe342820b1a320814196864f0c26158c1a283d91d7232ac0c681030c6221e202ac0af0b56333c056832d0c2601545408ac100ba01fc1be8cab0b8d017605785ab040a0cb432783e909ae18043078c8b055a1f0a02acccf015a193c3098439057618c46bf83950c3e030c21840538c5e02b402981ed0ac214c40914053999e02b4029800f00aa2b0402e8e7d1add017602980ad00aa2b04667862f0c2601746a4820b1b450156086805500bb07fc2864055999e18bc196861300aa14bc02e818d006232ac054825f0cb2191202ec60b09ba086c1ca4055865a193c3088d1b030a02a410580551e8e28cc13c805d01dd0436317800f065a193c309860d021a0bb40c681031a8904363178226815b014c3098c13199e02b4317852d0dde04f443a859f001e0cb4327825304aa043468d820b034d0436176810d19b2040c0e680e2834f0cb400b80a905da0a0c3088d59030a069a09ec0ad0a5a333c0f9817f059e08ea056c0ad027a05fc0f9c20b03fe05820bfc59f065a0a0c13e80a905f904f666782cf027a182c69d840f047504f626b83e31afd02b62cf832d015e0f74295820f081a182c0bf80ad1abe14cc1724053827a07cc66780530416058468c817f0c6608b434386ef063e118c2804053827a0cb4667859f015e171c0298ae1042200fc5408d3a827b0afc19685ab015e0dfc09e81ed04620e5209ec1ff0416333c68c80af001e0cb418b8ffd19560f642b184d7071619e4540813d1c090afe319864f0c261a146a4829b058a07b41a08ab684d3184c3368269051e2f343278180851f0c442d18d92850325c4272895c84d30cb411142398d7608ce0fa824a84570ae478e4229890225dc3f742258c5e18d425f410587ae041210dc3d51afd04d609a84d6840b304c057832d0b520834102825e8433200c1388816842b203c6c241fd99c226ba0f8c36f148a3ee404e41e3863a27620e9c1d3046a15420e9c54f1af9071e2be83ce8387131427e41198eb6193469e83510195025e2cd89fb10ce12044bb811903560fbc04b41bd8a5a34b20ddcc950bd106de033808f07fe3d4a0d2c1ab034e040456c41299aee35ec2678d46823b1e6c0f18784820b103c3e940d3864e032e33a8c00801b3cec39e8459080a00343d3409f86f6076a029c253050100b619f83a3005a0f2a021cff91abd00fe20785d68017010c0058421084633bc02384bd08ee07f4029400b808e002c0218615037a33bc01f84bf15c900fe67784c11e9600fc16a811c807f33bc36081b71182149c180400b8086002c1198b270466215c11a8cef068e03842f385d1097e11e471a8deb1c7a38346d78287007e1c92005c22d0086002c10a8047025233bc23b84bd023a014e33388c08017010c0238cef08f212fc1168229044a002c46085270b36014c045c2cd06ad01f63e0855080870c0c677804308ee12f403e8ad9020a04040238879036d01f60658cef097a11dc6e1804300fa027c6778477097a022c6788637126e08b417388dd0652346a04fc0cb0846)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac22b8e188157010463f80250a0a000c76286a301fa2d146ef81911bf1029e6fc87c71689028e58a80d50e51025e14280d0809703fc0258165012d026e0b9848a80f70b843a18eda80d305cc05440438086395c48e40438ad21122014c00309fa113470f400b82ca0392003c3b10b762c52001c055029600a46fc80691aaa002c70e815702ba36f41778003000e076c771810e800f003c65480291bf2002c0348d5502ae38740ae8dbd029603fc0ce8ca70322145470f851b1bbe001c6cf803501aa2e3c70b81f112ce386a001c42100aa052c0148df9000e367c0348d550016055c70e815d1b7a010c70882ef01fe076c0c883471bbe01ec70a90090006383c68f8e210e5616fc700407b805237e40348d55001638740ae8dbd00aa052c0ab81911bbe076c17780071b3e00d406a8ca719520cec1a98d6513ca386c74f8e1f03e20fcc70b4043884200a46fc80691aaa002c0ab8e1d02ba36f40b182ef0c7203fc0038d9f01aa052c02a8a871c2a2adc80487471ab6383c04d872b1c01002e0148df90a32001c6cf80691aaa00d406a814b194e32a40058191033a377c0218e171d0201ec1d38c8280f7001c6cf80691aaa00d406a80551d5a10c470f840b0145010e0078519077a2c8475a831b0b4e3124021400b805237e428c80691aaa329c6548dbd029e373c41b832700f60ef4005866b1abd002e19380691aaa36f40a78dcf000e052c65480c9081a102c0058b691e1206a2005c00f0016051a03dc0291bf201a46aa8dbd029e373c41b80071b3e052c02a8e17013e0e9c61b82411c321a54002883d00f60db439e855107fa0e7a04fc837064e027c08381a880d3001c0148df90296015403483c311ce3b0c00bc017013f146418d80431d5a10c4193840b03523bc45b484ba80d301a470e814b01ca385c02a809f1b7a05446e780a7010a005c0a1814118ca38742258e190752011c57540a79c3a052c0728e17013e36f42258069005237e428a8e1f0a0a01541d3842d1c3200141b684530f461cb439886830d560e2424f806d0ad215cc1268b50813f01a40a584210f8901a670e814b01ca385c0038d9f005237e40538dbd0f8a0e9c0078e19000a0db40c88ddf15b203d407f8dcf036a115c03484c51582061c07881cb0d9a1b441a382c91e9e1bfc70883a117fa15441538e0e80d33a7470e80291bf2052c70f8471091e3ac433e866d0d0e01a404f8550814f052c08980291bf238740a88dcf00aa1f8c35880070352041c7c28add1dc611444e8810f098a10e41d38d0f1c32145c65a8e1a800f00a46fc814b1952066c0c9819f1b7a031c05583ed07ee0fd470d8e1706de001c6aa80e11d860e9c70e8e1907fe1e8439180e30e7a3124073839c800f0fb470d83f7018e00a46fc81931bbe066c6de80f90296329c654814f02ba373c70e8837018a029c1a9835b1c3e38547088401099e0a2c06e8006818f00a46fc819f194e32a40c440c5805237e40a581b91c3e029e417846302160c8c27e40a58fd23862014c0291aaa02946e78155029a38744738dbc814b052c0538add08a23e1404980291aaa015402380a50152209c70c8e1701d20eac40483c30e66324c7f286af1c0220f429d85510af502960a580a7020e00a46aa8e1d02b602946de40a7805235540a580a71b7a056c060ce1d0786070407081a281530f040278d69046e3f92053c0291aaa052c07f80a5801e2b62014c06f0382057c70e802901d238640ac8dbd02a603fc06d814b028611440078b8f1c2e340c01d8bdf1011028e0f88e1a812f003c09340299bf200a46aa408b9bbe20a46e7407f82da373a02dcd550766386202ac0f301da0902018c1b3035e387c6e78463106100a60a5815302b2118c6a18dbc804f0fa470d402580aa0cd4012813b0052009c018806d152212040c085a311560cac18588cd040e2a4c66783770e1a40ac56080a909ce0f1c7878fa31ece016a012c029004a00c40c08055066a168c013806d152222ac195830b119a081c76481f90e021c0c746871915261f542228d0d0a12299202ac0ef004a009c10382b900520b8402a85a700fe0bcc0fa8eaf00b60174549407f8052009c0188207119a1c047468f87152501560148025004e081c09d8f3306662a4a018c181199e0154018802504c204ec1bb804c806306040148027004a081c5498145001e1e5c6c5830a805300a403f83350302333c01282610116167418383dd00aa00c429689610912006404b80a505f214aa04bccb10b3a0852018c181011601541ee802504c20c1c2ce8ccf009a025c319817701460b8c44e89eb05ce00c2051cead0862103c69d409780aa167404b80c705c61a7204bc3dd0b3a24e420788e481172a4c01382070302333c01282b901160cbc466806d0b622a447a2812f00b638fc2b3813b0b4e08a4793818d088204e407f80c10645022e01282b906961c7434688cd0b62177a03fced3008e2a4202ec62b066616cc3344027804e022c02e8ccf00fd022e02e8097008e022a04bc027004a098402e806d009b0f7402a811d0099022e02e8201027501fe03f806c80bb009c327832700ba1854548867106bd017609d8327004e193c02e8c49152101fe15286730e7e21b202eca910b460cd42b38c3500b729a42728a8a805327a427289ee804f009c2ce85a30b4e0754198806d1672) (ReplayFast.packedGroup 6 0x386c0038e1706de00046de8045001210040d9808f000603dc28987790d7a40f402f8d5501ce367c03480271c2101a60ee807f1c3608dc70081e11c1e09cc0e38258804f0a2c143828d1c2a383c0138e2080bf3b1434d80ce800f017c00380691bbe01cc2628f0880e738640038d55000236f403f8e1b00e61a543728c4080d335540008dbd00fe386c3c48008800f3864072816d1c3a0ebc003406188a63862003c0071c3a01a46ef809300be01844128d5480c301fc70d8009080206cc0008dbd00060154030803701b601d434a869b0e7a1b9442686a3050a0724068840f1c4238641b886ed168613a42db83d080d3001c70e800900fe386c0008dbd000603e426787d104b6355436680e51e6e05b46e787a71c31001e00481b30006142c03481c901ae001a034c6d71ed20fd400080ab1b79002603f8e1b00120ffc70c4031800236f470e844b0382000c6e7817b01ee03843898d9e801300c470e80a7014638840458e15036200c470e8e1f00fe386c04780011b7a01540348d55006e036c00480a480d3028c710808b1c2a387c02a8091012e01a4004c0090521025e0338e188123035c06f8d9f1c22024441e4069814638840458e15006238740d8807f1c36023c37386d51ea61c9c001877100d214147088833077e025c70b40a3811638540d880311c3a01fc70d808f000236f400185ad0532028c6cf803d01ae02a40528e1900ce0dc42038be903a61b540348e10814b018405240a980623874053c3af1c31029677f88388147028c1fa8e16814700c470e83b50062387404b87230e7a029204bc07f1c360dbc0008dbd089601141c2400b80c20edc06d8eff0015022e70f8055081a31dc70780311c3a01fc70d8e1906e200141d787c1112e38846808dad0aa2384462e85dd0b7900c60188e1901160eac70b408b80aa00c403f8e1b1c320fd46cf808b01de02a2045c3b31aa900c670f80011b7a000c018808b1aaa00dc06d80750d2e3da41fa80aa8117015401880a902da017e03f8e1b07ea017c6cf4031806201fc70d8e1906e20ffc053839f0a1e022c06d80df1c2220cc0e9408b881a01fc70d8e1907fe0dc404b8e170a1e028c34b80011b7a0114033808f0006015403a8d5501163f0c14280c701220342063c055081a01fc018850f1f6e10c2045c1ad035e022a053c09700fe386c70c837107fe1cb428780a3a07a01fc70d81c30799025e70c807f1c36000404b8dbc80630ef4018409788a2118c37680a71b9d00c603f8e1b1c320ffc033808f0006015470b840d0786355406d8b9b1fa200142a886950062025c373407f814637e4063807e814f3b1c28940a3814e02641f4807f0002015400b8d0300aa000403f83e9013236f400b8d551c2e011405140179d8605d41e1801681931e9c22c86c50e6a0eac40440c58f4e11643628735101102e6083885080ff01fc053c3ed1b3d01fe70e80011b7a000c03f8df90206387c0538ddf07d2385c22580b9052a373a05cc4d31e11029e03f8df9014e1adc064407f818a01fc70c8e1d01e204346e783a90171043670e80011b7a000c02a8169010a013c3df8e1681e3386470e80011b7a000c1d383e91c2e112c05c8dcf02d203c470f84530f461cb439886b50d56045c2518ddf008e3e12078c16901e219f447d804700da08044fd88f4817338641b680011b7a112c0018457021a321c42780b91b961af436286830d720e242b484a2821b112c01e8aa90e59040e0008dbd007a387400180d70366142c3fd40c59c3a35540008dbd006e000c1f683e91b3e031470b40ff8b7601d2077c16d00bd028e00180a280bf00046de80031b9e06bc3da805f0d421b942708c411c31039e0008dbd0a262acc35e40c787d20fb40638e171b3e1a943538f690112035c79b86a301de039c6ef40ef800236f400180f917ae13840a440e7800236f407384d309f6114423180e98a26373a073ce1900ce015470f80e903663f0c1428d64819f00040398dbc819300046de80f9000638743b6807e818f00046de83ed01571ed46cf40a7800236f4366824680ff0fa470b406981be1a02028c7a31f2a1db2020c45108b2008456e8dce804f01542078c768043114c22c807f1c39002e01d88388003002c70b80011b3e066c6fc81971bbe06b40d080250a0a000c6538ca90042355401d80db03921b6434c8075076e0dac70e402191ce38740058e170002367c0cb8ddf034201440128055194e32a470c83a907da10841fb8e1b010a3a940b28e1f09b611c42298aee80170004003c3f51b3d00060058ddf0332001c6fc80011aaa010470b8025194e32a40138e1d07e60082013c03501aa329c65483f3013a3a943538e1f0d460d62005c0071bf200046aa803501aa009428280030f8e2f5a003c0011aaa010470b80250322377c0058dcf02c61144001851907d2387470d80071c31002e00181b50a2a146470f8e1d13a61af47968c2f099e009a000ce190082385c0058dcf0006009428280a7077e05bc6fc8b450dae3da436c8f37035e01540348e1d08ae04c4000809c814f035c6fc81d101c90106012804101aa035c6aa8df9084205ba020c025015638740638dcf008214140018519014d031e0558e1d00820094282800301fe059c7e38e1f0a3237e40d987fa815702ac6e780c700963552063c041000603161db80a28157)) (q (ReplayFast.packedGroup 6 0x1f46e2859d1802216403a885280ff098433e84b1004612d4309807f0f9a080c19381d7003601f203fc67d096a12c401182610cea01fc19381d7003601f46e2859d18021ec403a87aa80ff0984044808d022a348433e84b1004612d419381d7003601f4069880480fb02342aa8f9d079101d6044808d0b09014604780890f0e3682021c32d02fe084c0b0403d871a2312017cc391876198a00fc5670ad6296a005c01f001e002c08a84eb168e26ea00fc043124224642b98aa0801300a446a8009119e00bc46988c7003e184c01284e30cde232c2d38205027e227c46188d905721ab415488ba8013007c004805111a9002601788d3118e0024468856b00f900260078037003e3b4c45d82e10cda148461a88c3007a232405e83830ec2138c0fc88cb0012227a01ec2e1086a18b436487650be21c6c44f8701069d00be01788cf003e01d446a803d118a01e637b8024807b007c2b5803d11a101d601788cf003e01462ba8567118a005c468402f803e00bc7698050805f003c01b88bb005e01e446a402f90ae07d400f866d00ea00bc46c8d31118501e64638c130bb6138c02688ca803f235c03c801f11aa011c2b988bb119e092c00781f5006e11ec751401f91ae007c467857700fb231401cc4210049007e03c842711ae092c0fa801f008e22ec751803880f3235c0368025118e30cc27188ca80ef3b5c11c407599de27ec293866d0e7e082416c80e503bd01ce2d88f8705c2189c3cb87030ece1dec76d858106e603ec22382c080d318847b8406790c62682030c62d0259017e3758737048a09aa02dc2331e3901564f380450091014676586590e1a1dd431986150a4e38a4609885713f600c41b1827b023a0dd419b4049808e2972022c2a90049010606a8c7d00ed00fe0368aa08073003c01bc029116e00dc01286f7115a00e445a80290ade22da01bc037117100f62e081bc807322bc0b882fe806f15e42b68573115a22d468888b2806340742a2402f8b3206ec39b4029884e0092010c4591145006e07081a4802f3f5401240118a0a0092006c02f0036085a005c9d503c500262d2835c800f0ccc334400381860a8461e4001800e37e403f8e1b000236f400180551c320ffc004800b001a05a40728e17002238742258c8711e21cb469786b511f61db402380f5030500460b483c30d26027a006ce191aaa0ecc0008dbd006e002c03f8e1b1c32000c5a5400b88a2001c6fc8009001621440b580b90216146443c80288017114470c8e1d08a6387c54080070a2a37e2004ce19000e37e46e780090016115c70e800d00923b0a006c0071bf2000402a8016801700046de8dcf01ee01fc70d8e1906e20ffc03380071bf2023c00686bd207a3da462083cf0afa002c70f84cf1bbe064c6cf803d013a0364050867b1c2209840ee82491e86383a005ce1900fe386c6e7800d0d7a40f462084c51ed23cb400580071bf200846ef801103ae3e22010c0071bf200046de809303260c546cf8e11007a32da008c0011b7a03dc4a0896f1c29002e70c807f1c360dc41ff8dcf001615441d2400d80fe386c70c8dcf00160dc41ff83a5000236f407b800300aa1e9c07e84691c3e377c70a809300f9002e0008dbd01ee01fc70d837107fe000c02a872d0e6240f476283cf02661e9c07e8469060a387c6ef8e1501261f045f68d008013373c70c807f1c3600046de80031aaa00dc005805b00121bb2005c00b1aaa373c70c845108b2387c1d98e19000e37e403f8e1b000602ec26283f51882367c39d86991629002e0008dbd1aaa00dc6e780f700fe386c70c83ff000e37e40018e171a0603140058e1f08a202ec2628c410e761a6403c400b808a2024004c7310e6a3b1434f80b11b95001e0008dbd000e367c3da8f69007e3862003c039001600340038009036601fc70d80011b7a386400881b700423cdc0188d02804300340008dbd000e385c0228009036601fc70d8003002206dc7a7869900ea1bb40108d54807f003403f8e1b001210040d9808f00ce00447e1403980fe386c0038e1706de00240008dbd1bbe133c12d86d300722912018c693008203a2008c00b000e385c03f8e1b001210040008dbd0006035c06d8d9f1aaa1a4c6e780f70191002e006807f1c36001c70b8009080206cc04780011b7a38740058d550022377c01f84c500a23c24018405180fe386c0038e17001200046de844b06de000c1d384a11c3100fe70e807f1c3600240038e1708020dbc03086e90929004607c84cf165a1e5412d400d802200346aa8e19004300240008453008200840604027800a0342006c0071c2e0ee40038e170012386400180011b7a011405980750d2a0a1403f8e1b08022e6c006854d1b9e017c70885510bc600fa008c0b3000236f40038e17008a01fc70d80030022355470c8d0301fd004603f8e1b000e385c1b78009000236f40018011074e0f0c70c8d231c3900460138dcf000e385c00484e700fe00046de801101ea03e46ef8f091c322da45288143075205b470e4011804e373c02f8e11046e380405a80b3000e385c00481b300fe386c00180511c1e0a4c0f08e21002220cc3518505039101460138dcf00be38440038e17001200046de8003012a20f47108e1900a238743498d9f0f6a2f8c3f4405f80aa0a2c143828d1c2a383c710809506cd009e05a828500fe) (ReplayFast.packedGroup 6 0x6aa013c00309e64082002c003003618542fb85f30c26001401383b309e600ac11a804f0ac2019c34e806d1542178c3f3402b97de099c5f340058006006c00283ab004f327c1338cc6800b32741338cc280070014001401d955e2aac2d88aa68007000c20e8024800700742fb865d004a10bc21680031afe02fc0364003804a10b4217801d1afe17dc2f985fb0c26197416e8a49096e02fc8008003005500761648d5705ae0b2416c80010c2a17e400e8d65049e135c0408cf4803b20f477e4001803a000401382c905ae013400290010bee17cc377818b1d6501360268000804f0b6400ec0010bee007416582db032a009a00ec01d000223b42fb85f301e620f47cd82dc803b018400e82c50685007603086150c260072030c9d7000101362fb85f30ac100ae18c88030b5e3412000c001009a0b24002802a809b009400080050c2a184c34e8061009a1854309869d0be617ec6ab829f053a0c62026c4a508a217cc2fc8b850099018630980611542000430a82570c461a7425282b10bee19740ec842f1c26356c754859115c640143348a4a80c3001403685f70cba408c000802b8c2a184c34e806b00490006002806101d600ac2fb86130cba0b2c67480010aa62a8403685c31aca163a030c02b0c26018455080010aa633a2030c02b05960b442fb865d00da178c2c88785047d01562548024805708d402a802b095a006c5fa83b319d100ae16c8235053a197c32b865d0c2e2fd4030822f003200ac093802f028231540a7833f10c2338a030c2d10c260b640238aa119d2153c42f8cf880ab0a7416d80051c26034200ec21919c5006e00e801a80a70454024401b80362962024c33305c20bd43818719003e0d3200ec0730039007e199870f0e321e5c767895b00c20d2c3ea8d8f052e037c278808e8037297c00d893b00aa012400f820514ad012600e808905aa02dc4628a390b5a1d3c21381c48037006c02a40318052007a00dc6230052296c2d9801b0572001a00dca39003a014c00e801b14b6194c3308c428037003c04f801b0092006c4c28031003626744d786ad057216ac49440498b3a265a00dc0490b56006c4a98031157e027c506809714b6360479940978cc2194c621801c803700c432c801b013a025c4fe409d8062006c2d18a5b0b3a2aec2d885210b56252417086271d921c1c38086c31d1a17c42c08f790866132c1e384e709ae2ad200dc653003a198400d8c4314b5006e2d5809d0f7616744a885210b62027c49982e10035027e32c8096813b19640fc822b13ce025e765801c80373e1c199889b012e1e5c3ce81fb03ee1c0c37187e10035025e7c386f3184101262d38a568063007461a80290b4e295c00f8a58803b29740368a55009200a400e8a5b00620ae452e800f13ce092c0fa80970f3a1ee43bf89af028a268a04bc3470dc61b7c35d81fd1e9100c652e800f003a279c52d80310495022e009808a806307d4106892912a6226c2ee8f1c803b003c00e87830f021c0c746802513ce296c2cd8119133a1aec0fa8eaf15722afc6c08c24803b149c52e859b0062003c4f386210c820074125870d004a025c03b8799013a04646ca409d9c5230cc68c8b0b08d9025e326899d01960fa413a4095953207e44cd405190e601441318da68127052c5c788da8117363c3ea840906660b8437186df0d220d2c1a686bb1d9e037c0d9808a80ff21a45c087d5066634346c784090696037c0d9828d0119005e0148ac900fe2b1c00b856f156101fe0398acb00522b2400b8579156101ce0b88024802f01cc5658017004a3b642ff8d3680e701fc00bc017159609c4562401780e6005c563407380522b242b38ac48037006c0394091803618a2047c01b0ee1023600d81be8117006c68e404d809a33c203fc391003901d6012807508422c0203ac075174a01fc044cc51004901d600789cb00ea15e4023806d0ae215dc5d18a290b322e7c5cc8ec11d4501fe03f8ba5001e24344e58b3b0c36011c514407f921a01fc5b7800f13962cec08a843500ea00941548a2905c218b40958faf155a1c2436387490d9621fa03fcc651f022e4203ac075121a127424c8487174a2e446328b6e80eb11d44478ba5095e192c5b7847f1721014643985f504ce381a026c17d1871006e00d8047103e00940288797009a1f6c6c785ad003601d4402857708421fc203ac075003601f63e983e900390146007807d03ea014203ec01b008e1c0c03f405180a201f203fc7c90d761f6a03ec01b04e2201203ac06d00350136026807480a3092c00d404d801e1f24028804d00361fac100801b00fa202c2b6881480fb201400d8089011a219c43781f50fb61edc03b86f504dd014600d80470fd601f4561801b00da092c00e820914e60fd440583dd00a101f600d87eb0402108c52b806d0ae216646c8880a80eb1fd427187fc809b011c00dc81b00360092011c2b900b9006e309866f00362bd4043808f011202343278555015e306403f8c268037006c0078c510fea1f240478089011a1e7c27187fd0f6e1fac011881f084e205413686f10d7e01342c188108047022404681151a42201200dc0250cea206c33e84b1096a008c03a832703ae006c3db808f011a2bd403e864f0aaa0f241f3807f9c5a3bca03ec613010d01d633e84b1004612d403f87cf04c219d419381d70036))) (q (q (ReplayFast.packedGroup 6 0x13e757803e809b37f43c78dd4809712fc11286448093001c41f401b80e2006a023c3b30035001e1ee800680870b84009400380062a6200ec003003901060018094807f000c550403b8006271201bc003100500d60018a4a8067000c4cd402f80062aba011c0031289005e0018aaa8027000c4fc4011800629ba006c0031031002e0018aa6800b2b040034003804a000c036800d084e002c023800513ee092c0fa8ea3092200d2006c00d0006109c5af803b00d90036001800d002e0464036400d80da000c213800d006a011c2bc8a16801b002c03b87991b1e16b403e4003804a011c001842d04e2001454b400b801e01040078029133200ec138800f1325001601285790842006a000c001010d000e13880130036000c007806d000a005c56f8491102e1e4c5b684e70b5a138c69d8006800b264c0a584c7102e00343c187810f161c0c38286e30f1a3a5417889f1069a0d2c06f862100d20c2403181af05122a6c28389810f26102404740038026006c2948011000a004c00d85290022000c009801b0a520044006878b0dc6008c0058fdb001e009449682b9084e2662005c013003614a4008800a8047004c00d85290022002c009801b0a520044006878b0dc61e04746806d1fb6363c72a87d5056216b40e084e719ba010c00384e30159004600687810e0a1e0c3818023005e098401980111426181400b4033801a1e2c37187810e0a3a3445e87a910b6237c3ea808b06123f6c1448090805f008c006878b0dc61e04746802f117a1ea442d88f5114a237c3ea834b16da2fdc0d982b705661024272808e805f00343c586e30f021c143c187030022005c5098c211a1a053476d4023946a247c30d8b4c80270004193802f0049004600687830e06148a006cedf0ff1001e01280330036001c006802915ae008c2b78ad4800f0094003803f064e075c33882ae801b003c0088007004a19bc67b800d009226fc4d884350066006c01b8487007e261c095862d005227244e3839b00ea11743a580128093001c632800d13620034783403380f2001a006c00d00230224003400d80220032013c56f00350036014800d004a008e0b88006801b009401f803300ea003459b8b350046283a006c03f13da001c3378009022a01d47d7807b0e021c0c01380651d1a1c6425380491b1e01fc2d9800c8067009403a804b006624d43de85050012001c632895700a62592025c0330002001c3378347010e1b7419f8ce4807f0094019c2a9000f01d40038a8500da00fc479804b172615c400d803308422e22025ca8500da0134130830d000d00ce0038a850066012c03688f3007e2b4c2838a22809b00fc53e8205007e2a14036800711e625aa025c0471509010602c8996800f2a14003806c807b10240464007807a001c5ca803f84e22a1201eca85000e15cc53e400780662a14003803b15ad001e5428007007a011c513403d950a00ee2bc80358cce006a003c07515060ccc5428621040a003c2b6803500b624ac4e38f49000e21bc38c85ad03ea017a01aca85040a003c15c892b00ee1e642ee8d8e806700940008a85064e00be33a83e0805715d400d402786661c043818e8d0e321f5450d834c802b0e0c00d400d80522daa005c00f133d001600789da8007003c4c440018bf2184c2f98003002a001423a800d01063bf4005800d00060054000865d0cae17a404180050c26046c67c85dd19a5002e228846f02fa012c6228c3f0886009a002c0150002195c32e85e9000a33c400a80031dfa05b430a865f0cae184c32e800b009600ba013c54f1541001600180050106003600a80010cba195c2f4800c800b0054000865d0cae17a400186150cbe184c6788c550786239c002803d005e05346424015804a108430a865d000603b42078427002a17dc2f986130d3a158415580d0800700a4001400d8c2a184c77e869c8007000c0008242800b184c28c800502d6130a002c6130cf2146406684b88007000c00086150cbe197430b8bf519ce00140f28a0b19d20ecc00d83bd001a15342a7890f19f2103c15585d3004e0fbc425827e804f33c41308bf50002334c06e85f70cba33b42ca8277183a00d44f9847d0e290036674800119a6037467383e9004e3324676400580020902001c0030002334c5fa8cf917ba1a5439e87e919d1000e0008241081e18542fb865d0c2e079415580050db609dc1f685950006174a002c1e50702000430a86171246001410b858d00ae00cc6698bf5183a32f4006826500810016000865f0cba212413f40038a9a00046698bf519d233b401d8be08003000400280030c2a17dc2f986130ac2178c34e4001800200aa002c001000a00ae11a8bf4800b3bf4002800300361854309869d0fce0b44550857712f1009e67383f518390006001801b001a000c002801b0002184c1dd83b31a2a12fc1fa814b0b9e308a006c06f007d0016001801b0c2a185c1308005001a08dc78b803e800b00140138003003600ac1fa803f807e21145ff403f87560ecc5fd402b98460ecc5ed4027846a009c1f68c1c804f17cc2fb856100061854309865d0d3a178c3f3858f007d001600282610056000c00d80010c2a17dc2f98613004e34241dc83b517fe345411a84b90ac20882015c00300360ecc001801b075e0eac04c80010cbe184c079802717f6342c25c809b0a32) (ReplayFast.packedGroup 4 0xac6a580110046012c32a801901d6026c11b8235003603840078519034a00045ea80330aa200dc7058dab18ea38cc13388a6802b006c0018029005603840378011001e143c28c88e701da06940428c93065a0064010803b006a014412e89fb002a000c014802b1ba6394422c802c8043004400180291ba2407c63a8e4900423912016ce4d021235d2001c0030049005601880150071001e003802c8077001c2424039800e205a01bc0070c8500d6003880c8067001c42f4031800e1322017c00701c5000e3258002805712c40014029896a000a013c4a70005008e3378002803f18c4001401d8c8a000a00dc007067d005e0b8800280270114001401198ca000a006c00d123600c4490400d80560da2005c04700360132001c003000f11940124003801e004401a8029001a002c019801700460ae4003801d00261b04001804105ee1dcc2ef4013807e00e40134007800e1b040098002800f167401f85670006149c08288e509c6001a00bc205000600a4009c025084200ea006c029002d002e02980290022005c01a8013001a010c01b802f09c61394027802300160ac415a82bd0d0a07d4179868b1f461d0444d8703035e007c01e400b8d5a017479c800b007e16b4024404f9e6608ac15c8fd7000607d402e800b0b36013a029c00f0065)) (q (ReplayFast.packedGroup 2 0x60128001000600a400440018006005400085190a1e00ac0088505001e20ac04983e90202001400581288003005c00880030056005400380290046003c00c801d0bfe000463c800d10563e8402b82fa801b109c001802b00520032000c0230001006628c8002802b0054001802901c9005600a80030052) (ReplayFast.packedGroup 1 0x980010006001402a801f003a196c0138f85031e00ba002c003000a00a40124005828e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27315 : (runProg 6 (evenMask 217) (s27315,get4 s27315 0) p27315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s27315 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4394 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),(R Z5444 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1992 7),(R Z6004 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R (R Z7491 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u84 Z186 84),Z4650,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1127,(R (R Z5562 u29 29) u93 93),Z1127,Z1127⟩,⟨Z2248,Z6304,Z2248,Z2248⟩,⟨Z3322,(R Z7831 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),Z4871,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z5686 u127 127),Z1339,Z1339⟩,⟨(R (R Z2452 u79 79) u127 127),Z6588,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3563⟩,⟨⟨(R Z598 u92 92),Z5310,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1712,(R Z5810 u127 127),Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),Z6855,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4420 u29 29) u93 93) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),Z5479,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6068,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u57 Z3022 57),(R (R Z7596 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4774 u106 106),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u71 Z1165 71),(R (R Z5579 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2264,Z6400,Z2264,Z2264⟩,Z3372⟩,⟨⟨(R u78 Z478 78),Z4895,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1393,(R Z5707 u127 127),Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z6664,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨(R u78 Z695 78),Z5349,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1789,Z5835,Z1789,Z1789⟩,⟨(R u126 Z2809 126),Z6965,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z5514 u29 29) u93 93),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u121 Z2128 121),(R Z6144 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7727,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4811,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),(R Z5608 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2293,Z6460,Z2293,Z2293⟩,Z3427⟩,⟨⟨(R Z540 u79 79),(R (R Z5227 u29 29) u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5771 u106 106),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2605,Z6761,Z2605,Z2605⟩,Z3670⟩,⟨⟨Z758,Z5383,Z758,Z758⟩,⟨Z1859,Z5854,Z1859,Z1859⟩,⟨Z2852,(R (R (R Z7130 u28 28) u92 92) u99 99),Z2852,Z2852⟩,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4582 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R (R Z5542 u29 29) u93 93) u106 106),Z1076,Z1076⟩,⟨Z2221,Z6232,Z2221,Z2221⟩,⟨(R u126 Z3208 126),(R (R Z7763 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4836,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5663 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6532,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3500⟩,⟨⟨(R Z570 u28 28),(R Z5275 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1654 u92 92),(R (R Z5788 u106 106) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6815,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3783⟩,⟨⟨(R u1 Z817 1),Z5415,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1909,Z5964,Z1909,Z1909⟩,⟨(R u104 Z2912 104),Z7323,(R u104 Z2912 104),(R u104 Z2912 104)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4402 u29 29) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),Z5449,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z7518,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5566 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2252,Z6316,Z2252,Z2252⟩,Z3326⟩,⟨⟨(R u65 Z427 65),Z4880,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z5692 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2458 46),(R Z6602 u99 99),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3569⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z5321,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1736,Z5817,Z1736,Z1736⟩,⟨Z2749,(R Z6865 u99 99),Z2749,Z2749⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4444,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z948 84),(R Z5487 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6092,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u57 Z3032 57),Z7622,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4781,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1172 71),(R (R (R Z5583 u29 29) u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2275,(R (R Z6412 u28 28) u92 92),Z2275,Z2275⟩,Z3378⟩,⟨⟨Z493,Z5196,Z493,Z493⟩,⟨(R u126 Z1544 126),(R Z5756 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z6708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3641⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5358,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1820,Z5840,Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z6988,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4025⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4556 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R (R Z5518 u29 29) u93 93),Z1030,Z1030⟩,⟨(R u46 Z2149 46),Z6172,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7738 u28 28) u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4817 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1213 84),(R Z5614 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2299 46),(R Z6468 u99 99),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3437⟩,⟨⟨(R Z545 u79 79),Z5235,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1614,(R Z5776 u106 106),Z1614,Z1614⟩,⟨Z2611,Z6771,Z2611,Z2611⟩,Z3718⟩,⟨⟨(R Z780 u14 14),Z5394,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1885,(R Z5861 u127 127),Z1885,Z1885⟩,⟨Z2858,(R (R Z7192 u28 28) u92 92),Z2858,Z2858⟩,(R (R Z4259 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4601,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R (R Z5546 u29 29) u93 93) u106 106),Z1088,Z1088⟩,⟨(R Z2236 u99 99),Z6248,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7775,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4843,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5669 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2402,Z2402⟩,Z3506⟩,⟨⟨Z577,Z5285,Z577,Z577⟩,⟨(R Z1658 u92 92),Z5792,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u52 Z2668 52),Z6823,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3806⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5421 u29 29) u93 93) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5976,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2926 u116 116),(R (R Z7358 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4407 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R Z5466 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2018 71),Z6040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),(R (R Z7578 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4700,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5570 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,Z6348,Z2256,Z2256⟩,Z3339⟩,⟨⟨Z436,Z4884,Z436,Z436⟩,⟨Z1384,Z5698,Z1384,Z1384⟩,⟨Z2487,Z6628,Z2487,Z2487⟩,Z3575⟩,⟨⟨(R u78 Z679 78),(R (R Z5333 u29 29) u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u102 Z1750 102),(R Z5822 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2767,Z6871,Z2767,Z2767⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z997 84),Z5492,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z2081 104),Z6116,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z3047 121),Z7639,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4792,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z5588 u106 106),Z1182,Z1182⟩,⟨Z2285,Z6428,Z2285,Z2285⟩,Z3386⟩,⟨⟨Z515,(R (R Z5208 u29 29) u93 93),Z515,Z515⟩,⟨Z1559,(R Z5761 u106 106),Z1559,Z1559⟩,⟨(R u121 Z2548 121),(R Z6741 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨(R u7 Z713 7),(R Z5374 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,Z5844,Z1827,Z1827⟩,⟨Z2827,(R Z7016 u99 99),Z2827,Z2827⟩,Z4035⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4564 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1050,(R (R Z5523 u29 29) u93 93),Z1050,Z1050⟩,⟨Z2189,Z6188,Z2189,Z2189⟩,⟨(R u126 Z3195 126),(R (R Z7745 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4821 u29 29) u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1221 84),Z5625,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2334,Z6492,Z2334,Z2334⟩,Z3447⟩,⟨⟨Z550,Z5254,Z550,Z550⟩,⟨Z1634,(R Z5780 u106 106),Z1634,Z1634⟩,⟨(R u52 Z2620 52),(R (R Z6796 u28 28) u92 92),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3732⟩,⟨⟨(R u78 Z797 78),Z5401,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1897,(R Z5867 u127 127),Z1897,Z1897⟩,⟨(R Z2873 u127 127),(R (R Z7248 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨Z156,Z4622,Z156,Z156⟩,⟨Z1103,(R (R (R (R Z5550 u29 29) u93 93) u106 106) u127 127),Z1103,Z1103⟩,⟨(R Z2240 u99 99),Z6264,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3303 126),Z7783,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4859 u106 106),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1296,Z5673,Z1296,Z1296⟩,⟨Z2418,(R (R Z6554 u28 28) u92 92),Z2418,Z2418⟩,Z3527⟩,⟨⟨Z585,Z5293,Z585,Z585⟩,⟨(R u1 Z1672 1),Z5796,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2674 52),(R (R Z6839 u28 28) u92 92),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3825⟩,⟨⟨(R u65 Z856 65),(R (R Z5425 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1960 102),Z5984,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7382 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4375 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4413 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5471 u106 106),Z917,Z917⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6056,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3018,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z247,Z4716,Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5575 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2260,(R (R Z6364 u28 28) u92 92),Z2260,Z2260⟩,Z3353⟩,⟨⟨(R u78 Z467 78),Z4889,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1389 u92 92),Z5702,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u104 Z2498 104),(R Z6644 u99 99),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3615⟩,⟨⟨(R u78 Z684 78),(R (R Z5337 u29 29) u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1762 u106 106),(R Z5827 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2800 126),Z6931,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4484,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5509 u29 29) u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2121 121),(R (R Z6130 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z7682,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4797,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,Z5593,Z1197,Z1197⟩,⟨(R Z2289 u106 106),Z6448,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3417⟩,⟨⟨Z522,(R (R Z5222 u29 29) u93 93),Z522,Z522⟩,⟨(R Z1574 u29 29),(R Z5766 u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2560,(R (R Z6754 u28 28) u92 92),Z2560,Z2560⟩,Z3663⟩,⟨⟨(R u7 Z720 7),(R Z5379 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1834 52),(R Z5849 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2839,(R (R Z7072 u28 28) u92 92),Z2839,Z2839⟩,(R (R Z4200 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4575 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R (R Z5527 u29 29) u93 93),Z1072,Z1072⟩,⟨Z2207,Z6200,Z2207,Z2207⟩,⟨(R u126 Z3201 126),(R (R (R Z7751 u28 28) u92 92) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4825 u29 29) u93 93) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),Z5632,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2344 u110 110),(R Z6508 u99 99),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3471⟩,⟨⟨Z557,(R Z5270 u106 106),Z557,Z557⟩,⟨Z1642,(R Z5784 u106 106),Z1642,Z1642⟩,⟨Z2657,Z6810,Z2657,Z2657⟩,Z3763⟩,⟨⟨Z804,Z5406,Z804,Z804⟩,⟨(R u102 Z1902 102),(R Z5872 u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2877 u127 127),(R (R Z7254 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4307⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4636,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1123,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1123,Z1123⟩,⟨Z2244,Z6284,Z2244,Z2244⟩,⟨Z3318,Z7795,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R Z4865 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5680,Z1322,Z1322⟩,⟨Z2438,(R (R Z6566 u28 28) u92 92),Z2438,Z2438⟩,Z3545⟩,⟨⟨Z594,Z5298,Z594,Z594⟩,⟨(R u65 Z1695 65),(R Z5801 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2683 52),(R (R Z6844 u28 28) u92 92),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3833⟩,⟨⟨Z882,(R (R Z5429 u29 29) u93 93),Z882,Z882⟩,⟨(R u102 Z1969 102),Z5996,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2952 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4388 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4396 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),Z5445,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1993 7),Z6008,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R (R Z7502 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u84 Z187 84),Z4652,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1128,(R (R Z5563 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2249,Z6308,Z2249,Z2249⟩,⟨Z3323,Z7837,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),Z4873,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u92 92),Z5688,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6592,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3564⟩,⟨⟨Z599,(R Z5312 u127 127),Z599,Z599⟩,⟨Z1726,Z5814,Z1726,Z1726⟩,⟨(R (R Z2743 u54 54) u61 61),Z6859,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,Z5482,Z943,Z943⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6074 u99 99),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u57 Z3029 57),Z7602,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z287 78),Z4775,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1167 71),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2266,Z6404,Z2266,Z2266⟩,Z3373⟩,⟨⟨Z480,Z4896,Z480,Z480⟩,⟨(R u126 Z1539 126),(R Z5753 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z6672,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5353 u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1790,(R Z5836 u127 127),Z1790,Z1790⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6972 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z5515 u29 29) u93 93),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2140,Z6148,Z2140,Z2140⟩,⟨(R Z3118 u116 116),Z7731,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4813 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),(R Z5610 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2294 u106 106),Z6462,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3428⟩,⟨⟨(R Z541 u79 79),(R (R Z5228 u29 29) u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5772 u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2607 u116 116),Z6766,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3708⟩,⟨⟨Z775,(R Z5389 u127 127),Z775,Z775⟩,⟨(R u104 Z1862 104),Z5855,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2854,(R (R Z7133 u28 28) u92 92),Z2854,Z2854⟩,Z4240⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4590,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R (R Z5543 u29 29) u93 93) u106 106),Z1077,Z1077⟩,⟨Z2222,Z6236,Z2222,Z2222⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7765 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4839 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),(R Z5665 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6534 u28 28) u92 92),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3501⟩,⟨⟨Z573,(R (R Z5276 u106 106) u127 127),Z573,Z573⟩,⟨(R Z1655 u92 92),Z5789,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6817,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3799⟩,⟨⟨(R u1 Z823 1),(R Z5416 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1911,Z5968,Z1911,Z1911⟩,⟨(R u104 Z2914 104),Z7342,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4403 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z5452,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6028,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2961 121),(R (R Z7522 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5567 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,(R Z6324 u99 99),Z2253,Z2253⟩,Z3333⟩,⟨⟨(R u65 Z428 65),Z4881,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5693,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2461,Z6614,Z2461,Z2461⟩,Z3570⟩,⟨⟨(R Z625 u29 29),Z5324,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u102 Z1739 102),Z5818,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2758,(R Z6866 u99 99),Z2758,Z2758⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4450,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z950 84),Z5488,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6100,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u57 Z3033 57),Z7627,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4782,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1174 71),(R (R Z5584 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2276,Z6416,Z2276,Z2276⟩,Z3382⟩,⟨⟨Z503,Z5200,Z503,Z503⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5758 u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 Z2542 121),Z6716,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5360,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u52 Z1821 52),Z5841,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6992 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4558 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1044 u29 29),(R (R Z5519 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2151,Z6176,Z2151,Z2151⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7740 u28 28) u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4818 u29 29) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),(R Z5615 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2300 46),Z6472,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3443⟩,⟨⟨Z546,(R Z5237 u106 106),Z546,Z546⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5777 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),Z6776,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3722⟩,⟨⟨Z783,(R Z5396 u127 127),Z783,Z783⟩,⟨Z1888,(R Z5862 u127 127),Z1888,Z1888⟩,⟨Z2863,Z7198,Z2863,Z2863⟩,(R (R Z4260 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5547 u29 29) u93 93) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2237 u99 99),Z6252,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7778 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4844,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5670 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2404,Z2404⟩,Z3517⟩,⟨⟨Z579,Z5286,Z579,Z579⟩,⟨Z1659,Z5793,Z1659,Z1659⟩,⟨(R u52 Z2669 52),Z6826,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3809⟩,⟨⟨(R u65 Z847 65),(R (R Z5422 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5978,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u57 Z2941 57),(R (R Z7359 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4371 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4408 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R Z5467 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2019 71),Z6044,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7587,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4704,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2257,Z6352,Z2257,Z2257⟩,Z3341⟩,⟨⟨Z440,Z4886,Z440,Z440⟩,⟨Z1386,Z5699,Z1386,Z1386⟩,⟨(R u104 Z2488 104),(R Z6632 u99 99),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3579⟩,⟨⟨(R u78 Z680 78),(R (R Z5334 u29 29) u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u102 Z1751 102),Z5823,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2769,Z6878,Z2769,Z2769⟩,Z3880⟩⟩,⟨⟨⟨Z35,(R Z4468 u127 127),Z35,Z35⟩,⟨(R u84 Z999 84),(R Z5493 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R (R Z7643 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4793,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1184,Z5589,Z1184,Z1184⟩,⟨Z2286,Z6436,Z2286,Z2286⟩,Z3388⟩,⟨⟨Z517,Z5210,Z517,Z517⟩,⟨Z1560,(R Z5762 u106 106),Z1560,Z1560⟩,⟨(R u121 Z2550 121),Z6744,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩,⟨⟨(R u7 Z714 7),(R Z5375 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1828 52),Z5845,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2830,Z7031,Z2830,Z2830⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4567 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,(R (R Z5524 u29 29) u93 93),Z1053,Z1053⟩,⟨Z2194,Z6192,Z2194,Z2194⟩,⟨(R u126 Z3197 126),(R (R Z7747 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z334,(R (R Z4822 u29 29) u93 93),Z334,Z334⟩,⟨Z1222,Z5626,Z1222,Z1222⟩,⟨Z2336,(R (R Z6494 u28 28) u92 92),Z2336,Z2336⟩,Z3449⟩,⟨⟨Z551,(R Z5257 u127 127),Z551,Z551⟩,⟨Z1635,(R Z5781 u106 106),Z1635,Z1635⟩,⟨(R u52 Z2623 52),Z6806,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3752⟩,⟨⟨(R u78 Z798 78),(R Z5402 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u102 Z1898 102),(R Z5868 u127 127),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2874,(R (R Z7249 u28 28) u92 92),Z2874,Z2874⟩,Z4287⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4624,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,(R (R Z5551 u29 29) u93 93),Z1105,Z1105⟩,⟨(R Z2241 u99 99),(R Z6268 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3305 126),Z7786,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4861 u106 106),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5677,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2423,(R (R Z6556 u28 28) u92 92),Z2423,Z2423⟩,Z3528⟩,⟨⟨Z587,Z5295,Z587,Z587⟩,⟨(R u1 Z1677 1),Z5797,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2677 52),(R (R Z6840 u28 28) u92 92),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3827⟩,⟨⟨Z859,(R (R Z5426 u29 29) u93 93),Z859,Z859⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5988,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u121 Z2949 121),Z7387,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4382 u29 29) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4415 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,(R (R Z5472 u106 106) u127 127),Z928,Z928⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6060,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u57 Z3019 57),(R (R Z7591 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4724,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1158 71),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2261,Z6368,Z2261,Z2261⟩,Z3355⟩,⟨⟨Z469,Z4891,Z469,Z469⟩,⟨(R Z1390 u92 92),(R Z5704 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u104 Z2500 104),(R Z6650 u99 99),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3616⟩,⟨⟨(R u78 Z689 78),(R (R Z5338 u29 29) u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1773,Z5828,Z1773,Z1773⟩,⟨(R u126 Z2803 126),(R (R Z6949 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4486,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R Z5511 u29 29) u93 93) u106 106),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u121 Z2123 121),(R (R Z6132 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),(R (R Z7688 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4799 u29 29) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1198,Z5594,Z1198,Z1198⟩,⟨(R Z2290 u106 106),Z6452,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3422⟩,⟨⟨Z523,(R (R Z5223 u29 29) u93 93),Z523,Z523⟩,⟨Z1584,(R (R Z5767 u106 106) u127 127),Z1584,Z1584⟩,⟨(R u52 Z2576 52),Z6756,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3665⟩,⟨⟨(R u7 Z722 7),(R Z5380 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1838 52),Z5850,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2840,Z7078,Z2840,Z2840⟩,Z4205⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4577 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1073 u93 93),(R (R Z5529 u29 29) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2212,(R Z6208 u99 99),Z2212,Z2212⟩,⟨(R u126 Z3203 126),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4828 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),Z5635,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2345 u110 110),Z6512,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3472⟩,⟨⟨Z559,(R Z5271 u106 106),Z559,Z559⟩,⟨Z1646,(R (R Z5785 u106 106) u127 127),Z1646,Z1646⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6811 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3776⟩,⟨⟨(R Z809 u79 79),(R Z5407 u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u102 Z1903 102),Z5954,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2878,Z7261,Z2878,Z2878⟩,(R (R Z4315 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4640,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1124,(R (R Z5559 u29 29) u93 93),Z1124,Z1124⟩,⟨Z2245,Z6292,Z2245,Z2245⟩,⟨Z3319,(R Z7799 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z396 1),(R Z4866 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1336 u92 92),Z5681,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2449 u79 79),(R (R Z6568 u28 28) u92 92),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3546⟩,⟨⟨(R Z595 u92 92),Z5305,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1703 65),Z5805,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 (R Z2690 u20 20) 52),(R (R Z6845 u28 28) u92 92),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3835⟩,⟨⟨Z884,(R (R (R Z5430 u29 29) u93 93) u127 127),Z884,Z884⟩,⟨(R (R u102 Z1975 102) u110 110),Z5998,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2953 121),(R (R Z7444 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4390 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4399 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,Z5446,Z897,Z897⟩,⟨(R u7 Z1995 7),Z6016,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z7508,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z189,Z4654,Z189,Z189⟩,⟨Z1129,(R (R Z5564 u29 29) u93 93),Z1129,Z1129⟩,⟨Z2250,(R (R Z6310 u28 28) u92 92),Z2250,Z2250⟩,⟨Z3324,Z7850,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z422 65),Z4874,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5690,Z1341,Z1341⟩,⟨Z2454,Z6598,Z2454,Z2454⟩,Z3566⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5315,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1734 u38 38),(R Z5815 u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6860,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),Z5483,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6076 u99 99),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u57 Z3030 57),(R Z7612 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4778,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1169 71),(R (R Z5581 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2273,Z6408,Z2273,Z2273⟩,Z3375⟩,⟨⟨(R u78 Z483 78),Z4899,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u126 Z1541 126),(R Z5754 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),Z6692,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5355,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1791,(R Z5837 u127 127),Z1791,Z1791⟩,⟨(R u126 Z2813 126),Z6978,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4510 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5516 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u46 Z2141 46),Z6166,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R (R Z7734 u28 28) u92 92) u99 99),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4814 u29 29) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R Z5611 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,Z6464,Z2295,Z2295⟩,Z3430⟩,⟨⟨Z543,(R (R Z5233 u29 29) u93 93),Z543,Z543⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5773 u106 106) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2608 u116 116),Z6767,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3713⟩,⟨⟨Z777,Z5390,Z777,Z777⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5856 u127 127),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2855,(R Z7154 u99 99),Z2855,Z2855⟩,Z4244⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4594,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R (R Z5544 u29 29) u93 93) u106 106),Z1079,Z1079⟩,⟨Z2225,Z6240,Z2225,Z2225⟩,⟨Z3231,(R (R Z7767 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),Z4840,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R Z5666 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6536 u28 28) u92 92),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3503⟩,⟨⟨Z574,Z5277,Z574,Z574⟩,⟨Z1656,Z5790,Z1656,Z1656⟩,⟨(R Z2665 u99 99),(R (R Z6819 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3801⟩,⟨⟨(R u65 Z840 65),(R (R Z5418 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,Z5972,Z1914,Z1914⟩,⟨(R u104 Z2920 104),(R (R Z7353 u28 28) u92 92),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4404 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R Z5453 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6032,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2962 121),(R (R Z7527 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4688,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5568 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,Z6328,Z2254,Z2254⟩,Z3335⟩,⟨⟨(R u65 Z430 65),(R Z4882 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5695,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2467 46),Z6616,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3572⟩,⟨⟨(R u78 Z632 78),(R (R Z5327 u29 29) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1741,Z5820,Z1741,Z1741⟩,⟨Z2761,(R Z6868 u99 99),Z2761,Z2761⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),Z5489,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2073 104),Z6104,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3034 57),Z7631,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4787,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1175 71),(R (R (R Z5585 u29 29) u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2277,(R Z6422 u99 99),Z2277,Z2277⟩,Z3384⟩,⟨⟨Z512,Z5202,Z512,Z512⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5759 u106 106),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2544 121),(R (R Z6721 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩,⟨⟨(R u7 Z707 7),Z5361,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R Z5842 u127 127),Z1822,Z1822⟩,⟨Z2825,(R (R (R Z6994 u28 28) u92 92) u99 99),Z2825,Z2825⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4560 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R (R Z5520 u29 29) u93 93) u127 127),Z1046,Z1046⟩,⟨(R u46 Z2154 46),Z6180,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4819 u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),Z5617,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2304 46),Z6480,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3445⟩,⟨⟨Z547,Z5240,Z547,Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5778 u106 106) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z6783 u28 28) u92 92),Z2613,Z2613⟩,Z3725⟩,⟨⟨(R u78 Z795 78),Z5398,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1893 u38 38),Z5864,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2864,Z7199,Z2864,Z2864⟩,Z4267⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4603,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5548 u29 29) u93 93) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2238,(R (R Z6256 u28 28) u92 92),Z2238,Z2238⟩,⟨(R u126 Z3301 126),(R Z7779 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4846,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1282 u93 93),(R (R Z5671 u106 106) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2407,(R (R Z6546 u28 28) u92 92),Z2407,Z2407⟩,Z3519⟩,⟨⟨Z581,(R Z5291 u127 127),Z581,Z581⟩,⟨(R u1 Z1663 1),Z5794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2671 52),(R (R Z6829 u28 28) u92 92),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3823⟩,⟨⟨(R u65 Z849 65),(R (R Z5423 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5980,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u57 Z2946 57),(R Z7363 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4372 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4411 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,(R Z5468 u106 106),Z910,Z910⟩,⟨(R u71 Z2023 71),Z6048,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7588 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4706 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5572 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,Z6356,Z2258,Z2258⟩,Z3351⟩,⟨⟨Z456,Z4887,Z456,Z456⟩,⟨Z1387,Z5700,Z1387,Z1387⟩,⟨(R u104 Z2489 104),(R Z6638 u99 99),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3609⟩,⟨⟨(R u78 Z681 78),(R (R Z5335 u29 29) u93 93),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1754,Z5825,Z1754,Z1754⟩,⟨Z2770,Z6882,Z2770,Z2770⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4474 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R Z5498 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2086 57),Z6124,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R (R Z7648 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4794,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1191,Z5590,Z1191,Z1191⟩,⟨Z2287,Z6440,Z2287,Z2287⟩,Z3413⟩,⟨⟨Z518,Z5214,Z518,Z518⟩,⟨Z1562,(R Z5763 u106 106),Z1562,Z1562⟩,⟨(R u121 Z2551 121),Z6748,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩,⟨⟨(R u7 Z716 7),(R Z5376 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1832 52),(R Z5846 u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2836,(R (R Z7043 u28 28) u92 92),Z2836,Z2836⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4568 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R (R Z5525 u29 29) u93 93),Z1056,Z1056⟩,⟨Z2196,(R (R Z6194 u28 28) u92 92),Z2196,Z2196⟩,⟨(R u126 Z3199 126),(R (R (R Z7748 u28 28) u92 92) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4823 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,Z5627,Z1223,Z1223⟩,⟨Z2339,(R (R Z6496 u28 28) u92 92),Z2339,Z2339⟩,Z3469⟩,⟨⟨Z553,(R Z5268 u106 106),Z553,Z553⟩,⟨Z1640,(R (R Z5782 u106 106) u127 127),Z1640,Z1640⟩,⟨Z2632,(R (R Z6808 u28 28) u92 92),Z2632,Z2632⟩,Z3754⟩,⟨⟨(R u78 Z799 78),Z5403,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u102 Z1899 102),Z5869,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2875 u127 127),(R (R (R Z7250 u28 28) u92 92) u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4291⟩⟩,⟨⟨⟨Z163,Z4628,Z163,Z163⟩,⟨Z1107,(R (R Z5552 u29 29) u93 93),Z1107,Z1107⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨(R u126 Z3306 126),Z7791,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R Z4862 u106 106),Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5678,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2428,(R (R Z6558 u28 28) u92 92),Z2428,Z2428⟩,Z3530⟩,⟨⟨Z590,Z5296,Z590,Z590⟩,⟨(R u65 Z1692 65),Z5799,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2678 52),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3829⟩,⟨⟨Z864,(R (R Z5427 u29 29) u93 93),Z864,Z864⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5990 u28 28) u92 92),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z2950 121),Z7392,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4383 u29 29) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4416 u29 29) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z5473,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2061 104),(R (R Z6062 u28 28) u92 92),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3020 57),(R (R Z7593 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4732 u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1161 71),(R (R Z5577 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2262,Z6370,Z2262,Z2262⟩,Z3357⟩,⟨⟨(R u78 Z472 78),Z4892,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1391 u92 92),Z5705,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2503 u110 110),(R Z6652 u99 99),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3617⟩,⟨⟨(R u78 Z690 78),Z5340,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1787,Z5829,Z1787,Z1787⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6955,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5512 u29 29) u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2125 121),Z6136,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R (R Z7693 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4807,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1202,Z5596,Z1202,Z1202⟩,⟨(R Z2291 u106 106),(R (R Z6454 u28 28) u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3424⟩,⟨⟨Z529,(R (R (R Z5225 u29 29) u93 93) u106 106),Z529,Z529⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5768 u106 106),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6758,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3666⟩,⟨⟨(R u7 Z723 7),(R (R Z5381 u106 106) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1855 104),(R Z5851 u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2848,(R (R Z7097 u28 28) u92 92),Z2848,Z2848⟩,Z4221⟩⟩,⟨⟨⟨Z87,(R Z4579 u106 106),Z87,Z87⟩,⟨(R Z1074 u93 93),(R (R Z5530 u29 29) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2213,Z6212,Z2213,Z2213⟩,⟨(R u126 Z3204 126),(R (R Z7755 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4829,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,Z5636,Z1232,Z1232⟩,⟨(R Z2346 u110 110),Z6520,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3488⟩,⟨⟨Z561,(R Z5272 u106 106),Z561,Z561⟩,⟨Z1652,(R Z5786 u106 106),Z1652,Z1652⟩,⟨(R Z2661 u116 116),Z6812,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3780⟩,⟨⟨Z811,Z5409,Z811,Z811⟩,⟨(R u102 Z1905 102),Z5956,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u52 Z2885 52),Z7291,(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4644,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1125,(R (R Z5560 u29 29) u93 93),Z1125,Z1125⟩,⟨Z2246,Z6296,Z2246,Z2246⟩,⟨Z3320,(R Z7822 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),Z4868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u92 92),Z5682,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6576 u99 99),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3547⟩,⟨⟨(R Z596 u92 92),(R Z5306 u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1704 65),(R Z5806 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,(R (R Z6847 u28 28) u92 92),Z2719,Z2719⟩,Z3837⟩,⟨⟨(R Z885 u20 20),Z5431,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1977,Z6000,Z1977,Z1977⟩,⟨(R u121 Z2954 121),(R (R (R Z7446 u28 28) u92 92) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4391 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4400 u29 29) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z899,Z5447,Z899,Z899⟩,⟨(R u7 Z1996 7),Z6020,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),(R (R Z7512 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z194,Z4664,Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2251,(R (R Z6312 u28 28) u92 92),Z2251,Z2251⟩,Z3325⟩,⟨⟨(R u65 Z424 65),Z4876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5691,Z1358,Z1358⟩,⟨(R u46 Z2455 46),Z6600,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3568⟩,⟨⟨(R Z621 u14 14),Z5319,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1735 u38 38),(R Z5816 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2746,(R Z6863 u99 99),Z2746,Z2746⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4440,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z947 84),Z5485,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6080,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u57 Z3031 57),(R Z7615 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u102 Z289 102),Z4779,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1171 71),(R (R Z5582 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2274,(R (R Z6410 u28 28) u92 92),Z2274,Z2274⟩,Z3376⟩,⟨⟨(R Z490 u106 106),Z4901,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5755 u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2538 121),Z6700,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3635⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5356,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6982 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4554 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R (R Z5517 u29 29) u93 93),Z1027,Z1027⟩,⟨(R u46 Z2143 46),Z6168,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R Z3120 u92 92),(R (R Z7737 u28 28) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4816 u29 29) u93 93) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5612 u106 106),Z1210,Z1210⟩,⟨(R u46 Z2297 46),(R Z6466 u99 99),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3433⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5234 u29 29) u93 93) u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1606,(R Z5774 u106 106),Z1606,Z1606⟩,⟨(R Z2610 u116 116),(R (R Z6769 u28 28) u92 92),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3716⟩,⟨⟨(R Z779 u14 14),Z5392,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1871,Z5860,Z1871,Z1871⟩,⟨Z2857,(R Z7155 u99 99),Z2857,Z2857⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4596,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R (R Z5545 u29 29) u93 93) u106 106),Z1082,Z1082⟩,⟨Z2234,Z6244,Z2234,Z2234⟩,⟨(R (R Z3232 u61 61) u64 64),Z7772,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4842,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1271 121),(R Z5667 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,(R (R Z6538 u28 28) u92 92),Z2401,Z2401⟩,Z3505⟩,⟨⟨Z576,Z5283,Z576,Z576⟩,⟨(R Z1657 u92 92),Z5791,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u52 Z2667 52),(R Z6822 u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3803⟩,⟨⟨(R u65 Z843 65),(R (R Z5419 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,Z5974,Z1923,Z1923⟩,⟨(R u104 Z2924 104),(R (R (R Z7355 u28 28) u92 92) u99 99),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4406 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z5465 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6036,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2963 121),(R (R Z7568 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4696,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5569 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,Z6340,Z2255,Z2255⟩,Z3337⟩,⟨⟨(R u65 Z431 65),Z4883,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z5696,Z1379,Z1379⟩,⟨(R u104 Z2485 104),Z6620,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3574⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z5330 u29 29) u93 93) u106 106),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u102 Z1744 102),Z5821,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2766,Z6870,Z2766,Z2766⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4460,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z5491,Z969,Z969⟩,⟨(R u104 Z2074 104),Z6112,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z3046 121),(R (R Z7633 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4789 u106 106),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1177,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1177,Z1177⟩,⟨Z2278,(R Z6424 u99 99),Z2278,Z2278⟩,Z3385⟩,⟨⟨Z514,(R Z5207 u127 127),Z514,Z514⟩,⟨Z1553,(R (R Z5760 u106 106) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R (R Z6738 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩,⟨⟨(R u7 Z710 7),(R Z5362 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1826 52),Z5843,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2826,(R (R Z6997 u28 28) u92 92),Z2826,Z2826⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4562 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5522 u29 29) u93 93) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2160 u58 58),Z6184,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7744 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4820 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),Z5623,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2310,Z6484,Z2310,Z2310⟩,Z3446⟩,⟨⟨Z548,Z5253,Z548,Z548⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5779 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2619 52),Z6789,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3729⟩,⟨⟨(R u78 Z796 78),Z5400,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1894 u38 38),Z5866,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2872 u127 127),(R (R Z7217 u28 28) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨Z141,Z4616,Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5549 u29 29) u93 93) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2239 u99 99),Z6260,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3302 126),(R Z7781 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4847,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,Z5672,Z1288,Z1288⟩,⟨Z2413,(R (R Z6548 u28 28) u92 92),Z2413,Z2413⟩,Z3524⟩,⟨⟨Z583,Z5292,Z583,Z583⟩,⟨(R u1 Z1666 1),(R Z5795 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2672 52),Z6830,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3824⟩,⟨⟨(R u65 Z854 65),(R (R Z5424 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1957 102),Z5982,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2947 57),Z7369,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4374 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4412 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,(R Z5470 u106 106),Z915,Z915⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6052,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7589 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5574 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,Z6360,Z2259,Z2259⟩,Z3352⟩,⟨⟨(R Z462 u14 14),(R Z4888 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1388 u92 92),(R Z5701 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u104 Z2497 104),(R Z6640 u99 99),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3613⟩,⟨⟨(R u78 Z683 78),(R (R Z5336 u29 29) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u102 Z1757 102),Z5826,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2771,(R (R Z6891 u28 28) u92 92),Z2771,Z2771⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4476 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z5502 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2089 57),Z6128,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z7656,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4796,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,Z5591,Z1196,Z1196⟩,⟨Z2288,Z6446,Z2288,Z2288⟩,Z3415⟩,⟨⟨Z519,(R Z5221 u127 127),Z519,Z519⟩,⟨Z1563,(R Z5765 u106 106),Z1563,Z1563⟩,⟨Z2556,Z6752,Z2556,Z2556⟩,Z3661⟩,⟨⟨(R u7 Z719 7),(R Z5377 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,Z5847,Z1833,Z1833⟩,⟨Z2838,Z7049,Z2838,Z2838⟩,(R (R Z4199 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4570 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u93 93),(R (R Z5526 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2198,(R (R Z6196 u28 28) u92 92),Z2198,Z2198⟩,⟨(R u126 Z3200 126),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4824 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),Z5629,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2342 u110 110),Z6500,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3470⟩,⟨⟨Z555,(R Z5269 u106 106),Z555,Z555⟩,⟨Z1641,(R Z5783 u106 106),Z1641,Z1641⟩,⟨Z2652,Z6809,Z2652,Z2652⟩,Z3756⟩,⟨⟨(R u78 Z800 78),Z5405,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u102 Z1900 102),(R Z5871 u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2876 u127 127),(R (R Z7253 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4303⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4632,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R (R Z5553 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2243,Z6280,Z2243,Z2243⟩,⟨(R Z3315 u127 127),Z7793,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4863 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5679 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2429,(R (R Z6560 u28 28) u92 92),Z2429,Z2429⟩,Z3534⟩,⟨⟨(R Z593 u92 92),(R Z5297 u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1694 65),Z5800,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2680 52),(R (R Z6842 u28 28) u92 92),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3830⟩,⟨⟨Z873,(R (R Z5428 u29 29) u93 93),Z873,Z873⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5992 u28 28) u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u121 Z2951 121),Z7396,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4384 u29 29) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5474,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2064 104),(R (R Z6064 u28 28) u92 92),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z3021 57),(R (R Z7594 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4770 u29 29) u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1163 71),(R (R Z5578 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2263,(R Z6374 u99 99),Z2263,Z2263⟩,Z3359⟩,⟨⟨(R u78 Z477 78),(R Z4893 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1392 u92 92),(R Z5706 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2509 57),Z6660,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R u78 Z692 78),Z5346,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1788,(R Z5831 u127 127),Z1788,Z1788⟩,⟨(R u126 Z2807 126),(R (R Z6961 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z3995 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4504,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z5513 u29 29) u93 93),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u121 Z2126 121),(R Z6142 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u52 Z3079 52),(R (R Z7696 u28 28) u92 92),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4808,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),(R Z5597 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2292 u106 106),(R (R Z6456 u28 28) u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3425⟩,⟨⟨Z535,(R (R Z5226 u29 29) u93 93),Z535,Z535⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5769 u106 106),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2596,Z6760,Z2596,Z2596⟩,Z3668⟩,⟨⟨(R u7 Z725 7),Z5382,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1857 104),(R Z5852 u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2850,(R (R Z7128 u28 28) u92 92),Z2850,Z2850⟩,Z4232⟩⟩,⟨⟨⟨Z88,(R Z4580 u106 106),Z88,Z88⟩,⟨(R Z1075 u93 93),(R (R (R Z5531 u29 29) u93 93) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨(R u126 Z3206 126),(R (R Z7758 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4832,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z5642 u127 127),Z1235,Z1235⟩,⟨Z2347,Z6524,Z2347,Z2347⟩,Z3498⟩,⟨⟨Z564,(R Z5274 u106 106),Z564,Z564⟩,⟨(R Z1653 u92 92),(R (R Z5787 u106 106) u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6814,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3782⟩,⟨⟨(R u1 Z814 1),Z5410,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1908,Z5960,Z1908,Z1908⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z7322 u28 28) u92 92),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4648 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1126,(R (R Z5561 u29 29) u93 93),Z1126,Z1126⟩,⟨Z2247,Z6300,Z2247,Z2247⟩,⟨Z3321,(R Z7827 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),Z4869,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1338 u92 92),Z5684,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6580,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3550⟩,⟨⟨(R Z597 u92 92),(R Z5309 u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1706 u99 99),Z5808,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2735,Z6850,Z2735,Z2735⟩,Z3854⟩,⟨⟨(R u84 Z891 84),Z5440,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1990 7),(R Z6002 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R (R Z7449 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4392 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27315 ok27315)
