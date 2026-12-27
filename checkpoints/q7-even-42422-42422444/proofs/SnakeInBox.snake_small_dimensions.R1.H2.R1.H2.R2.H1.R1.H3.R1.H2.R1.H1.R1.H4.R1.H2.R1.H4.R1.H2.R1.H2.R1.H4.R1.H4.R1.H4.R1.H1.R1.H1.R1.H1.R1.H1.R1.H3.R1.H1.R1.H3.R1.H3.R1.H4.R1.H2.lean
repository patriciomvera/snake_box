import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s36174 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 6125057699778824273932) (lf 90117)) (node (lf 864779649745649808) (lf 1026922978950807610) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869299194305052832) (lf 8486457122796149047324) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944728738600517664) (lf 9150611997831264501844) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 352267) (lf 3440987) (lf 6272640663966070390804) (lf 352267)) (node (lf 10994466657705893576714) (lf 125353386082390) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5973286981) (lf 837769592020877366) (lf 5973286981) (lf 5973286981)) (node (lf 843877) (lf 1103490770423824406) (lf 843877) (lf 843877))) (node (node (lf 3422724115) (lf 11543863340) (lf 7305658335394219212826) (lf 3422724115)) (node (lf 12953460911) (lf 125355869110316) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 954865381221695546) (lf 14698586323) (lf 14698586323)) (node (lf 1108019663920054450) (lf 6051198663690790535176) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236557) (lf 1116978477548142603) (lf 1071957877524906022) (lf 18143888236557)) (node (lf 105015911211163) (lf 123159932829786) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357895706) (lf 9372062987713613070400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 828759097586614280) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3522875) (lf 7305676342096147333132) (lf 1335431)) (node (lf 15235063971) (lf 1116998269764829248) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 9371981903129110954012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 1144040757645852758) (lf 6913040483) (lf 6913040483))) (node (node (lf 702640716170477700) (lf 3309923) (lf 7305766418486741418004) (lf 702640716170477700)) (node (lf 26941055082509) (lf 1117012562409111563) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 900819986804178998) (lf 1663051) (lf 1663051)) (node (lf 130857051963562) (lf 972867687720615972) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5704491029) (lf 14227767307) (lf 8191264180520473935898) (lf 5704491029)) (node (lf 12550824099) (lf 105565599039546) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 8486484160886587736122) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 828744803935240200) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638229) (lf 1026915282369413164) (lf 999903583229689918) (lf 103914654638229)) (node (lf 35738356244527) (lf 774704903586414620) (lf 35738356244527) (lf 35738356244527)) (node (lf 999919527894007962) (lf 1117002666804428872) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 7969876220142187741192) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 5682272796012252938260) (lf 2483200005)) (node (lf 125355869642914) (lf 9328836684) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377215173) (lf 8043681230626878980140) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 9150621013826612281444) (lf 7315693637) (lf 7315693637))) (node (node (lf 1433745) (lf 3252619) (lf 6493992586751244533782) (lf 1433745)) (node (lf 846773498580123812) (lf 1117018061242564708) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100344827939107644646129676) (lf 1026920777310191670) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 134703463465030) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777044239291965446) (lf 15436177510) (lf 7969741127546529169444) (lf 10256777044239291965446)) (node (lf 135802505339063) (lf 136352327729216) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 8265042170506912530496) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007675) (lf 8191047997842755108872) (lf 1007675) (lf 1007675))) (node (node (lf 6375612447) (lf 100064618528822) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117023) (lf 7084387479601361141788) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101304989) (lf 1026937269984591948) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3457357) (lf 6125039689778361270292) (lf 581639)) (node (lf 8486322024707295297670) (lf 981901276328181844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 9371900847131911159852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365607) (lf 1103475376589717516) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 2214731785) (lf 3539325) (lf 6051252716781923729434) (lf 2214731785)) (node (lf 11879702695) (lf 10469605404) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 7379562422871689527354) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 1071975466825269336) (lf 1007699) (lf 1007699))) (node (node (lf 102815008792731) (lf 85770967285788) (lf 8191237164420267802660) (lf 102815008792731)) (node (lf 12886417590) (lf 15435874380) (lf 12886417590) (lf 12886417590)) (node (lf 12691900403601495457864) (lf 1026926274868330560) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204310388959) (lf 7969732104954111623176) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966841503) (lf 864793387331960843) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 8043681221830785957916) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 1144039658134208588) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 7010456379322219577356) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 7305649320498383061004) (lf 286731)) (node (lf 1008911880453079184) (lf 1144016568994218042) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4765294659) (lf 1008892084881113116) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 1008926169741606998) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1400971) (lf 3162463) (lf 7969741118750436147220) (lf 1400971)) (node (lf 11745468587) (lf 136348502523990) (lf 11745468587) (lf 11745468587)) (node (lf 12101460469257547055112) (lf 8486340043499488362550) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8121000009) (lf 972862190162477082) (lf 8121000009) (lf 8121000009))) (node (node (lf 12013707411) (lf 12483354682) (lf 7305676349792728727578) (lf 12013707411)) (node (lf 12953460881) (lf 102266795671606) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1144016568389828666) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7010429355525432049672) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521685) (lf 819749693805658123) (lf 7969885243834116915238) (lf 51129505521685)) (node (lf 855787295844155546) (lf 139652607492186) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350171) (lf 1035937872303718472) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 8191147077034557440008) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3326271) (lf 7305703363693911605260) (lf 1597579)) (node (lf 12013887651) (lf 954873077803057159) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 7822239236948668891180) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 9150593986731289870426) (lf 15504023779) (lf 15504023779))) (node (node (lf 139275) (lf 3539301) (lf 7969885233938512265236) (lf 139275)) (node (lf 11068532859376786292772) (lf 1144034161448697946) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175202411205714526218) (lf 9371846809433940754486) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 101166210834470) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 1138774) (lf 7969732118148251156512) (lf 117108525670533)) (node (lf 20669939732) (lf 123157785346106) (lf 20669939732) (lf 20669939732)) (node (lf 9003002018649834406084) (lf 9150593969139103825978) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 7969669054559328321544) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 1144008872412823596) (lf 972886383511928902) (lf 103914386137229)) (node (lf 69823216705591) (lf 9150359765465805717532) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241869901) (lf 9150566955237920948296) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 8781541966586139164680) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 7305586274501646270484) (lf 11074084997)) (node (lf 125355869642884) (lf 123151745384459) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026937276696404162) (lf 954857684640301100) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 125909316706469) (lf 134704670924888) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 3449251) (lf 828753600967917590) (lf 1695883)) (node (lf 1433647) (lf 1117019160485757030) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8412697182392592056374) (lf 6375989323) (lf 6375989323)) (node (lf 17114718439) (lf 122058139721822) (lf 17114718439) (lf 17114718439))) (node (node (lf 86871553228934) (lf 16644137080) (lf 7305676355290286866468) (lf 86871553228934)) (node (lf 105015642841255) (lf 13422477384) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 954868679756578880) (lf 1777753) (lf 1777753)) (node (lf 208915397443676) (lf 7010483398720960593928) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 4228112407) (lf 981884783653765174) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 8264979100320919928860) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034775) (lf 119852807929932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7969660049559096819724) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3424597) (lf 7305631310497920057364) (lf 1630343)) (node (lf 3288653833) (lf 1026937269984591883) (lf 3288653833) (lf 3288653833)) (node (lf 927851487757353094) (lf 8486484153190006341676) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 127008828350631) (lf 1103469879568367636) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 3441023) (lf 7010483408616565243930) (lf 10805715085)) (node (lf 12819226795) (lf 123155772080156) (lf 12819226795) (lf 12819226795)) (node (lf 1695945) (lf 8265006138411358617658) (lf 1695945) (lf 1695945)) (node (lf 679987) (lf 5903588682303826657288) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 954848888546885643) (lf 828755801064947750) (lf 120409073885339)) (node (lf 136352328261814) (lf 119860995244116) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762026697) (lf 8265123235300205346880) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204243271902) (lf 828753600028393480) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 53330676293661) (lf 900822189384204346) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421881) (lf 9150485866255372320796) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202699612319) (lf 1035944469373567060) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162411) (lf 7969687071156861091852) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 6494001588452941152268) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 105558217064459) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 8265123215508996046876) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 1144034160575987798) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 42334217707533) (lf 3318163) (lf 7010555462912068419604) (lf 42334217707533)) (node (lf 12550791339) (lf 139646433148939) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 864791189785149494) (lf 14564270279) (lf 14564270279)) (node (lf 16040878283) (lf 972865488697360416) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161207443) (lf 12885426187) (lf 7453277323980437848090) (lf 14161207443)) (node (lf 483379) (lf 116560447045686) (lf 483379) (lf 483379)) (node (lf 48933972254741) (lf 9150539925943575281722) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 7969660047360073564168) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397525) (lf 900814492534374444) (lf 7305703380186586021930) (lf 88521223397525)) (node (lf 12685107373) (lf 139653010145376) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 8265096218100487585864) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 972878683709308936) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7305766414088694906892) (lf 7158066364012550996100)) (node (lf 6778298403) (lf 1026930672914726923) (lf 6778298403) (lf 6778298403)) (node (lf 46734412128261) (lf 7822257251347178405932) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892579) (lf 9371981937213971415130) (lf 1892579) (lf 1892579))) (node (node (lf 90119) (lf 3285391) (lf 6125012669280108625942) (lf 90119)) (node (lf 103915728511147) (lf 1117015861950873696) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 1008906378532192310) (lf 14698504387) (lf 14698504387)) (node (lf 1648386740299874350) (lf 972870986255499306) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 116558232961156) (lf 15033491552) (lf 8191102054232423186464) (lf 116558232961156)) (node (lf 34638307581975) (lf 139650460008506) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 9371972912422530613306) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775325369) (lf 6125012661583527231496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117414157133615939732) (lf 837769595577647158) (lf 999910180299456586) (lf 8117414157133615939732)) (node (lf 106115691405495) (lf 7379517370382741323804) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321693) (lf 8486529204579442917448) (lf 6510321693) (lf 6510321693)) (node (lf 3227925) (lf 5534689831825006821388) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 6272586620770541846548) (lf 13221601413)) (node (lf 6912663591) (lf 136347495530507) (lf 6912663591) (lf 6912663591)) (node (lf 1026937276495052932) (lf 1026915279751970860) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134155788124324) (lf 1103478674856214536) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1433759) (lf 3187075) (lf 855785094336987158) (lf 1433759)) (node (lf 7449485359) (lf 1144050653854679160) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8486511180285328752694) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 1103490773510832196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 774704906874748956) (lf 7305703376888051138596) (lf 1269787)) (node (lf 135801968320663) (lf 126457259802696) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 1026926274868248640) (lf 53332287348809) (lf 53332287348809)) (node (lf 16376365244) (lf 8191075019440519381000) (lf 16376365244) (lf 16376365244))) (node (node (lf 10805829783) (lf 1026920779927552054) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 8043645193033766928412) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825364451415) (lf 1026940568519524428) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391773) (lf 6272568601973985820684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79174032212100) (lf 3424599) (lf 6493992585651732906004) (lf 79174032212100)) (node (lf 401445) (lf 1144030862041055243) (lf 401445) (lf 401445)) (node (lf 1035941177349128326) (lf 9371954890327439704108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846534) (lf 1103475377126588436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879456905) (lf 100064886702087) (lf 7969714100451206758426) (lf 11879456905)) (node (lf 16040583343) (lf 139648446742556) (lf 16040583343) (lf 16040583343)) (node (lf 1646737) (lf 900822185156345914) (lf 1646737) (lf 1646737)) (node (lf 2007251) (lf 6493884492663606050824) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 981870486713761803) (lf 7969786164642314584102) (lf 120409073868947)) (node (lf 11585104751532957909034) (lf 136353669906516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354476007636) (lf 8412724209487914467392) (lf 136354476007636) (lf 136354476007636)) (node (lf 1148553160883421374) (lf 7453232278088559411208) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 87046201075363972919820304) (lf 954865384912748602) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389089) (lf 1008892084881031196) (lf 106115691389089) (lf 106115691389089)) (node (lf 9371954918371161129118) (lf 8412697198885266473044) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309867) (lf 6125039685380314759180) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 8191102043237306908684) (lf 1335429)) (node (lf 3422904355) (lf 1008911876090232843) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 9150593952646429409308) (lf 14161600707) (lf 14161600707)) (node (lf 15101304993) (lf 1035953265466703958) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 882806691967041556) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1026940568519524363) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490495625) (lf 8486367065097252634678) (lf 13490495625) (lf 13490495625)) (node (lf 15973761226) (lf 101166076616740) (lf 15973761226) (lf 15973761226))) (node (node (lf 1220629) (lf 1105996) (lf 972878684917268506) (lf 1220629)) (node (lf 3959840787) (lf 125356540198966) (lf 3959840787) (lf 3959840787)) (node (lf 12544200349672429617172) (lf 1116994970223034426) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 7986798679) (lf 6051207670890045292552) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572230805) (lf 954857684640038923) (lf 7969885249331675054128) (lf 121506572230805)) (node (lf 12684992669) (lf 136354877866086) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867210) (lf 9371900862525073948744) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 7969849198544423469064) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 8781541968785162420236) (lf 4630585349)) (node (lf 6778363941) (lf 1144024264971190283) (lf 6778363941) (lf 6778363941)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 9371972933313251541088) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 7969687076654419230742) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 1144037459110920203) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 8412670160794827784246) (lf 59928551710733) (lf 59928551710733)) (node (lf 2089199) (lf 972874284790382640) (lf 2089199) (lf 2089199))) (node (node (lf 47832446984211) (lf 15301640203) (lf 7305793446681575456800) (lf 47832446984211)) (node (lf 105015777091763) (lf 119859653066816) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641470487) (lf 900825483691229248) (lf 52232641470487) (lf 52232641470487)) (node (lf 1121531563521802424) (lf 7010456377123196321800) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302559) (lf 100064886882358) (lf 8191246189211708604484) (lf 1302559)) (node (lf 106115691372719) (lf 8264961085922410414108) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305051) (lf 9371981927318366765128) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3260747) (lf 7305604288900155785236) (lf 1105927)) (node (lf 819750800901554310) (lf 116554004594699) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834058006599) (lf 954857684774584364) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 1103500665089097736) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 3416479) (lf 7305766419586253045782) (lf 1187857)) (node (lf 4228243495) (lf 100066027552796) (lf 4228243495) (lf 4228243495)) (node (lf 1958095) (lf 9150611981338590085174) (lf 1958095) (lf 1958095)) (node (lf 974947) (lf 1103500669249847366) (lf 974947) (lf 974947))) (node (node (lf 85231410240267290920763402) (lf 819740903416971292) (lf 882806693040783396) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 704588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 8412670166292385923136) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529118) (lf 828752500516749320) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819095707) (lf 1116992771199516683) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 9371810766343270563868) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658228184424395685918) (lf 1117015860944044108) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178785) (lf 6051225687487578062860) (lf 3178785) (lf 3178785)))) (node (node (node (lf 109960827576454) (lf 3277145) (lf 7305649324896429572116) (lf 109960827576454)) (node (lf 25841543503907) (lf 119856096297046) (lf 25841543503907) (lf 25841543503907)) (node (lf 40136939708425) (lf 9150620983040286703660) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 972858891627593748) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1450129) (lf 10469212171) (lf 7453223280784909303834) (lf 1450129)) (node (lf 35737416605713) (lf 116559775957036) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 8265042167208377647162) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 8190984947447971807240) (lf 2023603) (lf 2023603))) (node (node (lf 8043618171440365453450) (lf 1026906483658555403) (lf 891813892429758502) (lf 8043618171440365453450)) (node (lf 105016045559979) (lf 15301640278) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 8486529200181396406336) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 6494019600652427411464) (lf 3219847) (lf 3219847))) (node (node (lf 123708011454623) (lf 981886979388424203) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 954848888681562140) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690051105) (lf 8486511196778003169364) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440941) (lf 7231844329804901122060) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 6272631652368769122316) (lf 548869)) (node (lf 1008894837821505680) (lf 1035930178205564986) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 869299194036617376) (lf 9150539909450900865052) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457348640) (lf 9371972926716181774420) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 614411) (lf 3473755) (lf 6494001592850987663380) (lf 614411)) (node (lf 10994520702001000833034) (lf 125351037157387) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933166948361) (lf 8043618185729653817398) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016393) (lf 1103472078994309146) (lf 8121016393) (lf 8121016393))) (node (node (lf 1812127763) (lf 12214919222) (lf 7453232287984164061210) (lf 1812127763)) (node (lf 106114751766673) (lf 126455380754476) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 102260353368122) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 6124985639985762959368) (lf 2040053) (lf 2040053))) (node (node (lf 51129505521691) (lf 1116978478823964700) (lf 7305766428382346068006) (lf 51129505521691)) (node (lf 102816351084699) (lf 125358956118106) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584816600607743361050) (lf 954873077803089992) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 7010555456314998652936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3162431) (lf 7453250294686092181516) (lf 1597575)) (node (lf 11476983971) (lf 1116998268757737483) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 9372062967922403770396) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 1144050653250650198) (lf 6913024067) (lf 6913024067))) (node (node (lf 774698310208405636) (lf 3424613) (lf 7305793440084505690132) (lf 774698310208405636)) (node (lf 59926672416781) (lf 1117012563684425818) (lf 59926672416781) (lf 59926672416781)) (node (lf 50033081294923) (lf 8265042165009354391606) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693645) (lf 1103503965503078436) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704425477) (lf 14228217940) (lf 6125057710773940551712) (lf 5704425477)) (node (lf 12550824083) (lf 109963645616186) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 9150566947541339553850) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 7010438362724686807048) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682645) (lf 1035922481624170540) (lf 1071961177267748926) (lf 121506840682645)) (node (lf 69823350956091) (lf 8043555121041219354652) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 1144024264971305032) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 8191237149027105013768) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 5903633724897170210836) (lf 4630683653)) (node (lf 1026915284114751620) (lf 119855827861580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 8486403088396713525292) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 9371981942711529554020) (lf 6778560549) (lf 6778560549))) (node (node (lf 1695889) (lf 3375481) (lf 7969732112650693017622) (lf 1695889)) (node (lf 846773498580123788) (lf 1144039658738401380) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12249124504285601103884) (lf 1116992771199778870) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911023) (lf 108864000188486) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279781031942) (lf 16643981319) (lf 8191102056431446442020) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 139650862661696) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 8412616123096857378880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007725) (lf 6051252706886319079432) (lf 1007725) (lf 1007725))) (node (node (lf 2080595991) (lf 100061329932299) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 7379535384781250838556) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832803997) (lf 1035944469373550668) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122439) (lf 3490125) (lf 6272613642368306118676) (lf 1122439)) (node (lf 3288653861) (lf 1008922873824018516) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821732469624815622) (lf 1008900880974135340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 56631493189671) (lf 1103490769752735756) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473609) (lf 3359103) (lf 6125039693076896153626) (lf 3288473609)) (node (lf 12819243183) (lf 116558702215196) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 864793388137316410) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 5460866824533992112136) (lf 1007667) (lf 1007667))) (node (node (lf 120407194837147) (lf 85767007469579) (lf 8191246171619522560036) (lf 120407194837147)) (node (lf 136352328261814) (lf 16643981388) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987498056) (lf 1035933474257289280) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310388927) (lf 8191093033839028895752) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140627843104918) (lf 864793392365174842) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028256) (lf 8265042150715703230492) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862863) (lf 1144050653250650188) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 7231817308207136849932) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3506485) (lf 7453223273088327909388) (lf 548875)) (node (lf 1008911880453062800) (lf 1144016568389681163) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033730115) (lf 1026906483659030556) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 1026940568519524438) (lf 15101321437) (lf 15101321437))) (node (node (lf 1663115) (lf 3211615) (lf 6494019607249497178132) (lf 1663115)) (node (lf 11611234467) (lf 136347495612427) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 9150422830154240180278) (lf 13490512069) (lf 13490512069)) (node (lf 991333) (lf 1103472079396962336) (lf 991333) (lf 991333))) (node (node (lf 14161191059) (lf 12482723851) (lf 7453250302382673575962) (lf 14161191059)) (node (lf 864788446912544912) (lf 105565330604086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 981901281160872082) (lf 8043735281518988918842) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523817079) (lf 7231790284410349322248) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164982626875817996) (lf 837764092583575563) (lf 8191246172719034187814) (lf 10478164982626875817996)) (node (lf 846779546229620890) (lf 125359358771296) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733439179) (lf 1117002666804346952) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 855785093397463048) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3350935) (lf 882806691430170636) (lf 1335443)) (node (lf 15235113123) (lf 109960223178824) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 8043600165833586163756) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 8486529214475047567450) (lf 1876195) (lf 1876195))) (node (node (lf 253969) (lf 3162479) (lf 8191246162823429537812) (lf 253969)) (node (lf 11068532857727317475340) (lf 1026943867054456843) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12175256455500754599946) (lf 954863182198439990) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438291535) (lf 1103490771497566246) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 85771907383428) (lf 14630838362) (lf 6494001599448057430048) (lf 85771907383428)) (node (lf 169328146415636) (lf 125356808634426) (lf 169328146415636) (lf 169328146415636)) (node (lf 9003002018649834406036) (lf 9371954898024021098554) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050661371723958) (lf 8191029983444245594120) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 121506572181645) (lf 1144008871808172043) (lf 999907981276201030) (lf 121506572181645)) (node (lf 96111964126363120197550110) (lf 9371720694350722990108) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869853) (lf 8412724213885960978504) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 8191264170624869285896) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 8191029990041315360788) (lf 13221568645)) (node (lf 1368103) (lf 123154631229516) (lf 1368103) (lf 1368103)) (node (lf 954873085387358340) (lf 94563771973676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 134155788370116) (lf 1103463281693196296) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1302663) (lf 3473785) (lf 7305658333195195957270) (lf 1302663)) (node (lf 3288719403) (lf 1117019160754192486) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8486484158687564480566) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 1103490773108179006) (lf 16040911055) (lf 16040911055))) (node (node (lf 100065692762246) (lf 17046757502) (lf 828759099465662500) (lf 100065692762246)) (node (lf 100617327796375) (lf 119860189937736) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 105558888251456) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007261) (lf 7231844327605877866504) (lf 2007261) (lf 2007261))) (node (node (lf 6375596055) (lf 1008906378532012043) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 8412553052910864777244) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690034767) (lf 125351037157452) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 8191020978444014092300) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3490133) (lf 7969714097152671875092) (lf 1122313)) (node (lf 401447) (lf 1026937272601968724) (lf 401447) (lf 401447)) (node (lf 8486430125394151096454) (lf 9150566939844758159404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 720657312494387220) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456909) (lf 3506559) (lf 7231844337501482516506) (lf 11879456909)) (node (lf 16040452267) (lf 125354795368476) (lf 16040452267) (lf 16040452267)) (node (lf 1843407) (lf 8412580091001303466042) (lf 1843407) (lf 1843407)) (node (lf 13651140118577370775602) (lf 6051162634893771505672) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 102815008776339) (lf 954848892238331932) (lf 828759099599880230) (lf 102815008776339)) (node (lf 16644571321) (lf 123159530176596) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930377) (lf 8412697187890150195264) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204243271870) (lf 7010510420318724866056) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 53330676293649) (lf 102259682131979) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421873) (lf 9371846795140289593372) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144037465621479630) (lf 1117009263874195540) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195179) (lf 8191048000041778364428) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 828753600296828940) (lf 1106053)) (node (lf 2886000675) (lf 954868679756480523) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8412697168098940895260) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 1026943867054456918) (lf 15101321377) (lf 15101321377))) (node (node (lf 42334217674757) (lf 3342687) (lf 7305703368091958116372) (lf 42334217674757)) (node (lf 12550758563) (lf 139647305891926) (lf 12550758563) (lf 12550758563)) (node (lf 13490512009) (lf 8043645207327418089526) (lf 13490512009) (lf 13490512009)) (node (lf 16040878251) (lf 1103475378200330276) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013756563) (lf 13422878792) (lf 7969786158045244817434) (lf 12013756563)) (node (lf 417827) (lf 12214517814) (lf 417827) (lf 417827)) (node (lf 12544200349672429731908) (lf 9371900854828492554298) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523800679) (lf 8191020976244990836744) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521223397517) (lf 900814488306286603) (lf 855785096081817648) (lf 88521223397517)) (node (lf 12685107357) (lf 126459138850916) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 8412670170690432434248) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 999900281473581064) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3473729) (lf 8191210129628363997196) (lf 1089541)) (node (lf 368677) (lf 1117002666804314123) (lf 368677) (lf 368677)) (node (lf 55530505150469) (lf 8043618180232095678508) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007363) (lf 9372063002007264231514) (lf 15504007363) (lf 15504007363))) (node (node (lf 253963) (lf 3309935) (lf 828747003898052630) (lf 253963)) (node (lf 97318390292621) (lf 1117015860944044043) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982089117834) (lf 1026920777310109750) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503584176538181550126) (lf 134702523875376) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 954848892909928580) (lf 15033171979) (lf 855785095008075808) (lf 954848892909928580)) (node (lf 11437512784544503578662) (lf 109964048269376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 9150620990736868098106) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708437720) (lf 6272586614173472079880) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8117414157133615939724) (lf 864791188308672523) (lf 999917876880851032) (lf 8117414157133615939724)) (node (lf 106115691405487) (lf 7822239228152575868956) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820749) (lf 9150611991234194735176) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 5682263784414951669772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 6493947549655459119124) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 136348770959436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276696404100) (lf 1035922479140929580) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892455) (lf 134702523547656) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 3219847) (lf 891813891356016662) (lf 1695903)) (node (lf 3154468903) (lf 1144050653250650123) (lf 3154468903) (lf 3154468903)) (node (lf 1695947) (lf 9150593966940080570422) (lf 1695947) (lf 1695947)) (node (lf 1958065) (lf 891820486613844036) (lf 1958065) (lf 1958065))) (node (node (lf 50031738724379) (lf 774704900767711243) (lf 7453277329477995986980) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 136352864600136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 1116998268757835840) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 6125057697579801018376) (lf 2089087) (lf 2089087))) (node (node (lf 12819112095) (lf 1035927978913873974) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588751548590) (lf 8412580074508629049372) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 69825364451407) (lf 1117012562409111628) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 7010438364923710062604) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900799099506311300) (lf 3490135) (lf 828752501322055700) (lf 900799099506311300)) (node (lf 303113) (lf 1144030862913814612) (lf 303113) (lf 303113)) (node (lf 1646665) (lf 8486529189186280128556) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 1103478675661520916) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187977) (lf 136348770959367) (lf 6493992588950267789338) (lf 1187977)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 1843345) (lf 7822320309438543102010) (lf 1843345) (lf 1843345)) (node (lf 2007219) (lf 7010393326728413020168) (lf 2007219) (lf 2007219))) (node (node (lf 6862900449933387776138) (lf 981870490002604060) (lf 8191147093527231856678) (lf 6862900449933387776138)) (node (lf 11585104751532957909018) (lf 139652204838996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354006204616) (lf 8486511185782886891584) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162371) (lf 7969741112153366380552) (lf 3162371) (lf 3162371))) (node (node (lf 10625756967207516225552) (lf 102263641784378) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691323553) (lf 1026906483658948636) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621381278) (lf 9150566961834990714964) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326251) (lf 6272613637970259607564) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 8781397853597086302220) (lf 1597573)) (node (lf 11208532131) (lf 1026926274868150283) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 8486529180390187106332) (lf 15235342531) (lf 15235342531)) (node (lf 15101272225) (lf 1117018059967332438) (lf 15101272225) (lf 15101272225))) (node (node (lf 95118293082253) (lf 3490145) (lf 891813891221798932) (lf 95118293082253)) (node (lf 26941055131661) (lf 1026940571136852058) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 9150449851752004452406) (lf 119310502109321) (lf 119310502109321)) (node (lf 15973761194) (lf 1103486373316771876) (lf 15973761194) (lf 15973761194))) (node (node (lf 46731190509587) (lf 622603) (lf 999900282681540634) (lf 46731190509587)) (node (lf 12550856883) (lf 126456051843126) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237843) (lf 1144016568389910586) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986798647) (lf 6124994647185017716744) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914386186381) (lf 981879282806915083) (lf 882809992917844030) (lf 103914386186381)) (node (lf 864795044787617948) (lf 139653412798566) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999920078253867162) (lf 981894675970048072) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 8191210127429340741640) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 8191264172823892541452) (lf 1409392645)) (node (lf 125905692565667) (lf 116553870311435) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853827) (lf 8412580083304722071596) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315693667) (lf 9150621011627589025888) (lf 7315693667) (lf 7315693667))) (node (node (lf 1187979) (lf 3391859) (lf 8191048005539336503318) (lf 1187979)) (node (lf 103915728511141) (lf 1144037459983581280) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 8486457137089800208438) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958095) (lf 1103503966308384816) (lf 1958095) (lf 1958095))) (node (node (lf 10256632915856606773254) (lf 15301959780) (lf 6494001601647080685604) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 123158187999296) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 7822320312737077985344) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905573990584) (lf 7305604282303086018568) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214846491) (lf 954863185621057590) (lf 8781541999571487998020) (lf 2214846491)) (node (lf 106115691372703) (lf 8412535038512355262492) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853205) (lf 9372062992111659581512) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3293515) (lf 7453178241490100633620) (lf 73735)) (node (lf 1035923583015338118) (lf 116557561380948) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151028807) (lf 8043735273822407524396) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927719) (lf 972852294557827080) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140957193) (lf 3441021) (lf 8191210135125922136086) (lf 1140957193)) (node (lf 7449468967) (lf 102265050841116) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 9371972910223507357750) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 972886379418288198) (lf 974931) (lf 974931))) (node (node (lf 85232590831888008332066826) (lf 837755296490422283) (lf 909828290805055524) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 14630469708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 9150539929242110165056) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529086) (lf 7010501413119470108680) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966579355) (lf 1116992772475125814) (lf 14966579355) (lf 14966579355)) (node (lf 9371806279240076607646) (lf 900805692481929244) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 105785658223678075989245982) (lf 1144037459110920268) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211553) (lf 6125012663782550487052) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138699) (lf 3342681) (lf 7969732111551181389844) (lf 1138699)) (node (lf 32438747504683) (lf 123154362794070) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973286983) (lf 9372062976718496792620) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 1103478675795738646) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 10470121500) (lf 7969732114849716273178) (lf 1204243)) (node (lf 4362477585) (lf 11543429164) (lf 4362477585) (lf 4362477585)) (node (lf 6107603027) (lf 8412616119798322495546) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 5534689829625983565832) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 1026906486276390940) (lf 909828290939273254) (lf 8043618172539877081226)) (node (lf 105016045559963) (lf 15435874390) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 9371972915721065496640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 7010528434717234380808) (lf 3227907) (lf 3227907))) (node (node (lf 106113677893777) (lf 981886982677020730) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 8043735265026314502172) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 9150593983432754987092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 7305631306099873546252) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3391797) (lf 6493992581253686394892) (lf 155655)) (node (lf 1008911880453079196) (lf 1116994970222805003) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869298094524989600) (lf 9371900838335818137628) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1585320401457315872) (lf 9371981933915436531796) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1155211) (lf 3490139) (lf 828753600833699860) (lf 1155211)) (node (lf 10994520702000933650442) (lf 125353654517846) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 4899512329) (lf 8264979114614571089974) (lf 4899512329) (lf 4899512329)) (node (lf 991335) (lf 101165405528090) (lf 991335) (lf 991335))) (node (node (lf 10134659219) (lf 12214255627) (lf 7969741122048971030554) (lf 10134659219)) (node (lf 12953460909) (lf 136350985551916) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1008908577555447866) (lf 14295916691) (lf 14295916691)) (node (lf 2007269) (lf 6493920521460625080328) (lf 2007269) (lf 2007269))) (node (node (lf 15944730714125) (lf 1144000076319801372) (lf 7969849215037097885734) (lf 15944730714125)) (node (lf 855787295844221098) (lf 126458467762266) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825607806998102042) (lf 109956934762568) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3350935) (lf 7305703361494888349704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3211583) (lf 8191120057635816423436) (lf 1204363)) (node (lf 12013854883) (lf 1116998270033264704) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128323) (lf 7379517379178834346028) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024035) (lf 8412724223781565628506) (lf 6913024035) (lf 6913024035))) (node (node (lf 774704907479523466) (lf 3457381) (lf 7969876226739257507860) (lf 774704907479523466)) (node (lf 59926403915789) (lf 1144034161180262490) (lf 59926403915789) (lf 59926403915789)) (node (lf 50032947060803) (lf 8412616117599299239990) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 1103478676869480486) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981046450943836164) (lf 1106006) (lf 7231862355198526914592) (lf 10182981046450943836164)) (node (lf 837769598262853778) (lf 116560715481146) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 8412724206189379584058) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 7305586267904576503816) (lf 17114783975) (lf 17114783975))) (node (node (lf 103914654638221) (lf 1116987273641295883) (lf 972885284000301124) (lf 103914654638221)) (node (lf 69823350956087) (lf 8412490002516081475612) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321755) (lf 8265123239698251857992) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 7969885227341442498568) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 6051207677487115059220) (lf 9463472261)) (node (lf 125355399856260) (lf 119852807847947) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907571875973) (lf 9150485875051465343020) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930162274341) (lf 9372063008604333998182) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1302667) (lf 3408249) (lf 8191093041535610290198) (lf 1302667)) (node (lf 846771849111306380) (lf 1144039658134208523) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 1144014369366655030) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 134704671424600) (lf 17114718415) (lf 17114718415))) (node (node (lf 100615985488019) (lf 16644104312) (lf 6494019616045590200356) (lf 100615985488019)) (node (lf 135802102669479) (lf 13422395464) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 9150485886046581620800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007709) (lf 6125039683181291503624) (lf 1007709) (lf 1007709))) (node (node (lf 4228112411) (lf 100064886964278) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 837755298369716252) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008927827197329564) (lf 1117009263874179148) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3375445) (lf 828750302298767380) (lf 1237127)) (node (lf 2617548809) (lf 1008922874092453972) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821735768226848774) (lf 1026915279752052780) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 1103464382010146836) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 3383707) (lf 6272613645666841002010) (lf 3288604689)) (node (lf 16040468655) (lf 10469687324) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 7822284280641524072506) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 5534653800828964536328) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 85771235721244) (lf 8191327236412815376420) (lf 102814874558611)) (node (lf 136352328261814) (lf 17046683724) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622493385) (lf 1116998268757917760) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310257855) (lf 6272640657369000624136) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1318945) (lf 900822189115768890) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 8412616103305648078876) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862815) (lf 1008922871206690900) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 7305604284502109274124) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 8191093036038052151308) (lf 286739)) (node (lf 1335331) (lf 1144016569262653498) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1116978477548617756) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 1035947767908483158) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1155085) (lf 3244383) (lf 7305676346494193844244) (lf 1155085)) (node (lf 12550774955) (lf 136348770959446) (lf 12550774955) (lf 12550774955)) (node (lf 119310502125765) (lf 7379562420672666271798) (lf 119310502125765) (lf 119310502125765)) (node (lf 827465) (lf 1103478676466827296) (lf 827465) (lf 827465))) (node (node (lf 10403111059) (lf 12483387450) (lf 8781415875692177211418) (lf 10403111059)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8265096210403906191418) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478164980977407000588) (lf 837764098019508268) (lf 8191327237512327004198) (lf 10478164980977407000588)) (node (lf 855786745484361882) (lf 126458870415456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733439131) (lf 1144024264971223112) (lf 121510733439131) (lf 121510733439131)) (node (lf 3383707) (lf 882806691161735176) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3375425) (lf 999900281742016524) (lf 1597587)) (node (lf 1351717) (lf 981894679258415176) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 8412535047308448284716) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 9150612001129799385178) (lf 15369789635) (lf 15369789635))) (node (node (lf 385041) (lf 3211631) (lf 8191327227616722354196) (lf 385041)) (node (lf 11068532859376786243596) (lf 1026943869671735392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198019) (lf 100061330112566) (lf 13893198019) (lf 13893198019)) (node (lf 69826438291503) (lf 972868787232243750) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954848892909928580) (lf 14630469643) (lf 828753601639006240) (lf 954848892909928580)) (node (lf 20669825044) (lf 126456320278586) (lf 20669825044) (lf 20669825044)) (node (lf 9002984002601856041108) (lf 8486529196882861523002) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 5903651732698609958920) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 837769595309211702) (lf 1071965575314260038) (lf 6936696433977169445004)) (node (lf 96114251527134608588390430) (lf 6863008536317934354460) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321749) (lf 9150593976835685220424) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 8191327221019652587528) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 6051225691885624573972) (lf 10000375941)) (node (lf 3691307043) (lf 125351037075467) (lf 3691307043) (lf 3691307043)) (node (lf 1026930679425286276) (lf 981879282807177260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134155788370084) (lf 1103464381204840456) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1433735) (lf 3506553) (lf 8191102048734865047574) (lf 1433735)) (node (lf 3288719399) (lf 1144040758250029158) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 9150566945342316298294) (lf 6375989319) (lf 6375989319)) (node (lf 17114718415) (lf 1103500668712976446) (lf 17114718415) (lf 17114718415))) (node (node (lf 100066162565254) (lf 17046683659) (lf 7010555471708161441828) (lf 100066162565254)) (node (lf 105015642742935) (lf 123158724870216) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 981890277923455040) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007229) (lf 7305631303900850290696) (lf 2007229) (lf 2007229))) (node (node (lf 6375858207) (lf 1008906381418037302) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 9371783744745506291740) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 139646433149004) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 8781316788803793485836) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4899086345) (lf 3539285) (lf 6125057704176870785044) (lf 4899086345)) (node (lf 319497) (lf 1117009263874179083) (lf 319497) (lf 319497)) (node (lf 1035937878814244998) (lf 8412724198492798189612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 1103472078591655956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187981) (lf 3539327) (lf 7305631313796454940698) (lf 1187981)) (node (lf 12819226791) (lf 126454307012636) (lf 12819226791) (lf 12819226791)) (node (lf 1843401) (lf 8486367067296275890234) (lf 1843401) (lf 1843401)) (node (lf 2023669) (lf 6124949611188743929864) (lf 2023669) (lf 2023669))) (node (node (lf 120407194820755) (lf 85770967367708) (lf 7010555472807673069606) (lf 120407194820755)) (node (lf 1531963) (lf 125358553464916) (lf 1531963) (lf 1531963)) (node (lf 1117015867454554312) (lf 8486484164185122619456) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204243140798) (lf 7231871349203642138632) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10625612834976808796176) (lf 954865384644313146) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691421857) (lf 954848888547278876) (lf 106115691421857) (lf 106115691421857)) (node (lf 1008928926708908190) (lf 1144030862041071700) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 8781343810401557757964) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 7305658327697637818380) (lf 1138821)) (node (lf 3422871587) (lf 105558888153099) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 9150566931048665137180) (lf 15235326147) (lf 15235326147)) (node (lf 15101305049) (lf 1117015860944044118) (lf 15101305049) (lf 15101305049))) (node (node (lf 42334217805837) (lf 3375457) (lf 7969786154746709934100) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1008926169741606923) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125705) (lf 8265006136212335362102) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040681643) (lf 1103478676735262756) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161240211) (lf 13422362635) (lf 891813891624452122) (lf 14161240211)) (node (lf 417811) (lf 119858981978166) (lf 417811) (lf 417811)) (node (lf 12544200349672429731860) (lf 981886979388653626) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523800663) (lf 5682272789415183171592) (lf 8523800663) (lf 8523800663))) (node (node (lf 86322065875085) (lf 94563100622859) (lf 972878686393663536) (lf 86322065875085)) (node (lf 12953559213) (lf 136354743648356) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 8486457146985404858440) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 7305766411889671651336) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3506497) (lf 7453376395475658784780) (lf 872488965)) (node (lf 6778363941) (lf 1117002668079775816) (lf 6778363941) (lf 6778363941)) (node (lf 97926090784102505085681668) (lf 8412553061706957799468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 8486529217773582450784) (lf 1859779) (lf 1859779))) (node (node (lf 385035) (lf 3342703) (lf 7010456384819777716246) (lf 385035)) (node (lf 103915460059301) (lf 1117015862219309152) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 8043735279319965663286) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 1103489672657010736) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 116558702747780) (lf 15033524320) (lf 891813892027105312) (lf 116558702747780)) (node (lf 11437512784544503578646) (lf 116561118134336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 9371981919621785370682) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708437688) (lf 6493947543058389352456) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8117414155484147122316) (lf 100064618446902) (lf 1071975470918910040) (lf 8117414155484147122316)) (node (lf 106115691405471) (lf 819740899860201500) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820701) (lf 9371972920119112007752) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 5903624713299868942348) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 828747003763834900) (lf 13221666949)) (node (lf 127005875298467) (lf 139646433067019) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 1116987273641558060) (lf 1630279) (lf 1630279)) (node (lf 6913024071) (lf 1103489669972656136) (lf 6913024071) (lf 6913024071))) (node (node (lf 1695919) (lf 3375485) (lf 972878684648833046) (lf 1695919)) (node (lf 4228243499) (lf 1144050654123114616) (lf 4228243499) (lf 4228243499)) (node (lf 1695943) (lf 9371954895824997842998) (lf 1695943) (lf 1695943)) (node (lf 1949872) (lf 1103500669115629636) (lf 1949872) (lf 1949872))) (node (node (lf 50031738740763) (lf 819740903148535836) (lf 7969786163542802956324) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 954868679890862144) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975096895) (lf 6272631650169745866760) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14966595743) (lf 1035927979182309430) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588751548574) (lf 8486367050803601473564) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 105784551419033653416149022) (lf 1026943867054456908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 8191029985643268849676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900799099506311300) (lf 3178841) (lf 7010501419716539875348) (lf 900799099506311300)) (node (lf 401417) (lf 119855827861590) (lf 401417) (lf 401417)) (node (lf 48933166964805) (lf 9150611975841031946284) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071983720075411622) (lf 134702523645972) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879587985) (lf 10469212167) (lf 828752501724708890) (lf 11879587985)) (node (lf 35737416622125) (lf 109962706092076) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159128375440) (lf 900822185827434554) (lf 123159128375440) (lf 123159128375440)) (node (lf 2023651) (lf 7453115184498247565320) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 1008892084880637963) (lf 855785095410728998) (lf 8043492070650799079562)) (node (lf 11585104751532957843482) (lf 14630469718) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354476007624) (lf 9150593972437638709312) (lf 136354476007624) (lf 136354476007624)) (node (lf 3187075) (lf 8191102041038283653128) (lf 3187075) (lf 3187075))) (node (node (lf 10625756967207516209168) (lf 102260353220619) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115557171377) (lf 1035913683047907356) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144036915530023070) (lf 9371927890719907987540) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375405) (lf 828750301761896460) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 828755799320117260) (lf 1138823)) (node (lf 11476967587) (lf 1026926277485690944) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 9150611967044938924060) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764448) (lf 1144039658134208598) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 95118293049477) (lf 3514795) (lf 972878684514615316) (lf 95118293049477)) (node (lf 24741897609229) (lf 1117012562409111559) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270217) (lf 900819986133090358) (lf 14564270217) (lf 14564270217)) (node (lf 15973564586) (lf 1103490771363348516) (lf 15973564586) (lf 15973564586))) (node (node (lf 5704425491) (lf 1138764) (lf 7969849208440028119066) (lf 5704425491)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 8265123232001670463546) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 6272568599774962565128) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230797) (lf 1008900880973791243) (lf 891817192172601406) (lf 121506572230797)) (node (lf 1564735) (lf 139654620758136) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 1008916274136924232) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 8781559983183671934988) (lf 2483134469)) (node (lf 125905692565637) (lf 116557561364556) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 9150449846254446313516) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778806341) (lf 9371981940512506298464) (lf 6778806341) (lf 6778806341))) (node (node (lf 1187975) (lf 3424627) (lf 7010483406417541988374) (lf 1187975)) (node (lf 97318390243469) (lf 1035953267949748324) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285601153092) (lf 9150539923744552026166) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958063) (lf 104465953677374) (lf 1958063) (lf 1958063))) (node (node (lf 10256777031044682629126) (lf 15436144742) (lf 828753601907441700) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 125357211287616) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 900825484362317888) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 7453178234893030866952) (lf 1040507) (lf 1040507))) (node (node (lf 2214846487) (lf 954863182198259723) (lf 8191327255104513048646) (lf 2214846487)) (node (lf 140200686117047) (lf 9150404801462079504412) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853149) (lf 981901273039798348) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3342667) (lf 7969687075554907602964) (lf 188423)) (node (lf 1035927981061849222) (lf 981901276059746388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687899719) (lf 8265096202707324796972) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 1103463281961631756) (lf 6912794663) (lf 6912794663))) (node (node (lf 2214731789) (lf 3473789) (lf 8191246163922941165590) (lf 2214731789)) (node (lf 7449600047) (lf 105563585773596) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 9371981917422762115126) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 972888578441543754) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897477251082) (lf 864776894657298443) (lf 7969849213937586257956) (lf 85232590957989897477251082)) (node (lf 9076653868811560468630) (lf 15033172044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 9371900858127027437632) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902398014) (lf 7305649318299359805448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095703) (lf 1144014369366392843) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 7822320292945868685340) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 1035953265466703948) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106507) (lf 3359067) (lf 8191093040436098662420) (lf 106507)) (node (lf 32438613270563) (lf 123151745466379) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166964745) (lf 7379535399074901999670) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121016421) (lf 101165137092630) (lf 8121016421) (lf 8121016421))) (node (node (lf 1543675923) (lf 11543830572) (lf 6272640667264605274138) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 119858310889516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 9150485882748046737466) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 5682263782215928414216) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 1035913685262712860) (lf 972878685722574886) (lf 1286173)) (node (lf 103916399583387) (lf 16643981398) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 9150620994035402981440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 7453250292487068925960) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454621) (lf 1008908580441292858) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118384) (lf 8265096193911231774748) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457348696) (lf 9371954912317672259668) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506477) (lf 7969714092754625363980) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 155659) (lf 3424565) (lf 828752500785184780) (lf 155659)) (node (lf 8265006124671624773776) (lf 1116994971498381370) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1597507) (lf 981870486714236956) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098144) (lf 9372062998708729348180) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 1269899) (lf 3539291) (lf 7010510426915794632724) (lf 1269899)) (node (lf 102816082665643) (lf 126452897726550) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973286921) (lf 8412553067204515938358) (lf 5973286921) (lf 5973286921)) (node (lf 843849) (lf 1103492969715548186) (lf 843849) (lf 843849))) (node (node (lf 10403094675) (lf 12214951990) (lf 828755800259641370) (lf 10403094675)) (node (lf 11879686289) (lf 139649520484396) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1116994970222952506) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 828743704423596040) (lf 2007253) (lf 2007253))) (node (node (lf 18143888187405) (lf 1144000076588236828) (lf 7305793449980110340134) (lf 18143888187405)) (node (lf 855787295844221082) (lf 136354072559706) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350219) (lf 1026930672914759752) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 7969786148149640167432) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3309887) (lf 8781415867995595816972) (lf 1335435)) (node (lf 15235080355) (lf 1144019866924613643) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150531) (lf 819749695282135084) (lf 55530505150531) (lf 55530505150531)) (node (lf 13060754226330580041762) (lf 8486511200076538052698) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 774704907278172292) (lf 3506533) (lf 7453376399873705295892) (lf 774704907278172292)) (node (lf 11068262641749675245580) (lf 1144034160575987723) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 9150485880549023481910) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 134702523793446) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670547) (lf 704523) (lf 7305649331493499338784) (lf 117108525670547)) (node (lf 20669939748) (lf 12482953274) (lf 20669939748) (lf 20669939748)) (node (lf 121510330671253) (lf 8486511182484352008250) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 7453160220494521352200) (lf 17114783927) (lf 17114783927))) (node (node (lf 121506840682637) (lf 1116987274916986924) (lf 999906881764573252) (lf 121506840682637)) (node (lf 69823350956079) (lf 8486276978811053899804) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869909) (lf 8412697192288196706376) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 8191246156226359771144) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 828744804740546580) (lf 10000343173)) (node (lf 1026915284114751620) (lf 119856096297036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 9371846803936382615596) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134568224772871192612) (lf 134700510175258) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1433739) (lf 3424633) (lf 6494001593950499291158) (lf 1433739)) (node (lf 846773498580074636) (lf 1144039659006836836) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214727) (lf 8265123229802647207990) (lf 5302214727) (lf 5302214727)) (node (lf 17114718383) (lf 118759604838488) (lf 17114718383) (lf 17114718383))) (node (node (lf 819742003734659206) (lf 16643981323) (lf 828755800930730020) (lf 819742003734659206)) (node (lf 135802102669463) (lf 116561655005256) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 9371846814931498893376) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 893021) (lf 6493974564656153624584) (lf 893021) (lf 893021))) (node (node (lf 6375596059) (lf 981884780365135883) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 8043618171436002656284) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826911) (lf 1144030862041055308) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3391829) (lf 7010483405318030360596) (lf 1368199)) (node (lf 319525) (lf 1026937272333533268) (lf 319525) (lf 319525)) (node (lf 98531217821735768159698950) (lf 8412697176895033917484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 1103466581033435156) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 3408255) (lf 828750302701420570) (lf 9731940489)) (node (lf 11745452199) (lf 119857237147676) (lf 11745452199) (lf 11745452199)) (node (lf 15101190345) (lf 864793388808405050) (lf 15101190345) (lf 15101190345)) (node (lf 811059) (lf 5682227753418909384712) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 954848891969896476) (lf 8781650068370359042084) (lf 120407060603027)) (node (lf 16644513974) (lf 14227783764) (lf 16644513974) (lf 16644513974)) (node (lf 136904298930389) (lf 1144019866924793920) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203773386943) (lf 6494001586253917896712) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53328528777233) (lf 900822184887795723) (lf 53328528777233) (lf 53328528777233)) (node (lf 175926222913568) (lf 8486403079600620503068) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612367) (lf 1026937269984608340) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 6272640659568023879692) (lf 548883)) (node (lf 2617548835) (lf 900825487650652224) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1144000075715493916) (lf 13356277955) (lf 13356277955)) (node (lf 15101321433) (lf 1117012562409111638) (lf 15101321433) (lf 15101321433))) (node (node (lf 24740957921293) (lf 3277151) (lf 7969759133148945661972) (lf 24740957921293)) (node (lf 11745452195) (lf 139647037456470) (lf 11745452195) (lf 11745452195)) (node (lf 110514274869385) (lf 7822284278442500816950) (lf 110514274869385) (lf 110514274869385)) (node (lf 991305) (lf 101165808181280) (lf 991305) (lf 991305))) (node (node (lf 12013723795) (lf 12886007872) (lf 7305703371390492999706) (lf 12013723795)) (node (lf 450611) (lf 12214435894) (lf 450611) (lf 450611)) (node (lf 46734814781461) (lf 8412670162993851039802) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 7453151213295266594824) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164982626875768844) (lf 864785690750451723) (lf 8781650069469870669862) (lf 10478164982626875768844)) (node (lf 12953559227) (lf 136354475212896) (lf 12953559227) (lf 12953559227)) (node (lf 121510733373595) (lf 8043735289215570313288) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 891813890416492552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3408193) (lf 7231979437793722482700) (lf 1597603)) (node (lf 3020202019) (lf 1026930672914726919) (lf 3020202019) (lf 3020202019)) (node (lf 55531042086981) (lf 7379535393577343860780) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 9371972930014716657754) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 3260783) (lf 5903651740395191353366) (lf 647185)) (node (lf 97318390292645) (lf 1035951068658057312) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 981884780365316150) (lf 14698537163) (lf 14698537163)) (node (lf 1648378493358686254) (lf 101166479269930) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 116558702747794) (lf 14630871130) (lf 7305658338692754096160) (lf 116558702747794)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 9150611983537613340730) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 6051225685288554807304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8117288054694580748428) (lf 837769590141796363) (lf 972888582535184458) (lf 8117288054694580748428)) (node (lf 96114251522628260181950494) (lf 7084369465202851627036) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510321741) (lf 9371954905720602493000) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 8781623031379431981064) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3375433) (lf 6125012668180596998164) (lf 11074117765)) (node (lf 3691372583) (lf 125353654517836) (lf 3691372583) (lf 3691372583)) (node (lf 8412670170696942895236) (lf 1008900880974053420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099004218327990436) (lf 1103473177297993736) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695879) (lf 3539321) (lf 7969786155846221561878) (lf 1695879)) (node (lf 4228259887) (lf 1144040758518464614) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 8412724203990356328502) (lf 7449731143) (lf 7449731143)) (node (lf 17114718383) (lf 972881981371777086) (lf 17114718383) (lf 17114718383))) (node (node (lf 819742003734659206) (lf 17046790270) (lf 7231916400593078714404) (lf 819742003734659206)) (node (lf 135802505322663) (lf 125357748158536) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 1008911876090331200) (lf 66526426882133) (lf 66526426882133)) (node (lf 1810621) (lf 7969714090555602108424) (lf 1810621) (lf 1810621))) (node (node (lf 10805829787) (lf 1026920777309929483) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833759) (lf 7379562406379015110684) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 1008926169741606988) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375389) (lf 5682272791614206427148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 6272631656766815633428) (lf 9740205138888510980100)) (node (lf 3288637449) (lf 1117009265149542484) (lf 3288637449) (lf 3288637449)) (node (lf 1035941177416278150) (lf 9150593961442522431532) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805189808295) (lf 738671711003901972) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715081) (lf 1105931) (lf 7453205266386399789082) (lf 10805715081)) (node (lf 16040452263) (lf 136349911810076) (lf 16040452263) (lf 16040452263)) (node (lf 15101141137) (lf 9150449853951027707962) (lf 15101141137) (lf 15101141137)) (node (lf 2007267) (lf 6272523563778688778248) (lf 2007267) (lf 2007267))) (node (node (lf 120409073901723) (lf 85767678558219) (lf 7305703377987562766374) (lf 120409073901723)) (node (lf 34638576050203) (lf 126458065109076) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866671304) (lf 9150566950839874437184) (lf 123159866671304) (lf 123159866671304)) (node (lf 140203706269886) (lf 7305658325498614562824) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10625756950164884652048) (lf 954865381221548043) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389105) (lf 981870486714155036) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144037465621479582) (lf 8265123246295321624660) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260715) (lf 6051252709085342334988) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 7453232280287582666764) (lf 1204357)) (node (lf 6644097059) (lf 981890277923356683) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 8412724189696705167388) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 1144037459110920278) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 855785094202769428) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1008926172627337306) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 8412580088802280210486) (lf 14564270277) (lf 14564270277)) (node (lf 15235375275) (lf 134702523777060) (lf 15235375275) (lf 15235375275))) (node (node (lf 7748434236364146507923) (lf 13422911560) (lf 909828290133966874) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 12544200348022960848916) (lf 1026922976333447226) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523800631) (lf 5903633718300100444168) (lf 8523800631) (lf 8523800631))) (node (node (lf 103914386186389) (lf 954857688062918700) (lf 7969849220534656024624) (lf 103914386186389)) (node (lf 12953559197) (lf 139653278580836) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 9150539933640156676168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 7453340364479616499720) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 8191246158425383026700) (lf 1409359877)) (node (lf 827429) (lf 1144024265575612488) (lf 827429) (lf 827429)) (node (lf 97926681079912863791333380) (lf 8043645201829859950636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 9150612004428334268512) (lf 1859747) (lf 1859747))) (node (node (lf 647199) (lf 3482023) (lf 7305604289999667413014) (lf 647199)) (node (lf 95119232770189) (lf 1144037459715145824) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688525) (lf 8265096208204882935862) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958119) (lf 1103500667773452336) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 15301927012) (lf 972878685319921696) (lf 1237015)) (node (lf 11437512780695877238806) (lf 12885606464) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 9372062984415078187066) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521802424) (lf 828747002958528520) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8117414157133615890572) (lf 100060658843659) (lf 7969885260326791331908) (lf 8117414157133615890572)) (node (lf 140200686117051) (lf 8043600157037493141532) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241755165) (lf 9150620998433449492552) (lf 6241755165) (lf 6241755165)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 7010456383720266088468) (lf 13221798021)) (node (lf 127005875364007) (lf 116557292945492) (lf 127005875364007) (lf 127005875364007)) (node (lf 56629748359235) (lf 1144008871808434220) (lf 56629748359235) (lf 56629748359235)) (node (lf 6913024039) (lf 1103490769484300296) (lf 6913024039) (lf 6913024039))) (node (node (lf 7600842271574581133446) (lf 3391869) (lf 999900282413105174) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 94568469331996) (lf 7449468971) (lf 7449468971)) (node (lf 1827023) (lf 8486529194683838267446) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 972885279906660420) (lf 1007735) (lf 1007735))) (node (node (lf 50031738707987) (lf 819740897712504843) (lf 855785095276511268) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 14227767372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 8265096213702441074752) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 6493992579054663139336) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579287) (lf 1116992772206690358) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 9150449837458353291292) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 105785658228184424664121374) (lf 1035951066443415628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522845) (lf 8781325796003048243212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 109960357789828) (lf 3227993) (lf 7231862348601457147924) (lf 109960357789828)) (node (lf 1400875) (lf 119852807929867) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 9371972904725949218860) (lf 4899528773) (lf 4899528773)) (node (lf 1108012517094375590) (lf 1103486372243030036) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1319057) (lf 10470088732) (lf 7305649328194964455450) (lf 1319057)) (node (lf 4362477613) (lf 11543347244) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 8043681238323460374586) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 7969624018563054534664) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539944263818) (lf 1008892087766876188) (lf 882806693175001126) (lf 8043618172539944263818)) (node (lf 11585104749883086422042) (lf 15033172054) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1117015867454554312) (lf 9371954901322555981888) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 8781397851398063046664) (lf 3195139) (lf 3195139))) (node (node (lf 106113677910173) (lf 102263910219834) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 1116978477548535836) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843297) (lf 8412724220483030745172) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7010483400919983849484) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 7010528436916257636364) (lf 1204359)) (node (lf 12013838499) (lf 1035933476740448320) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 9371972895929856196636) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1117019159478976598) (lf 1859683) (lf 1859683))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 999900282278887444) (lf 6346382602072256233604)) (node (lf 59926403964941) (lf 1117012563415990362) (lf 59926403964941) (lf 59926403964941)) (node (lf 972888033719779464) (lf 7822320307239519846454) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15168258218) (lf 1103500666968145956) (lf 15168258218) (lf 15168258218))) (node (node (lf 46731190509573) (lf 14228185172) (lf 8191210137324945391642) (lf 46731190509573)) (node (lf 12282388627) (lf 139650191573046) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 8412697184591615311930) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114800375) (lf 6493929528659879837704) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521223348365) (lf 1026915279751708683) (lf 972881985465417790) (lf 88521223348365)) (node (lf 35738356244535) (lf 7379472334386467536924) (lf 35738356244535) (lf 35738356244535)) (node (lf 990912328639266970) (lf 1026930672914841672) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260685) (lf 7453367386077380771848) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 8781650055176219508748) (lf 4630618117)) (node (lf 94569074278532) (lf 5771984907) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377182403) (lf 900814489246040108) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162520101) (lf 9372063005305799114848) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1302673) (lf 3506547) (lf 6125057705276382412822) (lf 1302673)) (node (lf 103915728511117) (lf 1117018059967332363) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285601153036) (lf 9371900852629469298742) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114718439) (lf 134703329247300) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044238822162438) (lf 15435874315) (lf 7305658340891777351716) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 126456722931776) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907479) (lf 8043681241621995257920) (lf 65427317907479) (lf 65427317907479)) (node (lf 1007707) (lf 7969687068957837836296) (lf 1007707) (lf 1007707))) (node (node (lf 4228128799) (lf 954863185889493046) (lf 8781650087062056714310) (lf 4228128799)) (node (lf 140200686117039) (lf 9371765730346996776988) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305045) (lf 1008922871206674508) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 828743704692031500) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3391821) (lf 6051252713483388846100) (lf 319495)) (node (lf 1035927981531652230) (lf 981901273039798283) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98530627489893313900199942) (lf 8412670155297269645356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 1103466580496564236) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288473613) (lf 3506557) (lf 8191327228716233981974) (lf 3288473613)) (node (lf 11879702699) (lf 109961632350236) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 9372062982216054931510) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 999917872787210328) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897410068490) (lf 900805696441352220) (lf 8191210142822503530532) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 15301640268) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691792317210438565960) (lf 1008911876090413120) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14093884496544365527102) (lf 7453223270889304653832) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966579351) (lf 1144014370239397942) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 900805693153017884) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 1117018059967332428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 828747003226963980) (lf 3277089) (lf 3277089)))) (node (node (node (lf 221195) (lf 3391835) (lf 8781388850795878055956) (lf 221195)) (node (lf 90067113590792198824411146) (lf 123154631229526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528713) (lf 7822257256844736544822) (lf 4899528713) (lf 4899528713)) (node (lf 6913040457) (lf 1103486372377247766) (lf 6913040457) (lf 6913040457))) (node (node (lf 1812111379) (lf 11543085067) (lf 828753601236353050) (lf 1812111379)) (node (lf 11879702701) (lf 123156845821996) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 9371846811632964010042) (lf 5839151123) (lf 5839151123)) (node (lf 1728691) (lf 5903624711100845686792) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 1116978478555529244) (lf 999900283486847014) (lf 18143888236565)) (node (lf 105015911276699) (lf 17046683734) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 9371981922920320254016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 8191120055436793167880) (lf 3260675) (lf 3260675))) (node (node (lf 123708011454609) (lf 1026922976333217803) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305118368) (lf 8412670146501176623132) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 12986944728738600517664) (lf 8486529211176512684116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522861) (lf 8191075021639542636556) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p36174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22416f80d6908f02e4956813c8f4302e43d087a511a223043c7884700de000c22f533580ce0b8406b5333838a01fc081833125954cc624884f48f571eac05c532f8eae0eba996c05b02794cae1ee830aa6530e7c0f65327865e0962992c7a1017122ee46c88bb0dd54c8e207852508954c86029812aa63f0c14200531d80b600e4242806ea51f0344065928e8efb02e43be81f2a6374abc3e352a3802202e495187768fe322443f85319820a4c5a0a5c06502954c5e03281df02914c4e0328105262520fe460883ea62b0194989c1d102912136415884ca4f349e496c5311809e0adc987c21d047d1e8e3d180b8a61b03ac185530b867a1002955c21b25554c2602d80db012e01bc983c7930f394c16081813a84ff0dbc13f530386d60d5a980c5a509fa17242bf52e580ce4b9297fc1d905c60f5a97ec08104fd4bee17b83e6a5f30e8c1f052f791ce206646c8818a5eb016c07081bd03da04ec979d2af0fb91fbe45887eea5e3018c0239282a5df0c1411f446980d213542078468a583021407582bd25814bb64638830a5d70b8412c52e98e92231446c88d6a5cf0194082814aa5cb0b84947489991321802971c8e710ff236443f52e18e220ccc13583e0a4cb1aa436a4817a4ca205a96fc60111321cba463c8c9118d1ea63d480b890cf236443352dd86220ca296dc3e124d349a440b475d8e2a173c3ae52d986220c9a96bc1d907b54b5618b83a906e5238e47288e324f91ebe3d788d30f214b4e26c80d6a5a313942f852bd81ce4af294bc06503ba4a5a964c31125911fae14080b925461faa3f4c8d10fd14b3e109866504a51f8e46087e2a59b1f743c9c8c10f250536032814ca597017405c92ad02854b26193925906e54b1e472881681470214051479b91a61e6a8eec6eb0e92477445c52c58f1a1d72961c78d24f94b06027809ea57f234c3f552bd810a011404f4785909a02e43c287aaa5771e9405c52b99182211a95bc40d0a7a119a95ac04700e14ace04592b189a6035a400c80101714abe46087baa55b1eec46087a490031e9c90b813a8f071e0c40047b791a21eda3bac05d0ee94a5605c92950f1d4aae1768067067a0962954c8b10f914a9e245844c8143021405052a5838604ea3e2c8d30f89210e4688842a547234c3d152a18fb207ba3bed2950fb105de04381768ef302fc1854775820602e43d087a30f4a1dd43bc877d0fb21f143dd81ef02b6172409e529f81ce01c23f2c105028d1ef63de88b10fc94a763db88d10f1d4a6e3ed929991a61eba3f3c7830fcd4a5e19f814684931f9c05c87830f51090612080190491126e24d807682f7021c086817aa52b23443d05293817e03041ed529180ce0bb4947c21b04b101de0318076a51b1494098528b80d2103c236528980364a1e017823ea3d3012c8f452858eb61e36471878d11ab23543a4528381de01c21eac08702f50f4e1ea80d107a5205635f876a8f171e2c40a5259a4b2205a940c225044e1c02399c7030ad21cca3c4c51510d61cbc3c488cca4ff1c1c3a8527d8e16201a924d249102d49ee1949279918a201646c8804a4ef2314397527585e60f82939c7230e060d7c39a52718e3211742a1526f83c20f5c92fc0d50be5180e3a4860324be235a936c7230e060d7c39b526ba42200c2934c78d1059499e38b875ca4cb1e3441683e2a4c720b4407c8e5101d49862fe886724bf236444b525d83d20f8a403c73d0eb91e1e40383e30f0e20c292dc8e324b3239440152578652484e3a49213100d49561878251066522f645e86eaa4a71f4c434c8c910d121f643e88e50f9d494638f876aa49f221444e881ea49b2194925c8e510f9492647288c2a48f1c0c39952458a862194437c8e510dd490e4648806a483100491fc3090602035a91ec3970ea148ee1748294a47317f444cc8c711922262325c7050c9548de38b83a5066548d62a6923389f2144a918c017005a112a917c21f043a0e2a916c21d056a0a52915c3b7070d48a603180f100e147ce20b91f2a44f04140955225825600ac122522387220e2a910c0bf018617b2411c8d11045487e1ca8750a43b030c0698202a43701a423452199092485e45887bca42b1d2445192139192236a908c21f04421c02907c06909b611a2906c71f0bd5482e03487330e4211c2039c06301ee1274039520989ca035a903c4d72409412e856904b0a6e42aa902c1d50bd91ce63908738a40703bc900c1d1040547fe07791fd80c601c28fdc0ef00c6126c039488991a222228fcc1050259082e05e80cb040d081610580bf04091cee2b5873aa3ef1c0c39d51f580c603c403a51f38116136c25951f18c321d428f7c60b0ea147b60ea82030c1a1d428f3c08b0822479a2f7c4d500d2122c207846a8bd717bc06985eaa3d7018c26a849308d547a603180f3093201ca8f3c4d30965479626a849308d1478e3a483e111ae236441751e187321d428efc74910fa477647288d4a3b7088c14a51d98e7e16a435391d7855247563a487fb116e23728e9c6ff0dee075c0ec835689df16942bf44e789ce13bc06b51d19186473e47288e2a39b04540ba51cb8df61bdc33b867105de09628e4c7110e5d471e28185050061471639786dd064d470e3a08317073e0dc28e0c22305ce09826afc5a50e7e172427e857c9a83357c2a985551a81357e69e855d1abd) (ReplayFast.packedGroup 6 0x500e3938768a803106c20c8700a7ff06843a853fd834e02829fdd32508954fe6369869c87f30fe43a853f78262170c0d953f580ca077406b53f38c2608229f8c02b02554fbe1fa8750a7db01bc983d30701314fae0ef814ea7d3013405146cd8d9a1da294bd297002e47f2950c7b725414f9e315864aa7cb1ae434e53d187ae0f641c993d0a6a301949a853e38c42191a9f0c2d725754f7e06a84f4a7bb03d48f884f4a7b7004c05053d9809a02829e5c0eb009e4f2a9ebc36f038a05629eac1d304014f4e1ec93d186360e2a9e7c3b501ad4f3617181e1264d4f2e15e80a2a793078490453c78c621a7a9e2c40908bd4f0e02b844aa6db0774032936ca7830524016921aa77f07bc04c93bd8f361f6a9ddc5b30e914ee62708470a4130bc490453b789c211ba9dac62b0d3d4ece3d8879ca56f077495b53b1881e138490d53af8f86056a999c7930f624abc999806ea75b0c441b853ab8cba40d2991c05526454ea622693a7805e09129d2c4d524354e8e1938805274320bc1f0539f8f7a094a9ced2170efd4e6e26a84f4a73306a43a841ab81da06ac0505397805e11329cac7030ea14e4e29e8142a7232274950538f8a2204929c6c17d02554e2e09e931b02b54e26010823ea70f0db41e85385809e02829c1d211048d4e0602491fca6ff1354238537d808a02829bdc76705e20f6290ad2150c8d4de607480a2a6ef07740a65375809e4d6607680a0a68f03b4051533b881e113a999c1250a9a04f2996c749106e0f8a992c41508261c020d2c1a5034e1d42984c80f10054b5602391fca59f226c2fe52c987be4c12962c0f709e94b0e43188d6a56f04140a452b59142490c96c4825a57e20921adc04f01450d4e1a986f906b51e9603387a48eeb071c3ba52678e7a4b12142c2d5050909fe040827ea44b020c99d520b85b24cca472c061259d238626492b691bf1cf496148dd80fa4c2246dc70324152366029922491a706f49ac48d180d24d1a464c1bd265923063a092c8917f1d0496a48bd80a608fa45bc73d24cd22d602981348e771c0c39d406f80b601ba2c2c73f0b09160639f85808afb1cfc2be415980fe0562140c0810501056e03f815a82bf01fc0af446380c2118a230c06108c1025e03e80968953020c254445f80c2117a233c06108cd1196030846482bb01fc0ae425380be094a0a1c05d028504f602e813c827f017409f414180ba050209dc05d0275129e04184a6813301f404c44ab810612aa3acc73d0eb10dc63a083708b071cfc2c1457f8e7e15fa277c73f09dd0dde3a0837686eb1d041ba43738e820dca3adc73d0eb51d7e39e875e8507020414148b380ca4ad2455c8c9117921c646488709027232440948a39192228a452c8d9117d217e46c885e8fef23643fb47d191b21f423bdc8c10ef521de46088768f6323043d8489d91a24c923b9c8d10ee5214e46888aa907323444294837907220da410c8391041203641c880c8fff20e43ff47d790721f5a44dc89d1135221644e888490e72274439486b913a21aa431c89d10c51f5644e87d490c322dc4304851916e2142449c8b711491e064728780905720ac45a48919056224a43dc82b10f5210641588408c4f224431348b1912222ca447c8b1111d21e645888788fbf22c43ef477791a61dda41ec8d310791d26470874891af237c3a448bf91ae1d2245cc8dd0e91228646d87488dd722fc375478191721baa313c8a10c4d00463c080108eff1dfc008477b8ef600423bbc77700211dce3b98010a6e70dbc0e282d507554a96081805d25494da60dd9368a5d7019c97553018e7e4c023aec73d0eb94dc63908732a477022491d47398e061ce2916c0892459479603491e48967022c25940a7810a029a326c7050c990966033825884c3019c130425d80ce097212dc06704b5097e033825e852b022414a51db8112476a295c7070a5511ae034846a829f01940a7407980c601e204fc085013d029604280a4829301940a446518e0a1942327c7050c9d14c638385308a5b1c1c29645298e0e14a2297c7070a5d01d603180748e6b1c0c39a47378e061cda8e6c087239905d6043817482e7021c0b94179810e05e2236c06908d911be034846ea6df1c84923520f882e483a8fac04923e947ee02591faa383019c8e0536d85e24b4a9b5cf0f030a3bd23f2c0650fc94da603f80ff02fe05629b3c63500614d9640487fb916e1fea9b1c395058106be0e8814c828f01940e88146835b06bc3a781ac8f7701940e887ba850b02040e2836f050a0562982c1c5260a4bcc0f65305838a017c1989304a40f184c90342fd87be0bf29b0c1d50c22080a3e4c611040911c60348470850b1f24142535f8c224d760ea85f28eab1d5439747ef8d721dba3e4c7ef0f91209e4488826a6b71bdc3b6485d905621723e1c8d10f854d6607e813aa6af00b42285355810e076c9935353820e00c29a8c1d101ad4d3e0178450a69b02fc06185f48f4f018c024807481731e9c05c529f808a018c94f534b809247fa9a4c04924514d1e07c84d501ad4c9e07c928389ae035a038c021003201c25e0cbad074a2f023ddc147002e4a0a3d9c8b10f651e9602d80b900b61e9446087bb264e04ea9a2c3df03d94d0e22a8670a6830204965533f90861e3a99ec7c510894cee20684aaa67303e49565337908a21564698854a55b)) (q (ReplayFast.packedGroup 6 0xca2843c397010a021c84349f7a392154c4fb55478116022435293b5140154feaa19545125d54ce82f81811f6d54be25184a5254552ae7e78fdb06623f82882d4ab0e9142c604280872a66415a831c80525b10fc61f88366a0a3022c04385df0b393fce04490511fe606040c290629fe7414404280891f7605fc7f950878b8207f40d94a4f811602243528a4e87e30fc4483839727ee0fec3819405010a009400a8089010e04c40da85a30b7a0b0c497830f210e0c9c1198900a10f203439f891d12021a9c3a443f1818e009c12c9531210e54fc47d89072a8a009400a812b017647f4062890d125e054c49490b107e24414aa38567040654ba858c0bb002a47f404390b104da3c52882c0bb002a47f40648029010e0fc4aa391050a6e236c88055478662099446043f1810a021c7988ee70662061c79c83f11e5954fe47d90872a8a009400a812b018e009c12c9531120e54fc48655458116021c2dd9536a10f550c8438906aa8723ec0908922a10f248c84385b50b662592843c8fb121a009400a812b018e009c12c9531210e54faaa0d0411f620604821553f862e021c497832902a6200c820904f258e0cc41b95087804a005409580c7004e096405d91fd018a022c04395410b3a54fc2ef83db129e0ea484390571e1209a41fd9090aa8316e4a9fc935062e0ca4405886b298a24a2a9ec5152a770ca4a9cc80d10d94fde0428025002a021c9fb81acaa6f14042cf5535802a009c11f5533aa5e0cc482090af030e3f3aa98c0c5004a053aa97c085010e438c82781871fb54396a1182c4a0a3021404480871fba43940c39050aa5b2aa41d489c8aa5700540138244949f4ed452755298e822292a8fc08b01124f9282bc085010e3fde7fb9056a0cf1c44a944ff7aa3e419c0c28ff6a0af415c8745527aa4e0cd2a94c3350e5e549e3c588ce93a3022c04486a513a15496188925691bf171c1d488deaa4717342bf49d1a76a2742a90d4a10a25415e82b81871fc1547e0bf81811f813ff60c28ffcaa3b0b9c111825aa53b4c7494e813aaa370b84a8a42a5900a2294152832c845308a41158700aa33357c2a985c910fe225c300551781020b2c3d455158436096aa89d34707320282a88c4c7081a119c99b84aaaa1f03d41fd830aaa1b020c264889caa1703ac15980a2aa131c4c3ad550781ea54160e980d68aef479c2cd85210c2a15daa81c0f52a03075406b54ff89c611baa7ec2df055e53ee10e829491c7238c46154f9a9d2035c043838aa5d34ba48e4503da07a117aa7bd2e30afd53d625986a0a9e715ec25354f180a604c2a77c1c302060562a76c2e3061553ae44d88d6a71f010c9c754e981120ba406b54e7a3ce3f1aa72c2ed04b1538e288855e8f5f120c28887af00dd538607e81031f651ebe3d781248c1b18340d38206a9bf044c1ea484780ba211a98dc1c302b24c6c09e54dd80ae00c297ec211053a4bf2a6dc63329b31ca438054d78596084414c8280a9ab133c32c8460a9a7075c086814ea95b136ca5654d183b20e0417483d0a99f0e0491d54cd873a09dc1c254cba48620c2a64c3b106360e12a63c3a923924744403543d873a50f2a62c4f90a961452a60c4f92981530e44d88eaa983152c3ae8515297f21a447454bd8b7e1d42a5dc5bf0a5152e63918734826b041c0b9412f826a005c09754b78c5651caa4bc6a3292d52d617483d8a967140429454b185d648b2a57c567293552b620b846aa9571f5c0c654a98e064782229c73d11711126224801b08a5529e208844aa94b491c37a864ca9470c3c4068326a94321ac46b549f90c21302a4ec5cd0b4a1802a4dc5bb0a0214aaa4cc5b3292f10bc26054958ba21612a49c5010a5d52461d18374a91f1c143a8548d82d206d2a45c22d064d522618783a50669104e37d864d0c96015c209844aa90f51eca42c81b24864b72a41c6e90651520614692228f13153c3c4547f8c561a62a3ec6f30ea151ee03f8081289151e62de9474a8ef225c2fe547582d2166aa39c4410c9551c62e6858086ef1ba41bb546f8e161cbaa36c62f0c5a00c2a21c5b1288551ae2808598a8d30e443a854358b4e50d2a33c6c70d8a50daa32c6c701ad518e97683e2a8c304840c6545f8a9e511aa2ec39d07c5516e96387cea8b30a3434d54578e921b5c39754558c561932a29c74111aa0c449638376a8a30a341c2544f876e512aa26c39d28971ae43b5544986220ddaa23d2e90e5d51163b28386a88701fc03e944183d2062aa1fd30128762202a1ec1e507fd50ee463872ea873135ca1bc4f301ad50d627d8582a5af0ba41c092d6a867020c265889ca863005c11f542f881e123490d53bd83da4ef404b511f80a202821d7c36f075d436e0298244a17742ec0e190daa17742ec85a81cb223d42ee0e481c5039a42ea86dc1c7038a436aa16c79b108950ae0ea80f7250550a602e853d11c248640a154278076017406e942511a61edc3cc5425830e025aa11c705048950863188698a83f0b3c1ef87a9104e0eaaa0ec5c1036d506e01c847908c240f699f806ea06b40f43329034a833075c0868172a39b164c8e65417812e4ef40f754158e024844018862d048d504e0e483310275504608381cf032205caa07c17302ee04542cc540d80a2028aa05c49d00f14d9e31b9366a81315e42f6540789ae17caa02c5c30ea1) (q (ReplayFast.packedGroup 6 0x2f427a53578da6494438f83ef0e694cbe2c784b2a1cb1d34872515ba3fa451e00c8258a2371a5434b8670a20f075c0a450f58b7a06da858c40908ea117a83dcc0b0aa6305a83cc1310256170c2944a65808a299224dc04b0935414600d8023005200bc8e3852ca08b138c235502f81a6030c104502b8d96401e31886709fe710442594fcf8e4e1daa55dc59307a92ab69408258955315ec0af4a97839a0b749974a938386040c0a14a85883e1c0253fc59523e529ce169825294d7070c081817f27152996073807494c30a043f9882b0d5d294e0cb8134949f1a443804a4b82920d72523c38f299128f6575812116d927f647b8121123d27ee83c907b0a6e41124fbcaf3012a2b620c5c87d031527c638f924693d30e3c3a849df8d7e1c943b449d58d4e12f24e8d37f093d273602380768db71b6c36e953c93931c9c1de876c938b1404309861b0b365044a4d49bf83a653a2287c6e50a1e191a4dcc5ad2981269e9f481b0931b18ac9da94b10d31261e314864a92f719343258057294d259631582890d35130e353809511722184261443d887a1114018492f802e4d5a480c6a5046a0bdc15648f3874a0f8a46fc051014d21ce0458089278d1cde7b4917708f245e20abd54b01210556450811ba4860c9a049c4230a5902460488093140e26c44c6954702aa27f44fb811b118a229439e951f141905560488093140e1a3c27689e8823716b42d289f12a8a27ea049c3f1053d024643980910126240484388fb07e2046c0a98087010a3f7c04a891c82370fc44789087023e1cdc2b3811b0b7224ba08dc025002a04b44979531018e0314045808720a216741ed86111fe5024e048908710e6046c1f889a71306022c0428089010e294c04a93b5012625ec55140939582294c06380c5010a00a400a95450b724144537845107b62b5421783a9205d024608d88df07e2259452995451546269c479808b010a01ec00a8089004e021c9da8ac1048e08e487a900722b6451c0aa81570126024413d827d2a5d25ee0a98fde92ef0e7440ac725102925961f8811b11be022c04493b514a629bc4d38029002a009c5608451048610bc11a915891bf237c494494f94f229fc2e68a9291bf0fc446f894f0b8e25cc4b5896492e7022c04385bd0b39253e1f88873129e25ae38f8734929f0fc406480c7018a0f6c2f9894e92b31c8439a494fa3420ea44a748df90e60fc406480c7018a021c46f85ed12b21c7c1ed8965223646841d4952d02a6261a4b2c965152e173c55449658b92174455d495987e21cd2478c0c7004e096246fc3f10e6a0324062808b010e1bdc38f85f30b4121ce08d83f1053e276a152d4eb0c010a7e39a811f8116022437a869e82371d041f895310116021c48082a52ad20a7c4e88959139a237c4df85b5023627242dc90510b3a167c4e289df0b8e13dc37b86fb0e1e153caaa88d510e6473c2a1875908aa1964354867113a9046e4df85b513a223c43a0808500f6022404381530e9223543eb924b286a26e404a84a51fba3f3c0c6818b04fa047c08d939d11a5237eaa289c902a6021404395571fbd0a7ea9883f112020a94ab488df12ca0a7caae954521621d043a4880d2a7e4b7214fc0c7010a022401380870b56054c18b8741220e3f7c859829f0e9220841b9833104b243fa4b2c08b01121a2c54248df92020a94ab489650e82022c04488df14ca16d49da8aad0d4a1d24406956291bf240415283f12ad225cc4b2808b010a0224043896b276a29ac51e86a5012a16dc7ef815314c241442ce88df14e525ae48082a507e255a44b989650b6a0c5c38887410116021404480870d3a1a7c35486fb0c3e167c52386a7012a3f7c35c88d502a654b455491cf0eb525964b589652abe1d042d98749101a022c04493b512f525ce48082a52ad225dc2dc85a3062e1c443a0897307e2022c04280150112009c9da869f0c3e090c52380950466401a4b9c08b0112557c4b5897309f61a7c30f91dc948f293c51e91dd09f6291a4bbc3f112ee292c04a8a6501160214014801501124ed45568451085e40aaab4d0871269559e375956590d6144aab0c5b3288d241e3839404854b24041529561120d25ee4bd956384724b62aafc08b0112557aab0ca5b11f5557e3528a85a76a25ea52dc5c314830e5c93f4907920e29042d689229483248c2ac874123922314aae88a4854b24043a085b1054a29044e889bf11aa551492589c902a64c044e24a41854a16c44808741150a1a9445288c5148247242a98a5a948324042d88741150a1a9445288c50e92208418b954514820dcc0a991c90aa629e2520d545073a29040a9955e94830e74aa28a412abf54b42fb80c9018a17b43f74a4187520e74aa29531120216c43a08a850d4a235492585f70192031c0628085004e021c9808a930bda1db43928261295602545204a858e2216c43a0808b0112557445288c50e5e154c9da8a84aabb1a9c52742a592020fc4152555b8d521d6aaacc6b70da90a962d885592aaa21ac286817d0e8202140128015024204cc28a86db0e5e3efc15288c4aaaf02544dc55558e82233446b91c913a14156832905503023efaaa9c5b920a15546090954f8652553640688cf0e5d42c62db85ab148d415e04280150112009c12282c49fe73fcc82b836f2161552e1ca808501120c141615549861e) (ReplayFast.packedGroup 6 0x33c05e80651df614f427a85670d1e2a228dcc06500c607040e58f16a36f064c0504aafa36e1824239957d2372185403495890ea2186c06580bd0046007c009951308963f142b38aaf1232560447b8173012a0e4447e55918196007c1ea958f872605d28dbc4730046004c8db844aab1b203419651b78c12085c03480650a4a426c82390a58a7a2492851c61b26fd182630484730046007c009957d0b8216fc22590a302664292854c70f0e5d428e00f8013026601a403190a91e1a120c85150a988fa11d478550a580d2018c78890a908f242924bec47b09023e72304c06900c618244be8f0d08f63c424bec60908fe01a424390a88c13085c30485c708e6033c05e897d0c3a13d276cc485090e46da304c47300d21d44ac4959108fe3b642418ed0842f085c23f8609042e01a4033958d04da4622ac6c487042d560e17982692a5925f600f8013034204aa10bc60900d2019403182171f1e3c84ac38f90842f55f410b86092b0601a4033806312fa11ec7b7958d0da619d47d4865b12795636031806900ce3dbc135958c92fb01a40318fa512fa294e23b8fa092fb018c30584731cb2564c77b80230026113430595950c26018c7a780671ee639640348fa501961974ac7921f07220e645298f3f030225f49f4936f0e520d8aac7c0631cb2033405e95972b1e0c2cac6559780ce018c1358f72ab2b018c72c8750ab2702f400995130ea1564603480631cb2395c23a8e54ab1b01a4031958cab1f01a403191ef07ea56367c2847b1f0d562e0de81f2ab13008c00987070e0a113aac1c06300d23e9c23d8fac8c1355f410b806900c618243078fa708ee46e47d154c182d20c6c1c34f8d8e4e5302304c485042e55f47c686090a92007c00992cf0e0e159c49289450e1e1d4409583932aab2424946d54d25b946e629292ce9f1b01a400f801308fe4a348dc4ab188ee3e3233cc8c510ce146210bc2172b0619e2557c06920b241a40d695551f8919e603180691e1a42ac06780cb090e42a430785ff15621a0c33c8aae842f11fc10b5555830223da10bc0631e2611cc10b85ff2aaa15d4788421780c6019477d95870c1e3c4210ac217042a1e02ac3c5371249561642492b9242e4aec003813cab0717dcabe4a218c5219324bfc97f03d22882ac0c39706d555fe42a87e0aafb11cc9bf557b900a0cb233cd4110be519d633c86f50ce94f6e06580bd04114ece034806704da45e2876c0bd27b53fee0c393b29fcb3f9487681851ff53f960c3817f1fc955e63858758a8231c94a085577874649f2abac40d094d3cb64628805064d3bfe11b92d89dd33ba477f8ee303023bf2774d5751dd206147965575830e05fc77353b381324ecc092557390ce225c2d68600a9d70e4ca755571807201bc21b883d0f2155be1ca8305080955b62d29266aad70e5ca9f55698b7a487aaafc723248d4e8e18793a2a17f14dc85f541b8812506aa96c06900ce018c7b7913fa27e09bc8b753fd84c609947c345ffaa5a4ff42ff9246aaab24c4489855112494ff606780cb27f954b62ff952d124a51d4033826d231954b62ff89252a5a51d4032806704da4332a96c9250a6e17fca3a806700d209b48c5547580d201940318fad1e5614dc7d353fd8e3e17ca977c2530f7a050a967c01f002604c28c7d1bf231619648c751bf8cba196c8df45ff8bfe152406780cd019624c44a592cf2972240c97787350dee1be449285f327fa0e741ed88b711d6226c2fe85a30b4a16c4495947511ed4ff649880cb017a46841d48909071e0e1c1ff815103ca080c3028169112e24ac43f9300a5df240c2ff894b019e0334065890f07b20e942f991a0a59f24c42ff894b0a921c0c00980210e624b3c11692ef12060d7c4878245047e55549f4893d0e26201c47388eb100a226ca9685fd0722168c3a852ef92960cbc1b092ef0e2e1c0c0098021047e0e543a885a30bfa22548e792650eb14bbe19792eea59f17fc4a589310e6215249fe955f121e0d7c48187172ad24b3c3ac556980d2019c3548679127a51543408936aac716bc48c555f85e6252c03480670da619e449e87132aba240caaa9557100d555603380652aa955761d288b72aaf0f84aa3c83711d94ff649887032a8e243c1af8903061e1c5c9fe88b711ce23a44028813064e099c19953fd861e02f4009839d075224241c7840103ca181444b8805064e08cc47e89e927fa0b1aaa3c93100ce01941ee83612a8e55561ce83a306ba0c6c48455478daa1aa43af92cf923223ac2d792cea9d716f40b481b08bff17fc9bf53578ea2170c225513184d63d5a2ffc96b0a9215a424b85fe9e8f3d141358f46a25709b413a912a94cf44c41368f508bff1c7c38180cf019602f4a75935714ce17fc1db838f0eda10042f682030b7a27a2533c93103ca299c1db94c9871e1002533d4c914ce225c402952da5b22422533c91f0b5a17f22ffc9090bfe298c53392d91016226c3024a67845a08dc3288a668bff17fc48454eb86c25304a9645ff926216b4a7585feaa7f16f43a8553da0c209b477f552d923e54b4498552f9e0a09b4841552d8b5a24242fe94eb912e201496c94c9845a08dc3288936a983019c03283c706360d72977c01300424bbc1b054b1927a244c22e8924a94f09a4132914aa82301a403386bf0cf14fa60348067278f18a433b537f819e)))) (q (q (ReplayFast.packedGroup 6 0x17c3bb515b85c2456a76cc47f1db12aa60e38aa8938b16fc4e2460d83aa1832a83c2e32a0d4c6e081931aa84b00eca12549589fa5252a38c5a528e109fe16a827eab13132c2555225898e4892472c2d711c9238603088e091bb00d446e552d8b765622112c2252a5942960ed90a49f5f076c7d74f0b80763c2aacfc10d220d56761d288b6a6f707849bd54c58b5a5312a89c0ed2a25234e02e88d2a4570e3c9154abb83b62aea7c3c2e91f0d47360ed91cc835701340d551db85ce476aacdc5a50b5e2912accc59b0dfe0e2aacbc4e505d6035aacac73d0e7e2a9aac9c6f90709564611c82aaab1305a4967558784360962ac1ca4514762924a578a50ab031bdc923557d877a3f3a81ec2e104bd1e860158017048900063d08001001640f2a96c33b04b952c610d825ca8131bf433b540383ca1812231c40908c543c607680a494e7084c5394ffd80a604ca62dcdbd0d4e316a477c8ef1ffa43c29f4c5bf0a554f7638c870f0e2a39129edd3db0b4e16cc5ad53db96d216ac57153bf8e5218a433853bd9b2604845f249b9824226e255dc1151575482603180e724114ece24e8a64a6fb039c9be5389808e47e29bfc5b9259f14042cd413583b604d28dcc3db07b20e3c1c55199822a165c1ea513fa27e09a496750ed87ae500c1e850a589ba16542f84f17846608dc5d24e8181ea0804104830b1c9b17048f043518cea19c41a8814e94f7086c1304a63851a0b022a0c2e104b512262448a630aa6295a244c5590a9e29ea10bc30f23b9016610b8059091211fc032806308f63ca210bd57d091211fc032806300b239347ce8e811dca019403180590c36183c79591b91e2e17dc10b803b01ba061c2a08297282d1506031805900ca019c78d90ed04ce3c6202cc48908fe016424484730a8242942ba45418a8201642448063124a183c29e84771f4546262d384fb0a25150602c84730a8217dc2ba85410bee1224852d0a50bfd150649880590a921224239806900ce008c009844b089a159c49294b1128a14f42a0867527d21aa4392894b21bb1d648e8872e8a7f00ec29f50d98c1e5022851c6b70ce93fa6158830a9f5f16540ba4f9d8c2a1d427c3c37924593d3e0de80e5108d3c8611f864e9def1c1c381856c9d0302f400995129cc700ec0c380dd27792abe35983ef155d294e285870080b3398c02c48ef830e05fc7f447558bfe251202cc0592b0e122202cc48900b21164492405980c6085c08c8f9d1e9e39640338f731e42122423980cf017a016419783311f3211dc7d087551dee061c47b84f5283a06b41f48e8080b323bc0de80631cb203f423980591f0e200406e8ef70eaa294a7c3c06700c63dcc16682db1f0e1b4c7d74f9d891211cc06780bd1f3a13d27fdc3e70c0e226c41a4f9d80c6184c8528fac9e4b1bdc37f835c9e4311cc06780bd09ea018c0328e631e421224ac389251f2214f43078f928eab033c05e801309ea544c3aa87509cc711fc2444617839614f409e44899f3a0194034848921a6398c23991a926fe184c79291aa8913398c244821700d2185c7ce8ffb090e46627fdcf9d0912121c034806704d246227d3c8cb23cd3e7623990a31cc53e3e0e5813a8c2f3e3c034811908e6033c05e80230026185c76c84f527ba112c22686190a561bec32682bb21d9185e1fd93db0c2e0fec06680cb017a08043a883992a1d3e3e23980692b123b462428ed09cc71224731806700d209b48974eab8a1a049274ec5c10ea13a0606680cb06f60f42731c473019e033406580bd00d2019474e81bd037606fc0e090d3216e436486e8e632b220fa41bd83d70bbe13d2731ce9d037a019403481c121ba3a0410b81192afa182c7319593036e23da74ec473019e02f427a8489042e3e743ee8fa71f1e038401b806900ce019474e90cb1d5603f49998ffb23113a767c782651d3a23dc2e095929ff71854ac94e9d80d2004c01094231d393e9e10b81191f4e507473188f69f4f122410b80e1006e1f6c3cd80690e9a1d3c7d39425052e4ecc7fd90ed2b0654b4967c26522a143b600993889ff7033405e93ef06153e9e034806704da40527cec5f70912085c07080cd019602f4034801f03de07cc0be818707ba3e3c7f281731cc60e441bd903107be0c2c8144e63819605f400f8069042e3e3c7f281750b72061c0348e630ea13e3e0be90ec9e4b14d4492448989122492785c1871e151dde04082130eed3c2e06e8098955f1d4c1ec48cba936112a428c03b030a0492427c7b10f8d1d5601180130b7e112a29fc187277d1226abe806300d20194792821702323c2c3078fa70a7e018c034860f1f4e152424489450ace247c239806900c6008c0098919089610a47ce448980d2019c5578683084624f424486752822213c42886a91296473c46587550eb53c2e031806900ca3c947d285350aaa15347d38945123e182c92386f70a552ac601d80dd1ff518263698674842f11cc06780bd09ea565410b806900c618245588f8e8c135654304806900c6560430a8f0b1e1a4b3c3a84f0b8c12185410b95950c1256047858750ab03018c00f80130e0e04c47254f0b80c611dc78592cfab2e56049675595890a5652acbc01f002604aaac0c5672b015656034821708fe019c1369186955f1a0c344893d130e24da10bc609042e2abc23f806308e6008c009844b0a4a) (ReplayFast.packedGroup 6 0x6d2b71c43d0c954a1e943844aadc30cf41c254b5adae167a17cc38b296a0e1a17ac2f905ea02e2b35c0c30be5517e45288e70eb148d62149234a6f31c3ca2f4dbdacd636f291cd2390e5d37be0d89379036936fe00c802f089536f66df85af0b4a36f26dfcdbf0b5237baa6cc7050c525362b5fd457101a5afc193552389f6548a6cac6851b2930de2e68c369b2b1a3c6ca56df9bfa15746cc56dd861e1c4419955b185ee0f82926c05912250076043801d2da537962d3924c9b5b5b241c24d9d9b3a56c4b678b709b3b37946ce8dac9bcb37946fd85551b2136b66d6854d1c295b6e26e84df2ca95b662ba8528adaf13742f956c187265b041c396d583a606c2b69c38707120224b6456d1810e02241c456cf8aa615745a456cd8176031410493f6ad972d342aa8b76ad930c841918030ad8f021c04281b4ad8b1cbc388870f192158b6b1696b8ad8716bc2d28b5aad8306c40da80e90411515e4679456ad7f1b8c36e9446ad7b1a4c38056bb824a4a6c0f756b9876e1db2b5bc80d0b5e1d22b5ac70b2a9d4b0e96189d4a8ef1724a3b8d5ea3630e4ca47502da362469c25a902cac0f13dc3749606ad671c3c2aa9446ad631bdc28e9246aaaf555c3ad4a4b87620c6c52556af84660c9ab56c6770ce6138c90d5607ac0e14bab55c31b078e0e1ab54c31b078e0e12b53c2332c9d5a96452882f07cd55ce2a59572ab935724b51c6d70dc6553ab50c6a311ad5a7e46791c8ad3b1f4c3eb92430e921b8c195569b8fa61f5c92187490dc60ca2b09c5cd2c255a661d2875cad2f0b8436a5695ad2a16a42d28dd8ad2b38a42d78dd2ad2733346b783a51c655a462e885cd1c295a3eb478e290b563062b47c5a50b6230526a6cd4d1a9e16a46b44d4d8b4a16bc6a64e118e161c3c708568d8dfa0e12b45c5bb0a0214a4a4d841100aa1132b44c1192a9131c61198c70ab93511c45086dd2b915a1e9078674ad0b0c6c1e1838497ef5a145fb85af18315a162db85b11bb15a0e2a496832a915a06b4085af0b622fcab41c11929355a066ea85b7182d59fe0f488f2acfb16ec280967b80ae014c297567985ee478ab3bc70306361c8c3805675a486593ab39c31b071959c61d293a2acdf1a9445255658b4e59ba453d565114d59be217924ca3bb169c2d98dd0909722c4425463d8c7a477293bc30f117649dab36c5d11c2559ae2d385b30b5a373a70bc54f1c2d51060f49440ac9716d4b2556698dda1bbc33853d382ea4f4c1c4515b81e2456aa9dd53b0a31599e2e78758accb16cc45c535b82de0f2c9ad859aacc70794a2e5661861e1c6c3c05275873a49d2ae6d5cd2989597ea628d66acbb1c8c2b792469b3b153c2ad8d9cacb708e4796cf2d2391596639e8748acaf0bcc8f156558e3e1da2b29c56b248d594611c964f861e0c9a542c41d15095636ac68748ac9b0e3c9ca564bac7638e2790c02f00363c82b24c0950981591e36a82e12c8b03e41855643872605a42cd86f10ea159063548674a947528c3a4563f871e0c6c1d88386ac7b47541554f21883e1044790563b8ab20484af44bedac7658f45f685af17f958f62d885b71b7d58ee2d985ad0b6a2fc25fcc55317f1522e187948aac7307a499656378d5258d617986d49153229c454880d10d658cc19555e98db657a2af3c01b014151061d295e687cb1f5c41b81e90722488c1c28151073a51041f2808d05e60b0ab19c6e90a2d58c61ce876eac5f143c289562d8df248aab15c80b101a21ac3a486e10a2d572e09095caac530f1c393876caae7173cab994c4a943528428c5605ac0a38dab13c42f0d465482b12c31b29b50a962e782a4a7a705d49e95593ab261db26faccb5074a37d2b11c4fb09f2382a604c54f18115886911838503b205d2796c30f1e59587ea2d947aa4a7494ca62561d83d22e2ab0dc15317c955eeabd872eac33022c8e385290a5610440938030ac2f530c2fe561581a60f629a9c08b0a5214ac2089352ac27173c705543b8e1650eab08c3952729583e083812a946f016451b4a0f80b2283ab06c1e92c170e94a3155a78e1e569ab04c1d907ad51de43f9476ac0f046419456058a96386ab01c36b1d2d58063748326abff1c5c1d2875aabfb03dc0d95259a4b24eb2a92c7412a4957ee9279434abf321ac45351dfa3be50d2afbc7250cf557d6208864aabe708ac10e864cabe3496c3ad55ef82fe0f8aaf6c1d7021a05d2af5c559288d57a639788c5100a219ca4155e78f0e5522af2c6292bbd578e0f4818eabc3528428b55df8e4219c2aeec803064d576e0908af0aaf755ec462524d89f650d49268512abb3048456e478989f21e22aebc01b048957563768750aba7512492c92d891c7238c39755d18b9e1802ae7c12129891e26090870f0f11573643695cb901a552293dc30f024249ec8e45463a8c64722ae4d2430651571e0e780d6ab8b2284ae1d2432a9157060908ae8ab7f0e8c46055bd8aae15646d955bb824256e628c9539065956de09081e920d556d62488674ab671c7c3b655b18aae15642a58da0ab5f155c2a58b48ab5b154c5b34207839e081aad5d2f70eb5520ea418514a20b048488255a98e7a1c2ca2355a78aa6511a261c5b70985531e38b94c6a82f0374a0b55a581ba14faad1c0ef00f1568607081eea853072ca1443af85aa0eba904c0852411214607f88508eef)) (q (ReplayFast.packedGroup 6 0x5f4ea2a943129e25154a1897d30b7a0e5c15e81ad07aa076420094fd2f8150c60159430afa70e5cbe883052ade10041d88366afa318ac2de94552f825f3e98797cd80ae192abe5c41100615f2626984b2af8f1ac44158828af8b001c44e57c381fa04f2be0c62b0d361a7c35d97bf9e4212cabdec305058d5eee225862d0c9931be1198c6eaf730c14bcb5771872e523a20ec41d09655b663159770ad231404b6c5489ad22383c2e78e2893232644ad88a0e8f0f1e1c1934e45833a1d4270fd3dd1c3d337e176825a857b0af47229489009e08fc317864a987334dc1cf8cde986f08cc61b8c38af6f0e8c1f157b591061fec1535063a0c656c2bd9c62b28fe1a7c10e979ea30b46148cb82691f310af638283991d3a026c72282bd0ca13e9623b8fa4a913391432851b5a33e46cc3ab91b4a613593c9849488af63058c2cd5063a0c620babc3c12702ca5b02653cc9f194615646534c438d0a310a15ec2bd2f2d549e385952728dd52fe394979b0e01326ebc38c9a8a3352fc28c57afab72381abd6c3a318f95b3e35382ac9b731a146dc54a78466574a7c0cf811eb2529c89e56cbad9e5b2abd5c5012ee55ea611992d8af4f356c1d18d10af4b0d640888700af47030405f83d698f31a3c63c4e459c8a4d5abd0cc4518f31a1c63c579f8d3e1af414a579d8c561a7c987864caf370c74bcd535780a24d1a7c0d3571f015dc6bb8869aaf370c7c018517389ae13d2722ce45057a026c1cc87051d3a5e5a7c4cf8922e609d47ba4f8984d609b47c4579985de096abcbc4f509b21b52b7fc70b2dfd5e563ac875f0e2634cc1d18d7ca1bb1c2c86e57858b5e181a64dccef0752326a722c0511c890dd61d1880725ee0dd26e3c5ad1b8d4d5e13782631ed139161cc87050c9a18b49ab46798d6e5dc41458289279e18ac33c864b0c9a53f4722976f892e5b7e92391c5a3ee2ade3918360954b2adc55285c9151d3916325825b06d647a4bb346798e0a0e6474e86bb2ee24f3c3158679272a51542e182b70c9648c4718c4f5017e03dc1ea94f1035919e63828399280a19e26cac5c3238e00c4093852a8cf31c141cc8e9d0d761adcbb893cf0c56192c32682b71b3a36f41169231084609dc6ca84f5017e03dc1ea81ad023219e47188dbd1c8938c66de8e309c8b4964adc8d108cf31c2c33c4e31aede35d26cacd951b761a1c7224d959b2a47148c486851c614716436886b101a23348e246798e5e19e46ca4dafaf0a36bcb6f5793a5b2344aad5c3a32b560dd2640c3a3074a3202bc2cdbb1c0e155c71f4daf8ab615646d7576faf0a5dbabc8d19f232a0f7c89b578f87460dc2b87c39f16615bb6b878b810ba22ddaad7d5af2dd95e365c4978b8b922dfa7c0d16b294e3e02bc4c32526490006030800099cb01540984c8f99ca0ea46475787874a0e8c64557859ade17346ba5783902623a2bc0c3a313c95dfe2e09394aefb04240858700aef70c7c1aa577983a60f5abb3d76722d609b47c057778b66514abbac3d503595dce2de8598a4b34b641d19258a05b17248165771873218ac382869f09be192c208953f09655c46b8895fea4b7496c3ac576f9aa635bc6ad92611a8938ee1288e3aaedb026c0d9576b8a12166a710c70d1c415da61cf93a2aecf09acaccc2751ed155862a79560a79f0e64315828d0d364f3cafa81690b7a56641c482f10ece07849e855f58c560a3434d869f09be57d42595523874a548aab4c7e90fb14f3e3829569051a18ac34f869b09be022c2598023051a0e64bb183b30712058435e80d687670ecc9e757658b82487abb1c39901360c0c161576196e62d542a68b7eaebf2cd4599854d166d5d765b4854f16e95d66bac8b70aeb7156c5b34d559a7615546aa56f189f6169cb78575996a615345be499180b22642babc1690b3d5d565c385a916c5387e3898e1eaea7030405f83d8aea3169c2d98caeae9f0b8c1ec574d874a0f82ba1c42f2e855d2e1b08734ae93177ca3c57478e46594ab78d6f111a953de38a85d109fa53dc3ac5745ae8a169c2d48dc4ae8b37cc2d98dd2ae8710b46c546c787921b1c3b55467a8ce1da2b97d72f1bed5d062e1852aae7f154c5bc572d8b5a5cb2b9ec39d20cd5cee374857ea87f1c3c9158151287d238e38588e2a8771d74a1d88e898b3154c2ac8c58ae2b228c921832d064e046437397150a5d5bf62a996fc9b8f16bc6e357398b663762b9bc2f305515cd63ae8e0eae671fdc41755238b5a1734a9192e3116d5cc62e68b86ae5f16cc6ea572d8b5e3702b95c6bf13be4f3436a572990721e6293bc71124ed5b1646296c4ae4f16bc6e2572584ee0aa2b91c54f16ed5c86a9c85168dd71c7418786eaae3f02e444785d4ae3b1c5427e85d129ee201ab8dc36112d55c6611c967491570c3c38e88aaae2f08e417b82a8ae2b108c3235713ab3a5c4692d964eae1f17342e78b74ae1b532c194570b89ba17b2a9bc5c302d254daa2ec5c728ba56cab84c1692d815c1ea008470a93f527c4415705836206cc0268130ae070bbc55657018c96015c11f56edadda2d1ab77d6ef16995bfe39791d10eb55bf6387943eadf7034c27a56f98222052ab7bc82f25f55bd645296e9912e5ba2b79d29910895bc6925857eaddf15345bb56ed8aa22d9ab75c56f23ed4986214855724c24622b74c5cf0bf95b9e6f796e580a2) (q (ReplayFast.packedGroup 6 0x573c49898030e122a042d185bb091248e2ae7c9313006603cae7581782425522540c6ed13d128ae02c8a2b00d2018c2a48489093e016451584410cfa2a02c07d80f302b154c492580f8e4e1c9438486f70e5e2314402980f3026240c009801f0256016449e89132a9227f42dd852f088219f449b580f872e603cc09c92530231724495580f8dda54fac06c31106e5573ebfd8930935b1c9c37686f7062226b41c7947912aa1d442dd95cf1375602e27c8542b013019419890d6b00f03840f69805a59a01bac01c945300324c42ff97ff8e3e5feabfec5bd27292a964988aa50b9e173453a57fb9296173c49257f3afe6166a568cad10b9e2a22bf9c0cb003e27a4bf6c751072e05ca96fc5ad0ab24b7abe8d1790a7a45fabe0c317073e0ccabdfc6b92f715eee35c947eaf730c1436a57ab918a5e864339232a8a30e44a28568da8b20a34b4657878882261abc0c66d2f3154662d29518875f07141d757578b7a5d5a904c1e12411298e1c88a628c1b03a4306542581ba5092bb5c5bd2ed552ce2dd94b2900301744004577892e15daa0fc1bf283d1dd603f8774ab0b0174ac25775856a48b412382eb28fd5c9e0de97c2ae1b17f4a618806ad6f16a4450569180aa48c409656378e3e1da417895b28da31c94368876aabe35cac40a550382424b7291ac5b32469519607b92d28d8b1b14a3254778bc61b32a0ac2e52a054f761e083bf01ad4f46b8697b68c0307a42d88600a587173445b4fa5810e022c2cf4fa19db23e947d052b5a37a11fc7d64e078dee1be408b401d8726021c04480c5018e4f4400e40e781ce028a316c62d087e192a6ddce231b761534703529baf7619428d8c6fd0dea0d5a831c7c50f213e062ad8b489c3f1c2c70f4e318cd61c02710c39703fa50726c0c3a3161135f60f083d68cf35b2433c4ce38b5e569a15ec5010a0a0f52147c2bd0b861c148f0828e8cf3170cbc38030895b18bc11d864c857b0a3c1cc8705057a1d421a0c1cf07a90af61a0828f057a35f42de85c11b02338c33c84ad005a38c26c0c651246233946c08ff30cf13606069902f2ee935f69e7828e9aeb0c7c1ea4c39987236026aac1d3035934de317864c9a0f00c40b296d299c716f4be48678986f4f7471046798cf251fa3afc3a32be24b62147cc370ebe1524be883410e0a34dc74e8ce32a8a526ca598055032e273421f836b26fe17843158d071b2a50e41478d538d7a1a6a671cce3186d35166aa854f0ab634f269bd7d12f7131e61d18c46986f31e41a0875f0a925f4469b8501293630dc0cb859f0b3612bc2f980bf0ef25e5a69bcd9d0ebd31e663c89d5afa246c23afc75f0e0a27544c897269a674a6c0924d09ac6e0f8267ec3112fe926461c98e9c8ebf1d7c5ce97f313aa338c280875f0e0a3a741c9862b0c9a5c0411687010e121cbc462880525b234d43418cfe8ebf5fcc1a097d113aa338c28087051d3a0e4c315899128aa08b467e875f1a8a1a1c6be4cfd9a661a1c67e49918c56192c1a089d50e0a3a741c9870b0e5e233c41b89912fe6338caa2862b088e5154bd9930f095e1a6c35486bd21ba13cc2e380d702c64dfa671c7051d3a0e4c63cc62b2f7e1932623c23320c528de2d2947693ab5fcc31589d519c6193a4eac9d52fe65f4422391b118f2311c51b8e3f1bc634dc11986a70b5e31c63a092b4946f311c28095450c5628dc382864d045a50c4b8094150e121cbc462880518e2354c96c8d089aa71a9c2d796be98e331c46954c47988e31ea63ccc792fe5353621f85030a5d2756bf989d5130e28843148447261e349e35b869a9a0f008403397ed047e3e02637c22d25b130f614c93ac93ab18acbf997d12f022754bf983412fa25e7439e91b1187a108c31584a118f21404bd08d071a5231bc3af4d078e7a341c119875f87464964adf92d904ee0544401869b0b36473c35485c70ebd341e68386a70b5e4b0a63cc44718f130f66778c3d1aea354c11992d90d4e5ada4eac9d50c56193cbf98ce3afa25a424ead7d12fe646c44ea84470c561934987869b0d524374b7f83a319c6349c3418cf899c7173c3478cf498f35f04a2a4c37afa2523a4eac42306825f44bf98c7928de231440288c70e7a46c44ea84a128fe1aa486e85c72f56353445086a719c630dc96c49d590be2014bd489d4aff32014bd449d599c633a42d789d4af03193cb48d1b12d225efab9cc27727595c9e3158a210d6e5ecc34d91db2d0d37f604380890715376e1d195b0941f283cb938dfa941f16b4b9c4991941e0164bc089909b8f371c6fe85b31bb55f2e04597caafef07841c34c478d1e311a63ccc7918855fd61d18372afe718ac4bd979c98e331c496c57f1809201da6a4c5ad0b5e3522bf7c0bb018e0c2abf6c0bd019a0c2abb5c1672ed55fae2f9859cafa70354be957e985be0b9434d57e78c56288435b97e5a9fa1a6abdcc7050ea20e4cbdc57e385be0a52bf0c04b00ed5bee05f96faaf3b18ac32697cd2f391de60688778afbf5e8ca7657c1a61e5f02beed4552fb75f04becd30f2faf18acbe657d381860c2a1a0c705072e3a741cb8705280a0e5c38283410ea15efebd997d32f7d5ee6beb9454ae031bf410f970086830d040fd97b92fa15f4e35d84d328fd0d061cb87052fa60c14ab784010c560d9c1a0833908261c02bebc62b12f65ecabeac1d907a9) (ReplayFast.packedGroup 6 0x15d42dd8903128a3e3438790a9121223141888545100a0c9c32fc441046e24da2fcc70f251913fe49884ff0b920854105890312563e3448485f90c8a491c4a2464586221d042a9870f21524a344628119100a219ca4d92d9123e08b42d684f926f248cc45d86450846187c32789368bf324c410a89031f1a242427f85c9125617e432f85710b76558c3c0465f9f1a24244e4890f00b2244cad98569073a0f8c417880525ba27f42de865e8bf3240c7c689091392243c49885c9125617e40f488f70b7a19ec3c0465f8e06197a3c0c7411262016448989450ae21c3cad385450882246435189368cf73e3448489c92b660e74381890f0cbf311c8f088fc8a8b1524396928d0ae20464a4944ff80b2085449880cb017a019403185ff128a240c2a9870f215227247c688c511862334104890f12122014437889b03d64a3496c860109fe01042a285710a1a04943d687b30f6e1e540378f5111a63caa2a2c06728ea14ee132918c842b14ec10582150a8a24944a88549126242a446191cf118a201439680cb00d2019c032801f0ae215d41b583671496197c2e7875d21ba0e74354835d0dfa19ec49e465f94122b3496c82372f0e2b0a29dc20b042a1514492895112621cb406780cb0be60d9c4a585492152230c8e7870f00d2019c032873d0b9e1d7486e839d0d520d7418691bf00d2019c032918b219a197c29d878092a3152449890a91186473c06780cb0be625442a48931019e032c2f9894b2152230c8e7806900ce01942e7875d21ba46ac8bf839d0d5219741a9867513a525464a580670b9e25443ae49978c6251624bfc01f002615a409849618b7a25561cb93948eab0cbc1b3454592622514bfd85fe842b151406780cb0be624c4034806700ca252c39e87550e162584a3788c3239e24942e7875d237a463486f904b12aa0b6429d865d01fa072409d8215273d25864b087559296082c3aa924715111d5649885cf0ea915162a2894a92db1bfc1c34545803e004c098854512492546c04917e8a8b254455285450ea9259e8d9853723551516498892b0aa61c542a24951819e032c2f9895112ce17fc49889450e2a154c2808119003e004c09594792aa9259e2ff850102322a244b3896d12c20c44b5a4967803e004c9c64951819e032c2f989310232082c00f801312ce4e3428085cf12da0c44b5a895092cf24c44b08951a48e2b42105d801041625844a24605aa8e5eda244c6f90dee05a4a3c83932889082e30287550c0a082c4a88a8884172544302893115a21c9c244872515921bdc1b189d71262172454f85c7019a032c034806700ca259c8699179066227b41e8947912fe082c89a496780ce019429e82512191257e0348065235214f486a4951affe24c2302c489121e25444989813126218142d185bb0b7a23dcb1d891e8c0b1c24498872f118a20644a885c70dee166c0a8895f03d218144b3896d130b0e7cc0649678912254437b85c70b3605444af893103d21814197872d019a032c1b288f728f20f44484839f13d9181649885c70e121cbc4628819100a259c2e786051205259e37b89c1130a60344b6495f92a2171c49887090e5e233c41b83e3150216c42d7895f12ce27044c2c6f7132e0e8c4b64967926225442e787090e5e231440289b50b8e181639386051309257e4a88931150216c42d687090e5e233c41b83e3118a21fc02c85c70df21bdc187839f2a9e04644b68967293614bc24b895f28f227924b3c9ad12cd25b64b6947913e52a0638489310e5e233444d860694bb1be437b859b0e9e0e1a4f6c06900ca434429e919c935316bc45246058dda1bdca3c85bd14125ea48f089a88a8b1cbc466889b0b4a17f20f5c8cd113607ac30244ff81fa13fc2a249ad873a0e7c4f68393070e05440b4930114b925464a887531262122438486f7019e032c487872f11c623341d1889b1212180447b89250be626b4a3c892a92a3254449249978e4e2a3a4a8c9510e4e252a4a8c99712961c24498872d09121cbc466889b1186203c1b286f900d21c94487893d12062544300830f0ec21d9447b954f0232295c484839f2f82468c332919c94af16f4b844a2b82d226ee1c98386932f1224065872d019e17b44a587250e4e0d944a8c06900ce019476490d7235645fc29d893d1206198c93b448992a2252c4cb84892b9e24c4c018925125626b638486f50e5e437446286a910fe357c2508698932f600c4b0d815126112264989803302a12224aac06700ca463419890de891325542dd86ed13d2032c2dd84890dda007cbf64955819e032c4a885f32b9e600c4a589550e521cb403480670ae246348de865d12792556396872b00d2019cb2090dc8913600c39695cf019e032c4a885f30dee166c2dd85bd0912007c009813313fa15c48564951ab9e600c49880cf019628ac4a885ed12aa1c2439788cd113617f42d885af12c12556376956a92a3600c4988a2b2b9e1bb437b8a57150225442de97f292a32a0437b80cb017a007c00981730b361d3c2dd80a10e121c9c39788c510ce25444e089ad12aa55444dd4951861e3cb4aa7822d04665ef44cb812112a12a06384872f119a226c521c5fd0b4a16bc5214a2b8e4a24c42a98a2b150d295eae798030e121bb437c89310196007cb168a8102ea603c4f485c309122974a1f8a56b01f16b42ac92389503))))) (q (q (q (ReplayFast.packedGroup 6 0x42062bd8f0e9e7716fc30781df0a5614140a449e58af612dc60a95a90bad17e623984692101116679d85f913ca11640c3847308d211fc13a909b07de424a79dc5f908e6279423481e501ba47a422c817d0302061c1ee85f71e1a3bf4acf81d91df606f43be860f1e26133429e81f30fba1f649578889027a175407d857902e91df62df877c93cb16fc38389e913c93cde20a844c93cb16fc2fc91e902fa060422c81e50a4a187409a8f3b07d219ec4f28f369e7f08a491d49e58302279423e91149e7716fc0f285250c3a05f409a87070bf211cc8f4818108b2116c202846921423cfc79d50a19e7e443c85682692556440222dc3eb0ea111662fc91e903ca16fc22d83ff071e1164292861d02fa04d42928473030211a479f911488b317e42398187030247a4234845921033bf423f905888b305f40f285bf08b21df630e91cd0a5511660f280dd23d217e42398469030e116c1ff838f072a100c0be807d07ba16fc2fb851d0c1e428486690d302e605e406881b90b3207cc20887d9089a1b4c00c877d0d3618c412d90812136018422c889ca1a711cc56850cd8bf211cc0f2845b08060ffc1ca838f214242e2840c2d905aa420285cc62b21671b4c34d50a185be53f414a8019005e5154226445b8b7e1c1c9f785bf03ca42cc30e85f723d217e4292847308d2061c1ee877d08b63c3413a909288b7037403e847f1e263c1426682cf08b51df6784847f2141116e03081bf0ef9116622c845b16f542ce2fc8473030e06040be91e90b7e183c859852b08d2473482c8efd08fa4172859c1e50e0e16fc0be93ef08020e3c09a817d03ca1c1c2df85f923d206049f7840100aa0e5430783dd0bee42e409594310c9a42cc31485eea16b06fc85a50b381f6041485950b980aa11cc85bc44d005a04aa79fc47b08fe3cfa859c0dd00fa418c02e81bd03e61f743ef92af027a42b429b8459223a444c16780b8a15b3cec87b826f221d418e78a90b908fa42da821d68b0b3d40b629b855e987f122c23445f98b7e07942fc85250c3a01540c0817d01ba47a41ee85f70e0e14344f481350ea240b42459063187e410cac587dd0f2621dc622855f0a6e3cea831c17d244d410e1ee818102fa037478a8c450f2a1f7c0f981bf208642ca816c5bf0e0e487c81649e582fa2792821c3e9244e42d26c5c40d098e1182622c03500dd30fe06e8f3f217200d40de980503e517e62df87071b164fa42a485650ace27a490f8187187e311482185f919e1410e04a85f9185d30fe6c28095187d40b65a2809515e9362e0f280dd23d2061c0c0817d011a0f742df85f70a3a141430e91cd1dfa00d403787950fbe562c0f9954103720522622cc45012a362a7c6c09516092b4600b8ad09ea30c5c1b94d3383be05325f5c08100fe3f724e0c64913812b2607e8ac895a300b42264acd805e00b4bc44ac9837a061c01d8ac39a6607ca552c0f328152a7e024864b04892a3e1cc977e95132fac5f185cd17c1088e11182e704b12a1eac38049018247f2540c25f01a20532023c0470261292e26d841708e1290e1398f029413173c4fecb3703d22b924b3cb43172207a4578484b90961aba35ac4d10d690cde19b896700ba4e724f9c5b90bbe166a4f6c2ef04bd27960c38181213a04d488c49d7824216d4af449d380ae4d3c12349c180ae091a4dac6291442261c94489ad80ae5ab412a823e92ff154ca1d496786660cdc0e4813c92bf1374259488b8baa056c3e2888a92a318c4339494ba38e14a24a2c4d30d761a6249ec74f0a5524de258859892630e5498f492b80ae5f2a48fc54f2f5651ba48cc7172611244e2bd90fe921f073c04380f725612426940825c920700dc07f817f01c2056c831806e91fb08942389707005e0d1412e48f7839614d4be148d3899a42c23d7c0f300c60784941478181120b9c06b4755898e103422f467b89164ec2331c0ff0376056a32fc483096a4fb2115c29504561a62322c5fb0382568227fc10d1f5d085601b87ae8417072c9c941eb893a03cc067c60f22e502f607684d30142006c25940698c561a6a032c6b90da9016635c869a804716ec9674013924a085400989f1126201640118065126213fc4a28059061e004c38e832f019e032c05e806904120d94487913712be259c0f485ed2a9e23dc322811929d5019649884ff00b2008c4a28013042a019c3c08645076e1d548be8331233d01662a989448047004c27f832f00ca0d9c86a401389fe0854009820b0bfe171c3b689310b920cbc02c8913125625fc2b4802312c207aa2a2c0cd25b907ae48f89fd2b990336a9c94c4804724c42e4892b019a032c05e806900ca082448783d129d623dc4fe81e920d214f482140138a9213fc38e832f1262033c06580bd0046004c2b88575128a0c3c85488c5100a15141b2890f2c9e197c0f585bb0b8617b449589190966028481641eb9262553c08c90a9118621bc462887f100a033c065806700c6581c29785010bda24ac39f85c91abe22ec0f591a70a863e4c8bf84c70cc6506a2a2c549128a15d42b884ff0e3a1e042dd867b0a891e0649890a9119a226cc088a428cf7152433d45458e0e15144f489088cf71c1c22089372cb6487c47e44ff89fe171c06580cf0bda085433d89030bfe24c47c68645928a1914484467b89fe171c2ff80cb019e17b410a85490ae2) (ReplayFast.packedGroup 6 0x3df40428ef5108a4afc3e292fd29de3d7c0be88d926d518263298085010e238442287c511e21824773836f02062aa2478c8e11092223c90b853d099a072404480871e66040c2bd8a932b160ea42ed46098ca6238495c84cd0392018403d808705aa289495d80df1e6a23c43044f238ca6022c0438f971e723c247918a251f353c263908ef30c1e491a779c0c9018a17ca512c53d0af65442503c7210e6a021c044967324e61c0c5038ef3121a005401382450112021c1d18a2514393bce00a8027048a02240438ac7141a289611b8a24940f0054013824501123dec0428ef31eb60a7419780c7018a02ec012801504ce09c47b58f8306860c2c7408f23058a3d24a13839902563c224edc9db010e0224b398a071582005401395a693b7276c1b195cfab42055a4edc6bf15aa2b0400a8089004e021c4ed9673140e569e12282371eb62896797836f1ea9276e5608015004e276cad38a252b42281c12283a9046e3d6aad3c3a51f1556860448087071e0e22ac5c089010e3ccc78e8f7f1ef3238499e8aa89ddf3bbc7aa82a11ef1553e439954e8d7f1c9435f9006aac7032406285f4aaab031c0628089010e0cf48dc55518d022b02aa7c0c7002a009c12d8f6f04ce09147ae4d1d87220acc171838b03b2035a5e4cbc91a3a16c45e34bc98b5616945e455478c5600b4146832328b24ed491184df02e212caa3ac08901164ed2a22c28d0722298c162943f81d60282a1dc5b11149505615992bca8170bc434d54059622048456c53f989c64d429f6c21b2f014e7e2ca9204827f03f409f539d846e38029cbc237046631b29c9c6e7064d4e364218874a6ff1c1438382371bed4d3e9a782449f031c0c5be870716ce15645bb84ed1f01212e4258464a67f4cfc3aa5347851a291a99dc79b1e154c7e24f930981da447a982c6212cc14b6e0e497c29aa71bbc6a952b19b5656f46c9528d80964cea93bc239172949162ac8b8ca47704643a5874d0e0e5b1caa152278d861b528dfcae502422d9a7d2c74b0de203247d285eca37b5bb4bc68b90a3571ca41ae51a78c621a6a121c28d0526090a869c6b921a61b524f6c9ed234740f436a518d8c621b2434d5135820e3eba88ec5b524ad4456383839928090d661aa835903ba5e940a4511380324e5a887c34904b143de2729414a1d7139426e9420a1cf076cbfb50df8e4a1b243394021805e009c0108019072636b286bc7070b761d42869d655279a4942866c0fd037a5aea856c5b90b8205d2855c74f0585252e2e1894a81cf011407350a780aa14a2831d23309f24912693c3a9062e0dc229fc6311a4d0a8e83182a30a7d424e0269346a11b041c085859aa103170c297506b8d6e5082834c74d0e9606c2831c1870a7d41860c3817f1fb541766bf8ced0752326282cc5372e4d413e26a846ea093470c1cf92daa0834104138826722d541068a5826b22793fe69ee876c9feb551c4794fe381ee187279dc567248d3c3e787818502fe3fe2787cfe3030e43aa520ca411f8927964f28fb89e1b4e9477ec01b00e92b0e7e4905d030241aa520d069030241624f2d04f0302418229fcff502fe3f7a22cc4750a222f72151c18521cd07c611b8233185904ee06e907121e606ec29f403d807a07c409d84ed14820154095802d276a11320fac25f04b60d14940403d8b7e1c1c90f875103ca037422c81f113ca0f742fb81f50fb61e6c09d8a410a4a18744f48135007a3bf402a84231e1a0fa48ed80dd02562b6c56b802b25b20a54bba880905d651fc34c8ac311262bac30f82a30c8d3c36201812b005648ea77ec7070b7e27a402a93f905be487c9f88294807b00f411980969df700d404b4a418b7e2902444c103027911a63158888827716fc0f281f10a4a18748f38459011a16543be8ae50bbe2bc438a857907ba17dc06e81f50fb61f143ee92af13ca171c02a811923d21c1c2768adf08d227a456d812b01f64b7440191cf100e06fc1d4815b0276418a564c10302b52b0e860914d21e64c1489d49e58b7e07940f8852526321872444d7e9264d1df61cb81b28bf308a414a41f181ba47a422c808d1c4207c401d850d0bee0f7456485f9111207940fa8aef0fba1ec4428877d0aca1a3c56f477d8b7e18743be8f3b1e2922260f283dd0b7e17dc286856724da18743be8d331e2a06ec07f8ac28bf314342fb83dd01ba07c456481e523d2023471084590b7e07d43ee87930f62311442884730d1e2bbc2b3926d0c3a1df42348d3320c5129626e8ff283e347a422c808d1c4207940f884a50b7e00d42fc861d0aca2b7a2fcc3dd0aee07943078f3b0efa41040dd98068aef06f4c0344a583ca12943078f3b21263c342458ade894b16fc30e8f130aca159c28e846917be3c3429e8efb2b3e3bf49bf857721022f820f8c1e5011a388422c81f10efa159c3478aee83e311cc23481e501ba47a40468e2108b201f41ee85bf0bee17e40dd81f10fba1f6c3ec87c50f3622247878f0d006a026404b86a7094a18749bf90ab0a92159c8f390a709922792252c29700b606ec2df860f09ae3cec295949b20921074a778103214e2b9c1b684a509461dec44e820d04f20b2414a908c9e1f0f7406e84590bee47a42fc81bb03e21f6c42a808d1c4211fc787860f1e76424a787d37f1e26479c2668f0f214310342bd84aaa1273c4477d853715c9)) (q (ReplayFast.packedGroup 6 0x11ec779413b8bfe3be430791f70dea3c4c279813b07ea3fa215ccd671f422b7a09dc6f51e2617fc77c82b90e461c848e0811f249a50e40ed81e103be183c30993b715962adc0d6813b045a515451a8aeb15be19fc5764d6795be2bce571854d15c928d622488ef13063fdc51a954113ca14dc1988b12946b3c3c2888475168d11663218d928277047c92685ff1df21bd4789943903b62adc30982b9035a1b5434a86a90e461c848e082770bc207840ef860f09e617dc9db87090e9e2b2c2e38703027648b415a89e908b223bc56e8af12e262b6222cc1ad27b65d84baf875911ce1f444338d671fee0e9422c8b11161e28d45794d6795be2b84571923515c911661d283df161e2c548ec8af282775154224807902750ae6a8982b900320a541c990f08277359c22c813b04d609d47a94459835a4494893905f121a116209dd153229e401425a813a9acf430c4779155225245748a090fb01ca4b2268dc3a52f5932fe65f8d13073e3572662cd1b198a0e7c6b34ab7959617fc77c860f23ee3b9455b4acb8bfe2b2c7938ef49597135c9238f3b2df62b2a793c5ff1df2159c2ff8ef9023e493437a8f132872178439186f70e9e1c0c29491e70d323c9c4f4921f2f3a444cbcf4f2786c247da791c27104e6099c7b34f1d8d4e0aaa78ac4fd0a853c4ebf48f098d7a1b5277cc4d72df617ca77ac7030ea2435c2df920c9de73fdc59183a916193bbe3518d849dcf1a8c5a24ee5872e04ba56ac10301c200d40c08acf012e0a5c99592f4959f040c3ce87990f3e4abc3e187df254a4ca40ac4acb8ace17ca563c97b08912b0eb58856e957b161c252444f803200bc22745ff93e2547c35c90d32caa171c30785fe956b0484b199256951b16d42db8dc294df0e74b2b4a418e1e558251ac0950242063a512c4f90a9e145250fc121223924ee8e49249238523be4778ac2811f51d4047868b127528767fa959c941b0324062808b010e5faa503c26d04ea420a4f1c29d053641c249ac38f1bf9023e044853f011d23ee9278582811f023c064802908e121ce37c86fd0ce11e162d8963886170e541c78090853f0c449e8408f811e021400a8089004e278c439829f058a51d4122429f853e281c05d80c7061609cc13a805b0116021403d80150112009c043823f141a452c8a990f322a240148a2825b06860cf4263840d08fe036c32990c1229a11840e182d50f0921ce1398275053e1c8c50380c7017600540448027010e1cd443988fb061608fc50690f3228a0cf41b7914c91f71c8c1cc80c50176080447d4929aa664132486cfef21c2061482f48fb84e64b64405886b11f60054012812b248e0214043898308fe245cb298569126a24a4aa194c5124521ce43989a3121921ce0638027141a21cc12d429f853e281c1b04a0d818e02ec00a8027061608fc5014a07a4e6055c06280c724e6022404395a1076e46e437e885a940709b413a8273227515fe27e857e940307a4b5249e3811251d456086810a7e2b2a4edc65d1f5126c61cc93f693470224043831b244526860c28ff093073f945204973a552057a4a7ceef129e3bac14c8ef0929f0a6c14e8f56811f51d40474941818e031404883d091c31be4a04488d9f6e190c7e148258be60ebe2dc859e811f023c05d801523f9023e044808711c2250404783c72ce5023e4a088e1011e553c4a795510cb219743a9832f018e021400a8089004e021c4b5825b048a3d4c7b28f311dda3ddc108829d111a3dac1d7882504fd22363a9833f0ece3c6c4468f74929f031c00a8089004e021c55e8acb140649cc50f825b048a08dc96c8f2f1eaa3d4c402836f04d64e824a0c8e1011e031c0628941129e2b2c5678a0324e60f5c50f83a3018e0054013825b048a3dac1338f5a929f2504470808f2a9e197434080c7018a009c5608ac7140249cc1eb8a1d0746096c7b5494191c2023caa780c7002a022401380870636488c12389410cba1a044d0823304b63d4a4a0c015004e0224043831b2446091c52380c701762af44d1823904b60c2c478d1311ea52386047954f2a3e238432e894091c3031c0138261018a02240438f651e62216c37e91b91ed6573c1c6836f13c626c41d28a0c911b021c79881c301163dc420684c70052005429e857b0bb6223495c845f08e611dc2268f6c90b7022c044869e811f031c0628089010e1afc047885b0df21ca48dc485b8c62023c06380270cee443c33b808f0d7e555439a86bf11c2216c5608ad515461a3451a84ed156a17347c948e1811e0e7435f808b010e551447088f10b4225cc37b86fb0dfe19dcaaa873515aa2a3455a8a6f1372260a478c6bf011e3bcc470c08b010e16e42cf86f70df61bfc33b955509da1cd4560868d1469216e35f956290b306040f746098e661142047c6bf2a9e0184045808500f6022404389db140e54c47918f092176182478a8ee51e3a3cac793857b099a103425582d50af60dbc42d885910ba1fc495487ab15520574047800d04fd182650395311e46194c04280250112021c3048ef91e823dfc1b782d511c2211495f87c525fa53bc7b1817d030a4c8478948e181163eac20684c700520054230847308ee11347d146098e42194c0458029002a022404384cd0a7a182479e8f7d06de0b54470846708ca10242398f9f089e551479d894e91c3021c0458f3d0112) (q (ReplayFast.packedGroup 6 0x22c41078fcb0cb61d5c03886b4841f3fd401693b91f8a3efc6998f931f72199402f810d1f6601fc03881c50f521f9c088810f002e3974197834714e6094c3808fbb041e09ac7db8fbd0c56090ca7e4ff5899e132c7fa51238006448c394814ca24704440878e5d0c621c027c9cf93229d19be334866f0e010b36001814c80e30b2401582cd00e209623ddc0f9028303cc89140718f763f340388fc5059a03ec01280031cba0cbc18f91530ca61b243658825022214247d885f51f9650a47e3869502823eea8a9c2cd05923dfe015825a8f770b34164802b04b20b747bf8fc080e30b348a98071059a00b416e87bb1f993dfe7bf82cca2a70b34164914f80560962554caa91f8d38c60a192190ea920963338e3085b71d9c41285090be90b3600f8fb905b63f3400184d9059905060a082d31f7145363b196bca2971da437a86988d670f643a986b295270b6c29e86651525451e3328460a28b0b94969513b81c201ba898c2d7050144a60798078a0ab1f9c539400380063ee48948ee320aa000c895c26b1f7144a6001912784da3ee2892c6951f8d43ce248904e81e303940718fb501de3b8a038cf7f1f81000e0018fb1017e03440388ee323fa00647c9825880e3000c7d880d11f7e43cc1a19586800703c4038800281e302fc06882590032086c8fe90f31dc501c603880bf04aa04dc0788fbd221f09c49c08fb680e302fc068807104b5000e77180d104e609d47db8fbf1f7a561ca8a8343067a3ec40018fb52a1e0abc29f45d98a66234c2ec888f1091434e2df852e8cdb124490740cb80163eec23386532a39000e77180e11f8206e406880cb018a39748698fcd224609cc7db8fbf0436561ca8d866d068a0cec19786530cce3f14380847f221e3f2c0ed8fb329c24a9494e87c1242e3f0c42687951f4601bc284800308c2131ca735123a1f63b8a88ec2751dc5434e77190d321f709d47de50d39dc6038487d8fb303b63f2c26890d31f8206e406880cb018a016c72e82731f6e3efc10d9587221e546c197834506763f143348701022a3e8c7e1931d253a5f143c7466d81a219b4a8a510f81c206e423f853d099a000416e82cf1f9a1b4c7de50fba1a63b8c8878fc5099e447487d510f9dc6443c88ec21b21e5443e08190d31dc643ec2658fc721e6105c0dc80d301a23b8cac3832f253a3f0c245921aa1f7040c03f81b901a21e92869cee305ae0b741688fbb1f823ef486990f384e63eda870c32f04b1434e97283c529f9430e2749334a09b47f4771488d83c23eaa3ddc66d1e4d050616582d71f7a3f3407c84d9266903c607882e104b647f47d8804b1f86194c0778fb501e20cbc5528fc9090201e42498fc50a6e050490c84628ee3102c25440ef9f7e1eec7d880ef1f8a41748268fc1011e018c9a591ff23d23edc446801904e23ef4170915b0da62a94a15825b068a3f347e48fcb0ee24efc29b87571c391eee82e8f930f7542ee17793f881df03bc83cc49300f13bf62498efd23d541767dc826b20ab3dec7de504d9f7e0bb419e914723fd1f8e32982e71f7602041708fbd05de3f3402e82c92a2e227445887d90d66035406887530eae3f2c2f985f70c263ed41ef81f28013072402e8331000e4aec96587e3001a094a003c00700124bba808c2c905c20b8c7dc8fc104260cc4549c2530f7a2a4a802c1bd037e3ec41a68fc09ff717dc0f94ff59f8e292c7e24ff187de4dea412c1e10ece1a5441285f49fdf018c07880d69fd306fc167889c9fcb020416a92ba859b0b341698fbd26723eea7d5c4d90ece183c2f94fa9882e47927d1d32529b93e7e7db82711f793df62668f7d1f953a060e98e809f370fec7df4f979f8e1a547dd4f9386863efa530c2d714c13dfe19e8fbe9efb131c7e3808b0f5d3dee13393491f6d3dd6a42980c9ee30e6404d81b69edb56c4a6596ae9ecf2c047b2c6a716bd315e35286a318ad3d7e3518af69eb735c42ac8d5885470a8c82a4f59a0ba34d41cf8cdc9eaf336c6bd839f1a613d567a98c97075233aa7a9c3a50746321a7a4d05d074a0e8c6444f4795965c3c5a14c9badfe2bba565cacb163d30e664d8c3899d3472466d4c95992a0ea46744d81872236027a2d5db16e52b5e57c812115ad3d0e2de97b09e631024a6a4e5389c65e04336802f08e10c1e79883051ca60c1c1828aa50e060dac03c93491d8a13b47958e96828306f429b81409e6309cc79882af0dde42ca7a0c04d02653ce642a84a89e6b015c2284f3380aa04ca798c3050e06580a797d20f0d313cae7c087050e063cac9bf854f046e38da795c7050e061c1c2a5855327393c9e27184709e47153c6cf4e538e060dac7294f0f8b623fea77ac72112a31adc4a84ef3801e117a778cef104da099c7ac4ef1a27a09cc7b44ee5a07a088c29f4d81a44607641c24d679ace3bc41358eec9acf09b413a9010823f17fc381811f23de3be2642c1db0b1205da565cd8116152ade8958f46946b5c041204a07954a04ea501c0ed22e523c6478912304da3d0a478c27304ce3d122f8c3a3074a3212252c5f1141a035a08fc11f248e17fc3078ef8857354bc503826b1e0504ee7918a0311e1047e56584d7249a17fc37b86f90dea1c84391811f1df23c4c9db84f30c26183ca1c81e103b6178409d869f071a1294259802d0036544c83c81ad00ea0ae44c188ef2ec2) (ReplayFast.packedGroup 6 0xd1a13fc4dd273d083e26e820b8b2a12ca065c0071f96002c0a08fb30d6a3f1402f8fb100e203ec00f80250056000ca1584d71f6a035c0de80f31dc6032c29b8fc90c1e17b42ca8fc701061e92065c0071f9605047d986b51f8a017c7d8807101f6211c000808308f23f1c7e1859523cd002e00f80250006036494140078056001c7dc80cb05da43840038fb901960bb402f8fb103961ad47e2853d02823ecc08a811300e203ec0158e5d04161f04426820f25960204041800b1f763f1c233865304c21a5c1a78700841f00ac13f40cb800e3ee40158fc1041e032c0788fbd05c209fe166865304b5032e7e080cb0d6a3f1407d805f1f62083c10587c1109a4abc0038fb9039614f40a08fb302260174038802b25963f940058fbb08ce0b9c32981e704c23f341ab87270eae2a42065c6b51f8a03ec02f8fb1041e082c3e0884d255e001c7dc81cb0a7a0174038827f25963f94065427f82823ecc08a8e5d01e23ef417081f50ca60b32107c0071f72175c7de80f1065e017c7d881cb005609743f18258800f017c7d8800706620b6c7e0400784d63ef435a8fc5041e3f34332827f00be3ec40e5853d00e203ec166800725950b6e1358fbd0d6a3f141078fcd0cca09fc2e38003065e3efc1f783d92caa0da213fc6b51f8a017c7d880fb05be0b8c7dd8fc106621ef4105420f83ce09ac7de82e5041e017c7d881cb0d6a3f1429e807101f6211a0f3c08101063e5a0a0c14109c63f3400f802500060b940f380f901ad079e27184d91f9905062718fcd09b23ef4078805f1f62070c038807f00ba15043d5889102823ee40f38fbf06623f04197827f09c63f340a8802d002e007c012800305b63f2c2fa83ad0d6a3f1402f8fb10a7a070c01687530bb615e42bd84b31f8d17d635a8fc500be3ec4001815109c63f347de827f03ce0cbc0a08fb906623f047df82db1f9614f407881c300e201fc02e85410f5622443d187c501f617d43a985db0af644922fac00307b61a541b68aa885b7009400f802d002e1d9c9bd83db07d25b2416d838a8a83017c7d881411f72079c1988fc1065e3ef413f84e31f9a054435a8fc5005a005c00f8025000613342638fcb1f8e1d9c34a83ad87b65b248dc41e79f7a09fc0a08fb90d6a3f140f38fc1075a3df445743ad9f7a079c7e080f109c63f3402f8fb1038601fc35a8fc500e203ec00192cb0a7a14dc7e58fab1f91079e13f80f109c63f340a08fb900be3ec40e1807f0d6a3f1402e8071003e009400185410f461ea490587bb10aa209c29e85371f763f2c7e481e701ae1a547e3840d095615e49a685ed0ea618441d683df1f69150600f80250006131406b80f3115d09fe07884e31f9a05047dc805f1f62070c35a8fc501f6000c06a82f105d63f047dd833106de09fc3dd815f099a15e47e586cf0be9138e0a08fb90f92138c06a86b51f8a05047dc866500be3ec40e180fb00060b7c1718fbb1f82084c808836f06622a4c29b88e51f963f243f087c521b2057a271c6b51f8a05047dc866500be3ec407d801f004a000c271854101b203c416680d71f7a0cc426b84d31f823efc7e58fc707de4e1c7bc454182823ee42a087c984d63ef22a0c05f1f6205047dc85411f7e0cc47e086b51f8a133c0e1807100fe01743d488b109c619940018aae8a831ad47e284cf00be3ec40e1807100fe03ec40044e38d6a3f1426781411f72199402f8fb1038601fc03880fb065e2004166c6b51f8a017c7d880fb003e009400180d901ae135c2698fcb28523f1a0a0c02b09c6050407885411f790506271814100561f2417382ed05c23eec7e08fbd059a1eea3e4c4e31efd050635a8fc5003e009400184c5099e13347e68fcb05de4c9c0a080d68f771ad47e2805f1f6201fc0e180fb00e24b2c29b8fc90a7a3f2c02e87a9104e1e8c3e293d706de4dcc0be941f07ba1f247da44e382a21ad402f801f004a000c3f382ef09c613143dd44e380be1ad40a887e705de083c7d881c300fe3f1402e807101f6007c01280030172485c271820b1f9613943ddc7bb01ad1f9e70388730ce21bec08b46b58fe23ee4012805f1f621ad41988fc10fce3b8c44780031ef623447de4f7b8fce22be1348ee2911f0b8c1348fbc8fe31f9c77186b5065e00ac97590fa8fcf00b48f247cb80be3ec400f802500064f3407c8fc1266a0cc47dc46b589aa00b490d84931dc643ec02f8fb101f61ad417282e105c60b7c7e68fb91f823eec32d8a730fce1efca0947bd8f7a29ca35ac025000623422ebc2e109c700ac8704347a5960b36197825c84ff1f2c41387f104260cc413f82f726e5094e134904c80bf017c1668fbd05c23ee47bd8252859b09ac7dc8fbf06860b32121c6531495017e012805f1f26090c7dc405f8186017c7e08f931f7209b477192971f7d094e1368ee283cf131427184e509be3f147e590a11f8d017e7c98fb900be04347d9807f00e207140f3820f04a6131427184e509be1eac7e28fcb1f8e217485042539f263ee40128243800609ac1368fbd1fde3b8a107c01f004a000c06c92d283cf04347d981c51f263ee403880fb003e00940018fcd041e036406b84d509ae3f147e586650eae079c45786b483cf135c7e584d31f8e15ec05792a9111e056c2eb817d0bee079c90e8fb4841f3f34891810d1f6601fc03881c51f263ee402f8ff50f52)))) (q (q (ReplayFast.packedGroup 6 0x3fc697697b68baf0e542eb4fe59aba04845ec4fcd9f96035c2f48ff89f97179c36642ad812a16dc8ea82ac9f931b24a10432587265ff2087c10f064915ce2b884ed0ae53f1e7e385552eb53f1e5a3854f16913f16ad796ef16d51fae04087ea9f87186c96240f581ea08227e0c0550a4a48c40984fbfa2d20dbc8ba4fbd85da09827ddc56723ed3dfe7bf876c9f73498c1994fb78e820c5c45d46d98c3e1b64aad869a9f6b49e4a374fb38b5a57aa7d8c55d28dd3eae28097149f47154c8544f9f87461d727cdc5c3036e06b41c982bc9f2f48fc0774f93a6ce1a7a18fc1bd03dd0c7637e831f063a5b8a7bfc3ff07fa43dc3b54f7da4fa239c40c887f2e760dca7bdd0951e2209a48444f7982e605e40ed85989e8f500490d4f3795da04845b74efd81d20292771c5b52b7539763158e11af9e193243bc6b92af9032e15780ca88cf133429e8466815f157c43a887710861f7422f80b7015e07ba706c4cd0bf614cc22f938d0abd351e1cf83a91a8d35d62418645259a44ea10ac0ff0429355626494f2992306cc02681b097c3014c02781b496430e441469547279e5882565c39521ad2abe0838174955301349ac4a938d1636d253cc967040a44da53acc81192129ce35386a318cd265e6e986a718d5249634f88e589be3fca458d4891c7d22be2f08f42911f0e0455d48278e82511a400c5eb03c22052162c28d07220b123f8d7d728a91f9e835853f23e6446a3f1c6b7132d1f8635e92d28f973844387870d14ea383453c95f08f930e640d847bfab1e0e123dec5b517c11eee016801b02551eae9228b6e8f4b022c26e95008c6718cc5c78b710a962df2360c0e125391ad60ed970a8d670c6c6ba46338c665c8c5b546338ab256b22facb5716ba15645b145dbaf321a6a2ebc30507f915061cb838f02e5139e391959f06ad138ea3f8f370d31118635380950b6e58f21d6c2a726ca0c9a1adc6f528e50d5690996a685b70e4c16d4351852610f49f3434f844647cc33a4347866a14d445b434582064e2a1a1c3a52b610b9e2a782e68663028c0d642e789f210bc2d9851285b751e4bab90e72dad0b360f085f284ff0a3434f42538726241a124c73f2de1082e37e86f506a9079e178950482cf03ac1ad414181ca05020a1cacb1e8e0e941d48b2081df0e5c200406383b23552001c0631dc643ec07c800280e3184413f405f88e6483a003c653209d000e00180632239000e7de80030ca601c2001c0631dc6000c03391268007023c0318ee3000e000c72e826d04e63ee47db8fbf266a4b9410d83450686131419d805f1f463f0c26a941b1f8901c60318ee304da09cc7dc951b1f6d018e0018063011e01c47e680ef01e6050c7de82e50d82035a0a1c0f3221d03be077905c81e3012c8fe40ef80e23f34bcc801901e647f2065c049261d01c603886530cb23f140798efc80e34174065893f225201c47e284cf23d23f0c23b840908c221340798061011e03bc7da80032a3a3eec16b8143200a1eac07890c31f79050e81e94b11f3d032e0388fc5099e47a47e184770812118495c80610d52023c0778fb500c6001c00186750196012410d80310c6619c41a887291f624b941119291037a3ef47dd8fc101e23f92065c6a900e2032c33a414185a24aea065d12901e6023c00190c31f3d01c6079907880bf3ec404780f11f7a000c035805f11a23f1423f80e11f6a036403893f304123f2c29e892509ce2d22038c0f11f7a03847cd8fb480bf3b8c0788fbd05c2449a00fc47f29a9002e0e0950c801303e48a24007805a1ad47e281411f66001c26284cd098e3f2c1058fc6800f001c7e5800902823ecc00f82cd019644aa004c00b01963ee435a8fc500be3ec4038814302ce3f34332800904923f020a1c0d50016032c7dc80071f961ad47e2805f1f6203ec05580f11f7a1f2c17282df02863f347dd87bf0cca41520b3c00b01963ee402f8fb100e203ec17882eb1f823eec0e483312681002e0658fb9000e3f2c35a8fc500be3ec400185371f92059c078800b1f7a035430787cb05ca0b7c2f68fcd1f761994539957f05b5059e35a8fc500be3ec429b8fc9000e3f2c0a08fb3003e00940f381bd03923ed47e0942b0c22030406a935f240a0efc0b3820683cf032c7dc82e71f82079c124c2e30f91079e12481e704a63f32124c05f1f62032c7dc82491f7e0cbc1738fc10d6a3f140038fcb00ba01c400187ab105619741358fbd1fe20fbc3598fcc85cf017c7d880cb1f720cc4124c24901963ee40038fcb02823ecc00f826b059b4d547de42538d6a3f140658fb90cca1aa40038fcb02823ecc00f802500060204041893f1f763f1c26e859501ae4d3434b95f6849309247de80c101963ee400b82528493032c7dc86b51f8a017c7d8805d00e20b9416f8fcd1f761994040824914e5032e06582cd05c23ef4078805f1f620bb47e081c90fc50b360038fcb01960b9c7dd808100e20b847de80f100be3ec402e82ed1f8207243d5885d05b622743ec80d500060b347da83df03923fec2f642db82823ecc35a8fc50af216549128fc6859b032c1738fbb010201c41708fbd01e2017c7d8805d05da3f040e487ab10ba03540038fcb02823ecc35a8fc5059a14dc7e4861104fe48147e3857924490b3606582e11f7a03c402f8fb105da3f040e482e71f76020403880fb0056) (ReplayFast.packedGroup 6 0x15420896c912be0e4c0b4952d0452453a4afc57525fa178c1028e9115be257c59952418dae16ec28094e723d65d5c2cf85df02e215d4444476580264d9a114c0132da60e2c3b282289b53004c2ef955327161efa6cdcec923d614f49078ec2945b1524a4d8d4492bf07a45a647bf8bbe1da236bc73f0d721efc6d285e31a7e1d1436b874300ca17fc1798da91b36154ca2b9239106e171cb1883e08f7f1ae492086f50df2539c4af80d101aa0f2414894f5005a1efa4afc0130e7e28b44af876f0bca50e24afc01326961cfca738a2d12bd4d2e92086f512894906a7386c728ee004c39f8a2d29ce512c4afc3cb286d1d8631a895e8bc7539c1db944b002654043b085e30bca539c1db95a1071e1be49a5829101ae07fc9204761aa02539ca2786f90dea1d8491595058d6a1a62a27d44f29cd5406a7383b70fdd53ceb5c86f7076e1dbc1c795930b721a542cc54e78e822c8a1a0c341036d53861c081769d030fcc74054dd872e5dfaa61c6a328c153061168fb49f5b0fd4a47453ba2ca14ec7d65083a1063c141329070a97b393405154a38b721d42a49c5bb2925431e13290c6a90b2adc0c38d66a8fb0e4ca6054798af212caa35c57902b506c60d895130359518e1cc82c0a8c31cfcb5b54298aa62262926c0ab00dd18f631e9520802749342768012a84f07040f7541f8a4a33927b9c26f1ee5504e0fd976ca8230a4c1c5540980aa5b92a01d47d2901390638083830bf136dea018e410d1a36daa01c6870d0236ca439c6fd0df21bfc33b970310e5500634c869f05d617e29fcd62b06521b8c37495e0a7ef491c37a864ea7e7170c29853db8c5e086c3264c59878e512a494cc5918c6153c62e490d921a24a27ecc0872b8d2436486818702fe3f629ebc09500054f463b483da9acb2f3c0a98d3e9ab735146b2854d1ab53f9e03e80831fcd4ee62c884dd08394e860a9971ca73f0e441c24e318a7a38c29cec08100fa020c81151fd8b7e14c2677d1c70a5d2a7e1b78cee887314440218438950f1c04334c5090a0e00c2333c04923fa0304a8a91e9043619a43338a9e8cd319a4543804923fa03049ce95148cd301248fe80c12a2a47a410d8669153d4e7610d93bf04894e2e3b68ff90c394e1e13f84df28b14dfe0278244a1d31a8ca2950bd84260b4c14050b58c6e0a2c34d50afa15e070c0de81c921d142be85781bb038a42f2857d0b5215d4dee1c89373851a0b0a9b5c5b5024256323dfc7bf07194d960b893638a12045a9adc0892b2d4d6629a8466979b36246e1842d1bb92f065e08baf17994d36b368e38a6970edc9a0c38f070947468e491d12bfd4ce639e94a2a66b16dc2d98bdca667012c22850958b6e2d5a847c003211e0a6c84a46a18c6a12c43505329895e4ca24f1c9e300054cae37d8698a65316e42ee859ca1eb43d40d65327835a06dc2de97d4a1eb43d40bd52fdad962d4a97ad62b06514bbe040807d2041063eb4e818ea5234a44256843c990b0a340344135957604d4642852aa5db1be437e867298ab31546ef86a718e9315635286a318a943ae87585eca5a70e645774fb99f720f8a277c6b92ca90dce40c887f06e61ba42774817873e205c4c252cd95c21a8c5754cff9a3633fa5f3c68517cd29ae31587008b970e7c18b91c928c6419c46288cf038203f4b938819106e4abc8e18f5107c21f7404082cb02fe29ac0728f4f0b9607ba965d3b500d24b2626f84b2a5530e7c18b832910062014407882f25c14a9e17883d6a5234a4432552a584ee469a94ec02d003604ca94bc2770a7d4a46a36823d0ca149e625696e297b32f643ee4f7d82a616ac7be4bc1975e2f025ecd2af08cd2ebe93c8bd907522eba941c12116d13f8e7f182010c3949f65b8812115dd1b761d1873d11aa499c96386dd2fe949e61d1839f177d49ae0f497b6a4c7473ca844ff19fe251ba82ad0552b39498656d81211649493eae187d285b30b6416a916884c3470413082ef00d1492619c83d2a48b05fcbdb522daa720caa7abce032c96307a7aacf551ead3c9e8358f270d31150e27e85d10a8548961d4875ca42752247194859837621627fcc0f71ff1240e0dd89029aeb00e46ba520b8e2a599a8add15b102948162da9460a3ff131caba511d892244727fdc5bf1ff5280e3058a02a1bf18c486f49c184422702622c0db18893e96182936291a703147d247818a66234a331c17f0cc5019e03387809c3f1d4c70f401d8052007261bc72d186d47ae2dd946aa3cb12744e64beb80fa2faa0bdc1d702f54756abc9794a36f03f49994d078726341a882c5b5220945763529590a2b75044b9551538b5a49828a7c5c32c31007600a801c986f1c2c61b5145872a5ef27e3cfc72eb144ae2f4935aa24f16d4b1d51258b7a590a891c40f083214ba88ec4d51f8542ae1208245043a42aa887c48b273543ee07491b68d6b165435a50f780a649aa42cc0dd10b12226095812f00aa52ca233c1c31111093e29e824f04a2119a127c24f2b093bee14d8efaa1c30764a744f3188ee3cc286cc2ed04bd430e20792a69e1f07a478750a18b9e5c3283cc813066541762e79010a0ab530c30045938dfe1bdcb5c8593245534de12d951b1a6d19d661f867491332264854504d8e4257949e38a2105de561a808c1e914394016a0189309ff7159c2954ff989b2079a7fac7072979)) (q (ReplayFast.packedGroup 6 0x2b462ff90ea80272b44009534b8e3e1ae4a25965503c2547ca25874505d21dda99ec4fd12e54cde35c944b0fde1be437a9505070d4bf649892070fdd4ace2ef87eea1d74acc5a9480193be200487548998aa62262959c68b169d36c63428db098b31c9c62c418b8316160a956c39d27591d86a2587690ec21d12895d12b0ed142368468888a547008c5a55291978616c467c5279978616ac67b4941877a25047de43418bca1db20dac341036949061ea877ca47f5a2ca9b522398fa596c61751cbad1647aa718c1cb01fa38c28e3c1d92da9453e38f944a97d3048456f4bdf97d2153c5ef514b8bbe53ca677c0eb0149004e0098ceea28f004c9ad4fd980263f62543c013150d19a60098668a257004c9c550f7802643da870c0132521424e00992789ff3004c7fc5069802643827e6c0131f993dfe0098f7e9f27004c7c9435180260d4218ec01306391e9600987a49f2f004c7cb47e180261f827f1c013256524ae009892a8013004c00441e78026079a68ec0131a393f3e00994be9f93004ca3644a580261292234c01308d1252e009894a9b5b004c6d64fbd80264f72770c01328c9243e009890e8d8b004c3624d078026341a33cc0130cf13b7e00997ca8767004c1d94d958026365276ec0132f353b6e00996c89daf004cb694ecf80264d4a764c013229d10f6009843c937f004c4df4ec380264ab275ec01329d13ac600994f89d5f004ca834ea1802650aa74cc01327913a4600993cc9d13004c9aa4e7d802648fa06bc01301ad00c600980309cf3004c8e34e498026472a6d4c6b9051a36a26d9c6b928b20a3437e86f527ca488c35a87689b531d143b44da18d4a368244cc5c91131368611c936a9b3721ac5124d4d80260e5c2de86b92a3e1d4437686ef1f96512c3b4869927ba16540fd90692826424c3be4a6b872e16f4535875085cf0b9c69c4d3d8d721fbc3b486f70dea1c9c2cd94d100b12f8e2da85b317b529ae00995530bbe1bc437688af28cd0b9e1738d3c8bc71ae42ef87bf0bc61fbc37b872700b253444f946418b6a16b45f1463da81e167231dc70f09f20c5c31e863b0c82559a4b9c2370c420c3cb3095dc926f128483548dfab7a36aa3dec5a70f7922b62a78ca08eef004ca1c476185d208ac3638f3e8e8b4f943b080588daf1ae4366c6cd00c91b3e00986b900ca547c8a58699279a1bd4a2546cd80261c9c7e793cd0ed11b262a78cf48d7f1afc8f98fc88d8f1bdc20e93b90d990e0e1c8940281b31cf406c8b5486fb029c46f804f0ca10dee2a78da284631d143a1925d106e515a06cc5ff01b1063e1c9953e81b30364315818f0d7225eca3f40d9831e0e0c6ce856d01b204642248ed72d46057e6cb97431b6503661c1818f0dae539c39f80d90e9e11240af85890b0e15b46ce96ab1dba3b5c20586b920d64f9477093b72382132c76d8ead09564cdc8a3415f8706063c6ce80d929ce58a44ef818f0dae11241c187410e7e1ae43b4914b0ada1bd4a56858f1cf23b5c76f8ee100b23b6c74484d12382102407f81c71d5a451c99e815e81b30e0c0c78d9d0706063ca73837b0ada39e4724875128d2036440a83790a7d036635c8ee12a3e1b5c2f485e7031e539c39e93b71db6133c1188019006603649f28eb100b2165416b86fd08920e3474486b11dae0f1c7de80ff115a10243bb8eac81b3004c26780610e821cfc148837d06f2035c7448ecf01b201fc0e280ff05ba25cc05c4231831e539c1c993bd046218dc12382371d4108c600986b91dc2133c030818f29ce0e4c9de951f00b20a4c148837d06f2112412380d71d123b3c76b8ea101b201fc0e280ff05ba010c204823125450dee36b94e70d721dbc3b486f70dda166c1bd87508d43004c334893700610e0e36b83830bc716e42ef86fb0dea166434887be87071b5ca7385b90bbe1ae43b780590f7e0de4aea418f8bfe063a16ac3932919063e36b818f293615d4a7386d705aa178cb3e85010b76063c297844700a20b142ef962906ca2bd43508e9885ab004c36b85010b76063c297949b2a8a1c1c2f194e70e7e0e0c363862b1a9a5b24380928b0e4e1c7c2ba85f70bbe27cc3a891eb2256567c1be837b095e0d940348eaf1d863af473e8ec90d9e020416a8061039a366c26680d701b25c7a363d4e70dae1c1c28085bb031e14bca4d9469089a104420a91eb0b3e177c2ba871f0d8e39049f246a184722d3a1c1c0130e4a18c4364870106420c8cb6497cb0d420e0c2cf495fa4ba18043b2c39d0b8e1fba114c62b00b1063e36b895f1b4204642f194e7045214943b28a6b00a6013432882c515ea1d143a1818e94d7178c36b895f1b421d94a73871f0232140438387450e8629ac380812b02e252043158af5031f2ccc56f8b4f168a2d3404a823903d2063a535c32302551d96009895f0dae1c7caa285010e0e539ca9b812702521d9438084b12d911d96aa287648453004c36b85bb0a021c1ca73852900aa29ac1c981692a5a54dc8a78411064208a2535c6d70b761404294805529ce257c38f8a6b0b3e05c44444a6b802616ec28085292a8a1c1c20896c914d65a2a6d0c71f0b76159c6d4495f82321b5c2dd85010bc6539c3a287432482483c4af85df2e9227cc89596292b3e3f8c2a483651d863b2473e853d2b9236824afc01324821b5c2dd95450a021c1ca7385750a52) (q (ReplayFast.packedGroup 6 0x1adc08145478e0e39e47e741038e52401c47181030e52124424594b30fcd0f3627484f101ad04debd088e68207238c27481370b8e2a2447187290e5a0cbc2a386330ae20f3437e834b06760d2486a88150be607540ed91190206467c86a81c9102a1b0433886a90da64374bc88a928d8344dc86a849309163e4436091a4879b2a24396854704ae04dc4718729011e13c41e680d703be4c0a2a3c72912a10f3616681e1079a035a09bc8e309d204da1a6c3c3173d04de47184f113be2984544872d0ae218cc394836b0e5e230c43786310a7e1adc83589510fce019c3388fa9091646945d881370dfe0d247a191b514f104de7c887290ce211540dc82571d8a277c197870109ee474c88c8137069a5de486a913702061b0209bc9df14c21ca41ab91b5026e151c5204bb1a8b2591a5cfc3c501ad2d2e3458c7694c31c2c5304a938d1635ea544c4ed11c529863878a418d163872518c8ad1d9d28be2f98a2d83b6167a512c2c126fe0b0a4e2c4eb01ad2466183877891c71a2c3478b4e915b429c2954899a1ee14ba448c4d51e8d209e0f080d6902f598ca7547f38b4a22623dec12721ed0ab635382ac8f1b16ac9d047898b6a1e2236cc5b50b4e304a320d2d929964be231dc5dd095e1662313d59f06b917561e3947c8a7313e4090922d0a2910c62e7855321b910964bf8c0a86f73b74380437387225a32173c11921010936179974c8307203cb6e413987524b0c2e6815306e6239a09ac5a709f65c8496e4011849a004409a89191526060c09c8b23169e152417393532936200cb4442e796960ea406c8f7d0ba23bbc68d424d80221a2c5f24139a8de2314461881915be09341d48f5126a6054c09c8cfe849b51bc466889b1186473c46280d919f6093467c92912cde30bc5658cf7258652741ce81e5126109361268acb244509362df946f118a1c1c06c92792cde487c617418383061a2c46f4183952624643888135002251bc46288c31032473c4078183049a0ea418b94c72dfe419c1998d2705ce189c1bd86410b6236421bdc21309a21c4406c88272cde1a8c53086211f6e14e46c242e7a8de231440c8d2704ee22fc0a98151062e230c407871107520ccca6396ff09a2419c0e585c7239e17dc173837b0b72166c27b86d91f6d0dee06c87bd1b1e59bc31d90bd0baa22443f942e7900a605c6c9424d802204d448c8a93030651bc4628805302e33ca0c1d46f118a2f945e183a92dfe1aa4bdc8bdd01b22e7c5f1966e826b00445688c8d03062c345498135049a29046a0868b17ca36ac0f48424849b51bc471824d118a230c467881926a620dc7a88a8902a634fc9358da4826b2c343888ad1191a0b9c2a4837b026a350c5e784310b8e3df44038d3f11ce28b44029688886316fc06c861d1a7227143518d1b1a7d04d62a4868b0b7e2f9421281e50c3a171c09a8f7d1b4e14048214425902e4d5467f437b8b7e036467d8ce117860dec0f2861d0b8e33c440386a30b6e1e321bdccfb143a10942e391cb24f10b9ea3788c51186206459193531ea23594a3788c510323d4446193531fe2054c5a541838022060c173837b15a2323445688df1a8a03645128d830d464cd42184a2581b2153c2da8eef0861237e7918d92915b03645ee8be5179e2f6c5f186a3086322948f188e705e64994aff442581b23634996437b83062b4419ac37b1b310b9e0c188ad193d09366708bc32c1a33e20c1c011049a2b443888c8d16aa51bc47196ff118a230c46784d11032219c407883716460c5c45f8d27066a0ccc03f810305a62cccb0592f915be2d1c7a7818302fe2892126cad11952329463e8bb1193e1c2c2da8c9d104d00461738a5b002104e61d4946f118a20647da965b275a08b409c8c4080230044126868b25610936008824d084a10c4345946f1186473c313cdab244a367a218c2e700220934212871119f633e42188627073a237a313c931244510c667c8cf303ca4b7c2e78cf4884b2b446da8daf046e3cb2126c01105ce2b4406c8ca9194a327c6538ca328de16b4462824d073a59bc612893103ca1c2c6518c9f25be173c650424d95a24d9c654401185ce0e5c2e0927f12322a4c69d868b002104e613b8fa48023364c7918685146228bc1d483170e220364a379527118a230c4078d870666367c2d9824d09f2247c09c88bb0862109431380109a771a2c67d4a9395a22a4a48cc68b19490b9e5868b2315a2323417386c9166605f45a78ff1222a2bd45a48239123214d4b894a4199f2237e4bf8cf48d932b445aa42e7961a2b44646817d14821b24173868b1b26350c46f8ff085cf1b245868a41169e368c69d8d450e221cbc462886705cd3fc618b91c9298e47447f89067118a233c2688819106e349cbfa92f9059643aa6d1c5c11f8e531c7f885c703ca15cc30e46c9961a33ec67986c91b1b1a8c67846c98d921c4406c94470b6633c2520cad11b6a366452086a31b1929066d180d91482363264ec6a319394d9e651897f19414d4e1d491cf258e22dc2e393531ea14d6e2e6956ca6ab287440b85c726a7054401152a5a54a4eb2875c0e50ee9346e0a985ab1a3540ae11196869a8f07f40774d1b91aa4b1c45f4cffac36369a3dec7bd19fe2f725efcbdf17b933fe2da85ab1b1d323667f8c8d19fe351c67046cb8d9640ac26d942099ff33fc1cf8d1b1951) (ReplayFast.packedGroup 6 0x49c7e44cf18b6a33c25f2cbe517dd350e575961d1679197e06d865e82d700940b540118e5a00424a0c3b7128135061ca9412934f269c6db45438e2a150a69fc0db1df534ee0ec94e085ab16f416a4d3995a236d269bc07f1fcd093e266824e868f1c541a34ad5838a2b5255ac5b515692496492869a89cf0d7c27343e58b620f9268ec0851a392b3e0e28ace8cbf00fc32f488b838e222a68dc037236d344e1708d3686a302241a84cff81ca3fa22ecc4cd0bb12ff6352971688d351d42344bf997fa15645fc4cfb964a153c5934cf9885248d48c48e0a866b0cd42aa855b1bd90f261e583c91d611df60fe85c11c42041c3be4cf5ae7e2e2a520c0bf14810be60b482f899e700bc20c8e4899e316cc5704c018232524a5f2c5a517e12a366008a8d17c930f61878c3c996f1c3c3888cc0996b2bac2db8b5e8ed33a443b44a89ac262a22658d2d92c9e321a651cb730ab2385a143c39519463e920b5c391005a005c6d68ed7050e05ac06b4cab9e923d62439c6f310e5279633e8b789343279483089a121c532a68ee8dc10b5237c2653d72d2e5d30065468c00979f1a2c5e7432386464d9264ecc9d196216cc65b4c9d8b5e16b46554c8d86ce0ff24fbc9f7161d31f61878121085e4bd2621c6a725d1310665182c0987b16d4090953a979b10a45e64c3781d20b0a612c47b1f292f9e07682c297c75bec1ed4ba79006203c91b49ad996a16a46554899aa0604846cd880a8f7b08cc79646cd8ab62db2339cc251859019e36b80668c5f1c143248ca68bb7023c36644318b8248f21dcd77328310d2e334859882070fa43a84067820613b4033810307720d2c64685bf0862023c2568e790c5a3b74a6c4431802e111c2ed8c9c8697040c3968067051e0ee42df843106961cf431784230ca250c42ed462f8d1e2f9c31784c3188518be3428d888bb718b4382808f0c961bec37a8898886318b43948987144218a44d643b9991a019c4c386291952103c35b93be869313cc27593f484ab54742ed41038692019c382808f0c5e33c4081844128e618b437d86f50f7a4202081ccf10c5e040c39680670692023c18e87ab27ce11142b883b906d6095425693cf2db229e4a7e917d04d6465212ad3e7084618aca18979d261e0954a78869b14ae23921dcd3e70c561c1404783971e261d442de83b909d20f347f981f712625e7212acc370f562e9c39788c510ce2014116930f0d361aa4218979324660952218c7ab174e095448f84310ce5095612a96010a252e9e5d3868517c52e9e33985b30d0a375a317c34900ce52dc1a484e902061cb41a4808f0ae230f42788cf1270a18bc5d397b9060a0e549b6920108012e9eacf872d0ae21eac0978bed286205240e888ef0d0a2e9cad48c208c5f040c3968571187a33c4033834909e24e14097808f063a18bcbdc8305072a43842568c4107720b0c200835d05d63f64703462f82061cb42b88c3d19e2019c1a487ab251218bc37a864b088a47a463e812f0d0a3cdc788826d211130f63d5872d187933c6a2a80669813096cbcc96968c5f023c1dc862e94f3096cbcc89648d87030405046738d0a37e212ac6851bd1059e3a08d128207019c1a489870e5211143149787011e0c74382872d0ce6040c1b583590ae218cc12a8a870bd646f48d94103930e11142748a212f0e023c18e84f1072e040c1dd81f701de24c40b3823f28624c3ca7893db148e43d48d5467380ce0d244c38729088a18a4bc3808f063a1c14396867306d60d642b8863304aa29e454385eb2dda46ca339c067069219c44c3844514424c3c29f42578e521b0c12b867297fb30245fe4ce195da07a45c64bf583d25e125d3cba70d4e2fd2654c64b27861932653c51d0e0132960ec92a699474e14161434986923232650d21d258918be047862f0c96015c76e8c7d06b918be37e862e993f0e741f792652dfd327604786510c9a111c7e44c2f8dfa30ba646c6850d1e2d4263ed3db2f325ee411f462f8c5e0d74620d7992a361b5261ec36b025e42743428f36985f5c043264547aade023cbdc8ff90bad0f3e17081f486971a3c6dc434980ce023c3948987144218a402b83cf0e5a019c147898714425b2c2ba834900ae18a4394832f158e112c209923100ee103c09693c7277e5364354833b069629e48d491af1f22427486a90dd08fe38c21a4c9871442015c3148729011e0d241e7c62d2d5a09542a34349930e288402b87290896104c20793c729b20d2419d85d72e010d0639383cf06813096a3788cf106e231440c83a31f6a30f497c48178232205a5f2c5b317e92f8e2d685af1b851b5e04786d6902f205ca3e4bdd971615645b6443b887636524d4c6a313512f6e3428e2a979f1a146bc4bc389b21b4c2788fd908012ec600b80a280cf019c5cfc68b152529863458a6095271a145c94a89a69a3892530c6851c8529060fb83970b7a058c36549df805e0a523d5c6850f55269e345868f1b6108ae115869c902b13d496280f908051b2e4d3877c8207023c73e922701ad019e0818729102a0c6c1d8963f148e1b2c27984eb00cd1b2e40a81030e52277cb7d808f0d961adc73e86d493bf291cb1f83b106361ca427484f100cf189c033816f0fcd205608187291029238e37d8598902b14fc35b89512f72476a360c0bf2cd519c635b97b887730eec1dc83cc8207)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ca183ccb9224e333a0baca6302ea0c1ca51417582ea511437e801b1919145e217851682eb0b14a22948128a2298c5a5801703b205d485693870bba12bc4714f67a8a249d45314f4f8af247ca781c711114a20bc1d28f032e993a0636784a1097931f62db86a318f936b606882e91c6533c66ea86a718d92fce678909515c52e965f98ba49ab714ac45690b70a512f966c88be497e316945f8435b86b61cca127c1cb049d062e2d5818a850f0c1414345398b6a14e268ec2e31d011a867af86a09a2311cc6ad4c9f8e2a42825a5c0eb1a3929062dd908d29351eae56b86a514790f3e1e7835c8ec31eac1e0c6cf00ca1ae4182830106123f8c1e0876b0fde1be43768e890bd248ac3b04899811e456c7b347bd977632e444c8cc08f5751543de8b4b1a2236b4033872d0a8e0c14bdc8a5b14821adc3d58c9e9b5b1ef403383051f4a451411190069a231ef4a2a872d09da5ee4457c6b7134d18ee84385c10c7622ba659c28d288a3fa47a780170036524c64686fd1a225202646c27f270e12ca5a5c67114c128363838dac8be7439c2f947bd80ce515464687bd18ae1a2c5a58cdb04665a9c40486b70a7e1fec13b97370da91ef6506868b1f9e1ef467a946f208a56a446285af100a41e23dec6a71b9632cc6ea85530f793f3e27689a0941b1c2c39e89a115ee1adc29f834f09da088c36a86752b6a2834a598bed1f9e24a4a235045a72e3cb46674ddda52e0aaa646d4550e5a411453089a714b613b439e94550d161a14b408c731bba1a9c4509243191941e6b538cb2a08b515483c8a610f5651bc4628805191b1a2c3428c732d4e335a520c397191928362de8a0d06122904ab58e7d0fc21bbc82250798e5a51547b3c4ed134d3d7e043808b0b3937367b38dcd1ebd3f3e3518cbf0d4e31b48938ba49b2b0e646ca4edfaa8a14047e7434b9dbe0d2a837d221228d189e18d8627070d2396315869f11ca01a26b2cfe90ca11b1e363869897631bec6b29080836b170c00b812903691df65d8877c8d9707f42e083970d95419ebbd931706a51df60fe85c10efa4902830c1df0045411625786989eff0ef43938f7ea08716f4bb84679852619e2815c5c3291d401e9be813a9ff30484b9098169fe30e3c1db933683ff07fc3f04925851a24927f4d44500a20b127f3c5b709813f260ed80d69f6f16dcb244fa1aa3a5b82613c6a30d4a309a7cacc2d0d4e32ca781c2f31e053d96778922920810d3e35b853f069e41aa75cc6b70c621b5478996448137026cafe4ead89e6035a72dd29f26920b0a6f7c4d909ae1dba6d4d13f1ede098c7c24d819d72396c1348eac9a530aa4b9995b09a330a347b28da89a2336040ba4c499a5234442a58d1897c32f846f746d18b5e16b462443bf877e1b42690c2511a413df69bb814d03a224c27bbd6051c013dce13b893a9e8f4bf41df83c10799372e35286a71b9532f62a58cbc844f0974111822700b130ce07c84f498331cfc3a08c32981b3064601854b181937ee1e081729bb337ec2178dd89b8b05b49b14d7d8dea1bdc7a38d7c82bf37140af4d0d99d634940f48bca8ec31b3c3b08d0d1ecb1bd402c4f598886524a7a8c69b0d3a18d42594f4fa88a01341624f4993c641ba529d32514a538ce3f0869a98af315c7194d7dac1235f42cd4f4785e20ba434d470d8e1e1c3470c4d0d80ca5f8c01797c88ec31ae43b04cc58b66343264ac6a30e9117c666285f11929313e35186a5189d38ce6f086a718ed37fe39e873f1c6529ce5398dd09a9716ccb1348af915e035a1ecc38507b20e140ec838a9903352c5774bf38d4e2fca235d4ad08d600bc640411782da045a5e6cdc51bfe1a0c5e64f238cd2166a77dc1690b7a141c258859e9a570354b0a4ce7a4c6219266ac65b0cb2460a287c8b929425484449850e998b34ac6bb839f19a9320631a8efa94eb29d466248e98e2e1d6c83c88e894eb29d41d48c8119cd3c4639e945e9bff1a0c3448dfe9e0749949424cbf997e1a8c3528c489b8b37147818e00997f317c3538dc0991f32fc64783a3074a31fa781c429085a377a6e2c42b085a37126e6c6a51ec9352e5c781e9168132b66e68cad074a352a6e7c5b11b9d11ae2359045295a03541154efbaf3e1a62777c551162d3b666708b3e9daf1cfc3a08d229d9f1cfc3a08d1e9c4752d42cd4d318e8234c2458d4891162484c2e48e229d631494b484e499dd211f44c14e31812a5b3a70bcadb07522bc2486c90d1dd125f67d08ed912f937e6a4282b89bdb09445764de99e02098c7814dd785da07d26dcd327080136de2e184489937326c57849a18d6e41ac815853e921b243413289a09b6b483ca7f947e9b632df45c385d1173936be6cd84029b5b16fc90f4dab9b56196c32e91ac9b5745e432c918093b7276c7b786591eed369e47792b515ca2b9c2e88af09b4b4baca7284009b47368c9fe8f6104d245526d1d1711ee645024edc65b13b5367e89e9013053a45a26cdc0c101a2080a0f9c0e103e500f655b803d1acd36661d48b269b2b16f4a474d918b5e16a42db8c109ab336446ac4d938aaa2de26c8c54f1ac12fc62d585a917e1363e67e924525b926b6ba889ac8dcb1b9428b4d8d94ca3da26c4c5b3189d34062d78d0091bf13f4b3046cd8d9a237a6c3cae30a9e2b926c2c2372c9d360eaec8b34866f249c19b4d658252) (ReplayFast.packedGroup 6 0x7540ef85e12df6126424b947315121b5435486b70d2a523ca89823114f6146492386f9071a2b6c53a8c7b989231ec0978df898f7385c56c4a75872e312453a8c8f0a9617c2624cc4904ea09b48b64c499f0609ac7b54adb95b606b41cb8119230a323c2f885ad2b712b6e5f6812f1ef623bc7a28ad915b62ba457283a9193d146602b822d0e564844495977d036218cc7bd88ef24fa3cb456c4231a91e51cc05f80d10e0a0c74b3987010e121c8c118851901de1d6603389e28a3359cca8a822d073606b408c8c49230a019c50797af0eb21464bd34c4980ce283c624832d18e2200c8e791d51bc61a9c63d42318e0a0c743808723291e51cc1169093047624c46ca8c09022e046455b806725a60cb4401880b239e21ac8ea823103d238fa544d3e728aa015c31587050da61d4434d8873856a57cc11f44698fde1ae426e93e70daa3fcc2f48468904b24c41ca8a8883eb0bbc0fa8825067621ca6abc0610106131c95d4047836e06cc08380469a7b08dc1198c3a98bf03cc96a47e78466317a394c7e70e520d3a678d7d90481313e6278cf09a7311b44be4d31848234c412993e70fe24a1a698c21d052a53f47844c41988211dc2428f4c848f1ae4a8f86cf00ca03e426982471a62016437a87698ed2512a698c2df1d8617a469e87ef0b7a0f2ca7d8092848f1b3c269806501f21ae4be48f51005e006c79082df1d860a5412383cb01260e4c99b4d29a9021bf413f4d2589421602686c8ed1f3d2ad62178ab49a1308e49f14ce38c621a6c1578240866b0cd46dd4cb786fe537a636c7b7108614f42668ef30c2d2f2e5e58c6d196a098c6d485371e3532d67ae85371e3131b689f826f04d242fa5e5cbcb0a6e43048638f1e93fb27f45bb4c5d85ee34a2620d13908fe3d2a61bc223027530b681792c4984337b456c4bff950a12ca296d5810a592fc6b7d8173280e16825f2cdf915bd2f066fc8bc0818303049ef4bcb9b5245425d8cb55173611745bf43bd8e4e0ef483389c8975716f47114ba5a4ee2c121acc6f706b10b4e8bc84cd22fd0ab617b82ac8427084c16987ea974311045d8864a9697547466f8384951330dc6204a738e0a0fe250fcba3174217445d549e3960a2d8c097927d014a4f5c57745918b2217b24dac72913692716a7d8e32930b154435387188ebb49f4097908e8c5f108c9f3451d9dba18ba14ec29d2321111e10d8254887f3e6c840437b8e461c0c223851d087e0dea1f2c28d28a20f941ce88ed0eb9257e1ca8f7e854b173c38a873d054a50f4933450f9c7a07a4610442d885a143a4a5c00313c60a8484548f38e7a0a9245dc7bb2245139e18d83b109ce58fa453c1291eb10d6637d86ff06b11fceacf90610fe5188631092148dbf153436f41678e7a059a38cc73d2de904de09b920a8dc30c6ca2846df89f21c64ab3450f8a1e1b7c37088a70c8d1b463688d8918b91fce2dd87f291330c6c1e394508f7b36443de47f38a02388a3decbe517e2373a3bec0f9138906d604e81b4869313cc6d683488ecb16cc6ab443b8876252a3a1c9a1134d1a862de976b0d411b2e01795d68d8f5d8c1d945dd8d961df41ea4365af7e0c1e1208760849b463411190de846335dc6ae8fe52cbd07fe14683d883f307e40ff40938d160044a2a8b5e8023019c3459455060e5a045a586c706ca004439e873f1c4a304c71781e90aa608c43b29428802351543458cb72d02004445088b926f2338ca23924310c237dc66785492a920c3c08c85dd1c721ae4740824d01250d9636394550ec21a2c65b83072d020044396874306ca08146a18e8e8e8722849bc8ce3288e490c6fb9683199d1b1ea2a868b16f10c1e03383070ec2515434586c70e8616dc008808f172e178c8ad84ed1a721a0cb59873f1c551d0e2db94550d1632dc3b080111c3a330418785e30d72382c126873f288e571450f854902324fa46f346c7860e16dca2a868b1696004439e8f0316310c1e5a5830728aa1a2c65a43078d1651545dd830f181600442ee8307183d177639e95a9074a201c46a43078e5a2262126c6fb0d8d00460338b4b0ec21a9c3a3868b28aa0934008830719662e946368c650bba07a43f9942914e6171c2dd8d3c860f1d84a2a868b196e257c18388f3118a233446788051032226c41b87bd117655243a1839f2bde2612183ccb7060e23ce67a872e900f473c4078346860f3d4c3a988c3119e0c1c8e78837100e23cc54493531a19257e60b907b1776302c5e58fa31e5a0e7c467883704e20f823a1cd250e86345a45dcf5524ba38e23deccc1199e336c3a1c55312bd00461269455169600446598dcc80230044a2a868b0e5a1ef2008d4550d162c647a98cb70e8647242768d9300211d0e46188cf239e20dc684875a860f233c41b88c5103220146c78c86849b51543458b4b196e1a9c616824d17ba1cbc46288c3119a233c8e7889b106e1d0c4eb83071bce37dcb4c895f1c051d0e5ee8cb70e86305c5dd8c0b17fe5a6418784f9183e22ec35c8db30c3e2f2c7b9869a849b515434587470d4e2d2c61681750e5a09343dec899172d09363de8cb71ea6093427686cc849b1cbcb7f88cf0d521b5441b824c82eb0e440ba47bd8f7a321a616c68b28aa2e9465f878918c92d2e3b094550d162cf2471c73d1a6117766368c57185a07a4a2090112c1604642e685492936)) (q (ReplayFast.packedGroup 6 0x35269c6856089c71d9402a96fb018213d47f184d909c5349e23e8cc49a0b119c87f4d0188fa14dc662d33f188927965bd89e516f9329e369916a993f30fc8bc4c9d85360a848b48cf12279323e978912c98f704bc095810b0a5131767538750981b127435dc76500f100d6082941f22ee00d403584730e6e483c9d2959f22f61eec87f817d0d752fe648190fe92d725ac2b84aaf830215e455790fe97db4c4c8644be9830e4a84b934bcb9ed22f0623f917897533ebc87f4adb85361a548b44a0f838206fc8bf888d22e91d9607c916b01e65662368d2f71a4d060e0c186d1141e08cc56d806719391b460c1823303061b443b282f71b7a2fb43a38adb193a1c8c5e08ba90c82311ca268dc697830e4c18d816928fa0e2c1ce827718b92b6e0c186d10eca0bdc6de8bed0e8e5a9cbb493a310122ea41ce87fb072605a4b9283888da32b6c2d18bed072e4e54507418383061b442d18bed2952283c56dcbed0b461a2cbb88ca683072b6c0c186d0870705a41c14183941e1d940338bed193a1a2c6539455279e08b45d4964f2ed20e7c401826b03051d966a487651a9d2ea65d48cc51a092ea62d68d009697077ca034adb8da22fb42d194a895130c6ca404a7b91ca4f9a523ce5d0451252e3a08749104231c411691e3275a0bcc13b9462916309dc116925891530c141ca97b909b20ecc07693728dcb0c14a24980d073a09dc412432b865622a4405864710d61b92415c6a7114120a63828430904f33c429f44b981c24e4225bcbe9168d0bd65e58da284f3173cb0b920a845f2014b7441eda8f2056a05cc79f096e12e4264808301ba509405c81ed045e09e417a91d68d77102c25a8d552e520262358c4d7104d1a864a58f48876300649f843ab81024f82105c5790bd507269a38a5d04821d8435d8a47052258fc1c783b104161a541d5831b126a39f40b788770d421ac49a38a5d04820a4c27383dd174a20a40e4916710563fd4458482b825e49f483f48299d361d442c78db122bd0eae487840083930db419783ab03911a8649a838f21ce3ab485243ab85ba134454b87572f8d072616e836d065e3a8c3a8858f2bda43140e483ab105220ac35084cf23e6458a350c2dd06361abc12186a08d77291c105869712891ac6523820b0d2e0a4418d89352c7e0ec40b0894503f51a8616e86b10d5e1d5c3299163169619948a141fb9f2e07ec06b420b871e291c149831b20d62d2c1d886bb0dea1a8410546bb8d321aec1c78a47052258fc1d88a7b1fb21b4c2004a7b861203dc2004a5da68e5e741d8803c946b04a473c4a31ae622e724fbd45b240925960f08ebc916f09dc8ec48b5a79e35923aec71706665e0c45b47598c521c84b56958701aa0bbc90d95e48c0b18147cf46a1871e0e6a313c22d28a90f3e38283972a7e5f721cdc31b1f42189a1c6c39d0dc108861c7828d060a3e949bd8a250f421b2c0278221245e3e4c9c3932e86f71b2c64643238c6241ac90795de84c320dc40688211b1d08c607e8f8e843f0d84391836a82db1bd437e83cf2361058e5fc8c0c822f0a8c087cae915ca2bc409b8ae2807b022c38284d30c564f9ca2a82311fe6104402b810f09da16e427994a3158e3c4c4fb80231fc6058c0e7816f02da187453d8031154a01a410d823b0da600f41cd410fa7ce515402b84d31fe608c4315808b06f651cc27889f7021e087c130892b0d4222d437b862b063a045c1e697e90645045e0a28116864713c41918e07028a1f8436a432389e218ac9f3945500ae05b41e687e11c6625949874261811608c41bd93e728aa134c7f984f113ee043c315821f0e461bdc10e8e331e86515411d84f10c5651cc3ac421fa7ce515402b8705011618ac18e84f128e6125c9238701150e14242cb821b043a08ec79280691c661b4c0e894f10c6606b447780670eba2ea2087c08b27ce1044130832327ce515402b862b043e3b6c087421f8e0a5be4380410f843e043a191c37b27ce125c130924728aa08c42698ff309e227dc31594730932015c0458705146229744958669150e0c8c1c6859b14f651543a780690da60b0c51a4a7b8d2a29d6a7e86d494bb515410d821d00d21b4c1b39766946318ac382977d29e127de02b940d270a08ec35047779f3209d48cb426186f613c4315947327ce125c24c848b28aa015c2698ff3046211a404586f704c21ddc015821d047601a471980a30d7a1b4c7a18f3313ee073c0b78c7a93ef1bdc7a1808b0b3629743a78a311ace31242f082b91f1227dc299853d1e5209d486749f793ee36647a24a31a6a229d23bbc6f709e2126402b84d31fe6022c49586a126121ddc2cd8a5d1e2628c49a88a7b0da65f9253dc1050e9e29d62008bc1189128c645a8e068eef05b478983cc84c34b9410d955904c10dee9f3945509a63fcc118862b01162b1c06085010b76008c3bb821b1462561c1bd85748eef515411884d327ce3fcc3158ac70eee1c142808023071a1c8c234828f0aea29023bbd3e70822134c382862b28aa3fcc56385010462008c1c6921b214613d407c80f30b7611a439593950eee1cc4bb34777a936065c52045e18bc209d41358f6e8bc33e14136916e8a3324c41b5438d8e024844089892a8463022c315823108d2501c78987768463134c9f38ff30b2a515402b822d157a108c31593b90b8e11a4045870501a2) (q (ReplayFast.packedGroup 6 0x2648bd84b5026643249c48f690cbe3114693878f0a6620e4989917f23fe44b40ef8aae826702648bd8765006a4f64809805522ee01348be84750a6e33140c040998eca00d49ec901308aa01348be812d0bee0264864853702660b4c309912d032244d487f419197b2216204cc04d22fa01548bb8475006a4e247b48c450f1e210c3c0917f09fe0262099c035009a45f402a917708ea04b42fb8537278a212490b887908ce158c87f8093020e3ff2082c1d922e90156026917d006a30fc8bc9309202601548bd91e91ed20aec6934055987e45e4026917d23d23da423e804d23d23da401a9309202630fc8bc805522fa31143c787950f6e1f7c43c81910a1a04cc0828107219243fc29b8466832301348be8035025a17dc816855f219214cc082931322fe3ebc87f8859225901360c8804d03464c8c8bb41a38eca04b496a8f690346404c06d860f22fe06ac8bd84c9081612d41a0816b10ad0d06254917a83570644026920e83471d9401a93d88323013401a81911d6245da0c8c12d0c3644b4307917f03821d9496a8f6901c20b4c026917900c217dc23c803900de1e3c3ca879318da1f7c86481f3020a4b9c0a492b7122a0d048ba92bb074e2d52026c12d006a159409740359d4e04b401a90130eca0134a5e403fa3d23da201ac1ab21fe065c0c8912d03463da401a9177025a17041a2917d0a4a125c01f4345810e036c0be85f70eca30fc8bc847d188a1e443ca879b0fbe07bc32281bf22fe45d426b90691d220c668b48d3f22d506ae0c8912d03463da401a9177025a17dc42c87dd0f2631142398fc1090e45f20c8c03522ee05f4096819121fe2fb40e186130c3645fc8be93590f721f1456485790af6479c8bd41a3806a06868f49176807f523c2244035806a036c06e8c8f1ed100d6096803f22fa00d486491e502fa17dc7b4861b225a0c7c3ee816b8f264c7201ac03f22fa04b40be85f70eca041498b917f11663da430d912d038207bc3ee8793006a311201fc76502d6432401f81a1013343fc09685f7090631143ca87df10b24c4c896403f82d64324082817d0eca075c0c88197225a02648bc8475007e12d48bd8fe311663da46ba917f0b2a0f5414896850fc900fe01f876502ba06864598f6881330644896803f02fa04b42fb81a101321e643cf88390fbe07bc05b81c122fe29fc3b8917a834312d40d0917a82d705ac29b9179025a00fc2e0817d0bee3a9c0d180990f3e1f7c18f93ff2259068e25a917b033f13b4907416b825a00fc0be819f10921e7c0b5809922f212d48bd91f30af2068487f81c3068906868f9812d1d4e065ca51419f82fa04b42fb92170fbe119c18f90ff032244b20b5c40908ea00fc2fb878108be1d548bf80b7099e45ec3099181225a505c3698adb22d5057662280db260d04b63f9812d225a068c0d08c5c825b04b40cf90130fe605f45679177083e11cc0b5811902ba45e42048a2d22fa47947b48c4511ba1e3c14b884329aa46043698c9d22d5057680980dd007e05f423981831d52124424991f322fa3da42bc8c451aea1e3c3c8917f0f861e6c53f809921fe12ec0dd815d02b60c6492b419f83561fca096c16b0eca15dc08288b3033e04b40298ef0833f2b3c8bb87650aee22cc7b4803922f6107c239817d033e404c62280db096a4c1a0cfc577111a45f48bd841f092245e4263876511663da45679177033e44b4070941b1b561b4cbb3488d911a404c0b5857712d6223480981ab83563a9c9cc496b820a3d02446c76502d615dc4598acf083e3da48bb917b081611cc32f80db096a05f4ab88643227a014c8fc4577a19245ec2bb8a2d22f915de20f847323ca12447b491790aee33143aa901310925d9c7789217174e4b022bbc41f092245e426391e51ed201740418acf22ee11cc0b5853d22fe135c67f817d074244b44b5935c8743135c01c9179011e01743b280e1037a15dc98e941b0f1e36ac3e1889d111a0b248ba80d70742076ca7790fe99ff107c2489179098e479404184730eca2ebc3c788431b1636ac446917526c244b467f8ca6945b15240b58a2c975f3da462297671de24b048094acf883e05ac24b8ace974f06546824acfa2fa28b68fb8632827b210c3db845f001e04f24f2d3cb1de11fce0b5812e8f5f4e6c39b44e3861e2e9caa4441f883e05ac7e2917c883f05ac2b742bb8a6614dc8bf93192191060696a8f6882d7138c0b5818129661b3c20e418182d6147c29186cf083a28b48f5416b89c61d94753808b09a613d40c0917d23ca148c24885691ed24f9c8bc8273227a107cbe490a313ca05ac3a886b900ca0f046d582bb048e2e620b5c0530a3e1d9475387f3219214f48bf935f059a45d41a9872b21ee4e0c0b5956f0285107e0c0917d23ca3da42718273227a014c9f393a6883b17ac8de917e83031d9426984f509c614342a494b3096610748f9802f005a006c203841f0a5245e476481810a6e14cc86485dba62e45fa0c0d1770356404c01f874f22f2152423984d30116127c789884b25e244b406e8e0d22fe3ebc3d781df21fe45d41a983ff2192060498d8acf012e0db45d78297052a0162271c7650a4a443c8be917909c611048fb85db16f21a2c5be484b811e45e43b280d70fc20b248c08dab099e212a2edc08f0eca14dc29990c922fe077c3f294070fc2176a516ca2d280d) (ReplayFast.packedGroup 6 0x45f401a9085017a3fcc8f984b3032645dc8bc8407225a144423a8e0c811b022c2ca81db041e02f4016801b0c6a066c1ea80a328b247bc36292d080bf45f401a90850eca023401d805f225a03740c3812d22fe036c87f859503b6479c7f191770a22050486490cd0bee1ad20a0c59509fe05ec1c98291283a1d1485240db80be44b4096917f006a42140c3917d01fe06ec09981df01721ec49c7818122ee1f6c8f387c528d502e63ee814080bf45f40458035210a06447b480db00be45e423e8c45033e43fc0c282150172051c8bb419f832212840cf917f0b2a481a02fc4a10322067c8bf8f69082e017c0e241919f521aec8bc917d006a4214239819122ee14440f290c903d645fc2998781108a212494c887910a2158487f806729a507ae309920323ee4fcc5b8868b27ce2db20f2d179081200d4842851103ca3aa429b81eb046242c423180b72f861ee43e0883d10f610e433e85608463144401d8845109220f443c84350abe16bc25d860283d723dc90c8780825b12840cf8035210a45f406e81c1030e17ec0f781910fba45dc95c87810259067e7b480db0001057690784931ed2056607189e522d50006000917a803f00d484281d103ae2fe489640018b8e45f401a90851ed200dc3b284d3003e13d4239806f0f1e210c3db885311ee43240ac910f22f20b4c299884b08ca06e40ee8dab000245d434a82d882b3134c8be8035210a45dc288878122f247cca4d8159225a17ec5b5415981161d949a882c90d7a460426882430d5d007e7b4803502b2479ca4d801e82b345f401a9085006e45dc241806f0f1e210c3c0819f22f1007e2768ac708921924778400f807e00d4842803b02ba311446e86a70f1e1e4414b882310861edc3e1929903d645ac00790ff10a214344e089d30da600d484280ff0eca01a4a7e82df06da1a647f181b902b1003e8b58057011e00d484282310da6460403490c322f2007c203800f1d563cd2118d16b052e08b401a908504ee53f410e94cf05be0db48ba8e8922fe0aa43fc92432c9e08c454b90c92302075c00441eb852e015c14d930f22d1073620888cb23e507160458c4523e6083c2bc80b921fd06c6246920e82b7186c13d912c820b02647e1912c817300d4842818501fe1e3c3c887c30f3602e40ad40df806a421487f81851ed2036c01b805b01fe01fc8bb821522fa19b48bc873708122374622878f0f22210c3e187730f36007c10680b923020564348836d04fa3c4c14a9168817300d484281850eca071c0e2917f22ea13744df8eaf063101763b2939b22e65f42025c1bd006a421407e805d030e037401d80830eca3aa4b938be90f724abc90b85f70f364a643ee8f0b024a12d42869177009612642259173080e45fc05c877e813345e426987651d4e02640828f69093a07ac27a917f01be404c02280a31c9a4df2082c09922f200d4842876500d603840d8878f0f2a210c3ef810502fa061c80980bd261243c42ca873722fe31b486481d72832534c7f1828d07225a12082c765039a45dc79891810da6283c0d1916b1fc6042c082427b8bee183c0f781c122fd073626987650822125c10784f522fe17dca1341b181c200d4842803722f211fc0374099a2f2079401a908521fe03fc0bf81bb01323da401b80e103621f743ed87930f8a01bc0ad81470e6d06c60f2917901323da40708035210a00dc87f81bb02fe152426984a10eca07bc2fb84f508e6125c037890322ee1e3c3c98a3710861edc0a08467278a43240ef82d2813343fc26980350eca12740f584f522fe185404c9013008a06c40504181806a42140bf80ff22fa06049c78f69035706448bb41418eca3f8c2698035210a1f1c9b4814122d63b0c1718fbe828300d484280ff03761f1c0ad85790eca3f8c0d19181028247cc8bc4141837601fc03084cf0281068e17282f122d6042c8ba41918822012c24c8fa6830300d484280e10c8a08548bf91770cf6479c8bc857908fa240a099c1bb006a421407f90c902663da40708d1b042a1f1c8bb815b028f15e48f34133806a432484280ff23d245dc9c787ad0f6e4164096cfa922f1042e072934481bf134c2fb808b006a42143b2803b021644b430d81cf1fb20b2406f80ab039a072c8ba90c905d2079c757810d22d245ac14d812d012e05f40b9834d028d04b68b4917d006a1e743cc92b90fd21e048bb841123ce526c03494d71e6a44f206fd17d00fa134c04580350eca04b406d80df1ed245ac0048ec31d5e46048ba87570bb245dc20891e7293601a4999412d8a66133403092bb2e3e4ae42bc878123ce45da085c07d099a018401a90850eca070406e8187272207bc16487dd1fc64abc0eb90c90a7a5f0a04cc035210a00ec03e84cd00c217dc07f81c7030a02648be861b225a037442c941727221f6c14b82c90f8a056c9b4857906da09ecbe489df22d1026601a908501fe1334299888b0af2479c8bb80558f025bcc9c7404d892a4f0201ac09922f21354085921b013245e402a804d006a04b420c94bb2539042e276812c807300e489d409980aa45dc026917d006a04b42fb8475013214342df8529021604cc8648537205a21d442187b718da1d54233917f175245ea099c12d013216fc02a804d0a52042c2869177081245f423a9313225a38342ed4099809a45f402a917708ea00d43b293d92026)))) (q (q (ReplayFast.packedGroup 6 0x48bd8005098e45e4006917d006a421424993b122ee144400781df276e4e9439c802d20a2365c033814e801f00d4842917d0a2200048bd90c901fa29940679012801b45f423993b1090245da002c08d22fa00142438f69034202348be8481000b00148c0800f22ea06fc046917d22fe00048bd8083006a42143b2800d1ed200dc070913b01b61e5416782d90fbe45ac8a380b903b6404c87f82b302fe08549ab9176801b00148c0800f22ea02348be917f000245ec01a90850eca027c06f800d059e0b648b591470196076c89e90ff01fe05fc8f491770c86102c9c7843910821ed206fc08d22fe01848bc917d006a421433d8493274a45dc82885111451027e0728ca6801b45fc002918109ca003c8ba81bf000245ec0418035210a1d943d4889d0f061f6405c9013010a0114006817d02fe027c87f829703b6035c17282fd22d500360df800122f6020c44e87d9001902e60df8035210a061c006c10b194d00160079175037e00048bd8083006a421416e800522ee0034809803b01ba02e401f80db80b6036a05cc00522ee02348be917f0cf611ec8bc400d800a45dc8bf87651d4e02e423984d726ae003498440b9801e45d416e81bf000245ec0418035210a02e47b4805b006e038406dd295227502e6002917722fe1d9475384d726ae4c2424c800d873247bc27a4005801e45d416e81bf011a45f4000917b010600d484284230a22025c7b4800d000a01848bc80cf202602e49be93f3092628a2067c4b515610036000917b010602348be800f22ea06fc16e80971ed200d4842800d0172404c06e84b5017b4cec3d140b988e62992006c00122f6020c046917d001e45d40df82dd012e3da401a90850a22108c8bf800d01ba0394809916b017220ec4218f3122f2124c8fa8a03227a19442988458817300048bd840b006a421421c8643279644f2006c00122f6020c0df82dd012e3da42058035210a144402192bb0f4650cc3d8883f257e1f6421a84b5202601149be80e702fa0a5c085938f22d60034a85913122d1025e02d848301c24a5401c400f811a45f48bf800122f600d4842876503c2135c75e9169001e45dc02185110816025c7b4805b0906038401c878f0f221e4c41c883d086a12d480980851d3246041d59589037606f42bc90ff219205ec086834d27d5025e01a9085011a45f400791770a2245fc000917b0eca025c8c092091d32404c04384b5156202be07f90fe812f45fc0f0876509ae3af400086a90d39003e01f808d22fa003c23e8c9e801f038401a9085006e45fc0f0876509ae3af489d87910f3602bc8098187012e003c6cf40af8f1e1fa43c980e100b607843b284d71d7a45a41ce808526ae3a643588e91052e4604164916b07560a0ca6b81bb118102368bf808d0eca033a055c0dd01c23634809409994ca404a046c49708e600048bd808d22f2131c0308083006a42143b2917709ae12747b480e128364c740478dab0f1e283c44e82c901ae076c0ef90ff219205fc1d0408d8eca013a038ca2f0bd5013e270860f26610006027912d000219b404c404f809e45dc000876500e2404c269911d1f8645e424e80611ed2023406882c901724604ada8dab1e62133c49f941b015602ba05cc08b0fc102be7b492b902b24aea046c00109a63f0c239911d22f2013c8bb808b006a42143b287a5121e4d448bf82d321fe432429e80ff011a185a038c04f00022a940388473241e1cda038c0350002013c842807121fe06145528f690116237414b80de80e3013c8bb8001006a421402f90c901fa01c48bf80af22f20b4c30b853d0f82213423b93c4815f19b400040a38c2e14f4046c7c1109a4f1202fc10d2629013e00081b109a6125c0824001806a017c8098001008a028c0279177091e0732027c0af02fa028c20b84db011a43fc027917f038e00d484280ff22fa4e3c3d687c303d902be02f9013000201143b280a08147017c8098001008a1d94050804f22fe45f48bc8001006a421404690ff01fe05f402a81aa8003013c8bf805f202645f42508ea71ed2000407180e122d644b40ae93cb22f211f40d28533006a4214984809322ee14446a48780809f137401a9085011a43fc07f805f202645f43b280af22ee013c05280a301ce05f400d8f69271e085425987ad015615e49d7404f806a421405791770086137404690ff01fe01fc02f901322fa1d9414b80b90036011402784b31ed244f42bc805b0906240c89687a505920a248b4821105021fb43c9877b00de10240ae9178817302bc8bb805f20261d94050817d017244b40d380bc817300d4842917d011a43fc07f938f0f6202e40ef8132817b0e6462e40af80be404c3b28ea7281a2af48f0911e811b017c80984a10eca3a9c046917f017a163c057817d26fa43c47b4800101c603848b5912d07f20afc8f88206815f02f42cb8ea70eca017c809808d22fe45f40578f43039e4df4984912d1ed235d48bb40af817a163c01a949b0eca017c809917d210a3f8c05780a121e24c249c2801722ee024c0b9851118060e449ca40af817a3a9c3b2805f202602348bf917d011612840c9976b225a070405780db1ed2038400040db859201140738031052e0a2410690b522d20a04ab481a2815f17ec01a9085080e104420b917722f2144423a8533015d02f6753876500be404c046917f09a6) (ReplayFast.packedGroup 6 0x2e0028613225900268bc90c90016002429b804a80130024000917b22f21034263800d1e721ee2006c00122f645e48648009001a1d54239840d098e002c01a908501fa0184002912d01061d9475397c3027e185c23392db03720cbc8bf90ff22ea1e9c89e80410952215c3bd820d042245a4a6889bf25ae0e04a6783f307da179c0bb81a5058d0036000917b081a131c79c8844801743248bc800122f600d48428f69006e002c5e5800d0ea9002e7b48009219245e429e853722fe45f423f8005225a18440ea9179000245ec3b29207280e15e48ff808f10ae1b1495c8dab1b15002601a9085219203f4000917b22f2131c002912d001245dc25a901300161cdc051917f03aa184c3679406801b212442692170f2e4934be1400b806a421407e800122f6131c002912d008a4df487d807302fa43fc8be81c308ea14dc9c7813d0f5900268649179000a44b43b280092026002c7b48499001e45fc0e5800c801f184c8b9400d800a44b40058f6923f645f429b8035210a00048bd97c30f82213423d8754801700048bd800b1a0245f2005c00122f6001489684970c36017423f8cc4801300148968ea7034a4c22002c005038200048bd8035210a00248bb8043001a003c0058473093a12447b4917901c201bc3c98d568017003c006800922ee00140e0800122f600d4842803f003e015480980dd096a3c2c04f879d0f321e6c2e492af00160234b93805b22f243247b484d503ae013202ac00f001202648bc805527661cda02ac00d006a42140049177008600140e0800122f602ac6ab92b90f26015200fc01f001a00048bd800922ee102c01a90850086001426481c10142404c04c91790156355c04692b90f262154253842900ab01bc3aa80551ed102663b28ea70131028620584b51e165ca42534099a74a006c04bd39b0142544c74e408d801a00048bd800509920704041806101561e8a01fc01f000245ec00491770816001401a908521fe15ec33187cd10ba355425a84292026240c6c6401f806a4214004917700860014000917b007e43fc07f817f0af6007c092403f801e00248bb8005038200048bd8035210a3a9c01f85f7013e404c04b80e101ca3da48b58f9d057e023204bc035210a00048bd8005038200248bb803f0bee027c809800f012e43249d98098813f12d4ad24099801e18542fb800d006a42140049177008600048bd8005099207042e380831ed2016c25c92bb02fa1e4caf6806f0b321cdc28393a4812f00fc2fb800d006a42140049177008600048bd800509920704041876501fa4334067884702fa404c29e91792bce4e9201fd6fb007d02360cd92bc807f00340049177000245ec00284c90382020c01f808d2026025c04c8f6900b605ac95d4099811a026204bc0e11b190236006800922ee00048bd8005099207040418035210a03740c384b511ea02f201fc087001200d4046803f2102094c15e408d82fa00243b28f690f5e027a01fc00922ee00048bd8a65202612d45ab400fa2fa00248bb800122f600d48428005007e43fc05680830992070400680971ed2003c0468481169102b6000917b010600248bb80050992070400680971ed200d48428511081611cc2498e0d22f102360eb85c700023a9c29994d322f213549d2846f0832536cb1283b90d6500fe07f817f0af64e3c00fc84f0cc500360028765007e00347b4801f00aa3c348bc4055800a14cc025cc0d22f9007e249849d22f214cc8be400d815a0b2401a9085001245dc021800122f60014264800d00aa11cc037878f003e012c8bc401f88e600d48428765092213548be88f7011e432400f80d680ab00248bb8485001201ac04680ad006a42148bb8043000a1d9403787950fbe01548bc84d5274a106427a815b21a605f425b4055806a421402180ad00de1e3c000917b09921154025d41b18da4324025916b0da636aa00fc00122f6075c489801e807f02b40049177007e3da402a8485169102367b49177000a00d4842917d0bf614442418b4d23fa2d1a02ac035210a00248bb8043000245ec00284c908e601bc3c78795108621e49e29179092245f42fd94e2807f00fc8648035210a015407d80ff220e43fa02ac03f2192012c8b5805522d20b5c369918080ab00fc864804b22d60b240049177000a00048bd8035210a0224369918105ba45d40ee88d122f2023402a917d2766404c25a8f0b285a3cc2046c035210a05f40c394152025012e3b282cf05960b448ba9169230202249b6403f800245ec0049177006a42140029727001a3da4025901314ca00d484280fd000245ec26484730926028c8bc400da42e1e540568009263a45da004c00923d23da423f8c9e8013002400690ff010e02340eb803f013f00048bd80050992070401a90850eca016c01b80e100de1e3c3ca88431072002c3ef82c903de035c26a9179081a1d542e484aa811b001401a9085219247a47b4803701c201bc3c78c6d193d0036002800122f600d4842857b120600fa004c035210a05f40c3930920250016000917b22fe00142639179001219ec8bb4009a2fe0234000917b000a131c8bc84cb230200348be8035210a027c7b4803722761e543ef8791107a1e3c3f480b7098a1d94288840b086a12d425190131206021487f81db228e035c0049169034645ac0be94d7270a44f204fd17f011a)) (q (ReplayFast.packedGroup 6 0x7641b392471c0e046409781352ffa2e020bbd7b909b2552c06096fb258a24c435c88a907b505ae2eb815da1b200020adc35f12bd05660a988fb2921053e1a686e0829b1f8c0394141806e491a09fc39103fd04f61b18042826751545d08d31045104b6a5b828e82233494a3f410d8c565ecc79084b301aa030c06989c482171ae4114947f04ee4ab423441058e7e1d2441086dd2fea52442e982190fd503fe7b88d41023205447ba40fb808a22d2073c7230e65039635b8ef51dca1b52071d36f130e4134246840f0eb22882002c0050bc5013e93e868b14790016279804f000a2504959404f800a177c4e4914b0b72035406180d309a637bc26c804f0c7900162dc85df2296038c53580e50b32554c1ca87510dda00143df8fcd0d2a0c0c5f340e58dee14246fd876c81c716e44f986f1243d037e11b8e2c81bb08dc5ca40db81b615a406f80dd15de15945fb8b7d171e152438c8b9d00ca0f041798f0f1681037e06d856901be52dc5ca40df8ad2036c06f40dd8ad2036c4a48ba1172a037406fc6a316c5037688a85650ad2036c4a48ba1174a2e3c06e8253165d037663885af16c5036e06d808f00ce52dc06f868b16f22c645498b2b0a7e456c13b80dd0da22e5a06fc253296e019c04780db0a921a2c5758b791632037c8ad8b970b9e415459e838f21ae1ca206fd4b7173d03765959225172d036e2b294b7019f1a2c5c540cb8d6e0c8a05ed653043e1cea05cc501082502de25b8f3708ba46fa057c30f0dbd02b62148ee281573de415140a184ce3bb204dd2f3063d0266389955680eb18ac04f8074812f16dc4154075813613b4aac862b128a11bca3a870528aa192c78986d500ca13cc3f08075086207e49ba809701421d3c2dc85bf0c161004b4887a703b218540558da7073a0262050d4550e0a1d44050898c8157026c36a947503f25154382843126ea13b43158f130c9655642df96912a2a2f9204cc549015a1ac40ec861d0b7e5a447248af280eb026c36a947509e61f84354862b0c96108ca2a822d00ca3c4c2769559128a11bc055874f0b4617042dc85bf0c2a1864305911f23ce01d4a8a87a7015e02dcb4880b9069202f413f8387061a0c6c04c8ff70eee2f7c056c4871849026604c83351c3e02b4774898308fa2d24299925b064d02b65ef8d11074a02b45de409991de02645df8f2d1845026604c8bd72e222ef204cd0dd2b52026450f86a7195902f6a2a85192f6502e60f1839d1f8e23bc64d40b780ca491c39196911bf22b6456e971115e102be315864b246205e413f979c80eb026c276862b0c9602ac2df8dbf2462104c2dc88e523ce18542e080651e26556438291f700ea57b40bc8d3b04fe3904395825506a501d604d84f301561854315894509da47dc32585c1223e18642df955908de01d4b488fc705463e448d4847f15bd02b62aa8bb4815718aca2a87050ea20284439869e81472d8c7c68aee8143026c36a947509e61f843158f130c9613b401e8ac723ce1ac40ec92ce813713b404d862b28aa192c01e8ac71fea3e1c85c409faf9a515204dd4550c561a7c157979c81334374ad4891f0ba2316a04bc3b52991023653a806880e75f9caac406f974a3a5a005c237001501861d9934080bf1d34379838a80bb05a42de946909121bcc7e58a2b01360f2202dc3971b5d01562a58718809f4f442ee86f70c75013653280468097088c0e491da808b18ac13f823b047a551c2588030808709440004041813a0b0a01fc7212e9500de24b93e6806b1d7c18892592b7e19041d186ab0f0e06ec17d8212803f00f4bce400f8b7a0e0a006c3a52aad002e1198b008013170404940058bbe1efc178876c800300340048001091645da000c00d08e6002c7b48005225a3a9c00087910081000601a9085001e45f4288800b1ed200048bd840b001a00dc2398273227a00148968765107a4a6421a84b520264e140be8193015e4e3a007c00d09220022006c009000a44b43b2801f24361064007803f22fe0754309804f001a080a007c009001e45dc0058f69000a44b4241911d22f900fe0058f69000a44b4753803f0083311480981a5175d00fe5a4800122f6132401f800f22ee102c01a908500163da401b878f0f2220e441e8437094e18e42e886c8807f002400f921b0036003c8bb800122f61d9475384b5012e404a00fc4d50011003e61f800880172a948f4800909261354002912d001643240e893c0801700d4842917d22ee1444000917b0816010c0048493000a44b43b2848114ca404c25a843510761edc47b800f22fd002601a90850016002400f91e922ee2a948be93f30a222d9a00fcf6917820024005800122f645e4002912d1d4e33140d290128013002400f8005035e44b200fc005225a007c30d80091d4e00fa00fc005225a00240e887650405002e002912d001207443b2800b0406007c0058005225a00240e88ea7029a00fe1ac803527d245f4002912d03a20004842876504020534acf963f24da43fc1d7927d1b0e5d740a98cfa803f002c002912d001207443b2861b0405002e002912d00120744005931500be04440a6861b000a44b43b2801f041100368be80352e823f12005d17922fa14cc8bf8005225a00240e88ea7001600340a6959f06b2007e1de8bab083900368bc917d0a6645fc0058005225a00240e887650411) (q (ReplayFast.packedGroup 6 0x49b48fb812b248e1bd403b89d1093e105c159813b0da61a620bfcf6104da4502095c12b0b860e5caea924682733f5429b9036825704e4095929f2fe201249a4835b215623640f296b10a5504ae09c823d02562904b5882810a560a8c61f926d23ee001c923872129621e840a589f105a6078c8de8057048a0874365844d04821be498f904b21560fec1f786d314ce4e7c8c7817f030e05e4a558b1a8547491c39089f1025629040f1800706b636d48de80d9256a15443438b8c85030ec42939611117908f609c92470a5a1bd432588d8827304ac52081e324da27c411e91bd0a5a1eec62f82810ca204e2140d16522c23d8c24180d926de274209cc00b046e2c645c58aeb17062e5c09c8cb3026d08f68fb870305020a8c8f4926d23ee0a0416883fb047a110ca1f8007025629044f8936f06b6078c169890d02a246f43de82d7110215fc5c1868117090b5e92182d716321a0458d42d7ad4e36141828b0085a72bac5788ae715da2b6439e933c847b4dbc936828105a247a44f8812b14824a2c11e42a38a4e4fba11ec1e3000e49b415191bd01b208f42a88b8d08ba09448c542d1a6de40f2140c28103c647dc9368703248e5ac43908dd704be09746cd83b1127a1002159c70326de0aca140d1e9027504ae0f1812b0b760b42095d58123ee001c9368d3303c622b429587bb02560ec4b08943105a614ac9b7828104ba0bd496a89f10d810b4e38193ee85a3483492342cfa39a22b4b07852a83c7537416785bf09da078a167d4dd26de13b4003926d059e2a3479b80d916c22c6c5b7830f08521534a9d42cf89da0b2e34380d8859325f406c42bf87660e1a050c0a11dd609b480040a184e6028215dd38127ed099e1338a428567097c06a88fc854746f429d428189c2236a13dcc71026d011e097929f25e2011a11eceef01b1081e39f88de800f4dbc003823d16f5001e92386f50c9a49b414094b104f6491c37a800706b6081c32591e9013e4c3c85c812f0572359c56b8ae5012a2d62140c27b248e1be4003835b025e081c9368395291e0c147be954b00ea4384bdc82c30b8a0bac6e283cc840f001c936820704ba0a0412f4207800e4dd40039309253e09ec0038aa913a2006c828943f237e081a14ac23704663142141c23716bd0a0600c86c2844b470411290d9268109f61fb91ec84f72dec3438b48800f4dbc0038b7a84d316cc11b86a3085e0caa107c237041d090eb6883f080ef1b2c79a89d0800f001c923871f12aa16f42e0920d09e201dc182926d0ca627b41cb82430b8216f48de8f8884874a7c9c082c680ef491c37a80770c9a08f63408b7880ef0f3c1204007847a001c5a483970e061d4400d80770b8625f4224841503d64a24326423da252194c5a489550b8608f4a5293c31a7108f63298b4908da25546db897c80b7086486c825f207a016a11dc057275108c61d48c308433436481e83fc842b0484572421382422eea108c8bb2435083e1198c64841b1c9c1c896ab078e5aa4b1481db20de1daa104d2dd1651081e8418de904de09a48364203861e5c4c1d2955d04c61d72100c80d272507fe96c8b2883f317fc0f7413783de04dc0fc8b2b06b603640ff8687165907fe0fc8073165507e60d181ef026e4dc43408b2c826f07bc09b8b2b0d1a1a0406c8b2d0e424dbc29f906b0922446a09bd3e70846515459281ef0bfe01d40468b311652060c3548b270a9604da0f7c1ef165601d45948b27165e3e8c462880503de2caca2a822d00ce593c58441ef8d162cba0f6c0db0ae9079663d853083471a3406cc1a301b2019c5a941a381b22d4c4d0868516a103660f78b4f01b207940d19273161a07ac57a83550d4e2d120d1cb3303de2d3c2ff8b5528aa08b49f381a315ea07b411d81851645068e59981ef169e17fc5aa9455045a4f9c3158075052e0bdc0d1967116462c3439196771586491a0f7c1ff0e0607e457a86a503de2ccc31c8ad116aa0364939811f161a5944401880d258e1d242d1939513d20e5c5918adf117e36842d5815125462d1a0fcc1f903ff1a2c5a941f983de2ccc1ca8639122e4e542d18221164608dc7738c7083df0f740fc8eb903dd07e611b863915a22d540f68b230fc607be3408b5083db0e8c32092d924b20bcc4018277239e14fc5a892652a1107ae03a8177a4e605da0f2c075169a16bc5a241e380ea356c37b8f3a83bb0e341f141d7a22a53c4672864e83ab2034a8140fba8ea03ea030c93500c101061cc804083a31a9468441b5873206d20e7c5b30a2d07360638dac8397216c71941c78d4e3eda0e2c005269500e624180388387076465b41bf811219e20dec473179906ee1cb8db883633d7c1a541af8e0e3b7a0d5c5b51ff1069e963810a808b0c6c0228b20834b189cb3841a395ea31e459941a1860a0e4414681a1064228920d0c8a928a104fe14686f31aa604fa0cfc8192549064e0469454832304d4256862b27ce5154116818516524b6440192c703221b3c34f85f12e710646a2a822d095a4f9c0c28b2925b2200c963803d02160f4a0c2c62b04fe551c49541819c76334a0b5c25106ce05aa09ad7b909b2151caa5839502ee13c487093e7092e110409a89310d7a1f845e1935103ee0d9c0978e07248d04d60bb84f12a9643849f3844116d6125c21197b909b2151c1ca88a905e23ef49b68b2907b6) (ReplayFast.packedGroup 6 0x1f416c8a5f085e1304430845285b301fc041807d28e21734441888510c223ac260842f14265674a40831b13790b5e03f8aab153229a42e6824885a356540c1807f01062a9c52a8a71286a492c46a86a3279e2b1215fc3992ffa445403f8083057e282c5538a71286a221c410947a857f0e64bfe9595222a060c15f828705a2291446a86a315325b6415bc2b728a90b4603f808328e2221c41082d105a751ec4f042d180fe020ca38888710420204164d49112150afe03f80830102286454a8b2916d657eca4842bb83c21292143c07f01024b1c1438a17154e52444fc4287a58e492c03f8083010251c42c183771415073603f89cf14d2548c54c4171833a52a2052ca8f0149056e80c903f0cca40da052d77f072601f404088ff121651ec40e87fb22ba01d449c405f814a017c00385671242001c2a4815b29ba23e20adc5b501fe1f4c92188690242520a07fc07f00fa481202fc05f134a029403e808101fe0e3c502947b103a1fec8ae828681ff017c4d2815b01fe2604052807f010601f43a894a30b7e2a840b08a6c82b701f404087070e0a29b455f815b0ffa457202fc0ff1302029403e8081072a2834536815b103e51ec502828d039a528c02f8e6102e23d040908e70839b260403f808300fa2a840b0d435110e1f5c902415b81fe260403f807d0faa481207fc161014a5d94377815b073a17040fe839700f6251415d8a05290e03fc08c81cd238e035a15dc28d0d8d0a1e03a8abe82ef4574b8c87f882c326940528829157e056c2e08397046a01fc040875104823a4cae98e83070228120adc0a503fa24c40ad8a05014a351c179839700f601f404089a504660eb418683872682058416f877c82b751ec40d924302b65ea44d2415b814a07f449840a5814a24cc4a380070a9201fc496815b124215a449380d909fa17249808881110e21c4410927128f624fc485964d0a42261c346893882b7020c03f9435110e208400385491bca108c44284fb0e7e51ec48584e7120a246cab289390c96249c30f86ea81db01fc04194351abe2962052c15b01da24cc052870302ee55ac47c41e38b7a16ec4b44177871e435c490807f00fa048490287d310d2531449340a58e0655ac00381770ad249cc07284f1127e27b4097808300fa078c0528003202e0944a0240a5a6fa02949c283050275078e52581e321e20a1c34a97b883c724fc03e80810592403c80a86950cb2406a0bbc7032ad605dc93982bb12b21cd40f1893f08d61bd4789825f057e12bc49f807f00fa02041648fdb201e4b5c40a42bba4e61c0cab5800700fe01f40408731134227b449f846b21e20afc1648fdb201e165c15d42c980fa196c32e90390d2a4bba15fc08300fa4eac80b42bb818217e20f1cefd19de078c05241c78b6216bc4b140ed838e260415d81690b7a0e5c03d807f010601f44f491250de63a1c72f84dd01da0afa15dc2bb157e020c03e8081140a51ec40e87fb10c245744d28acb14a229b40c194968577071c8218980838f2acc2d8815b15a61cf403f807d05762694164874911ae44143eb886314da06340e38c00859326943538a508577056c569873d05762b2c53642bb80fe01f490291050f9e4b1ca3d8a0514a21a8c07d8abe82b701fc03e893302b60aec502947b103a207c43087d51a9a26042d89205031a29b408c9493038e1c1c2dd921f1349071e2118083038e294215dc38f076e164c54582bb130205a4bab848907121a543b542bb80fe01f486b8a6d0242494c902415b82b6258415d927312090aee47c82bb121651ec40d92432d4d0aee38f807f01060e3cb5c964d21ae16242c3812f1242048482d415b8e0655ac47c815b0b76584447f415b8b6201fc03e82bb031a056c3e942bb824224820adc8692486001c2a4807b2a920ca43748515137a056c4cc42b38b7a52a2151ca17144e001450c428b8d461a9462942818d122b4211ed6fd047a357a0dfc3932d9a06fa122c72d03dd08f60a884a11a5106fe4538efb02d206fc0fdcedb071507966388b2e814302840fd41e3a526100a0dcc6670001061e96e813682ff0914078c02f0c6e0a2c0784135860a2092095d67b048903c634d92c90d3d03be93e9064814307dc0774061a6161012019ce750ea100a61b38007a6de001c94f81e30256060c936802913e213c49c08033228a3734028868116362e6c01d8b0280a32c645cb8b0100771cf41aa403381e20aea014d129000f04ac0149247294a1bd404f864b000e36fc0f5823e800f00a492386f50c96108c04f94a5045a1be44f881e30256060c00391f724da13c4274803300764c3c030813725b2202c402886b24662dacb748b72807747dc936800703c604ac01489f1294a491c37a864b006617bc211870913da060c18281352f7236042f086a904f22dcc5cd8b1f09f20c3c32a9566806713a432585ef013e27b4019803b060a4c3c859403b8bc214cc7c482cd1262007a019c3fb26ba17842998f88805304ac00391f724da0f740f28449125e052c6728077006600bc014840f04ba04ec1fd8301060a002c478935702fe27ec050803b030d00ce8fb812b03ca11240038077248e1bd44978ce524da052c1ee845100320054019805104ba4514050813b07f60c0400588f102fe061c5258f26830f11cc4fd83cd030e06e4c038cb483cb079482782c883cb))))) (q (q (q (ReplayFast.packedGroup 6 0x1a42d4888310c24f3c14680f1157e04e4351809d098210ac2178a3314da159421d413980c601f40408e611c99029602e8a0514a20174545805f00ba288c031947b103e22140348aa1000a2b4c40d8869258e1d0403d807f01021c541ba85c72ed6029453685b3246a235451986a321c22afa052c05d00c605f49698ff480d3017403f8083151613f42c185a914a1018e02e8ab300d22a8405288871042018ca3d8a0480c7017455980691542169439f8063134a029444288d7279e2afc3518a50814b01fc9808a8a80d3017403189a500d2003c502406980ba01a4559406380ba2acc0528aa100be288c03189d900fe020c03e808102b6281462c8ad328e20bdc11997b4814b017403f8081014a529c50240a580ba017c511806313b22acc2ea947d14a22b4c1ce86a70b5e1cf4b3c406380ba2acc03189a500ba0294502805f1446003c550817b1a322b4a052c05d00d301fc04095d314a208b42d794530d46515455f406380be01745118063140a0e7c623406380ba2acc03185af14a1018e1c9805d00fe020c52886a700c62a8439f946111ae490c4429651286a2afc8158a6c80c70e4c02f805d065e01fc2de816900c60da4742406380ba29443538297061e20ac92b924302325944b738be10ca22afa02ec05f014a17fc034891100ba018c55c899d13960e940cc406380ba24440b8806902725654031807f01061694129816502f626ac52a8a710d4e477a09cc99b138e04e40ccc30f1ed905ee1d2807f010651c497192c282cb01fc4ee89cb131226f44db85cd0d4e092209cc9c7074a2a9a034c17100c61c0c391831b00d206640b28139150a05ea09cc06900ba04e4041807d19e25154005900a8273018c0cd83930271066e0348063063601fc04189bb033634dc88b833d26224a7c88190f904ca3cf20cdc1650e06018c18d8723150a06640b8806902f71a5c285967682cb05ec031831b0e4605c402e83930e060594b5585eb02ca01fc041819b17fe46f4890419b82ca005c061902f0661066603185c302f601a418d872300ba0e4cb60959f07020d5c75c839a832b1c8c1cd417b80ba018c034829302f622f41488393032a34dc0cc9394832b01fc0418195261a4a7c8888f3d04de43e20bdc06300d20a4c18d872302e21c0c03d8a850d2e59dcbbe8a350a1501a602e817100d24a24965824080d3018c1c9831b00ba05c41c587230e0601f4040813920064e745ff84df00d2002a0b8c32500c705c4031805d00fe020409b817b29220e8c40c882f07c20bdc47f417b80fe0204a5389aa82e301744c789e102b701fc04094a6827306749ca406389de1c7ca25806300ba04e40ad8767010201fc886869b00fe02043188637127e292c884866519be43f20add6db0e3e1c0c34a925103c2164479f413980c61c7c02e870302721a54b2a9251111e3cfa09cc06302b61ad438f870300fa0204ad996552c6e07641e89199203a0ce4527406380ba1c0c0318139229e017403f80830102442c17486b90455056e381813983363912031c71f0e06020c03e8081204634dc03195b324a22aec349940080c71c7c03e80830102408c69b87031e7e0ba40ec888f0d7243b202ec703010601f4040805d0566018c0ed8139204634dc0ad95b32caa5f540e181152299056e02e807d010604e415981db237a40ea09cc1db00c60acc02e870300fa04e406a80d32db6137c26d83d7039a0afc0bd94df23321a5c38087230e420b4449f91c105ae056a09cc1db00c60acc02e870302722fac0e681710e3e56cc0e18bfe82e32fac03e8081194a407c040807d17d605ec7e8902523e64bbc29e8170839b01745f581db00c60e64b2a81cd25fe0b0a0e6c07d00ba020481381db2caa409403182b304b6407a09cc1db00c60acc02e807d0d2a595409c87230e420f4c49f8a4b23820afc0ad817b03990afe0ed965500c60acc02e807f00fa3fac7f6825b1fc104e634a8138839b0b5c168413983b6595403182b300ba1c0c03e91f309662ffc01682bf02f65f54168817105ae04e416c81cd14310b66acd8287112a17f216bc17100fa096c81c853d1fad0b4603e903320623f4c29e8a7d1522173453b42bf83b6595403182b300ba01fc03e8feb1fda096c7f092491fbd096e3ab81711572172455341db8566017403f807d0102096c0ed81e11a6e3f7434a92510bd5096e159806300ba5c2c90687031a6e0f54a6f8abb00561c042f6807d0106035427284e10c62096c49f42b78b8652a2031c2b300ba1c0c15f80630e3e5b6c5ff828d05a20dfc5f54063857e0adc159805d0e060b5c031828d17d6070c2698bff26f61c8cba742d780ba0acc15f82d1858a4f3c1b9869106f50afe02e807d01060204146902284b740d412d9016856f0acc02e82c501e24f3c86d41cd95720e8c5944171942a2a441d189f480bb0acc02e8171222a060c03f8081056e073452290e913f1073603f80830e7e0734a1a42b780fe020451d90e913dd07364438821110a51ecb5089ea82e3017403f808302e227fc54c947b103e4454442943514d105c60b882b7045101760b8839900ba34620b8c171073201fc04191152ffa0afc16893cf039a29245088a4528e2173444288eb2b3a2a244db41cd85ae1a8c5558a1b29020c6c0e642d785ae060c03f808300fa0b6454a8b6b286a10bca4f42d98106) (ReplayFast.packedGroup 6 0x40ac4c78a130306156403496be80bf017402f8a1900ea02a63458a1a80bf01740be8093045a017c2a98a1480bf017479680671365017602f805d122101a63538a1080bb01a402e88fe80d308cc03440a5a4d24be2034c2f702e201fc041807d01020a9c1d687f90fea1ff43fd86e30dd2490c92587d5106611841969443240a0f9c08c81890b06560a02ec05d010601a405280a9016202cc4b8897512de357c440888724862084a3d895b041a255cb27822d196502ce034892d00be244405280a9128e24cc2d5807f0106510c0f487cf0faa492c41a945d0b0102c605880a9014a01a402f80b5041a03b409080b3290e27e205ac0b1015201a402f80b501db297c5b58a1301da21f4a2140b580fe01f490280b30fa6271c9219816816701fc041807d02c102c605280a9030601a402e807f010625c44ba89690e7e50d44408887110a490c41088d728f6256c106815a815301a402e80a9016202cc4b885a712d102ce2d585b514bd02c603d8947014a1c7c05485a30ace44ac2e380690e060174058946912b616ac4fc40b1928e01fc041947b290e207c08c88851ff613dc2c2892c8153251c052871f00d201ec03f8083015216fc2b3912b0b8e02c44438581125902c605280a9128e1c0c2df9469104251ec0fc40a980fe020c05887d30f9e490c92592c701520294034805d12e2297ca3d812113f2552444c89c68163017447c80ff124102a6a1a858309fa2962052c94d014a02a40348171152a16ac02f8a1900fe02c459483a32e3a29f2058c0a5015201a403f8a95010602c4a4a8a7c81630294054817100d22a542d59595110a235cafa8aab0d462922054c07502e201a4aca805f00fe02040548a17153202c41c889f92922206c9218efe816301a44a387030ea216fc522817b14bd02a64a3817100d25654381818d02b2059454185ab052e02a405880b3016a01fc351817b020a062c3a885bf124105662d589470e06017c03f808300fa5254441886103321d442df81591436525c509415980fe020c27e85ab01020564b8e94f7073a1aa41b98136833301fc0419495110e208427e85ab00be02041c882d302b204da0c6c05f142201fc0408199110e1f5c4109491031a0e4409b418d80fe01f4902818c833301fc0419495147d06364a387030ea216fc51d418b872227d20b2c05f142904e66958f50814b017447c805f00d201fc041807d014a2a9c51381e9031613f454840a580d201fc041959500be0294a2187cf249651c43ea88350b620a1c3e992430fae07a409c8a5f024251040ee89c6827301a4aca874900ba01ec5228cb30d4608b454c964f008a271a052c5b100d2017c03f8083142e51c444388851042235ca3d89e1051a28443518a7b143501a6052805f00fe01f40b8813900d227841c890d714264814090924e80d305c40b2894700d204e4052870300be01fc041944303d21f4c3eb87d52486227c41a95492c9e605c1f383e3023208b4179839d2b66171c3008549293627bc1c89469058e16242c3860d21dd05960b2806980d2253209cc069031a0294505839100be289c0b881391572510c86b87d314e221a409094c5152104e6052806914160e4409c8946831b02944a38703000a066459489cb07220634a344199928e029438181990b7651a409b419982e2029402f819913c227bca2181210fa621a4a6289f4833305c44a3870300be0e44a34818d136626f4a2181210fa621a4a6289c2831b5aac2c4962882e3017447c415b92ae593c4b7822d10d213e42a588ab2466187c31f84230c9e25e2052c05d11f201a44a380a502b6059455c94af0232521a0b2c0051265056e052807f00fa056c002818d16d5056e034807f00fa063453840a582b6587ca21406980be0174034895d014a05c403f807d21ae284c0b289e1031b27dca3d417b810601f4351842f2cca21847f3416580d2017c05281711422435c509805d12ba1cf403f807d01f6286c351910480d3029439e894700fe020403485b128861f3c3eb91cf258e52440bd8c9502ca06344ff4165814a01a407d8164831b1cf438194690fc624fc389818d0dfa0c6ca2c86a90e9257fc35189ce831b0a340c6417b8e0627ac14694690fc624fc389817b0dfa0636a4094510b1e0e74aad869c82f7516413f86a90b1657fcb3b89b680d301a402e896301f625e435180a5038e251c381808300fa51a40f1842f0982217c031896e80d3017403480a482e301741c8815b02ca01a64ad806912de2084686416580fe0204a2187cf258e0b220adc05f122102964a3870300ba017c03f807d014a257450c85b928d22784a3d881f0faa481450994af023228442db818c814b1cf44a3805d014a0e4407d813914922aac35189750b6e01fc041807d11721d2443087d709820634211842f0232524c5b541398b724e52052c947014a2ca403a84ed13fe279c065867f127d029603f80812922206c92180a500ea24ca052ceff127101a602e805f00fe02044ad949112b9018e2a596e880bb01fc041805d00c6170405287f524964b1c034947b15422814a1a839324fe29b2034c05d00fe0204031800515a6017c51180a50fea4b1ca488a0507261cf43fd806900ea294462a966514da1c1ca5140a580ba01a44d2806300be288c03e807512022afa034c0a5001e017452880a500c601ec041807d1542)) (q (ReplayFast.packedGroup 6 0x18e45b185af0d4602045b8842f27f2046493e80a3046e0792051c5bd07ba17541c98169001e0da45d28be12dce4562040cb630d4601ec5ce8005171e16bc1ee86390a0202040f69741023254940f781bf247d020603d8b9d000a07b457785bb16c61a8c03d8b9d000a2e3c2d7949b14820b3c08c88892d36578c08480a32902549409b407d95de081409795b680f701ec0f7873d07ba25245b1807d00ea2e3c2d78081160a1a9c3a488370152320497d40a9872605a477d862b013e38440fd408180f607bc07d807d80f607bc5b1873d172a1a8c03e8b05001e2bbc2db88a110d22ad45b885bb0a0208dcb8a407d972a01ec0f78b630e7a0f744a4823900fa0c9c196964f061a046458e808102d253ac5158a5705aa03a4994834c810308e43518aef24fa025c2dd8faa80fb2d8c351880d24861d249dd80970b5e2dc45778b8f0e0e264203dcb6307460c447b68b0507ba0dac03d86a3172a01d4315807d00fe193445896d880ff04bc1028c8101dd01f603a8b8f0ea60f740968c810c0a2df203dc3a306223db4582807d0b6601ec3838b7080fb0e8c39e874912960984577407b8b5e16dc5c792d32945017e389873d11aa3c4492586a90221017639e82ac809708d435282f7106e1ffc6ed83e10552533409b401183ae4a22006c05d00ce0034462805d00f6017c8e4868b0d1e00445628a3900ea52dc651401180ba012c00688c500be1a3c34591c90d0a24fc318801111ce20bcaff83430d5251644c9899f09da52dc494405f80ba0034462805f09da270c7d189ca80f70174342815b127d0046006882f10220174025801100f6282c4d7830f0d0a4b844bb893e80f70034408805d0096020403d87112f8209ac824407b810201fcae9822d00ba515434589ce8023004403f80810096017438595ab0d520034417963525f101a603a8b288023091402e400d80ba019c03d822d002202a41628a6300d201f402e8093001e02740ac872f0a92346402583dd001e03c41798391051a04e435482e507b21bf413f8ec9137a003453840a980f608b440c805d28aa04ca03dc05d00f6004440280a9031203fa041c62d191901ee0338819100a51ec03d4069810601fc43f94350022217c40c805d012605dc082813e80231fdc00880b302ca05c40bd9454802301a40088233133100461169455010601fc43f9435045a217c40c805d02e2004408285b3133e03b454c86a7072616f40b488a51c8e1d42059c80500ba593c0cd407bac9e26ba034c7d100f601f4034805d0d1602cca2a822d100a1fdcb278067033902ce0258aab288625e2034c05d00ea01a42768b4f15061554854407b8e0e206402e807b01662644099c68b01d902ce03e805d00d22aac7d18a8280f70174396807b026604b203ec07d103251ec02e88050166593c03389ae8167206403e822d28aa08dc076407d816621fc40287f700fe020c03e8081033206bc0c6822d065a0c9c08c86e9292605840b282ab031629120b0c07f010626540b0899a831b06bc0cc805d0166231c43f88050fee01f404094550126170cb0381c3031a45744ca94c31335070e1c9807b292605a477d8129024e3b6ca088030835f0664025805d01661c1c463885f0fee0f7403d808300fa020421181c328aa024c2e18393038e45744ca86a30cfa5184260893f133616bc31881691df654b44ce94091db606bc873800505f1071e42f808300fa267c52686a7098226442d78aaa838720143fb822d2c9e02a40cec9b702ca26220cdc06713110666059839121ae012c02e80b3119e20dc4028199045a3d9c04986ff061a1bf4194892505cd066640280b300ba06241c888c710fe0c9cb2786e9031a066451f8a45047a3fd4524419980ba1a8c0339461138d063603f8083149a058454c4189916a08b4193830d01f62c82059c0b3031228ea0c5c7470b0506260598189010601fc43f943510321f4403e8a4528f648144f5800f12c504fe522800f027d06260b89455132a05ee11687f7009601f404082f7054d05c652687f700fa02048ae89948167233c41b885f010601f403481710b6602cc0bd9455133e1a9c25f417b810601fc43f9435103220143fb87d1009601f411681651336593ca3d9205065a26244c5881712a502ce041807f10fe05c4a1a881902ee08b4059417780ba51540498a99001e03b2059c819100a1f440bb964f28f602cc4e793cf135d05de0b8808300fe21fca1a88190fa201f4a3d920502ee2a64076800f12f105de02e872d00f601140f74171903220143fb807b14d2515411681651332593ca3d89bd008a27ba0b2c07d01023c7209cc04b07ba0a341b9800f027105862d4858282b701ec8ad405f80ba019c02f415980ba1c4438789c280bf017434289a1127d012e02e805f0ec21a1449f86710a7e1adc3188241009619d4325413fa8f627aa082c08300fa1a8ca4c40ff80ba1a2cb2789ce81db51ec4ff40b580ea52dc2e240b380fe01f44ab9205137902c603a8ff080d31a2c02e405f80ba01fc041805f12ba01a42fb8075143602a44d98a110166263c88a80b114260a8cab284ed1a8902ce03e808102ed02c63a9806900ea286c0548a110d46017c4ae85c100fe02048f09115027e284cbbb89e08153019c02e406980d2189c11b8a1a80d30174054805d1432017c4ae807f0102574c4f08393279e) (q (ReplayFast.packedGroup 6 0x26d44c38629028103d600f8723248e15240418c2f00361de403a80f5148e0bcc3829455269250c4944814906ba0e7417194ed2f460414354862b27ce1fc40ac870114a6108c672818309ee4494088812501322cd46738512824b259c7a2953c822304946708110803f006c0418779148e5d3c00f401b803604ce00396de82270f4c01e97b2803700dc041801b02264f9c29087f10895044e08987310266056e041801b185e1c14a2a93e70fe205649fd413382260d84b268083148e01d40608be30171044e0418c2f148e1b5403a94b90e6a1bd4aea81130c9a030405c97972df650c4ba985412371044e34a979c8173020c00f401b80364a24316929a810718ac25680290e0a192c04f808301721d3c099815b010e05840d8866902261664543871f1afa00f20b0c1610c99056e099864d0172192c3a78083013e12b40ad8161a3ce26320adcf5f1e4504ce08f864b00525dba05cc09f095a01d40ad816101721c8c923856f011e1c1418e8a86817300a432580830266056c0b080b92e96125c8e240b9813e01d438280b912f648c42258acd0e3e2fc20b0c15b026601d42e2939482b74e543258521248e00a48e240838e0a51a40ad85bb010504ce88a80750052192c099836123ee125cb75413380ea04ca0add47502590566a3a851c828313a4390936f285e19da09fc07506b61712039c7690da900a601492732a9601cc0a04029805207ac09f41538aba155c6f940298a8e4f9c24b80288283151c0a0835f028b019c01a414183d60d9a09fc3670a8d04e688a8a4682233cdc097953c80d308b45bd80691932322496c8803101a473c467807519a23e7c7d1811119b901a61168b7b00d233b496c8803101a473c46780751ae648947d181111afd01a65bd822d2c9e200c40291cf258e20bc03491c3073e09dc1f180750c5608a434d96d90d5257fc2874069845a593c40191cf00d22e6403a81912d325c6c69a4069ac9e20344678fa300d104ceb2e8723028104b63159547051a4ed4849897a824b2cd46bf8d631ae626e45ea411b8c6241ac35b936f0cda577a088d71b1731042e2a489f106c600045cc818104a2042665e8cc2820b591436a40eba79603aca0686508203090404940ff9dc25ee2006c00d0efd03ee21782370d4609a437386e90c8e57e40e740ef967207a45c040ed8bfe2e22074c567000d03365c480b30bfe00d205ace29140235ba058c0b101b902ce1e080b3019a2b4405a8cf6819b1a2c0668d1f01bb1ae40c940cd89da1a2c066822d28aa1afc5ed40cd8d164b6440192c7019a042c71240cda5b220344678803258e1a2c7d1810b1c1502d6a2a822d01d24b62059cd19016601d412340b398b21cb4a8f915b06c6089c3458cc9008638aa056d28315cd028e79d821f1f75028614d82a1229102060928101023620aa03ec1210a8a531464595cb10d901ee066832c80bb135c7e4403580ba2e54040807b171e2d8c2d78035026e1a8c638403580fa2c145b1805d172a01ec5c785af006a2d047f881c9173a2c7439e9719105501f65b1805d172a1a8c040807b171e16bc03e827a80bb00d45a0894900ba028c039c62b060a251478983cd0a8e4384bdc8705243e0e54a2a809f00e613c422383670776051449880a1007a3c945e1827d0b4202d2051c0351682017427894b7079e278a039c53f0ce24c3a02ec035168201745cc906b0d6e01cc51095592d0e0724972405d80f62e3c5b180d9010200d45a080ad00ba2e741478aef01660e54182937b058604dc13b80a32ba502ce5b185af160a26145be40ad81b202045b1807b006a2d0402e828f15de0df403e813725b2200c96386e50147054c5c38acb16e23674056405d8ca600d45a086b910ee017458e4081845a515406e407d806a2d043f181c9173205ac58e407b80ea01145ca405f8cfe036202ec3672346010a022c4ed034500d601a81ef00f65d545b18b870e7e011429f906b0fc609dc58286a70e921ffc02e8bfd172901768f38986808b00d40f78b6300f60f744a48b9900ba1a8c3538b95160a18ac45a804501e209541b580431639017601a81ef00f62d8c5c39461248601740c486811729017603e8b9d0e2601ecbaa8b870e7e1d243ff8b6328c2490c582808100ea2e3c518935b04665abc17b805f00ba0c541898285055102060068b0516c601ec5c394611146490cbaa873f07ba250c5ca8ba50cfe0744193958d16a6108c213842f08660c5418981190ee62dc43d680db09da04949f990f11b6217ac5c7809503d208147ff407d80f62e1c01a81ef2eaa1cfc62c8d19163a0d54582403580f65d545b18035172a1a8c11b8c70806b189c03d975516c60f744a192d918e2200c35392c7160a0534078810b173229e41b58b9d0e2600d4000407b80f62e740028b8f16c616bc05181ef01022e541ee80fb160a1a9c076807d06360da403f85bd016501f65b8807b173a00145c783dd0c6615c403e807b173a028c0f7800507ba175452b8b1d06d2046476395c481db01ec5ce80a303de02045ca85bb01671c143a882292f760de423440a381022e5403d8b9d014602cc08c92dd01d3069c40140a380f62e740028b8f16e2028c2a28b7c816700140f6949a814749f45b1807b173a00140c1874101022e540518b050d4e1d24410810a814702046ca8b94810301ec5ce8005171e) (ReplayFast.packedGroup 6 0x2e940308e8b1d063a547498e9b07be2a7a013c071004e01bc727407180061b5413a827304da3a549f68ea480731d9c17882ba804f000c72986d4804b02240128e59002a183c77b40258e0e002400a8025004e13843a586f1241e183c038402581b21c1438384490049005605980150122009e3828707089203642438026802b1c0c38385730072021c2768091093e000c00a8f2b04ea3a52043c0910006021a071c0030da900e6001848b0122038c048803901ea13b400187050e061c1c0848e7b1d6e14d405885f5085e1a2c6f5410984ea024207ac00301e900e60018091007203d613a8eba8073024427884ed00061b5401c809100061b54278808f04ea3a3485d806f1d4900e624580030072038e13a8eb48073000c01c808784ea3ada01cc0030e0e17ec01c8d7516d61e540be81210fbe021c0718e7307be39dc047936c81c71c1c09740b38e061c1c2b940918e061c1c04485731cb1022638187070c6613b47e34087838207ca042c2131971015e00187050e9a086c02b406f800609b41358e5080af2894120401580ae1c14383934e8007005400180338e0a1c0c457401580061c143818015134d009e2428ed4804b00947688e56804b11dc23f8e54802b000c3778f2f2cd1000e019874d0de637f406380c50176021401280150112009c043870721ca5fbc048832f00de0fec1f7923b245205240988e771cd2392c732800315aa399a037c0150112009c04290e52fde1c14a95876100dd02c65ee8f76806702c405987031232038c01980eb80ce0d9a019c7070e961c143a683ff03b200cc046970481c70fec0fb803281671c0c01a40b18dde5fa41e6406f8e0a1c0c120806e80671d2c382874d0e061c1c0978032809f2e947364033809e00ca057c4ad116a06149f3407d800e1c0c1ca8f9c803f0c84a08400980121ae4a8f8072801302bc004801f000a1c9c39287090ea601f4058855b0a9e03345bd873f0b4e13ec059867d0a9e31946608dcb042e0c3cae288d50c46189432b8123023a203c19b40b3815e0024058854f00fa02ac00f87270dda038c726868b181635646608d1702424aa2058c07d015e007c39387090dda02c40718e4d0d16024c116954d196102c603e80af003e001439380b301d602c47968f9481d71c9c00f8005015e02cc7968c27016102ce03e80af0012007c00287270e4a1c24376822d01262644059800501d63b3c6e6944681d71cbc46182391832511c3518c270c7e0a2c6258207189902ce65485b30b4e08e462640b1ad7e3cb44d640af803e01d400f84ed0e3e007c00297450e4a1bd435c869914961c9c02c91c101622e640048ad102be112422e91871da646ec330867f015d02c638f872517321a0470d40af99b202bc70d407d80ea007a004c01f00ea1c7c392800917321a047004009803e001439387090dda02c439788c5118e201403e8cb91be23704b27800928c102c6058807d80fa0a02058c07d0d9900261168cbf00124784049407d89da007e058807d015602cc384872f118a20143938b350d16007c65c964f045a379c43f8b6b0dea024c35c80590d3209dc250893b1abe343c2448df0816701f434580b1030602cc00f80ab09f21c9cb118cc11c2635848938f2d1816122408440b3830602c403e87270d1603ac38480f513ae1cbc462880510ce007c059810b09120424658410b8126522c5dd40b39ba233e40594109845a024c39386f500b209dc384872f118a1bb4a9f8399021208cc61a410992763e54a9440f58e4e02acb62872701561bb440288670a2a048400f8d6b17a616f424491e11a7a32c2075c01f09f61c9c05587090dea1cbc46288c710ce21fc28a80eb021213ec09080f4821335842e4923881eb1c9c37a86b90d3212842c1857d1abe171c66085cb26361fbc187973c81d715e40558dd5199e35c4a308059189e09dc68c893b1651038e37a86f928a21d8ca2c40b98d72291c64280dc80fb01f406e807d1b66291a03ec71f030602c405c8e0100fa36cc38f8ddf0e4e33641878e1b174a31d462a85392d4e3074921848928c238b203ec71f0e4e386c71b807d1a5e377c0718ba518aa31c2071c71f183a386c71b87270e4a1bb4969953f1c5a17247168cd915822e648a98ad1044e3d1c09e40b98e3e1c943408b9881631bd4058868b00b22f74326864b01ba291caf9818481631c7c39380b902121c945cc822700860d8c05886811eed02e638f80b91c6e1c9c39289ed148e00a408540b996d61c7c70a84f90e4e334c3928b991b3a11cc3a98dd912e61cfc066871f0e4e334c5b58741165212240d5816281570d940148a4706c902363d0876081074e5c0ff4037a5b23cb4643401f948e36cc06e401b80361c8c923803702b5006e00d801f006e001a00dc11f01ea49cc05c80e313da006c04180eb06b61c14046964d14e65dc4097945528623eb439a80010dee116c610803d015502360418c2f01ea02e400d83090e9e0444a2a95351cfa049409f808d076605bc1c3408d8172049409f835b01ea001c0418a4702225154a1894f1003654d407580750306152418493e72f3a0234211803d0b1e1aa40f383ef022d049607a8083079d044627480b981ea006c03a80b9000e0fac1f787352dd61bd4aea85210c9503d600f801b010603d468993db136a261c5108445047d03d600f808301ea)))) (q (q (ReplayFast.packedGroup 6 0x11471686a3051a03c40e486e1144a29bc6b7400d80b2374c0228e2d0d462a74019817d18d608e40308ccd18e2348c62c8dff02aa56343738313062a4854213842f086600343d9808080c301147168c6b047201646e986a32c9e203403780451c5a31ac11c964f1012218402c8dd30d4610ac33f84bd126e2e6202ec00313210166001805900662644b4a4059808a38b40d180592e8a00cc0da8aa32d2a1594078843a80b3348c1889745008a38b40198c6b047201640668327100a20bc6ed8a5b1add0166022868d1c590116bee8033279e5f740198d23005202e46b796d928aa22c45c4403380b200d402e804500b200cc01a80bd03450166019807500c100ce573807117120114019806500b2006c0778b81170616c411b80732506039c0d140738e7a0a7cac6832d026e1a944028afd105e0772038c5ff0065019601985ff15ce2c5402280ef171201648de8a1c80b30114019811b1ada006c3408d6a806701140198d691ade01840228bd1224e2cd4a5b945501b208b42ae8f2d00ce324a019c0331c52304402c806501b21f2c038872f0aaa3822038c0331c520184a2a822d118a2014b278067198d0196a5b806080b32dac3c48e08806700cc60a81e900ca02e45c480591be60484ab98e0e80b3019405c803300b2348cb4794b701b201c405c8b89182a07a403983e3105a473cb9a4073817201141ce96930dc2265a038cb89182a07a4707855111e501960198e2d00b2348c0328c6b00e236cc5c44071982a01c4666905d1c1d01c618d83e51c1d0196019968f182a0114352806505ee02d2032c73d1bfe0334400867f173100ce019806180ce0192019c05901722e240198bc7179207a48938d0b296e03642ae8fb1119a226cae88d14806702e45c48033296e03647d888c5119a201444d81890aba1ef403081e917ea57446e4406197de2e8c4c28c06806702e45c4870b0e7a18ac0228093045a01845f78bfb1f6615643538f2d174600cc5db406181722e2439e912700ce02bc6fa8c5b0f0901661888061045a4b64402882f00b24b64402882f1006473c1b6806700ca03745c48fb52f6e17ecabb40618126018496c8805105e0c4402ccc1503d249ac3c38b89073a0e7c02c944a80c3024c06f8c1500c202e45c4406183d2181470740598e4e3332023c39d20090116022814524e601160308059008a011c60a8ccd1c5a37cc63e8dd280df59640664047808a01843458c131be21b6409095e9224e156c0238e24808b018402280658d160d3c5ed404580c201646668e2d008a000c1ca8e2d154636144068a0d2d1e1d441108ed7192a374a022c04500b231ac666968f0d4a01943a9868d01990186030805900ea5a3c666802918d6265c52380659bfe0d52030c0ab1712024c116802900ea01940308f2d296e0d3c06c86830aba389a030cbb7185601846574065800601d401480930b8a27a40ab810c80c31cf431784c280bb006c5c1405980b2036434380e51709016600385690ad601642e2961080b3001c2b4856b16ea2e040568b692b9a01ec1198c2a80af000c3a8404f87520c5c40d8821118e204c476946f068e382a019c3910dc20a3464683c5078600b49e940058126013c0198009048200146d940338d16024c027822d0066593c9218d5117a635ec39e809718761f8c5e7404f8d16024c11680332c9e2034467880319d609040278d7b001200146b08fa31ae1013e18b83a91f6a201c6b040338066002404981010d72547c0028db300e6019437a97e4800b1ae40028ff5056a13ac7a84033809e00cc3298a60809f00cc027809300ae14fc35b82af0da9015e049822d0d1600cc02b8c1f1bc2013c63b8c5700b259d43fc4059812a377202bc32f00660934027c08f0d16306c72186cf0d7201cc03284a10dea0bcc07c84d300b238647618277209234b41e5876f0bd217947158e3503d25462019c68500ae0bcc36a832f0d160e94342804f006659fc39686b7134e13b471a4057ae9a00ce19783a5009e1a2c3968057134e13b40194057865e268441888c723921a2c2768cf4809f1a2c60d89a109da109460b404789da036201cc30f074a1c447dc875d2dba17ec3c5969e806738d482e8e18804b5b7447488110d52067a00ac223234d000e07180150e0a1d3400180490482508c10e8e5a800700cc00a849d0072000c08c8057004a1c0c383927d0c660054381929f1c420daa001c057002a000c382874d0e063a7c5d2929f058d00e600a874b0e9a1c1c02380030e9a00e416380570e0a1c0c0274057804a1c0c0754039a53e0052013d5c116d5009600a8025004e12740018eb3002a3b14795826b03723a5a013c0250e06036438380271d8211ec01c4027804a1c0c06c8707004e3afc24080398ada3b12013c0150e0a1c1c94640258e0a1c0c38384ed01b2112475f86b703790056376805728961bcc02b802509da005401c86ed280e077c1ae802680af005401284f109ae1bbc0f08ebd039500e601284ed002a1bbc01c805711a6456c8e0805880af00e4013c02509da005426b802700061bcc3a687030e0e501c2f9935d059a077c20080571d9639fc02e85731d99017629b8f8080af1c143818c390d163d5201cc0030daa00e435b951c80731d2c00a84d7004a13b4278803905de000c38286f30e9a1c0c02b83850582023c0338ea100ba) (q (ReplayFast.packedGroup 6 0xbc00c860922250116120800b00833c04136906c807b17fc0024039a292402414d9150806f3dd45944035838a001600280348067001493e4025aed60032007c501001900160338037006600a43428033006e18ac030800528aa111c396836300020094b6c82af001e0f4c655826b232500de00280330732003c01b954b060a038c3b0808d01e205fc512809d00a60a240dd81f701fd00de01e80610d1600dc0068039019e17340338685179e080c66b403d806602bc0024039804a01845304037800a0374019c033004a018453080370066003c030868b00721a14696831107523db41838d78807300cc033803c806f00cc030868b0d0a31ca019c005079e019c0548004804b1b5c01c80ab004a13b41234025808a0012007c0050726003c4838008801f003c00293cf13a90086111825d21b20082007c00f00ce01843968025060e09041b180332a3a4102019c00f004a0c1c3968067000a0d8c120806100661bfc37c8091208100ce1c9838507b20e2c69582f102d23d42012c00f060e001400e8067001e1de401282912fa63fbc6788ee50e5a0d8c778402580ce003c3bc974f000a0e4c1c286fd2165003e033800507260a3400782ff060a0f6437e86d328b1003e1468a630082003c0bf400580661a140029475296e0094096809300c2019c0148068800b019c01b80ab000900de030868b006e1a1470c40378d16019c025802500fe0e54030870d006e011c06f809302fe0124027854900ed013e049822d0d163cb4042957a808f009403f803700ce1a2c39680b11eae016402788cd0b9e25fc44d8046806f01fc01280610d16283401b85530d0a38d201bc68b00ce01644628805012608b4012807f2a96068401b407f80ce0016002803d80c21a2c3428cd6804b0094080403380ce00e2012c093004a019ca3a810d2f6618ac0308447286202e439680390e56192c01e843d022601fc2c580cd015a00ca012c067013e1cb41b1862b00c200e4049864b296e50c41a8802511c9027ea3a8a5d007213c4274979d076600f2030c09f00ce012c276809f00ce012c396806102161d8404983630a7e1ca411188a71ec9042e08e882680c3047404f8241013e1a2c08e800900ce1cb40588761012614fc35b87290446254497686f705b6238c030810a823b027c29f811d0d6e015caac8ce3012616f4394411d856a0e64049409f8c62288429f809f029a4c3a054c0b90151045ea49800c81bb0e6406e41118b320032011c023001902a6a2a9475022602a4bee40ed8df603b2085c183192e3d6c6a88c431875042621480d8805715ac00340138056004a052c0a519f9040e15c827504e24aac78040f58562015a001c00323c103be00181f481db000c0b640eb80062242071c0032ad5037e00194a281bb000ca9f40cd8006040a05ec003086102d600193828167000c68e40af80063932056c00308b5025e001866e812b000c2fc409180062422047c00327dd02260019280810f000c55640818006487a03fc003242101ce001870080e30cec470406f846e1f9a032c4d5042100e639689a1007101860048f5500b2231446188cf100a203c41b8cb100c2336c3398c8680c30f8413196dc80b351bc674404f8d16333c60b927b16d5012e3968742802b19ac00a403981b21a1c06c868f1731009600d945525125e74012945527ce18ac04f844b088e02e401e803329da019cba9403380664f9a012c62b013e51549f3928908965e7422380b9004a00f4bef803389325d9a012c003031e01d403f400d80722ce40068007004a012c2b78a5b0065012e0018b5b001a001c0128033009603642b38b1516d22dd491a886d101a5a9cbb28afc804b0094006804f000e15a45c18473019a2dd400680070a922da427c873d1a962d6a027c0391671012e01c800d24e62ce201cc00d01da00e40278afd16b61a9c39e800d006608e417b86412ce204dc58a83930636012c9dd86810d1a2da45c2937101b1013e14b8b5b15fa00cc00682b7001a00cc5478b812d8601645b4804f00710166076800c809f10bc11b8064808b445400440399706009600d800d806600345c480090272547c037806122b638aa006c00d00c2009414b97dd17b60034030804500b2009414b97dd0072332468f83171ad60e9429f8277009e0dc201cc003008a0184019800d00b2009414b97dd1ad633241d28991010100960018061001a011402c8033007239340128d6b199238941d28072804b009401c804500b200cc9e7862b2db257cc1b1814d190609546908000804b00e4012807081033894039c97f1c1501c6030800d008a35ac0a686851ad900e603097dd18cd0096012803900df1a140064039800601840068059006631a47158ccb1c9a0694713826b007100961d1831100c2003402c853f04ee5e3c92c8819045a20bca2a92f91992098c01240618d16003202cc06700190116006868b008a515401497da808b000c01980452eca0c1c0064045801a0c1c0228d1f15360682022c00d060e389400680ab171200cc88a8df10ec21564a60400d808a38b411b8061001a00cc0378e29222a01646e980451c5a1a8c6f98153085901be001800d1c9a00ca032c6a30e7a48541008c9480c301640668dd3008a38b4351806126723332030cdd3008a38b43518059019a31c4691873d001a00cc1cc80591ba6) (ReplayFast.packedGroup 6 0x1040158029000e00cc1af87310112366c0434045800a00cc1af8ee48077001400a80410056060c014812f000e152402d803b16d600f400d8305008a1eac7a2871901ad00ee0028033002a01040158183005204bc1af803d00360c1402287ab15ae501401d95da80b7001400a80410056060c014812f000e152415c8027007a006c36a8f45147a1aa413c80d7085e04845704041800a010400a800700ee15ba020c0050036010402d804d02120a5202dc0050082090400a8029025e001c04880e3154a3c02020c00504820054003805100de126c227800500b600cc00a8029025e0d7c048804104ea4bac838406f802a00a4097809120ed016e00a8029025e02447804051800a00a4019835f000e15240f8804d187a3c5a014c0bd000a006c01e805b002a060c019835f00a22c444918b6d16e608dc351873d18e20d5409b802915f10146002801b007a016c00a8183000e1524037880910162014449886b00a2020403f9189085e2e2c5cb806316f101460028015030600cc1af80070a92002c6e6805101f610bcb17406f800a006c01e8015030600cc1af806f1b9a0144072868116065a9c58d406f800a006c1cb905700dd013e00283050066013c1af8c371f4901be00283050066013c1af80e5005227b409b8c6f0275016e00a818316ba016c002801b00660d7c5878283123a4b64b53813703422bda02dc005007a2d940038549100a5ba45ac404d802a01ba019c00524e603140268015019e3cdc01994050086031402d40cf800a034406f84f9018a00f402680070a92005406781830a2a219443691cf10de20340c3838f09ce08640008c21302e1b6c58d8b1f162e482c2e786653015033e00280c5019d037e00280c501be033e01580ce81bf001400a803d16e60134068812f16d6173c84f803124e6031400a8b6f1622097c02140d181a2035e00a8b6681a3013410a8005009a0054097801b0a8e09041079072819f013400a8033025e01d2066cd0301f6345a026c0050a8e49cc066895900360e5c00a80070ade07f42e082410432013477840cd800a256400d803d072e001c2a48015005649cc0c18547019a373406780d10d022e6c1528b8c81a3001400a8183003600f40038549172e0a945c540cf802a060c57d8b6716fe2dec5bc873d047210bc31040cd807a2d9400280150306256400d873d16ae2d846e68b5916be2c3c27c930511a90326614823118c101ae035810304e641c2058c74f00c101061338040811f00141af83fb1b36561c15c4061800a005400380cd011e5934b0880610add024600281a3003628f2030c137000a02449398061002a04bc15c80b1019209d41388f00819352c41209431043610f44c340b18572088c7829091211609cc1b7907120a650c494781728123001400a92730121029e01e8f44812350149308ad7062e00f47a287170752312412583332ff22042045c005002a060c939808b002a2b8c0029549101621ac401880f061e005409780070e6249cc2a486db0a2a13dc27c8bc50572092c043809106660efc1d48c0e81172ecc5d68bb90a8a2ed200ac10d002900667f18084802b00140038aa5000a001c2b480150e42031a00ac005000e15a439a801507ee296c3a79273071e0324032804907d20fd41ca80e907ba00f400d86d50482002c503822305de021c12c8505001e147c00c80b1041602b405390af20fa403401c8e62802b001407480070ad2296c6508005000e15a4939808b002a413a045c00500ae01f400392730a3615a4044808b019e031c31896ac819f18d4210408b800a001c07485692df601cc04584d3020239f4365813a81934b9cb7c852e811302246d240c782160012046c08d137503164ac8004815b02b4bc58b90815b174405640bb9f16455c1379192815b17345bb40ab82660012054d36f000901ce00d800480a718c40394015a0d6005402980568143037c78a4085801e043a029cf4f00f900c6068925e804b07a4029401f822a033a00ec5152a720822006c08d007a01fc006808b0176031406380c9003a02b405e84a4801b017403f803d003e003405480ad01561394995401f87260a441c583890dfa502a006c07f010a0e4c00f800d1922341c76d8031071600943608964801b00349ae80ac801b01fc1c980f701ae1e940e9896d0019021604280a1015502b6046807f015901d603a90992516426c07f97e11e0d01d6078904f213500ce05e8113006602f40898075034628f2019c02b0065044e07480048073253c07f803882232bfc583827915f50436002811b0219043e03e8110802b41ac29f90a3002a446a06ec0dd04f10436002810d02170b2c085410d892e1ccc00391c48217068c00d8b928203134ca3c40d988ae0362036c06d01b103fe23f80d881e311dc06c40e3890a036206fc45d01b103762a880d8819f15e428540b98af20f52058c57902f100362cd800c815b167400640ab8b3e0032054c4af00190286258800c813f163400640938b0e0032046c16900190216283800c80ff16f4006407d8b760032014c029034101de03e8004808f006c02340699346053a033c71b24a9018618582428013002470140598306043a02ac5ad00a9014e0909572807300e40299021053240a2029c0a10539013e0278aa5000d013e894849d2dbd012e3918aa5248d012662080d8808f))) (q (ReplayFast.packedGroup 6 0x43cc9d2802f005a140c20d9123222a0044000825701aa281a00cd6fb0171003e2fb8ef9003217dc6198085241e008c00a800f0156001408380312642281c01f86d4800b00ac043811700e608ec00280cb181204ea018c02300fa025a014c5f701d1001e00a807300b61aac35686530ea61aa436a804b01f20b2c02e805509d2001c03490b51812276c0188cd50052022c05980bd231e196c32c8681219644bc880961d01c21dd202eca4b09d21a6431a847080b701cc340806e80631aa436a86530ea60e743ab918f1696082c07686990d36024c07a40078d521b543a98007019e0b840188cd50eae463a000c08f0001011e03880008087039c000403f81de000201ac33b000100a619f8000804f021c00ac01500010086010812f0466009c0c1807300ee0a5c1208e6f20be0334352958c804f000401382f70042037c039803500522baa01ac233065a20243fd8e3100522d7a013c0010042037c040803500d600a4013403b808e000201ac23300f60102013c07300dd00860278f3700e61a0451e401794ca126c03c95a3139a02fc21f4001807e01cc000814b0f42005c0628a811ec900060628027006a000402d830f00c2019c02182510ea60084058875c800301d401d80db00ba01b40008b6e80db00ec06d8b1080bb01745bd8b13000301b4000809080bb00d402e82030121017603f873d007613e42a480731632352c5874035806a01b4013805d011201ac58b8001171902260448b1680bb01b402e809080cf019c030822700850246036802700fe022601e8b9b0086436481e94b1004202c405d407f807a2c7a02ec5cf00822dec589800184a20e9402e800080eb00d4013807300ea090488a80c880eb00d40368ef10182097a036caa50075009e062803b004e036c063402780e6009a02ed0d9207a52c405d4027818a00d403b812f004e419407886810199009e03b8f37280a009c1288001044e436412f8f4500da44cc05180fa806b031401d8089209e00ec02c805d006a501479b8075011202dc8ce825102b900d601d8aa50076016402e812f00ea425c01a809101ca419404480d308de426c8238f0701c22ec4307909f0a7a01045bd8b1309c6036412740758076016402e812f011200d403a806d9e8a50141d280d080bb00ec552805d02fa00d403680b1006a01fc01d80891f16038c8cd406d8076186c307803500fe02242fb8c3f020202c47c590d12342425c8ce913300da03f429e809b1191040601d80891f8103ee01882ed234103de2e485d11721025e0cb805680230044095408f8676025a023c0df011d001602380048097012c0024007800e0412078c0071db103a60038c2c81cf065400240e5800e4f5206fc007043d032e065800481af001c4fe40d5800e5912069c0071a5503460038d82819f001ca7640cd800e350a064d6eb000902f600392fe8163001c0a140a79e760012051c0071411027e00389668123001cba9408faca60012045c00724dd02262b58004810f1c8c0024081800e2cd203fc00707a501de003820480df001c59e406b800e2cea033c007168501860038b3e80b7001c58540598ace001202ad747000901469b88004809f046c0024029800a594c0d1401b800a152400d936f005101369238004808b00142a4955e8083001c59b403fa972001200cc0d30186035426b8018807747dc0024033800e028c002402bafc2273408b401f800a039c002856923ee0056003836080132d9c00f800900562dac0c18007000a2cd482e81e90c0a31fc39e801b19725d2c00a86f907ca30a2015c03d16e500260028007003e0714015801b007e00243408e0480570014015801b16d900ae015801f000e001401f8007166a0e946c28803101e019c5b7402b800a001c00f801b007e00a665c86811975007e002801f16d65d1c002801b03462db200fc007000a2cd40f48bf30e46007c44b92470a92181a00fc007166a07a42fb820500522014039801f287500a6097873d014e39aa00fcb6d000e2d9c59a82371dfe0cb419387ab24c20c3401e83e516e500761d1878c802b59bcb7b4007800a001c00a854900660d7c020802b0306007401d830f003601140148ee3064e2dac00f88052dd2379c34080e516f500a600a802915c6001400d803d00760c3c00e8015008200ac0c18029000e00cc398854915d22b945758af100b213e438e873d0b9e1aa4ab3868120c6187c9a18aec807700ec022c005045a007400d804f00a100ee002803306be00a400a9405003a01040158183000e1524adc8b10803b00140038aa50039007e01e801516e500760028015008200ac0c1802900660d7c00385490076011400e8b6b007a006c00f940501ae3d1451e822f1b09007e00280330082007400d803d003e0d7c1118029005602c400a812f00d6100409a808f009a3bf483a86a101910076002801f006600a4020802b0162016c27b80150306001c2a48055004e007200fc005006600a4020802b0162016c37f835f04460054112838b19e6007c04f806080ab0014037802900ee048401e801b259a0154578407780de151409b406f800a00cc0148041005602c402d86ff09ee0d7c111807700d60e1400d806e80d700cc00a8029025e4aac03581031e0901de014821480df00140208029002a00ac0c18033000e1524045851510da0754066405b800a) (q (ReplayFast.packedGroup 5 0x2c0028015007a000c2a480a9009a00245bd80870001000e0028003001e1a8c0278012800700f439e873f002e0034001400f807a00442fb8019114a003c2fb80192dd100062a585cf0406000200dc073009e068c0028b928003000400d40198002060a00bc00102cd00560008080802700046e1401180022dca007c00116cd002e0008b6c801300047024007800a013c5c9400580b601cc01e8027000a002c3408aeb172e001c057800103062e2c026854904f22de2002c005007a01cc3408b96800b00040be8009024216d40058681000a20144339817065a0ca496e822d0dd21454022800100e605f40048c87198200940ba8cce800b001c38988e70eb60e8c0058653002a0e74002813680171a040398b0100020084340800b007a01cc5cb400b80e6005402d8681001e0e8c1ce868100162c0409b82f707260c6c0468385116e2d7a007c00701320bdc58040058722010a001c00100123012000c00100a2032a000c0330006007c00080f309e9000e00f80030003007c827810d0002094c039801f000a0124078805f0199001600280ab00b201da002c2530001000e0618078800300f400f8015010e029c00080770025000600a80010006003c401886f010e01342a48005014e082c5c89129002203dc2a1807304824e5c07f8f62802700540008003001e200c4378087009a15240538b91000a2ddc2a1845500e60062007c087014e01cc0414003802a001404380a70006003c00980011652005c5c84019810e029c894810d0092068c06640138b8626c41cc87c9036e01ccb7d809d002602e2007c015010e029c07440038002005404380a71722013400281190a4a147c2918209100621bc00780e90005003e0008015010e029c08c8209100621bc02685230a922e44002845500ca150c0084003a2520124043804d0a92029c00180d7001e03dc38a80a101e1005e5bb806b003a2ba2002c0150002021c0538b91002e01ac0118151010e029c59483a3014a00dc17981190009005e00a8087014e3be2008c00116522e442e180410746311c0018c62801f021c02380528003005401480ab001e000408680110bee021c894801700921354075803518662ada00bc5a50bee035c04f80dd0d52001ca1080f08023051c90784a10a9217dc8948049146e035a000c5f7001e0004008810d21025bec15e4011824e0062000c5f70052170c00780ab002e082c02b8399000206b49ab90810df6192c120800b015a3d8c07191608003170c05580570a3e04a40d480150156005c0148001001e17dc2e185a50a92021c0d9839900e6030405a80d5012a1b5401c86a90221000600a80ab0b86) (ReplayFast.packedGroup 1 0x278005003600ec5c6803d000a00040278b9a8003013c00280030e7a00042fb801916f6018c4d48b60800701cc003400180e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36174 : (runProg 6 (evenMask 217) (s36174,get4 s36174 0) p36174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h52 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36174 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,Z6946,(R u1 Z4 1)⟩,⟨(R Z805 u76 76),Z4400,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1656 u128 128),Z5016,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2477 u64 64),Z5777,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3737,Z7095,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4598 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u52 Z1832 52),(R Z5422 u107 107),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6206,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z3984 u12 12) u76 76),Z7325,(R u1 Z395 1)⟩,⟨(R u120 Z1217 120),(R (R Z4778 u12 12) u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2115 121),(R Z5532 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6734,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z654,Z4115,(R Z7596 u28 28),Z654⟩,⟨Z1487,(R (R Z4876 u12 12) u76 76),Z1487,Z1487⟩,⟨Z2319,Z5652,Z2319,Z2319⟩,⟨Z3325,(R Z6829 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,Z6975,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4462,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5050,Z1706,Z1706⟩,⟨(R u57 Z2509 57),(R Z5810 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z295 u102 102),Z3773,Z7138,(R Z295 u102 102)⟩,⟨Z1088,Z4643,Z1088,Z1088⟩,⟨Z1871,(R Z5445 u107 107),Z1871,Z1871⟩,⟨(R (R u117 Z2771 117) u125 125),Z6387,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4011 u12 12) u76 76),Z7385,(R u26 Z459 26)⟩,⟨(R u121 Z1279 121),(R (R Z4813 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,Z5561,Z2173,Z2173⟩,⟨(R u121 Z3046 121),(R Z6754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z690,Z4232,(R Z7738 u28 28),Z690⟩,⟨Z1555,(R Z4928 u107 107),Z1555,Z1555⟩,⟨(R Z2347 u125 125),(R Z5678 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z6859,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7037,(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4520 u102 102) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1752,Z5250,Z1752,Z1752⟩,⟨(R u52 Z2572 52),Z5855,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3854,Z7204,(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),Z4688,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1949,(R Z5475 u107 107),Z1949,Z1949⟩,⟨(R u120 Z2857 120),(R Z6542 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4032 u12 12) u76 76),Z7497,(R Z518 u12 12)⟩,⟨Z1374,(R (R Z4836 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2209,Z5591,Z2209,Z2209⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6776,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4334 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1589,Z4966,Z1589,Z1589⟩,⟨(R u126 Z2390 126),(R Z5711 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3675,Z7069,(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z4560,Z969,Z969⟩,⟨Z1788,Z5276,Z1788,Z1788⟩,⟨Z2626,Z6054,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z339 7),Z3879,Z7293,(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4740 u12 12) u76 76) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5509,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2943 57),Z6699,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z628,(R Z4078 u102 102),Z7543,Z628⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z4854 u12 12) u76 76) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2266 u12 12),(R Z5619 u107 107),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3254,Z6802,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z751 71),Z4371,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z4994,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z5742 u102 102),Z2431,Z2431⟩,⟨Z3500,Z6923,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,Z6952,(R u1 Z13 1)⟩,⟨(R Z809 u76 76),Z4418,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5022 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,(R Z5789 u107 107),Z2481,Z2481⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3750,Z7103,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4614 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1840 u40 40),Z5426,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u52 Z2680 52),Z6279,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3994 u12 12) u76 76),Z7336,(R u65 Z421 65)⟩,⟨(R u120 Z1228 120),(R (R Z4799 u12 12) u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2128 121),(R Z5541 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6739,Z3018,Z3018⟩⟩,⟨⟨Z665,Z4195,Z7614,Z665⟩,⟨(R Z1497 u125 125),(R (R Z4882 u12 12) u76 76),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2325,(R Z5658 u102 102),Z2325,Z2325⟩,⟨Z3337,Z6836,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3612,Z6985,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4473,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5212,Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z5821,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3783,Z7154,(R u7 Z302 7)⟩,⟨(R Z1098 u30 30),Z4648,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1894 u53 53),Z5453,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2825,(R Z6411 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z484,(R (R (R Z4016 u12 12) u76 76) u107 107),Z7407,Z484⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z4819 u12 12) u76 76),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2183,Z5570,Z2183,Z2183⟩,⟨(R u121 Z3059 121),Z6760,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z695,Z4250,(R Z7750 u28 28),Z695⟩,⟨Z1566,Z4935,Z1566,Z1566⟩,⟨(R u62 Z2356 62),Z5685,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z6868,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,Z7046,(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4527 u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1759 u102 102),(R Z5258 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2596,Z5939,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),Z3861,(R Z7217 u28 28),(R u71 Z326 71)⟩,⟨Z1129,Z4702,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5482,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2862 117),(R Z6559 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4044 u12 12) u76 76),Z7505,(R (R Z541 u76 76) u107 107)⟩,⟨Z1378,(R (R (R Z4840 u12 12) u76 76) u107 107),Z1378,Z1378⟩,⟨Z2242,(R Z5598 u102 102),Z2242,Z2242⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6784,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4340,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,Z4972,Z1594,Z1594⟩,⟨Z2402,(R (R Z5717 u102 102) u107 107),Z2402,Z2402⟩,⟨Z3446,Z6897,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,Z7075,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z976 20),Z4567,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1813 u107 107),Z5287,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2655,Z6110,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),Z3883,Z7298,(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R (R Z4744 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5514,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2947 57),Z6716,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,Z4083,(R Z7568 u28 28),Z635⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4860 u12 12) u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2282,Z5625,Z2282,Z2282⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6808 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z774,Z4376,Z774,Z774⟩,⟨Z1633,Z5000,Z1633,Z1633⟩,⟨Z2443,(R Z5756 u107 107),Z2443,Z2443⟩,⟨Z3517,Z6928,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z6960,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4427 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5029,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R Z5795 u107 107),Z2487,Z2487⟩⟩,⟨⟨Z263,Z3756,Z7119,Z263⟩,⟨(R u117 Z1064 117),(R Z4619 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1849 104),(R Z5434 u107 107),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u117 Z2757 117),Z6335,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3999 u12 12) u76 76),Z7347,(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z4803 u12 12) u76 76),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2151,Z5549,Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z6744,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z679,Z4206,Z7636,Z679⟩,⟨(R u126 Z1535 126),(R (R Z4888 u12 12) u76 76),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,Z5665,Z2332,Z2332⟩,⟨Z3352,(R Z6844 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7002,(R u65 Z34 65)⟩,⟨(R u26 Z873 26),Z4491,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1730,Z5225,Z1730,Z1730⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5831,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z307 7),Z3823,Z7175,(R u7 Z307 7)⟩,⟨Z1104,Z4666,Z1104,Z1104⟩,⟨(R u117 Z1914 117),(R Z5457 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6479,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4022 u12 12) u76 76),Z7420,(R (R Z490 u76 76) u90 90)⟩,⟨Z1358,(R (R Z4825 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2188,Z5576,Z2188,Z2188⟩,⟨Z3107,Z6766,Z3107,Z3107⟩⟩,⟨⟨Z701,Z4316,(R Z7756 u28 28),Z701⟩,⟨Z1580,Z4954,Z1580,Z1580⟩,⟨(R u62 Z2364 62),Z5693,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3415,Z6884,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,Z7056,(R u65 Z68 65)⟩,⟨(R u20 Z926 20),(R Z4547 u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1763 u102 102),(R Z5262 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5986,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z330 71),Z3866,(R Z7248 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z4730,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5489,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,Z6602,Z2869,Z2869⟩⟩,⟨⟨Z599,Z4054,Z7515,Z599⟩,⟨Z1387,(R (R Z4844 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2247,(R Z5602 u102 102),Z2247,Z2247⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6790,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4348,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,Z4983,Z1600,Z1600⟩,⟨Z2413,(R Z5726 u102 102),Z2413,Z2413⟩,⟨Z3452,Z6905,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3719,Z7084,(R (R Z188 u76 76) u84 84)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4587,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R Z1817 u107 107),Z5297,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2660 u116 116),Z6122,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3914,Z7303,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R (R Z4750 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5521 u102 102),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2952 121),Z6720,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z644,Z4091,Z7584,Z644⟩,⟨(R Z1469 u30 30),(R (R Z4866 u12 12) u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5632,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3263 u125 125),Z6812,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z782,Z4384,Z782,Z782⟩,⟨Z1638,(R Z5005 u102 102),Z1638,Z1638⟩,⟨Z2451,Z5762,Z2451,Z2451⟩,⟨Z3524,Z6933,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z6968,(R u65 Z22 65)⟩,⟨(R u1 Z828 1),Z4443,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),Z5040,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2495 104),(R Z5802 u107 107),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z269,Z3760,(R Z7129 u28 28),Z269⟩,⟨Z1077,Z4627,Z1077,Z1077⟩,⟨(R u104 Z1857 104),Z5438,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6363 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z440,(R (R (R Z4006 u12 12) u76 76) u102 102),(R Z7358 u28 28),Z440⟩,⟨(R u57 Z1254 57),(R (R Z4807 u12 12) u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2162 u58 58),(R Z5557 u107 107),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3032 57),Z6750,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z685,Z4215,Z7714,Z685⟩,⟨(R u126 Z1546 126),(R (R Z4896 u12 12) u76 76),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2342 u125 125),Z5671,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3372,Z6852,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7021,(R u1 Z39 1)⟩,⟨(R u26 Z882 26),Z4511,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1736,Z5240,Z1736,Z1736⟩,⟨Z2560,Z5842,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z317 7),Z3833,Z7184,(R u7 Z317 7)⟩,⟨Z1110,Z4671,Z1110,Z1110⟩,⟨Z1934,Z5467,Z1934,Z1934⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6519,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z509,(R (R Z4027 u12 12) u76 76),Z7461,Z509⟩,⟨Z1368,(R (R Z4830 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2202,(R Z5587 u102 102),Z2202,Z2202⟩,⟨(R Z3121 u116 116),Z6770,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z705,(R Z4328 u102 102),Z7800,Z705⟩,⟨Z1584,Z4959,Z1584,Z1584⟩,⟨(R u126 Z2377 126),Z5701,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3666,Z7061,Z88⟩,⟨(R Z964 u84 84),(R Z4555 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1770,(R Z5268 u107 107),Z1770,Z1770⟩,⟨(R u52 Z2619 52),Z6014,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z334,Z3875,Z7258,Z334⟩,⟨(R u7 Z1146 7),(R (R Z4736 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5497,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2939 57),Z6638,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z620,Z4064,(R Z7523 u28 28),Z620⟩,⟨Z1391,(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),Z1391,Z1391⟩,⟨Z2254,Z5611,Z2254,Z2254⟩,⟨(R Z3232 u64 64),(R Z6796 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4363,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,Z4990,Z1604,Z1604⟩,⟨Z2426,(R Z5736 u102 102),Z2426,Z2426⟩,⟨Z3469,Z6918,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3729,Z7088,(R (R Z192 u76 76) u84 84)⟩,⟨Z1024,(R Z4592 u107 107),Z1024,Z1024⟩,⟨Z1822,Z5305,Z1822,Z1822⟩,⟨(R Z2664 u116 116),Z6155,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z3975 u12 12) u76 76),Z7314,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1196,(R (R Z4774 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u57 Z2086 57),Z5525,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z6728,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z650,Z4099,(R Z7590 u28 28),Z650⟩,⟨Z1475,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1475,Z1475⟩,⟨Z2295,Z5638,Z2295,Z2295⟩,⟨Z3320,Z6818,Z3320,Z3320⟩⟩,⟨⟨Z794,Z4391,Z794,Z794⟩,⟨Z1646,(R Z5012 u107 107),Z1646,Z1646⟩,⟨Z2458,Z5769,Z2458,Z2458⟩,⟨Z3530,Z6938,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,Z6947,(R u1 Z7 1)⟩,⟨(R Z806 u76 76),Z4404,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1657 u128 128),Z5019,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5778,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3738,Z7096,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u53 53),(R Z4599 u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1833,Z5423,Z1833,Z1833⟩,⟨(R u52 Z2674 52),Z6238,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3990 u12 12) u76 76),Z7326,(R u1 Z398 1)⟩,⟨Z1222,(R (R Z4779 u12 12) u76 76),Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R (R Z5533 u102 102) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6735,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z656,Z4116,Z7598,Z656⟩,⟨Z1490,(R (R Z4877 u12 12) u76 76),Z1490,Z1490⟩,⟨Z2320,(R Z5653 u102 102),Z2320,Z2320⟩,⟨Z3326,Z6830,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,Z6976,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4463,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5056,Z1712,Z1712⟩,⟨(R u57 Z2521 57),(R Z5816 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z296 u102 102),Z3778,Z7145,(R Z296 u102 102)⟩,⟨Z1092,Z4644,Z1092,Z1092⟩,⟨Z1873,Z5447,Z1873,Z1873⟩,⟨(R u62 Z2789 62),Z6390,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4012 u12 12) u76 76),Z7398,(R u26 Z460 26)⟩,⟨(R u121 Z1280 121),(R (R Z4814 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,Z5564,Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z6755,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z691,Z4236,(R Z7740 u28 28),Z691⟩,⟨Z1557,Z4929,Z1557,Z1557⟩,⟨Z2348,(R Z5679 u107 107),Z2348,Z2348⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7038,(R u1 Z44 1)⟩,⟨(R Z913 u84 84),(R Z4522 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1753,Z5253,Z1753,Z1753⟩,⟨(R u52 Z2576 52),Z5856,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3858,Z7211,(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),Z4690,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1950 u40 40),(R Z5479 u107 107),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 Z2858 120),(R Z6543 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z519,(R (R Z4041 u12 12) u76 76),Z7498,Z519⟩,⟨Z1375,(R (R Z4837 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2210,Z5592,Z2210,Z2210⟩,⟨(R u62 Z3181 62),Z6779,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4335 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,Z4967,Z1590,Z1590⟩,⟨(R u126 Z2393 126),(R Z5712 u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3677,Z7070,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z971 20),Z4562,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1789,(R Z5278 u107 107),Z1789,Z1789⟩,⟨Z2629,Z6074,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z340 7),Z3880,Z7294,(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z4741 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z5510 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z6713,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z629,(R Z4079 u102 102),Z7549,Z629⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4857 u12 12) u76 76) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2267 u12 12),(R Z5620 u107 107),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3255,Z6803,Z3255,Z3255⟩⟩,⟨⟨Z754,Z4372,Z754,Z754⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z4995,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2435,(R Z5752 u102 102),Z2435,Z2435⟩,⟨Z3501,Z6924,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,Z6953,(R u1 Z14 1)⟩,⟨(R Z810 u76 76),Z4419,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5023 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2482 104),(R Z5790 u107 107),(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3752,Z7107,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4615 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1845 104),Z5429,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6294,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3995 u12 12) u76 76),Z7337,(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R (R Z4800 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2131 u107 107),Z5543,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3019 57),Z6740,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4199,Z7615,(R Z676 u30 30)⟩,⟨(R Z1498 u125 125),(R (R Z4883 u12 12) u76 76),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2326,(R Z5661 u102 102),Z2326,Z2326⟩,⟨Z3339,(R Z6839 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z6993 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4478 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z5214,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5823,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3818,Z7155,(R u7 Z304 7)⟩,⟨(R Z1101 u30 30),Z4651,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1897 u53 53),(R Z5454 u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2842,Z6422,Z2842,Z2842⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4018 u12 12) u76 76),Z7412,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z4820 u12 12) u76 76),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2185,Z5571,Z2185,Z2185⟩,⟨(R Z3069 u107 107),Z6761,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z696,Z4251,(R Z7751 u28 28),Z696⟩,⟨Z1574,Z4936,Z1574,Z1574⟩,⟨(R u62 Z2358 62),Z5687,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,Z6871,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,Z7050,(R u65 Z65 65)⟩,⟨Z917,(R Z4528 u102 102),Z917,Z917⟩,⟨(R Z1760 u102 102),(R (R Z5259 u102 102) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5958,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z327 71),Z3862,Z7220,(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z4704,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5483,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2863 117),Z6574,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4046 u12 12) u76 76),(R Z7512 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1381,(R (R Z4841 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2243,(R (R Z5599 u102 102) u107 107),Z2243,Z2243⟩,⟨(R u126 Z3205 126),Z6785,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4343,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,Z4973,Z1595,Z1595⟩,⟨Z2403,(R (R Z5719 u102 102) u107 107),Z2403,Z2403⟩,⟨Z3447,Z6898,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z7078,Z141⟩,⟨(R u52 (R u20 Z977 20) 52),Z4568,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1814,Z5290,Z1814,Z1814⟩,⟨Z2657,Z6111,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z363 71),Z3885,Z7299,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R (R Z4745 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5515,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6717,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z637,Z4084,(R Z7578 u28 28),Z637⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4861 u12 12) u76 76),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2285,Z5626,Z2285,Z2285⟩,⟨(R (R Z3259 u125 125) u128 128),Z6809,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z778,(R Z4379 u102 102),Z778,Z778⟩,⟨Z1634,Z5001,Z1634,Z1634⟩,⟨(R Z2448 u107 107),(R Z5759 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3519,Z6929,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z6961 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4431,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5030,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2489 104),(R Z5796 u107 107),(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z266,Z3757,Z7121,Z266⟩,⟨(R u117 Z1067 117),(R Z4620 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1851 104),Z5435,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u117 Z2758 117),Z6354,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4002 u12 12) u76 76),Z7349,(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2157 u58 58),Z5550,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3029 57),Z6745,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z680,Z4207,(R Z7688 u28 28),Z680⟩,⟨(R u126 Z1536 126),(R (R Z4889 u12 12) u76 76),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,Z5666,Z2334,Z2334⟩,⟨Z3353,(R Z6845 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3617,Z7006,Z35⟩,⟨(R u26 (R u20 Z875 20) 26),Z4507,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1731,Z5227,Z1731,Z1731⟩,⟨(R u121 Z2547 121),Z5837,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3824,(R Z7178 u28 28),(R u7 Z308 7)⟩,⟨Z1105,Z4667,Z1105,Z1105⟩,⟨(R Z1919 u102 102),(R Z5458 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2850 u56 56),(R Z6494 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4023 u12 12) u76 76),(R Z7444 u28 28),(R Z491 u90 90)⟩,⟨(R Z1363 u28 28),(R (R Z4826 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,Z5579,Z2194,Z2194⟩,⟨(R (R Z3118 u116 116) u128 128),Z6767,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z702,Z4319,(R Z7763 u28 28),Z702⟩,⟨Z1581,Z4956,Z1581,Z1581⟩,⟨(R u62 Z2365 62),Z5696,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3417,Z6885,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7057,(R u65 Z69 65)⟩,⟨Z943,(R Z4548 u102 102),Z943,Z943⟩,⟨(R Z1764 u102 102),(R Z5263 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2613,(R Z5990 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z3868,(R Z7250 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z4731,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5492,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6603,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z609,Z4055,Z7516,Z609⟩,⟨Z1388,(R (R Z4847 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2248,(R Z5606 u102 102),Z2248,Z2248⟩,⟨Z3211,Z6793,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z739 71),Z4350,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1601,Z4985,Z1601,Z1601⟩,⟨Z2415,(R Z5730 u102 102),Z2415,Z2415⟩,⟨Z3454,Z6908,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3722,(R Z7085 u28 28),(R Z189 u76 76)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4588,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1818,Z5298,Z1818,Z1818⟩,⟨(R Z2661 u116 116),Z6126,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3966,Z7309,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1182,(R (R Z4769 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5522,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2953 121),Z6722,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z646,Z4092,Z7585,Z646⟩,⟨(R Z1470 u30 30),(R (R Z4867 u12 12) u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5633,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3317,Z6814,Z3317,Z3317⟩⟩,⟨⟨(R Z783 u12 12),(R Z4386 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1640,(R Z5006 u102 102),Z1640,Z1640⟩,⟨(R Z2452 u107 107),Z5766,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3525,Z6934,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z6970,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4447,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5042,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2498 104),(R Z5805 u107 107),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z287,Z3762,(R Z7130 u28 28),Z287⟩,⟨Z1079,Z4628,Z1079,Z1079⟩,⟨Z1859,Z5441,Z1859,Z1859⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6366,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z447,(R (R (R Z4007 u12 12) u76 76) u102 102),(R Z7359 u28 28),Z447⟩,⟨(R u121 Z1274 121),(R (R Z4808 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2163,(R Z5558 u107 107),Z2163,Z2163⟩,⟨(R u57 Z3033 57),Z6751,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z686,Z4223,(R Z7733 u28 28),Z686⟩,⟨(R Z1547 u90 90),(R (R Z4897 u12 12) u76 76),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2344 u125 125),(R Z5672 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,Z6853,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7024,(R u1 Z40 1)⟩,⟨Z897,(R Z4515 u102 102),Z897,Z897⟩,⟨Z1740,Z5241,Z1740,Z1740⟩,⟨(R u52 Z2561 52),Z5845,(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3835,Z7185,(R u71 Z318 71)⟩,⟨Z1113,Z4672,Z1113,Z1113⟩,⟨Z1943,Z5468,Z1943,Z1943⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6522,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4028 u12 12) u76 76),Z7490,(R Z514 u12 12)⟩,⟨Z1369,(R (R Z4831 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2204,Z5588,Z2204,Z2204⟩,⟨(R (R Z3123 u116 116) u128 128),Z6772,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4330,Z7802,(R u7 Z707 7)⟩,⟨Z1585,Z4960,Z1585,Z1585⟩,⟨(R u126 Z2380 126),Z5707,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3668,Z7062,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z4556 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1771,Z5269,Z1771,Z1771⟩,⟨(R u52 Z2620 52),Z6015,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3876,Z7262,(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z4737 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5498,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6639,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z621,Z4067,(R Z7525 u28 28),Z621⟩,⟨Z1392,(R (R (R Z4851 u12 12) u76 76) u102 102),Z1392,Z1392⟩,⟨Z2256,Z5615,Z2256,Z2256⟩,⟨(R Z3233 u64 64),Z6797,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4364,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1605,(R Z4991 u102 102),Z1605,Z1605⟩,⟨Z2427,(R Z5737 u102 102),Z2427,Z2427⟩,⟨Z3470,Z6919,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z194,Z3732,Z7091,Z194⟩,⟨Z1025,(R Z4594 u107 107),Z1025,Z1025⟩,⟨(R u52 Z1826 52),Z5312,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2665,Z6190,Z2665,Z2665⟩⟩,⟨⟨Z387,(R (R Z3976 u12 12) u76 76),Z7316,Z387⟩,⟨(R u20 Z1199 20),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2089 57),Z5526,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6731,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z651,Z4100,(R Z7591 u28 28),Z651⟩,⟨Z1476,(R (R (R Z4871 u12 12) u76 76) u107 107),Z1476,Z1476⟩,⟨Z2310,Z5642,Z2310,Z2310⟩,⟨Z3321,Z6820,Z3321,Z3321⟩⟩,⟨⟨Z798,Z4392,Z798,Z798⟩,⟨Z1649,Z5013,Z1649,Z1649⟩,⟨Z2461,Z5772,Z2461,Z2461⟩,⟨Z3531,Z6939,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3564,Z6948,(R u1 Z9 1)⟩,⟨(R Z807 u76 76),Z4415,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1658 u128 128),Z5020,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5782,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3739,(R Z7097 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R Z4600 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u52 Z1834 52),Z5424,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6255 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3991 u12 12) u76 76),Z7328,(R u65 Z415 65)⟩,⟨(R u120 Z1223 120),(R (R Z4782 u12 12) u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2119 121),(R Z5535 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6737,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z657,Z4118,Z7601,Z657⟩,⟨(R Z1495 u125 125),(R (R Z4878 u12 12) u76 76),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2321,(R (R Z5654 u102 102) u107 107),Z2321,Z2321⟩,⟨Z3328,Z6832,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3608,Z6979,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4464,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1717,Z5210,Z1717,Z1717⟩,⟨(R u57 Z2522 57),Z5817,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z297 u102 102),Z3780,Z7148,(R Z297 u102 102)⟩,⟨Z1095,Z4646,Z1095,Z1095⟩,⟨Z1876,Z5448,Z1876,Z1876⟩,⟨(R u62 Z2790 62),Z6406,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7403,(R Z462 u12 12)⟩,⟨(R Z1282 u90 90),(R (R Z4816 u12 12) u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2177,Z5566,Z2177,Z2177⟩,⟨(R u121 Z3055 121),Z6757,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z692,Z4247,(R Z7744 u28 28),Z692⟩,⟨Z1560,Z4931,Z1560,Z1560⟩,⟨(R u62 Z2351 62),Z5680,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z6865,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7039,(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4523 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1754,Z5256,Z1754,Z1754⟩,⟨Z2579,Z5868,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z324 71),Z3859,Z7212,(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),Z4691,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,(R Z5480 u107 107),Z1977,Z1977⟩,⟨(R u120 Z2859 120),(R Z6554 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z531,(R (R Z4042 u12 12) u76 76),Z7501,Z531⟩,⟨Z1376,(R (R (R Z4838 u12 12) u76 76) u102 102),Z1376,Z1376⟩,⟨Z2212,Z5596,Z2212,Z2212⟩,⟨(R u62 Z3182 62),Z6780,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4336 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z4970 u107 107),Z1591,Z1591⟩,⟨(R Z2396 u102 102),(R Z5715 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R Z7072 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z973 20),Z4564,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1790,(R Z5279 u107 107),Z1790,Z1790⟩,⟨Z2632,Z6102,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z3881,Z7295,(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5511,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6714,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,(R Z4080 u102 102),Z7561,Z631⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z4858 u12 12) u76 76) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2279,(R Z5623 u107 107),Z2279,Z2279⟩,⟨Z3256,Z6806,Z3256,Z3256⟩⟩,⟨⟨Z758,Z4374,Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),Z4996,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2437,(R Z5754 u107 107),Z2437,Z2437⟩,⟨Z3503,Z6925,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,Z6956,(R u1 Z15 1)⟩,⟨Z811,Z4420,Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z5027 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,(R Z5791 u107 107),Z2484,Z2484⟩⟩,⟨⟨Z247,Z3753,Z7111,Z247⟩,⟨(R u117 Z1058 117),(R Z4616 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1846,Z5431,Z1846,Z1846⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6306,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3996 u12 12) u76 76),Z7342,(R u65 Z424 65)⟩,⟨Z1235,(R (R Z4801 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2136,Z5544,Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z6741,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z677 u30 30),Z4200,Z7627,(R Z677 u30 30)⟩,⟨(R Z1499 u125 125),(R (R Z4884 u12 12) u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2328,(R Z5662 u102 102),Z2328,Z2328⟩,⟨Z3341,(R Z6840 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R Z6998 u28 28),(R u65 Z32 65)⟩,⟨Z864,Z4484,Z864,Z864⟩,⟨Z1726,Z5216,Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z5826,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3820,Z7167,(R u7 Z305 7)⟩,⟨(R Z1102 u30 30),Z4652,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1909 117),(R (R Z5455 u102 102) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2843,Z6435,Z2843,Z2843⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4019 u12 12) u76 76),(R Z7413 u28 28),(R Z488 u76 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z4821 u12 12) u76 76),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2186,Z5572,Z2186,Z2186⟩,⟨Z3071,Z6764,Z3071,Z3071⟩⟩,⟨⟨Z699,Z4314,(R Z7753 u28 28),Z699⟩,⟨Z1578,Z4952,Z1578,Z1578⟩,⟨(R u62 Z2360 62),Z5691,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3412,Z6878,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,Z7054,(R u65 Z66 65)⟩,⟨(R u20 Z919 20),(R Z4531 u102 102),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1761 u102 102),(R Z5260 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2608 u116 116) u118 118),Z5962,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z328 71),Z3863,Z7224,(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z4706,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5486,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2865 117),Z6586,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4047 u12 12) u76 76),Z7513,(R (R Z544 u76 76) u107 107)⟩,⟨Z1384,(R (R Z4842 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2244,(R Z5600 u102 102),Z2244,Z2244⟩,⟨(R u126 Z3206 126),Z6786,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4344,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,Z4978,Z1597,Z1597⟩,⟨Z2404,(R (R Z5724 u102 102) u107 107),Z2404,Z2404⟩,⟨Z3449,Z6900,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3715,Z7082,(R u20 Z160 20)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4583,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1815 u107 107),Z5292,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,Z6114,Z2658,Z2658⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3886,Z7300,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1172 71),(R (R Z4746 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5516,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2949 121),Z6718,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z638,(R Z4086 u107 107),Z7579,Z638⟩,⟨Z1447,(R (R Z4862 u12 12) u76 76),Z1447,Z1447⟩,⟨(R Z2289 u107 107),Z5627,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6810,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z779 u12 12),Z4382,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1635,(R Z5002 u102 102),Z1635,Z1635⟩,⟨(R Z2449 u107 107),(R Z5760 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,Z6931,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z6964,(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z4435 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z5034,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2491 104),(R Z5800 u107 107),(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z267,Z3758,Z7124,Z267⟩,⟨Z1070,Z4623,Z1070,Z1070⟩,⟨Z1853,Z5436,Z1853,Z1853⟩,⟨(R u117 Z2761 117),Z6358,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4003 u12 12) u76 76),(R Z7355 u28 28),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z4805 u12 12) u76 76),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2159 u58 58),(R Z5551 u107 107),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3030 57),Z6748,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z683,(R Z4211 u102 102),(R Z7693 u28 28),Z683⟩,⟨(R u126 Z1541 126),(R (R Z4892 u12 12) u76 76),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z5667,Z2336,Z2336⟩,⟨Z3355,Z6849,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,Z7016,(R u1 Z36 1)⟩,⟨(R u20 Z877 20),Z4508,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1734,Z5229,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5838,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3825,Z7179,(R u7 Z309 7)⟩,⟨Z1107,Z4668,Z1107,Z1107⟩,⟨Z1931,Z5465,Z1931,Z1931⟩,⟨(R Z2851 u53 53),Z6502,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4024 u12 12) u76 76),(R Z7446 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z4828 u12 12) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,Z5580,Z2196,Z2196⟩,⟨(R (R Z3119 u116 116) u128 128),Z6768,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z703,(R Z4326 u102 102),(R Z7765 u28 28),Z703⟩,⟨Z1582,(R Z4957 u107 107),Z1582,Z1582⟩,⟨(R u62 Z2367 62),Z5697,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3420,Z6886,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R Z7058 u28 28),(R u65 Z70 65)⟩,⟨Z958,(R Z4551 u102 102),Z958,Z958⟩,⟨Z1765,(R Z5266 u102 102),Z1765,Z1765⟩,⟨(R u52 Z2616 52),Z5998,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3873,(R Z7253 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z4732,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5493,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6614,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z615,Z4062,Z7518,Z615⟩,⟨Z1389,(R (R Z4848 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2250,(R Z5608 u107 107),Z2250,Z2250⟩,⟨Z3230,Z6794,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z740 71),Z4352,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1602,Z4986,Z1602,Z1602⟩,⟨Z2423,(R Z5732 u102 102),Z2423,Z2423⟩,⟨Z3456,Z6914,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3725,Z7086,(R Z190 u84 84)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4590 u107 107),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1820,Z5301,Z1820,Z1820⟩,⟨(R Z2662 u116 116),(R Z6130 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3973 u12 12) u76 76),(R Z7310 u28 28),(R u71 Z368 71)⟩,⟨Z1184,(R (R Z4772 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5523 u107 107),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u121 Z2955 121),Z6725,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z647,Z4095,(R Z7588 u28 28),Z647⟩,⟨(R Z1471 u30 30),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5636,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3318,Z6815,Z3318,Z3318⟩⟩,⟨⟨(R Z784 u12 12),(R Z4387 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1643,(R Z5007 u102 102),Z1643,Z1643⟩,⟨(R Z2453 u107 107),Z5767,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3527,(R Z6936 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R Z6972 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4448,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5045,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u128 128),(R Z5806 u107 107),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z290,Z3763,(R Z7133 u28 28),Z290⟩,⟨Z1082,Z4641,Z1082,Z1082⟩,⟨(R u104 Z1862 104),(R Z5443 u102 102),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6374,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4008 u12 12) u76 76) u102 102),Z7366,(R u26 Z450 26)⟩,⟨(R u121 Z1276 121),(R (R Z4811 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z5559,Z2164,Z2164⟩,⟨(R u57 Z3034 57),Z6752,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z687,Z4227,(R Z7734 u28 28),Z687⟩,⟨Z1553,(R (R Z4903 u12 12) u76 76),Z1553,Z1553⟩,⟨(R Z2345 u125 125),(R Z5673 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,Z6856,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7026,(R u1 Z41 1)⟩,⟨Z909,(R Z4516 u102 102),Z909,Z909⟩,⟨Z1741,Z5245,Z1741,Z1741⟩,⟨(R u52 Z2563 52),Z5846,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u71 Z319 71),Z3837,Z7193,(R u71 Z319 71)⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨(R Z1945 u40 40),Z5471,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6535 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4030 u12 12) u76 76),(R Z7491 u28 28),(R Z515 u12 12)⟩,⟨Z1372,(R (R Z4832 u12 12) u76 76),Z1372,Z1372⟩,⟨Z2207,(R Z5589 u107 107),Z2207,Z2207⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6773,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4331,Z7827,(R u7 Z710 7)⟩,⟨Z1586,Z4964,Z1586,Z1586⟩,⟨(R u126 Z2384 126),(R Z5709 u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,Z6890,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,Z7064,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),Z4558,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1773,Z5270,Z1773,Z1773⟩,⟨(R u52 Z2623 52),Z6030,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z336 7),Z3877,Z7275,(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z4738 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5502,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6659,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z623,Z4071,Z7535,Z623⟩,⟨Z1393,(R (R (R Z4852 u12 12) u76 76) u102 102),Z1393,Z1393⟩,⟨Z2259,Z5616,Z2259,Z2259⟩,⟨(R Z3234 u64 64),Z6799,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4367,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,Z4992,Z1606,Z1606⟩,⟨Z2429,(R Z5738 u102 102),Z2429,Z2429⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3733,Z7092,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1028,(R Z4595 u107 107),Z1028,Z1028⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨(R u52 Z2668 52),(R Z6195 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3982 u12 12) u76 76),Z7320,(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),(R (R Z4776 u12 12) u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2095 57),Z5530,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z6732,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,Z4102,(R Z7593 u28 28),Z652⟩,⟨Z1481,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1481,Z1481⟩,⟨Z2316,Z5645,Z2316,Z2316⟩,⟨Z3322,Z6823,Z3322,Z3322⟩⟩,⟨⟨Z800,Z4396,Z800,Z800⟩,⟨(R Z1654 u128 128),Z5014,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5773,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3533,Z6942,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R Z6949 u28 28),(R u1 Z12 1)⟩,⟨Z808,Z4416,Z808,Z808⟩,⟨Z1659,(R Z5021 u107 107),Z1659,Z1659⟩,⟨(R (R Z2480 u40 40) u64 64),Z5788,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3741,Z7098,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z4602 u107 107),Z1051,Z1051⟩,⟨(R u52 Z1838 52),Z5425,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6270,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3992 u12 12) u76 76),(R Z7333 u28 28),(R u65 Z418 65)⟩,⟨(R u120 Z1224 120),(R (R Z4783 u12 12) u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),(R Z5540 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z663,Z4120,Z7605,Z663⟩,⟨(R Z1496 u125 125),(R (R Z4881 u12 12) u76 76),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2323,(R Z5657 u102 102),Z2323,Z2323⟩,⟨Z3333,Z6835,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,Z6981,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4467,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1718,(R Z5211 u102 102),Z1718,Z1718⟩,⟨(R Z2530 u53 53),Z5818,(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R Z298 u102 102),Z3782,Z7152,(R Z298 u102 102)⟩,⟨(R Z1097 u30 30),Z4647,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1893,Z5452,Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R Z6410 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z473,(R (R (R Z4015 u12 12) u76 76) u107 107),Z7404,Z473⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z4817 u12 12) u76 76) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2180,Z5567,Z2180,Z2180⟩,⟨(R u121 Z3057 121),Z6758,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z693,Z4248,(R Z7745 u28 28),Z693⟩,⟨Z1562,Z4932,Z1562,Z1562⟩,⟨(R u62 Z2354 62),Z5681,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z6866,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R Z7043 u28 28),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),(R Z4524 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1758,Z5257,Z1758,Z1758⟩,⟨(R Z2585 u58 58),Z5891,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3860,Z7216,(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),Z4692,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1990 7),Z5481,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2860 120),(R Z6555 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4043 u12 12) u76 76),(R Z7502 u28 28),(R Z540 u76 76)⟩,⟨Z1377,(R (R Z4839 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2213,Z5597,Z2213,Z2213⟩,⟨(R u62 Z3191 62),Z6782,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4339,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,Z4971,Z1592,Z1592⟩,⟨Z2401,(R Z5716 u102 102),Z2401,Z2401⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,Z7073,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4566,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1791,Z5286,Z1791,Z1791⟩,⟨Z2652,Z6106,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),Z3882,(R Z7297 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R (R Z4743 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2061 104),(R Z5512 u107 107),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2946 57),Z6715,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,Z4082,Z7565,Z632⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z4859 u12 12) u76 76) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2280,(R Z5624 u107 107),Z2280,Z2280⟩,⟨Z3257,Z6807,Z3257,Z3257⟩⟩,⟨⟨Z773,Z4375,Z773,Z773⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z4997,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2441,(R Z5755 u107 107),Z2441,Z2441⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,Z6959,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z4422,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5028 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2485 104),(R Z5794 u107 107),(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨Z261,Z3754,Z7114,Z261⟩,⟨(R u117 Z1062 117),(R Z4618 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1848,Z5433,Z1848,Z1848⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z6311 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3998 u12 12) u76 76),Z7346,(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z4802 u12 12) u76 76) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2145,Z5545,Z2145,Z2145⟩,⟨(R u57 Z3021 57),Z6742,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z678 u30 30),Z4203,Z7631,(R Z678 u30 30)⟩,⟨(R u126 Z1530 126),(R (R Z4887 u12 12) u76 76),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2330,Z5664,Z2330,Z2330⟩,⟨Z3351,(R Z6841 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,Z7001,(R u65 Z33 65)⟩,⟨(R u26 Z869 26),Z4489,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1729,Z5223,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z5827,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3822,Z7173,(R u7 Z306 7)⟩,⟨Z1103,Z4654,Z1103,Z1103⟩,⟨(R u117 Z1911 117),(R Z5456 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6455 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4020 u12 12) u76 76),Z7416,(R (R Z489 u76 76) u90 90)⟩,⟨Z1341,(R (R Z4824 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2187,Z5575,Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6765,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z700,Z4315,(R Z7755 u28 28),Z700⟩,⟨Z1579,Z4953,Z1579,Z1579⟩,⟨(R u62 Z2362 62),Z5692,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3413,Z6880,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,Z7055,(R u65 Z67 65)⟩,⟨(R u20 Z922 20),(R Z4532 u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1762,(R Z5261 u102 102),Z1762,Z1762⟩,⟨(R Z2611 u118 118),Z5978,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z329 71),Z3864,Z7244,(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z4708,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5488,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2866 117),Z6587,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4048 u12 12) u76 76),Z7514,(R Z545 u107 107)⟩,⟨Z1385,(R (R Z4843 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2245,(R Z5601 u102 102),Z2245,Z2245⟩,⟨(R u126 Z3209 126),Z6789,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4347,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1598,Z4979,Z1598,Z1598⟩,⟨Z2407,(R Z5725 u102 102),Z2407,Z2407⟩,⟨Z3451,Z6901,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3716,Z7083,(R Z163 u12 12)⟩,⟨(R u20 Z982 20),Z4584,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1816 u107 107),Z5296,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2659,Z6115,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3895 u12 12) u76 76),Z7301,(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R (R Z4749 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2074 104),Z5519,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2951 121),Z6719,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z641,(R Z4087 u107 107),Z7581,Z641⟩,⟨Z1461,(R (R Z4863 u12 12) u76 76),Z1461,Z1461⟩,⟨(R (R Z2290 u76 76) u107 107),Z5630,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6811,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z780 u12 12),Z4383,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1637,(R Z5004 u102 102),Z1637,Z1637⟩,⟨(R Z2450 u107 107),Z5761,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3522,Z6932,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z6965,(R u65 Z21 65)⟩,⟨(R u1 Z827 1),Z4439,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z5036,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R Z5801 u107 107),Z2493,Z2493⟩⟩,⟨⟨Z268,Z3759,(R Z7128 u28 28),Z268⟩,⟨Z1076,Z4624,Z1076,Z1076⟩,⟨(R u104 Z1855 104),Z5437,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u117 Z2764 117),(R Z6362 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z436,(R (R Z4004 u12 12) u76 76),(R Z7356 u28 28),Z436⟩,⟨(R u57 Z1248 57),(R (R Z4806 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u58 58),(R Z5553 u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3031 57),Z6749,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z684,Z4214,Z7701,Z684⟩,⟨(R u126 Z1542 126),(R (R Z4893 u12 12) u76 76),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,Z5670,Z2339,Z2339⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z7019,(R u1 Z37 1)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4510,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1735,Z5239,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5841,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3830,Z7181,(R u7 Z315 7)⟩,⟨Z1108,Z4670,Z1108,Z1108⟩,⟨Z1933,Z5466,Z1933,Z1933⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6518,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z493,(R (R Z4026 u12 12) u76 76),(R Z7449 u28 28),Z493⟩,⟨(R Z1365 u28 28),(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,Z5586,Z2198,Z2198⟩,⟨(R Z3120 u128 128),(R Z6769 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z704,(R Z4327 u102 102),Z7799,Z704⟩,⟨Z1583,Z4958,Z1583,Z1583⟩,⟨(R u62 Z2368 62),Z5700,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7059,(R u65 Z71 65)⟩,⟨Z961,(R Z4554 u107 107),Z961,Z961⟩,⟨Z1768,(R Z5267 u102 102),Z1768,Z1768⟩,⟨(R u52 Z2617 52),Z6002,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3874,(R Z7254 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R (R Z4734 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5494,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2938 57),Z6615,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z618,Z4063,(R Z7522 u28 28),Z618⟩,⟨Z1390,(R (R (R Z4849 u12 12) u76 76) u102 102),Z1390,Z1390⟩,⟨Z2253,Z5610,Z2253,Z2253⟩,⟨Z3231,Z6795,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z742 71),Z4362,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1603,Z4989,Z1603,Z1603⟩,⟨Z2425,(R Z5733 u102 102),Z2425,Z2425⟩,⟨Z3458,Z6916,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3727,Z7087,(R (R Z191 u76 76) u84 84)⟩,⟨Z1023,(R Z4591 u107 107),Z1023,Z1023⟩,⟨(R u52 Z1821 52),Z5302,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2663 u116 116),Z6134,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z3974 u12 12) u76 76),Z7313,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u20 Z1193 20),(R (R (R Z4773 u12 12) u76 76) u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2083,Z5524,Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6727,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z649,Z4096,(R Z7589 u28 28),Z649⟩,⟨(R Z1472 u30 30),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2294 u76 76),Z5637,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3319,Z6817,Z3319,Z3319⟩⟩,⟨⟨Z787,(R Z4388 u107 107),Z787,Z787⟩,⟨Z1644,(R Z5010 u102 102),Z1644,Z1644⟩,⟨Z2454,Z5768,Z2454,Z2454⟩,⟨Z3528,Z6937,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z6973,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4452,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5046,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z5809 u107 107),Z2507,Z2507⟩⟩,⟨⟨Z294,Z3764,(R Z7134 u28 28),Z294⟩,⟨Z1086,Z4642,Z1086,Z1086⟩,⟨(R Z1868 u116 116),Z5444,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6386,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z458,(R (R Z4010 u12 12) u76 76),Z7367,Z458⟩,⟨(R u121 Z1277 121),(R (R Z4812 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z5560,Z2166,Z2166⟩,⟨(R u121 Z3045 121),Z6753,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z689,Z4231,(R Z7737 u28 28),Z689⟩,⟨Z1554,Z4925,Z1554,Z1554⟩,⟨(R Z2346 u125 125),(R Z5674 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3376,Z6857,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7035,(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4519 u102 102) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1746,(R Z5249 u107 107),Z1746,Z1746⟩,⟨Z2567,Z5852,Z2567,Z2567⟩⟩,⟨⟨(R u71 Z320 71),Z3840,Z7202,(R u71 Z320 71)⟩,⟨Z1116,Z4687,Z1116,Z1116⟩,⟨(R Z1948 u40 40),Z5472,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2856 120),(R Z6538 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4031 u12 12) u76 76),Z7494,(R Z517 u12 12)⟩,⟨Z1373,(R (R Z4833 u12 12) u76 76),Z1373,Z1373⟩,⟨Z2208,Z5590,Z2208,Z2208⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6775,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4332,Z7831,(R u7 Z713 7)⟩,⟨Z1588,Z4965,Z1588,Z1588⟩,⟨(R u126 Z2386 126),(R Z5710 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z6891 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3672,Z7068,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),Z4559,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1787,Z5271,Z1787,Z1787⟩,⟨Z2625,Z6038,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z337 7),Z3878,Z7287,(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R Z4739 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5508,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z6691,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z625,Z4074,Z7536,Z625⟩,⟨Z1427,(R (R (R Z4853 u12 12) u76 76) u102 102),Z1427,Z1427⟩,⟨(R Z2264 u12 12),(R Z5618 u107 107),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3235 u64 64),Z6800,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4368,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R Z4993 u107 107),Z1614,Z1614⟩,⟨Z2430,(R Z5741 u102 102),Z2430,Z2430⟩,⟨Z3472,(R Z6922 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3735,Z7094,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z4596 u107 107),Z1044,Z1044⟩,⟨(R u52 Z1828 52),Z5421,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2669 52),Z6198,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3983 u12 12) u76 76),(R Z7322 u28 28),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),(R (R Z4777 u12 12) u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2099 57),Z5531,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2963 121),Z6733,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,Z4114,(R Z7594 u28 28),Z653⟩,⟨Z1485,(R (R (R Z4875 u12 12) u76 76) u107 107),Z1485,Z1485⟩,⟨Z2318,Z5646,Z2318,Z2318⟩,⟨Z3323,Z6826,Z3323,Z3323⟩⟩,⟨⟨Z804,Z4399,Z804,Z804⟩,⟨(R Z1655 u128 128),Z5015,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2476 u40 40),Z5774,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3534,Z6943,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36174 ok36174)
