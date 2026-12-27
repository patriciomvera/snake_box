import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125351036649483) (lf 828753601236353050) (lf 57349)) (node (lf 58827831877675) (lf 16643981370) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 1026940568519524410) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 1130525563267301412) (lf 958565) (lf 958565))) (node (node (lf 900799099506311300) (lf 100059450884107) (lf 122058139484240) (lf 900799099506311300)) (node (lf 1387172460461703188) (lf 7379517379178834346028) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52233044189259) (lf 8265123239698251857992) (lf 52233044189259) (lf 52233044189259)) (node (lf 3547567) (lf 1130525565414785092) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 704536) (lf 10134659219) (lf 10134659219)) (node (lf 106115691421881) (lf 105557411708980) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930430971973) (lf 1026943868799320160) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391803) (lf 8560036922513145774088) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 123151745466392) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 8486367065097252634678) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 1130494775867523092) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 8560262104693537964044) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597573) (lf 704523) (lf 972867685371658276) (lf 1597573)) (node (lf 59926403964965) (lf 125357748158536) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307530437) (lf 128651317035066) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 1130525563401519142) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206973497100812292) (lf 128649974464523) (lf 1044942872669372484) (lf 1206973497100812292)) (node (lf 135802505322663) (lf 7379562415175108132908) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126020317460381850) (lf 1035944469373567060) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260687) (lf 134705073340496) (lf 3260687) (lf 3260687))) (node (node (lf 116558232961156) (lf 1116987273641295896) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624713411) (lf 1035933474257109044) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1103463281693196296) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 855758701360300040) (lf 3195205) (lf 3195205))) (node (node (lf 1843393) (lf 136347898544152) (lf 1843393) (lf 1843393)) (node (lf 127557845983428) (lf 981884780365398070) (lf 127557845983428) (lf 127557845983428)) (node (lf 7315742765) (lf 1130494776001740822) (lf 7315742765) (lf 7315742765)) (node (lf 3473779) (lf 855785094202769428) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630585349) (lf 1032203) (lf 999890383050162214) (lf 4630585349)) (node (lf 846773498580123788) (lf 15435874390) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1777753) (lf 1026926274868330560) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1130514568956166192) (lf 1040507) (lf 1040507))) (node (node (lf 1187979) (lf 116554004594699) (lf 1187979) (lf 1187979)) (node (lf 34638576115755) (lf 8634031084182186917932) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269373646) (lf 9150621005030519259220) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195163) (lf 630578719320277000) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346057) (lf 1053942375476805656) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377182403) (lf 8456421428) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726957799) (lf 1103489669972656136) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 8560289124092278980616) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 475188) (lf 12013887651) (lf 12013887651)) (node (lf 13624713357) (lf 1053942376819408950) (lf 13624713357) (lf 13624713357)) (node (lf 1949872) (lf 1103503964563554326) (lf 1949872) (lf 1949872)) (node (lf 3473789) (lf 1071938082557181972) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1105927) (lf 109960223064116) (lf 882809992917844030) (lf 1105927)) (node (lf 1369121227842879504) (lf 128658162139236) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426865689) (lf 9150620994035402981440) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438225983) (lf 134705074077790) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 1117012562409111563) (lf 5436219409) (lf 5436219409)) (node (lf 34638576148527) (lf 1008900882987483180) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 126452293746774) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 8191029983444245594120) (lf 3457325) (lf 3457325))) (node (node (lf 1269909) (lf 954873077803057176) (lf 1269909) (lf 1269909)) (node (lf 56630687883331) (lf 136347898544180) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257893) (lf 1130485979237498892) (lf 15638257893) (lf 15638257893)) (node (lf 3539291) (lf 8559955859918876213260) (lf 3539291) (lf 3539291))) (node (node (lf 1368103) (lf 12214517814) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 1117002666804314170) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 1130531060154433562) (lf 2007267) (lf 2007267)) (node (lf 1138712) (lf 855785094336987158) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 548869) (lf 11543085063) (lf 8191327230915257237530) (lf 548869)) (node (lf 90068884532267570048622602) (lf 12885606464) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 119855223881786) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 1130500274633703462) (lf 2007269) (lf 2007269))) (node (node (lf 109960827576452) (lf 1035927978913873974) (lf 1044957171689521246) (lf 109960827576452)) (node (lf 34638307581975) (lf 8412535047308448284716) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 8412724213885960978504) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227913) (lf 16442327110) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 15435874328) (lf 10403111059) (lf 10403111059)) (node (lf 12953575609) (lf 119852807700532) (lf 12953575609) (lf 12953575609)) (node (lf 107598678076773038304280644) (lf 1117015861346893920) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 8560054936911655288840) (lf 3522875) (lf 3522875))) (node (node (lf 1826975) (lf 136347495612440) (lf 1826975) (lf 1826975)) (node (lf 57729259970569) (lf 900819986804178998) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288167125515646877738) (lf 138001058529300) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 8191029990041315360788) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 15033171979) (lf 828759099599880230) (lf 1597575)) (node (lf 11068532857727317475340) (lf 13422805064) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1098997070630109380) (lf 9150485886046581620800) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872496543863466164312) (lf 138001058709546) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187981) (lf 9329164346) (lf 118753162035270) (lf 1187981)) (node (lf 9076653869361651925158) (lf 8633941012189639344172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 8265123246295321624660) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1103503968992739416) (lf 3277077) (lf 3277077))) (node (node (lf 47830836387863) (lf 5771788312) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235375299) (lf 1008916274136809524) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 1103466580228128776) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227975) (lf 7969876220142187741192) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 105564659515436) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1116992771199778870) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 134702523662358) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408249) (lf 101165002522644) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483200005) (lf 94563771711499) (lf 7969786166841337839658) (lf 2483200005)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 8412697187890150195264) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 1103503966308384816) (lf 2056427) (lf 2056427))) (node (node (lf 1302667) (lf 116557293273172) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957909018) (lf 1008900880974135340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123160269275294) (lf 1008926169741606998) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162407) (lf 828743704423596040) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 109955995090968) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 1117012562409111604) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365787996386) (lf 1103492968507588616) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424597) (lf 6051198665889813790732) (lf 3424597) (lf 3424597))) (node (node (lf 55528894275619) (lf 704564) (lf 55528894275619) (lf 55528894275619)) (node (lf 13557596300) (lf 981890277923356730) (lf 13557596300) (lf 13557596300)) (node (lf 974947) (lf 1130493676758532122) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 1044916484390387732) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 5771788299) (lf 999903583229689918) (lf 581639)) (node (lf 12953460909) (lf 15436071014) (lf 12953460909) (lf 12953460909)) (node (lf 66526426767385) (lf 1116998269160849472) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544365527102) (lf 138004682702958) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1187977) (lf 1117018059967332363) (lf 1187977) (lf 1187977)) (node (lf 96114251527134608588390430) (lf 9150620983040286703660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504023779) (lf 9150593986731289870426) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 8191047997842755108872) (lf 3309873) (lf 3309873))) (node (node (lf 12684845197) (lf 1026930672914726936) (lf 12684845197) (lf 12684845197)) (node (lf 98531217821735768159698950) (lf 981884780365168694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 1130494775330652172) (lf 15638257865) (lf 15638257865)) (node (lf 3408225) (lf 738667309400621068) (lf 3408225) (lf 3408225))) (node (node (lf 10847144907794593103878) (lf 128655075131446) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130856783569098) (lf 1008922871206674490) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023651) (lf 1130496975964553252) (lf 2023651) (lf 2023651)) (node (lf 9328558104) (lf 999900282413105174) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 286739) (lf 12214255627) (lf 792723699739787300) (lf 286739)) (node (lf 128654404575370) (lf 126456722931776) (lf 128654404575370) (lf 128654404575370)) (node (lf 51133264076821) (lf 1117015860944044090) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 1130511269750145062) (lf 8121147479) (lf 8121147479))) (node (node (lf 352267) (lf 109955995090955) (lf 104458973921342) (lf 352267)) (node (lf 11437512780695877238806) (lf 864785690750566444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 1026930674659786824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 138003608223814) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 94561490010136) (lf 14161240211) (lf 14161240211)) (node (lf 12953559217) (lf 136347495383092) (lf 12953559217) (lf 12953559217)) (node (lf 107598678076771388835266596) (lf 1117021358905032810) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 882806691161735176) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 1117012562409111576) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 9150485880549023481910) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411765419) (lf 81371712847892) (lf 131407411765419) (lf 131407411765419)) (node (lf 3162479) (lf 738671708118220820) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335443) (lf 15435874315) (lf 909828290939273254) (lf 1335443)) (node (lf 97318390292621) (lf 125358553464916) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 8265096213702441074752) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775456473) (lf 138000118448170) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1417357) (lf 981894678989979720) (lf 999917870841004102) (lf 1417357)) (node (lf 9076653868811560468630) (lf 900814489246040108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001951) (lf 8412724220483030745172) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 1130534363923857512) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279781031942) (lf 100059450884120) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042021381) (lf 981901273039798324) (lf 55531042021381) (lf 55531042021381)) (node (lf 65428391780391) (lf 1130494775062216712) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457353) (lf 999873890375745544) (lf 3457353) (lf 3457353))) (node (node (lf 6644097059) (lf 119858310889516) (lf 6644097059) (lf 6644097059)) (node (lf 12175328519692063694858) (lf 8486484158687564480566) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943847) (lf 1103489670912180246) (lf 16040943847) (lf 16040943847)) (node (lf 3506553) (lf 1071957876316946452) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 100064618266676) (lf 101166881488944) (lf 10000343173)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 981890280339488832) (lf 66526426882121) (lf 66526426882121)) (node (lf 958557) (lf 134703329247300) (lf 958557) (lf 958557))) (node (node (lf 1695903) (lf 126452897726550) (lf 1695903) (lf 1695903)) (node (lf 1581245) (lf 8412697176895033917484) (lf 1581245) (lf 1581245)) (node (lf 53332690018385) (lf 119855223881814) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 7969660047360073564168) (lf 3309863) (lf 3309863))) (node (node (lf 10404224882845061103626) (lf 8456192024) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14295801989) (lf 1117015860944044084) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720846502) (lf 1103500665089097736) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 828743704692031500) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565667) (lf 15435874356) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 1053947873035026490) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 134702523695130) (lf 1007699) (lf 1007699)) (node (lf 3506559) (lf 738672807629848598) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 125351036878859) (lf 111063023042630) (lf 1122313)) (node (lf 1466419) (lf 94561892728876) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 9150539933640156676168) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 138001460625470) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 136347898544139) (lf 1543675923) (lf 1543675923)) (node (lf 12886466742) (lf 1116987274044571692) (lf 12886466742) (lf 12886466742)) (node (lf 15772475619) (lf 8634112174264247173210) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 738665110377365512) (lf 3424565) (lf 3424565))) (node (node (lf 12684796045) (lf 116554004594712) (lf 12684796045) (lf 12684796045)) (node (lf 57729259987013) (lf 1053942375476838454) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 1130507969470382092) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539297) (lf 7969759128750899150860) (lf 3539297) (lf 3539297))) (node (node (lf 127005875298467) (lf 13422362682) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502259728) (lf 1117009263874179130) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056403) (lf 1103486373316771876) (lf 2056403) (lf 2056403)) (node (lf 109960223064088) (lf 882787995705966614) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 1106053) (lf 13422878792) (lf 972878685588357156) (lf 1106053)) (node (lf 26941055131685) (lf 116561655005256) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632852) (lf 1053968763756265530) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 1130514568285077542) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400971) (lf 5771837451) (lf 1044939574134571070) (lf 1400971)) (node (lf 101717107859607) (lf 1035922479140782124) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1117002667207360584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 138002265931850) (lf 3326221) (lf 3326221))) (node (node (lf 46732801122309) (lf 94563771711512) (lf 46732801122309) (lf 46732801122309)) (node (lf 4765294659) (lf 105558888153140) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004484) (lf 138001863581764) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3506497) (lf 972878683709308936) (lf 3506497) (lf 3506497))) (node (node (lf 1843359) (lf 1053965465221333016) (lf 1843359) (lf 1843359)) (node (lf 128107668906181) (lf 8265096208204882935862) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498567338) (lf 1130534358286712852) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3482023) (lf 747678907372978196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 16643981323) (lf 1044936279760633894) (lf 1089541)) (node (lf 97318390243469) (lf 14228111444) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 9150539929242110165056) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521933496) (lf 1130507971886301232) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 385055) (lf 1053952273028038728) (lf 999917870841004112) (lf 385055)) (node (lf 136352328261814) (lf 900814491930394668) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451359) (lf 1008922873220038740) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424537) (lf 6124949611188743929864) (lf 3424537) (lf 3424537))) (node (node (lf 100066162565254) (lf 100061329932312) (lf 100066162565254) (lf 100066162565254)) (node (lf 117111478853827) (lf 116556688949300) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 134702523547656) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293515) (lf 999873890375827464) (lf 3293515) (lf 3293515))) (node (node (lf 15235063971) (lf 128654404042796) (lf 15235063971) (lf 15235063971)) (node (lf 14698504387) (lf 8634103147273783115830) (lf 14698504387) (lf 14698504387)) (node (lf 131407344877774) (lf 1130514567211335702) (lf 131407344877774) (lf 131407344877774)) (node (lf 3375485) (lf 81369229738004) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 9328607284) (lf 972874282441424944) (lf 11074117765)) (node (lf 7449600047) (lf 128657893703776) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 9150593972437638709312) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007229) (lf 16443179088) (lf 2007229) (lf 2007229))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244527) (lf 981879285223211052) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 1117015860944044118) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244331) (lf 7231799291609604079624) (lf 3244331) (lf 3244331))) (node (node (lf 10671579283) (lf 981890277923356696) (lf 10671579283) (lf 10671579283)) (node (lf 47833655337027) (lf 1117019159478976564) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755017) (lf 1130531058946473992) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391835) (lf 7453151215494289850380) (lf 3391835) (lf 3391835))) (node (node (lf 1026915284114751620) (lf 12214288438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 109956934729786) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 137999044624410) (lf 679987) (lf 679987)) (node (lf 94567060045835) (lf 747680006884605974) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 79791760533807327459983364) (lf 9060728884) (lf 127555697705030) (lf 79791760533807327459983364)) (node (lf 3959873587) (lf 1116987273641361452) (lf 3959873587) (lf 3959873587)) (node (lf 136354006204616) (lf 1026930672914841672) (lf 136354006204616) (lf 136354006204616)) (node (lf 3318163) (lf 1130534361105285182) (lf 3318163) (lf 3318163))) (node (node (lf 3422740499) (lf 475160) (lf 3422740499) (lf 3422740499)) (node (lf 1581121) (lf 981884780365135924) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 1053962168028708954) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 747672309632122888) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 1053958868151468056) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 864791189785149494) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084363) (lf 137998105182220) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457381) (lf 855760899712466956) (lf 3457381) (lf 3457381))) (node (node (lf 126456052375686) (lf 15033172026) (lf 126456052375686) (lf 126456052375686)) (node (lf 6107619411) (lf 128649974693946) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1130514568150859812) (lf 1728691) (lf 1728691)) (node (lf 119852807421963) (lf 1044917583901933590) (lf 119852807421963) (lf 119852807421963)))))) (node (node (node (node (node (lf 90117) (lf 126452897726488) (lf 101165405093914) (lf 90117)) (node (lf 58827831894059) (lf 1032250) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 1035947767908483130) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 1103509463061299236) (lf 958549) (lf 958549))) (node (node (lf 900799099506311300) (lf 900819990092513334) (lf 127555697705040) (lf 900799099506311300)) (node (lf 1387172460461588500) (lf 7822239236948668891180) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52233044189211) (lf 8412697192288196706376) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 1103512763743715396) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 14630469656) (lf 10403094675) (lf 10403094675)) (node (lf 106115691421873) (lf 109955995090996) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930430971941) (lf 9150621011627589025888) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440955) (lf 828755799051681800) (lf 3440955) (lf 3440955))) (node (node (lf 1302683) (lf 125351037157400) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 8633941017687197483062) (lf 57729796874309) (lf 57729796874309)) (node (lf 58830516477995) (lf 1130496974890811412) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457383) (lf 828744804740546580) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138823) (lf 14630838362) (lf 972867685371740196) (lf 1138823)) (node (lf 26941055082509) (lf 126457259802696) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 136347898544186) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130743) (lf 1130534359494672422) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887652990688889487364) (lf 136347495383051) (lf 972885277557784644) (lf 9887652990688889487364)) (node (lf 135802505322647) (lf 8043645201829859950636) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321755) (lf 1053958868151484500) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 138003608223824) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 3892740120) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 1116998268757737524) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 1130484879457419272) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227973) (lf 7969849198544423469064) (lf 3227973) (lf 3227973))) (node (node (lf 15101075601) (lf 11543150636) (lf 15101075601) (lf 15101075601)) (node (lf 118760746287240) (lf 1008906378532274230) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315693613) (lf 1130496975025029142) (lf 7315693613) (lf 7315693613)) (node (lf 3506547) (lf 882806691967041556) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409392645) (lf 94561892663303) (lf 1044926379994955814) (lf 1409392645)) (node (lf 846771849111306380) (lf 15704342614) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287348821) (lf 1116998268757917760) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007723) (lf 134701986218032) (lf 1007723) (lf 1007723))) (node (node (lf 1187975) (lf 981901273039798283) (lf 1187975) (lf 1187975)) (node (lf 34638576115739) (lf 9150539918246993887276) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926708908190) (lf 1035944470984310868) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 7969624018563054534664) (lf 3277083) (lf 3277083))) (node (node (lf 48929945329673) (lf 1116992771199516696) (lf 48929945329673) (lf 48929945329673)) (node (lf 14295834821) (lf 1008926169741606964) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 1130511267736879112) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 8781650052977196253192) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 12885426228) (lf 15235113123) (lf 15235113123)) (node (lf 1654980) (lf 1116992771602710582) (lf 1654980) (lf 1654980)) (node (lf 15973810352) (lf 1130525562327777302) (lf 15973810352) (lf 15973810352)) (node (lf 3506557) (lf 909808493958610964) (lf 3506557) (lf 3506557)))) (node (node (node (lf 73735) (lf 109955995041803) (lf 104465953243198) (lf 73735)) (node (lf 1369129474381430800) (lf 136354743648356) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526963769417) (lf 1035933475868033088) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 138003608961118) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731940489) (lf 119855828156506) (lf 9731940489) (lf 9731940489)) (node (lf 69823216705591) (lf 9150611975841031946284) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 136347898544214) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 8559964864919107715080) (lf 3178801) (lf 3178801))) (node (node (lf 1269901) (lf 109956934729752) (lf 1269901) (lf 1269901)) (node (lf 98530627489893313900199942) (lf 864791188308705334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 1130488178260787212) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 8781316788803793485836) (lf 3277151) (lf 3277151))) (node (node (lf 56628540137507) (lf 123157516910646) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 109959619084346) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1130534358689366042) (lf 2007251) (lf 2007251)) (node (lf 94567060045848) (lf 101165136658454) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 155659) (lf 11543863340) (lf 828753601907441700) (lf 155659)) (node (lf 90068884532267569981440010) (lf 119859653066816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995625029) (lf 1026943867054456890) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007253) (lf 134702523793446) (lf 2007253) (lf 2007253))) (node (node (lf 1138699) (lf 1116992772206690358) (lf 882809985267433534) (lf 1138699)) (node (lf 65425170161703) (lf 8633895976193365557292) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 9150593976835685220424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 16844980294) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 15704342552) (lf 12013723795) (lf 12013723795)) (node (lf 12953575601) (lf 123151745237044) (lf 12953575601) (lf 12953575601)) (node (lf 107598678076773038304280612) (lf 1035953267077333092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 7969786148149640167432) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 8456421400) (lf 10671579287) (lf 10671579287)) (node (lf 57730333810761) (lf 8043681236124437119030) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176132714901618730) (lf 1130507970007253012) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391851) (lf 828747003763834900) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 15301640203) (lf 855785095410728998) (lf 1204363)) (node (lf 11068532859376786243596) (lf 14227783764) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1098997070630109332) (lf 900825487046672448) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693419988264583272) (lf 1130507971483648042) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11611021453) (lf 900825487650652224) (lf 122052099571782) (lf 11611021453)) (node (lf 9076653869361651925142) (lf 9150449846254446313516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 8412697198885266473044) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 1130525566756962392) (lf 3162391) (lf 3162391))) (node (node (lf 47832447000599) (lf 123151745187864) (lf 47832447000599) (lf 47832447000599)) (node (lf 1613893) (lf 1117002666804314164) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 1130488177992351752) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 8560172030501967134728) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 109962706092076) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 100064014549046) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 138001058545686) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3424633) (lf 972878684514615316) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630683653) (lf 981879282806915083) (lf 101166478917674) (lf 4630683653)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348809) (lf 8486484164185122619456) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056411) (lf 1130525564072607792) (lf 2056411) (lf 2056411))) (node (node (lf 1695883) (lf 119855827861590) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957843482) (lf 1116987273641639980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610177917086) (lf 1026940568519524438) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211559) (lf 7231790284410349322248) (lf 3211559) (lf 3211559))) (node (node (lf 50029859659795) (lf 5771837464) (lf 50029859659795) (lf 50029859659795)) (node (lf 117111478853765) (lf 119855223881780) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071984270166999206) (lf 1130514566271811592) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473749) (lf 6124985642184786214924) (lf 3473749) (lf 3473749))) (node (node (lf 55528894341157) (lf 14630469684) (lf 55528894341157) (lf 55528894341157)) (node (lf 1605772) (lf 1008911876090232890) (lf 1605772) (lf 1605772)) (node (lf 974931) (lf 1130494776270176282) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 1071938082557263892) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122439) (lf 9328836660) (lf 1044939579503476798) (lf 1122439)) (node (lf 11879686289) (lf 136355146301546) (lf 11879686289) (lf 11879686289)) (node (lf 123709622493385) (lf 954873077937373256) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 1130511271360757822) (lf 3162371) (lf 3162371))) (node (node (lf 11879456905) (lf 126452293746699) (lf 11879456905) (lf 11879456905)) (node (lf 96114251522628260181950494) (lf 1035922480751755308) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772459235) (lf 1008926171754922074) (lf 15772459235) (lf 15772459235)) (node (lf 3326257) (lf 6125057697579801018376) (lf 3326257) (lf 3326257))) (node (node (lf 1220749) (lf 1053952271081603096) (lf 1220749) (lf 1220749)) (node (lf 1646665) (lf 1008906378532044854) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1130496974353940492) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440993) (lf 7969732107153134878732) (lf 3440993) (lf 3440993))) (node (node (lf 10847144912192639614982) (lf 136351656640566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396644407632502259728) (lf 1026937269984591930) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 1103478676735262756) (lf 2023635) (lf 2023635)) (node (lf 100064618266648) (lf 1044936278686892054) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 548883) (lf 475147) (lf 7969786163542802956324) (lf 548883)) (node (lf 1053936882281627786) (lf 128655746220096) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 48933972254741) (lf 123153758814266) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 134701315047462) (lf 8121147447) (lf 8121147447))) (node (node (lf 614411) (lf 116557292929082) (lf 972881979022819390) (lf 614411)) (node (lf 101717107957927) (lf 954857684640153644) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1035937873914544200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 138004279394374) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 94561892663320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526449) (lf 8456192052) (lf 12953526449) (lf 12953526449)) (node (lf 107598678076773038304034852) (lf 137999045009434) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 101164197134344) (lf 3375425) (lf 3375425))) (node (node (lf 14966579351) (lf 119855223881752) (lf 14966579351) (lf 14966579351)) (node (lf 99135754527527676485877828) (lf 900819989488533558) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 129207851638955) (lf 81372115501076) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 8560027921910960783380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 15704580202) (lf 101166210482214) (lf 1597587)) (node (lf 103915460059301) (lf 126458065109076) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232775720983) (lf 8412670166292385923136) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775325369) (lf 1130525563669954602) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 253969) (lf 1008916276754251848) (lf 1044953867785797702) (lf 253969)) (node (lf 136902151184567) (lf 8043681230626878980140) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701903) (lf 8486511196778003169364) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 5460866824533992112136) (lf 3293463) (lf 3293463))) (node (node (lf 819742003734659206) (lf 864791188308672536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953868501719538221060) (lf 1008922871206674484) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808136231) (lf 1130496974085505032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 1044909887320539144) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 123156845821996) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 981884782781349942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 1130511268676403222) (lf 16040943823) (lf 16040943823)) (node (lf 3539321) (lf 882786895523250196) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074084997) (lf 100059182432267) (lf 101166881570864) (lf 11074084997)) (node (lf 7449468971) (lf 14630764634) (lf 7449468971) (lf 7449468971)) (node (lf 48934106505241) (lf 8412724209487914467392) (lf 48934106505241) (lf 48934106505241)) (node (lf 893021) (lf 16443179078) (lf 893021) (lf 893021))) (node (node (lf 927828394321723526) (lf 136348502523990) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1548461) (lf 8486484153190006341676) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 1026943867054456918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 8191020976244990836744) (lf 3326247) (lf 3326247))) (node (node (lf 10404368998033136959498) (lf 900825483422728216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369543813) (lf 123153758814260) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 1130522262853320712) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 7010429357724455305228) (lf 3424599) (lf 3424599))) (node (node (lf 125905692565637) (lf 15704342580) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1116998268757737530) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 138001058578458) (lf 1007667) (lf 1007667)) (node (lf 3539327) (lf 828753600967917590) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40133852209157) (lf 126452897726516) (lf 12348686406) (lf 40133852209157)) (node (lf 3691421747) (lf 864785690750517292) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554312) (lf 954873080621727816) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3252619) (lf 1103500668712976446) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 11543085080) (lf 1812111379) (lf 1812111379)) (node (lf 12886466718) (lf 864791188308672564) (lf 12886466718) (lf 12886466718)) (node (lf 15504007363) (lf 9150621008329054142554) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 7969732104954111623176) (lf 3473717) (lf 3473717))) (node (node (lf 103364428988556) (lf 981901273039798296) (lf 103364428988556) (lf 103364428988556)) (node (lf 40136939708425) (lf 1116992771199549494) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 137998105100300) (lf 16712016073) (lf 16712016073)) (node (lf 3375461) (lf 7969786150348663422988) (lf 3375461) (lf 3375461))) (node (node (lf 100066766635142) (lf 14227767354) (lf 100066766635142) (lf 100066766635142)) (node (lf 1728595) (lf 116556688949306) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1130507971080994852) (lf 2056371) (lf 2056371)) (node (lf 116557292929048) (lf 82468741365782) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 1138821) (lf 14228185172) (lf 7969849213937586257956) (lf 1138821)) (node (lf 26941055131661) (lf 13422477384) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974708232082422267924) (lf 1117019159478976570) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 137999850012710) (lf 7986798679) (lf 7986798679))) (node (node (lf 1663115) (lf 119852807700491) (lf 107757508804676) (lf 1663115)) (node (lf 135802102669479) (lf 1053936877918699564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967331868874) (lf 981901273039814740) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162383) (lf 1130525565817438282) (lf 3162383) (lf 3162383))) (node (node (lf 10182981044251920580612) (lf 1008900880973791256) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033730115) (lf 981890277923356724) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004452) (lf 138002266234954) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522881) (lf 999900281473581064) (lf 3522881) (lf 3522881))) (node (node (lf 15101075615) (lf 1117015860944044056) (lf 15101075615) (lf 15101075615)) (node (lf 119310502109321) (lf 8412670160794827784246) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126029114627145898) (lf 1130488178931875862) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3359091) (lf 828759098391920660) (lf 3359091) (lf 3359091)))) (node (node (node (lf 872488965) (lf 16644137080) (lf 1071957877524906022) (lf 872488965)) (node (lf 103915728511117) (lf 14630469718) (lf 103915728511117) (lf 103915728511117)) (node (lf 65426780905495) (lf 954868682575216704) (lf 65426780905495) (lf 65426780905495)) (node (lf 1121531563521802424) (lf 134701986136112) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647199) (lf 1117002667811340360) (lf 1044953867785797712) (lf 647199)) (node (lf 16644513974) (lf 954857684774584364) (lf 16644513974) (lf 16644513974)) (node (lf 69825364418639) (lf 8634103163766457532500) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490073) (lf 6272523563778688778248) (lf 3490073) (lf 3490073))) (node (node (lf 819742003734659206) (lf 981884780365135896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907571876035) (lf 119852807929908) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214755541699262988326) (lf 138001058430984) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342667) (lf 1044909887320621064) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 136350985551916) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 1026920779055136822) (lf 15772246211) (lf 15772246211)) (node (lf 16040927409) (lf 134700241387542) (lf 16040927409) (lf 16040927409)) (node (lf 3391869) (lf 972858889278636052) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074183301) (lf 105562176487476) (lf 1044931877553094704) (lf 11074183301)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 1008911878103760960) (lf 53332287332377) (lf 53332287332377)) (node (lf 16779215036) (lf 16845832272) (lf 16779215036) (lf 16779215036))) (node (node (lf 5435957261) (lf 1035947770123173978) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244511) (lf 8412724198492798189612) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401323098192) (lf 123153758814294) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309867) (lf 675614715594063880) (lf 3309867) (lf 3309867))) (node (node (lf 14698143899) (lf 1026926274868150296) (lf 14698143899) (lf 14698143899)) (node (lf 56629748359235) (lf 126452293746740) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500738633) (lf 1130534357481406472) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 666609716033650700) (lf 3440987) (lf 3440987))) (node (node (lf 125355399856260) (lf 105565330604086) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 1008916274136809530) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 1130514567479771162) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 100064618266635) (lf 8191102048734865047574) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 9740205138888510980100) (lf 8456142859) (lf 130854232637510) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 94566456131628) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007624) (lf 1053952271081717832) (lf 136354476007624) (lf 136354476007624)) (node (lf 3350935) (lf 134703328313412) (lf 3350935) (lf 3350935))) (node (node (lf 5570224147) (lf 12885426200) (lf 5570224147) (lf 5570224147)) (node (lf 175926223028272) (lf 1008906378532012084) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1117012562812010586) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 747672310303211528) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 1117009263874179096) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 8043645207327418089526) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930564976683) (lf 1130525561656688652) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 972854491232124940) (lf 3506533) (lf 3506533))) (node (node (lf 1035927981061849222) (lf 15301640250) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839151123) (lf 136347495612474) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 134701180911652) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 123154362794008) (lf 972859988790345750) (lf 123154362794008) (lf 123154362794008)))))) (node (node (node (node (node (lf 155653) (lf 136348502523928) (lf 101165405175834) (lf 155653)) (node (lf 90067113590792198824411146) (lf 109964048269376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 1053962166686400570) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 1130534359360454692) (lf 958517) (lf 958517))) (node (node (lf 109960357789828) (lf 954863185621057590) (lf 999917876880851032) (lf 109960357789828)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 9150566955237920948296) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 1130534361507938372) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 15033171992) (lf 12013707411) (lf 12013707411)) (node (lf 12953575613) (lf 116553870164020) (lf 12953575613) (lf 12953575613)) (node (lf 57731139018789) (lf 1035951068054077536) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 765686708141637640) (lf 3473723) (lf 3473723))) (node (node (lf 1302679) (lf 126450683002904) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 864791192469504054) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609034) (lf 1130500273425743892) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3228009) (lf 675621312663830548) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1204359) (lf 14630469643) (lf 8560262117887677497380) (lf 1204359)) (node (lf 59926672416805) (lf 128656283091016) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 7822320312737077985344) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 1130500274902138922) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940485) (lf 9060728890) (lf 999906875724660804) (lf 9731940485)) (node (lf 135801968320663) (lf 8412580083304722071596) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869909) (lf 1117009263874195540) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 138004279394384) (lf 3326223) (lf 3326223))) (node (node (lf 30238247673875) (lf 109955995041816) (lf 30238247673875) (lf 30238247673875)) (node (lf 15235326147) (lf 109956934729780) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 1103464381204840456) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 882780298453483528) (lf 3162439) (lf 3162439))) (node (node (lf 123158188507280) (lf 100067101294636) (lf 123158188507280) (lf 123158188507280)) (node (lf 127556839309448) (lf 1026920777310191670) (lf 127556839309448) (lf 127556839309448)) (node (lf 1957999) (lf 1103478675795738646) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 101165002440724) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 94561892663307) (lf 972868784883367974) (lf 2483134469)) (node (lf 846773498580074636) (lf 16643981398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106603593) (lf 105561572687936) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007707) (lf 138000521101360) (lf 1007707) (lf 1007707))) (node (node (lf 1302673) (lf 1035944471588290644) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 954857687458938924) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373598) (lf 9150639019429028773972) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293467) (lf 8559919828922833928200) (lf 3293467) (lf 3293467))) (node (node (lf 1261056275853262856) (lf 100064014286872) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15369576645) (lf 1026940568519524404) (lf 15369576645) (lf 15369576645)) (node (lf 131407143526567) (lf 134699301781512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 5534689831825006821388) (lf 3375445) (lf 3375445))) (node (node (lf 8338730055520019054755) (lf 13422362676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13557596300) (lf 900825483422728250) (lf 13557596300) (lf 13557596300)) (node (lf 1900720) (lf 1130531059885998102) (lf 1900720) (lf 1900720)) (node (lf 3539325) (lf 972858889278717972) (lf 3539325) (lf 3539325)))) (node (node (node (lf 188423) (lf 116553870114827) (lf 104465953325118) (lf 188423)) (node (lf 1369129474381414416) (lf 15301853284) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53332287234073) (lf 9150639008433912496192) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902529086) (lf 134705745166440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1187981) (lf 1117015860944044039) (lf 1187981) (lf 1187981)) (node (lf 69823216705583) (lf 1026915281496997932) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181475939) (lf 8412724223781565628506) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 828747002958528520) (lf 3211569) (lf 3211569))) (node (node (lf 1548443) (lf 981894675969933336) (lf 1548443) (lf 1548443)) (node (lf 98531217785703672605851654) (lf 900819985864540214) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 1103472078054785036) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 675616914617319436) (lf 3318163) (lf 3318163))) (node (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 116554004594746) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1130494776941264932) (lf 2007219) (lf 2007219)) (node (lf 94560952975371) (lf 101165136740374) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 286731) (lf 425995) (lf 747687702794911780) (lf 286731)) (node (lf 129204227498147) (lf 123158187999296) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132995624981) (lf 1035951066443415610) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523817079) (lf 138001058676774) (lf 8523817079) (lf 8523817079))) (node (node (lf 106507) (lf 100064618856502) (lf 882809985938522174) (lf 106507)) (node (lf 11437512784544503578662) (lf 9150404810258172526636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 1008916276150272072) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 134704670638150) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 16643981336) (lf 14161207443) (lf 14161207443)) (node (lf 106115557171377) (lf 125351036928052) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598382910851810972958756) (lf 9150639028225121796196) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277119) (lf 8191147077034557440008) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 1008926169741606936) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 8265042165009354391606) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 137998641971220) (lf 131407411962059) (lf 131407411962059)) (node (lf 3441003) (lf 828752501322055700) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 15301959780) (lf 882806693175001126) (lf 1335435)) (node (lf 97318390292645) (lf 119860995244116) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098995421161226388) (lf 954868679890862144) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693419988264583256) (lf 138000118366250) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11610988677) (lf 954873081225707592) (lf 127550328799302) (lf 11610988677)) (node (lf 9076626847213796245654) (lf 864785694911365164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 8634058127770183745620) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 1130531064717836382) (lf 3211543) (lf 3211543))) (node (node (lf 84022336846697872777953286) (lf 125351036878872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042021443) (lf 109959619084340) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 1103472077786349576) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 74772159971336) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 116559775957036) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 8265123229802647207990) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 1103486372377247766) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3449251) (lf 999900282278887444) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 1116987273641295879) (lf 972878685991010346) (lf 4630814725)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 8634058116775067467840) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007725) (lf 134702926594110) (lf 1007725) (lf 1007725))) (node (node (lf 1302663) (lf 119852807929867) (lf 1302663) (lf 1302663)) (node (lf 11585104749883086422042) (lf 94566456410156) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 1053962166686400598) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 666607516339306504) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 119852807700504) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571875973) (lf 1026943867054456884) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108013067185963174) (lf 134699301863432) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490133) (lf 6272559594774731063308) (lf 3490133) (lf 3490133))) (node (node (lf 55528894275589) (lf 15033172020) (lf 55528894275589) (lf 55528894275589)) (node (lf 1695823) (lf 1026926274868150330) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1130496975293464602) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 8191327227616722354196) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1237127) (lf 119855827861556) (lf 107764488126532) (lf 1237127)) (node (lf 12953460881) (lf 15704506474) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930389) (lf 8265096218100487585864) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 138001460543550) (lf 3187075) (lf 3187075))) (node (node (lf 1450129) (lf 1117021358502264843) (lf 1450129) (lf 1450129)) (node (lf 106115691372703) (lf 9150638997438796218412) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 8634103167064992415834) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 6272631650169745866760) (lf 3375413) (lf 3375413))) (node (node (lf 1548437) (lf 1117002666804314136) (lf 1548437) (lf 1548437)) (node (lf 44535120453701) (lf 1026920777309962294) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016101) (lf 1130500272888872972) (lf 16712016101) (lf 16712016101)) (node (lf 3490145) (lf 828753600296828940) (lf 3490145) (lf 3490145))) (node (node (lf 10847144912193109417990) (lf 12214845494) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1513254010252492816) (lf 1035944469373550650) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023603) (lf 1130500274499485732) (lf 2023603) (lf 2023603)) (node (lf 9060171800) (lf 855766397270605846) (lf 9060171800) (lf 9060171800))))) (node (node (node (node (lf 548899) (lf 12886007872) (lf 101166076182564) (lf 548899)) (node (lf 128654337392778) (lf 136352327729216) (lf 128654337392778) (lf 128654337392778)) (node (lf 51132995510293) (lf 1053967664244621370) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800679) (lf 137999849930790) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155211) (lf 116553870163979) (lf 1044939574134489150) (lf 1155211)) (node (lf 105015777091751) (lf 94563771826220) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 9150639012831959007304) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 134706147213382) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 900814488306286616) (lf 1220629) (lf 1220629)) (node (lf 869299194305118384) (lf 900825483422728244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425541) (lf 137999716098084) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 909828288926007304) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 1026943867054456856) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527523827993837576) (lf 954863182332723254) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1126030764498763978) (lf 137998642053140) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3309935) (lf 828753600833699860) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 15704612970) (lf 972878685722574886) (lf 1597603)) (node (lf 95119232770189) (lf 128657088397396) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 8486457142587358347328) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 1130534359763107882) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 253963) (lf 1026930675263766600) (lf 1071975465952673862) (lf 253963)) (node (lf 12886417590) (lf 8486403088396713525292) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701855) (lf 8634085149367948017748) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 5682227753418909384712) (lf 3326231) (lf 3326231))) (node (node (lf 86871553228934) (lf 900819985864507416) (lf 86871553228934) (lf 86871553228934)) (node (lf 11953940559313576148996) (lf 1026937269984591924) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 65427854647335) (lf 1103478674856214536) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195211) (lf 1071931485487415304) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 8412724203990356328502) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 134700241305622) (lf 16040911055) (lf 16040911055)) (node (lf 3187075) (lf 882786896194338836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 9060171828) (lf 972878686393663536) (lf 13221568645)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 8486511185782886891584) (lf 66526426882073) (lf 66526426882073)) (node (lf 1711434936395595868) (lf 16845832262) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187857) (lf 9060728918) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 8634058105779951190060) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1035951066443415638) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162411) (lf 8559955857719852957704) (lf 3162411) (lf 3162411))) (node (node (lf 10404369013426501148682) (lf 954868679756480536) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125908377182341) (lf 1117018059967332404) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 1103503963624030216) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490135) (lf 7231790286609372577804) (lf 3490135) (lf 3490135))) (node (node (lf 94569074278532) (lf 16643981364) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 105561572507706) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1130507970409906202) (lf 811091) (lf 811091)) (node (lf 9059893259) (lf 7010510428015306260502) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 40133852274697) (lf 136348502523956) (lf 118759604551750) (lf 40133852274697)) (node (lf 3959857203) (lf 954857684640104492) (lf 3959857203) (lf 3959857203)) (node (lf 123159866671304) (lf 981894675970048072) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260675) (lf 1130525565012131902) (lf 3260675) (lf 3260675))) (node (node (lf 5570207763) (lf 426008) (lf 5570207763) (lf 5570207763)) (node (lf 105565935550622) (lf 900819985864507444) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007331) (lf 1035947769519194202) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 8191093033839028895752) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 1008922871206674456) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 100064014319670) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117020816129425608) (lf 1103492968776024076) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391845) (lf 101164465651724) (lf 3391845) (lf 3391845))) (node (node (lf 126455045701766) (lf 704570) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839167571) (lf 119852807929914) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 134701180829732) (lf 1859795) (lf 1859795)) (node (lf 9060401176) (lf 972859988790263830) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 1204357) (lf 14227767307) (lf 882795691616272420) (lf 1204357)) (node (lf 59926672416811) (lf 119860189937736) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726246480931749908) (lf 126452293746746) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798647) (lf 1130522264866586662) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 119856096297018) (lf 972885277557702724) (lf 1155085)) (node (lf 100617327796375) (lf 1116987273641410604) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868826) (lf 1008922871206690900) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211535) (lf 1130534361910591562) (lf 3211535) (lf 3211535))) (node (node (lf 14295408787) (lf 1035922479140667416) (lf 14295408787) (lf 14295408787)) (node (lf 5570601027) (lf 1008911876090232884) (lf 5570601027) (lf 5570601027)) (node (lf 1099004218327990436) (lf 138003608412254) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 1044936277747367944) (lf 3547567) (lf 3547567))) (node (node (lf 1581201) (lf 123153758814232) (lf 1581201) (lf 1581201)) (node (lf 128106595131529) (lf 8634031089679745056822) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444022773874507946) (lf 1103472078725873686) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3391859) (lf 792714902975676436) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409359877) (lf 1032199) (lf 91264834388006) (lf 1409359877)) (node (lf 846773498580123812) (lf 15033172054) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 103367511432038939215151174) (lf 981890277923536960) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121530463204868280) (lf 138000521019440) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 647215) (lf 109960223506504) (lf 1044957166320730192) (lf 647215)) (node (lf 136352328261814) (lf 8043735273822407524396) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364418591) (lf 9150611997831264501844) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522841) (lf 6493884492663606050824) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 1008906378532012056) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295802051) (lf 123151745466420) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777123) (lf 1103486371437723656) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178833) (lf 8191327221019652587528) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 11543756844) (lf 12013854883) (lf 12013854883)) (node (lf 15772377291) (lf 8634112154473037873206) (lf 15772377291) (lf 15772377291)) (node (lf 1949928) (lf 137998776270870) (lf 1949928) (lf 1949928)) (node (lf 3416479) (lf 999880487445512212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 105557411659787) (lf 972874282441506864) (lf 13221666949)) (node (lf 35737416605713) (lf 15033417824) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426865737) (lf 8634103152771341254720) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975227967) (lf 134704671424600) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288473609) (lf 1035947767908483083) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956091) (lf 8486511174787770613804) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321433) (lf 1035953265466703958) (lf 15101321433) (lf 15101321433)) (node (lf 3326251) (lf 675614716265152520) (lf 3326251) (lf 3326251))) (node (node (lf 14698111123) (lf 1116998268757737496) (lf 14698111123) (lf 14698111123)) (node (lf 56630151028807) (lf 1117021358502264884) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196222757368004680) (lf 1103463281961631756) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473755) (lf 7969660049559096819724) (lf 3473755) (lf 3473755))) (node (node (lf 1026915284114751620) (lf 109963377180726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 1035937872303685690) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 137999044706330) (lf 2023669) (lf 2023669)) (node (lf 9060401163) (lf 792716002487304214) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 9740205143287027277830) (lf 9329164340) (lf 111063023091786) (lf 9740205143287027277830)) (node (lf 12282388627) (lf 819749694074175532) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454554312) (lf 1117002666804428872) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3449251) (lf 1103500669115629636) (lf 3449251) (lf 3449251))) (node (node (lf 3422773267) (lf 13422362648) (lf 3422773267) (lf 3422773267)) (node (lf 21475369022) (lf 1026920777309929524) (lf 21475369022) (lf 21475369022)) (node (lf 57731139264549) (lf 8634103170363527299168) (lf 57731139264549) (lf 57731139264549)) (node (lf 3522871) (lf 7969741112153366380552) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 116556688949272) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 8265006136212335362102) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801099) (lf 1130534357749841932) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539301) (lf 1044912086343794700) (lf 3539301) (lf 3539301))) (node (node (lf 1400875) (lf 15435874362) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 8456421434) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 1103500666968145956) (lf 2007157) (lf 2007157)) (node (lf 123154631229464) (lf 1044917583902015510) (lf 123154631229464) (lf 123154631229464)))))) (node (node (node (node (node (lf 286725) (lf 9060728856) (lf 972862187813519386) (lf 286725)) (node (lf 90068884478223274941366282) (lf 116561118134336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981901281160872082) (lf 1117012562409111610) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2040053) (lf 1130496976098770982) (lf 2040053) (lf 2040053))) (node (node (lf 109960827576454) (lf 954863182198259723) (lf 1044953873154637912) (lf 109960827576454)) (node (lf 34638307680295) (lf 8264961094718503436332) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905995) (lf 981894678385999944) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211529) (lf 138002265882694) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 15301640216) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 5771837492) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162274341) (lf 9150639026026098540640) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506491) (lf 7969759126551875895304) (lf 3506491) (lf 3506491))) (node (node (lf 1564831) (lf 128649974693912) (lf 1564831) (lf 1564831)) (node (lf 48933166948361) (lf 7822320307239519846454) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261609002) (lf 134702523645972) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3309929) (lf 675621313334919188) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335431) (lf 15033491552) (lf 828755801064947750) (lf 1335431)) (node (lf 11068532859376786292772) (lf 136352864600136) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307415701) (lf 900825484362317888) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 134702523826218) (lf 2039929) (lf 2039929))) (node (node (lf 11611021453) (lf 8456192011) (lf 1044942872669454404) (lf 11611021453)) (node (lf 7010591510958326464662) (lf 8486367059599694495788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 116556688965716) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 138004682096720) (lf 3195157) (lf 3195157))) (node (node (lf 30238650343447) (lf 116553870114840) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161633475) (lf 981894675969933364) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1130485978969063432) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 882780299124572168) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 11543199788) (lf 1335331) (lf 1335331)) (node (lf 127557845983368) (lf 1053942375477067830) (lf 127557845983368) (lf 127557845983368)) (node (lf 69826438324327) (lf 1130500273559961622) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 909828289731313684) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 900814492534374444) (lf 8191327237512327004198) (lf 4630618117)) (node (lf 3288719403) (lf 1032278) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 8265123235300205346880) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 1103500667773452336) (lf 1007675) (lf 1007675))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909034) (lf 981879282807259180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008928926708908190) (lf 1117009264277127252) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 5534689829625983565832) (lf 3227941) (lf 3227941))) (node (node (lf 1261056275853246472) (lf 105557411708952) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13490495621) (lf 1035947767908483124) (lf 13490495621) (lf 13490495621)) (node (lf 135805726941351) (lf 137997836664840) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 5682263784414951669772) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 14227767348) (lf 1351717) (lf 1351717)) (node (lf 1654924) (lf 105558888153146) (lf 1654924) (lf 1654924)) (node (lf 1007735) (lf 1130534358420930582) (lf 1007735) (lf 1007735)) (node (lf 3359103) (lf 999880487445594132) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 9060401204) (lf 972881985465417790) (lf 319495)) (node (lf 106114751766673) (lf 136354877866086) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 1053947874377547840) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902398014) (lf 138004280049768) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456909) (lf 123154363039840) (lf 11879456909) (lf 11879456909)) (node (lf 96111964126363120197550110) (lf 8634112148975479734316) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 8634085152666482901082) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7969687068957837836296) (lf 3244337) (lf 3244337))) (node (node (lf 10403094669) (lf 1008916274136809496) (lf 10403094669) (lf 10403094669)) (node (lf 98531217821735768226848774) (lf 100061329965110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712016103) (lf 1130493675819008012) (lf 16712016103) (lf 16712016103)) (node (lf 3375457) (lf 675616915288408076) (lf 3375457) (lf 3375457))) (node (node (lf 10846928735012479320070) (lf 126456051843126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040845519) (lf 981901273039798330) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 1103475378200330276) (lf 2056439) (lf 2056439)) (node (lf 9060122648) (lf 972878684648833046) (lf 9060122648) (lf 9060122648))))) (node (node (node (node (lf 548875) (lf 1138740) (lf 7969759141945038684196) (lf 548875)) (node (lf 94569476931722) (lf 125357211287616) (lf 94569476931722) (lf 94569476931722)) (node (lf 51133264076869) (lf 1053965465221333050) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 1130507971215212582) (lf 8121147495) (lf 8121147495))) (node (node (lf 221195) (lf 109960223064122) (lf 7969876249829001691198) (lf 221195)) (node (lf 11437512784544503578646) (lf 819749698637578284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 9150611991234194735176) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 134705073340486) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 1032216) (lf 12013756563) (lf 12013756563)) (node (lf 12953559225) (lf 126450682773556) (lf 12953559225) (lf 12953559225)) (node (lf 107598678058756990325784612) (lf 1053967665586847844) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309887) (lf 855785093397463048) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 1026940568519524376) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 8412616117599299239990) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962027) (lf 1130514567077117972) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457387) (lf 738671707447132180) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 15436144742) (lf 101166210400294) (lf 1597579)) (node (lf 103915728511147) (lf 123159530176596) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098997070629994644) (lf 8043735284817523802176) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1693419988130267224) (lf 1130514568553513002) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1155205) (lf 109960223178824) (lf 130849266335814) (lf 1155205)) (node (lf 9076653869361651826838) (lf 7822320301741961707564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 981901275455766612) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 1130534363252768862) (lf 3227927) (lf 3227927))) (node (node (lf 84023517438318590189256710) (lf 136347495333912) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55531042054213) (lf 116554004594740) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391780423) (lf 1130493675550572552) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342663) (lf 972852292208869384) (lf 3342663) (lf 3342663))) (node (node (lf 3422871587) (lf 11543429164) (lf 3422871587) (lf 3422871587)) (node (lf 12175328513094792527882) (lf 8412697182392592056374) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 110621361574202983892762670) (lf 1130507970141470742) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473785) (lf 1044936278552674324) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 1116987273641295883) (lf 8560262121186212380714) (lf 9463472261)) (node (lf 3154468903) (lf 128657491050586) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348761) (lf 9150566950839874437184) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007709) (lf 138001461477438) (lf 1007709) (lf 1007709))) (node (node (lf 1695879) (lf 123154362794070) (lf 1695879) (lf 1695879)) (node (lf 12953559213) (lf 8265123224305089069100) (lf 12953559213) (lf 12953559213)) (node (lf 53332690051161) (lf 1117012562409111638) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260711) (lf 666607517010395144) (lf 3260711) (lf 3260711))) (node (node (lf 50031738707987) (lf 123151745237016) (lf 50031738707987) (lf 50031738707987)) (node (lf 15369674949) (lf 1035951066443415604) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365787996326) (lf 137997836746760) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539285) (lf 6493920523659648335884) (lf 3539285) (lf 3539285))) (node (node (lf 10773348923200854310916) (lf 15301640244) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 1035933474257109050) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 1130500273828397082) (lf 1007715) (lf 1007715)) (node (lf 3473791) (lf 738672806958759958) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1368199) (lf 119852807651339) (lf 107764488208452) (lf 1368199)) (node (lf 105564995944592) (lf 16644030584) (lf 105564995944592) (lf 105564995944592)) (node (lf 136903762026697) (lf 8412670170690432434248) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 1130514569895690302) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 136348502573176) (lf 1204243) (lf 1204243)) (node (lf 105565935550622) (lf 1053936879261270060) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789603) (lf 1026940570264436826) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 7010501413119470108680) (lf 3391797) (lf 3391797))) (node (node (lf 1548429) (lf 109959619084312) (lf 1548429) (lf 1548429)) (node (lf 48933166964805) (lf 1035927976698921014) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 134702523580428) (lf 15638241481) (lf 15638241481)) (node (lf 3514795) (lf 747674508655378444) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952352403462) (lf 12885426234) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513262256791076880) (lf 1053958868151468090) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056419) (lf 134702523777060) (lf 2056419) (lf 2056419)) (node (lf 3892510731) (lf 8560145016600784257046) (lf 3892510731) (lf 3892510731))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426187) (lf 101166076264484) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 12885934144) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 125352782102586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800663) (lf 1103492970520854566) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 9060401210) (lf 972881979022901310) (lf 1269899)) (node (lf 105015777091735) (lf 981879282807029804) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825607806998102042) (lf 1053952272424058952) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293453) (lf 138004682096710) (lf 3293453) (lf 3293453))) (node (node (lf 46732801155093) (lf 954857684640038936) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 954868679756480564) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 138000118751274) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440961) (lf 101164197216264) (lf 3440961) (lf 3440961))) (node (node (lf 1581215) (lf 1035951066443415576) (lf 1581215) (lf 1581215)) (node (lf 99135754527527676485861384) (lf 8043735279319965663286) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1126030764498763946) (lf 1130525562193559572) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3342703) (lf 747678906701889556) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7158066364012550996100) (lf 16644104312) (lf 999900283486847014) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 136353669906516) (lf 103915728511141) (lf 103915728511141)) (node (lf 47834326425623) (lf 8634031095177303195712) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521933528) (lf 138001058758704) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 385035) (lf 1035937874518523976) (lf 1044957166320730182) (lf 385035)) (node (lf 136352328261814) (lf 9150485875051465343020) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 9150593983432754987092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408153) (lf 6051162634893771505672) (lf 3408153) (lf 3408153))) (node (node (lf 100065692762246) (lf 954863182198259736) (lf 100065692762246) (lf 100065692762246)) (node (lf 13490495683) (lf 1117009263874179124) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798918) (lf 1130500272620437512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244363) (lf 972852292208951304) (lf 3244363) (lf 3244363))) (node (node (lf 12013838499) (lf 126455380754476) (lf 12013838499) (lf 12013838499)) (node (lf 15772278987) (lf 1008906380545622070) (lf 15772278987) (lf 15772278987)) (node (lf 131407411994831) (lf 137998776188950) (lf 131407411994831) (lf 131407411994831)) (node (lf 3219847) (lf 909808493555925012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3892740107) (lf 96762392526896) (lf 10000375941)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 8634085138372831739968) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056381) (lf 138002266783818) (lf 2056381) (lf 2056381))) (node (node (lf 1140957193) (lf 8456421387) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 9150566939844758159404) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 1053965465221333078) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 828744803935240200) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 105558888153112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670170696942895236) (lf 125352782102580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 1130525561388253192) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 666609715362562060) (lf 3359067) (lf 3359067))) (node (node (lf 125355869642914) (lf 1032244) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 954873077803057210) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1130511268944838682) (lf 811059) (lf 811059)) (node (lf 1105931) (lf 747680006213517334) (lf 1105931) (lf 1105931)))) (node (node (node (lf 9739988966106397196292) (lf 136347495333899) (lf 122058139484230) (lf 9739988966106397196292)) (node (lf 3557187603) (lf 94563771777068) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007636) (lf 1008916274136924232) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293443) (lf 1130531062570352702) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 12214255640) (lf 1812127763) (lf 1812127763)) (node (lf 12819284126) (lf 100061329932340) (lf 12819284126) (lf 12819284126)) (node (lf 15772442819) (lf 9150639022727563657306) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 828753600028393480) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 1026937269984591896) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 7379562420672666271798) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1130514566540247052) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 972878683977744396) (lf 3424613) (lf 3424613))) (node (node (lf 1035927981061849222) (lf 14630469690) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107603027) (lf 123151745466426) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1103492970386636836) (lf 1859763) (lf 1859763)) (node (lf 5771558923) (lf 999881586957139990) (lf 5771558923) (lf 5771558923))))) (node (node (node (node (lf 1335429) (lf 1106006) (lf 90165322760228) (lf 1335429)) (node (lf 24741897609229) (lf 123158724870216) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400518164) (lf 1117021358502264890) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986667575) (lf 1103503965637296166) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652990688889487364) (lf 125351036928011) (lf 999906875724578884) (lf 9887652990688889487364)) (node (lf 105015642742935) (lf 94566456180780) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331803290) (lf 1026937269984608340) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244303) (lf 134704670638160) (lf 3244303) (lf 3244303))) (node (node (lf 14295408773) (lf 1053936877918584856) (lf 14295408773) (lf 14295408773)) (node (lf 5033746499) (lf 1026926274868150324) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867796758692) (lf 1130480481410842632) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178821) (lf 855758700689211400) (lf 3178821) (lf 3178821))) (node (node (lf 1843345) (lf 125352782102552) (lf 1843345) (lf 1843345)) (node (lf 128107668906121) (lf 9150539923744552026166) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742821) (lf 1130493676490096662) (lf 7315742821) (lf 7315742821)) (node (lf 3424627) (lf 792714903646765076) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483101701) (lf 1106046) (lf 972868784883286054) (lf 2483101701)) (node (lf 792728653582860428) (lf 15301640278) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 1008911876090413120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 1103492971191943216) (lf 2056315) (lf 2056315))) (node (node (lf 81605370723245044590002182) (lf 116557292945492) (lf 8560289168072744091736) (lf 81605370723245044590002182)) (node (lf 16644571321) (lf 8265096202707324796972) (lf 16644571321) (lf 16644571321)) (node (lf 105785658223678075989245982) (lf 1026937271729553492) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162395) (lf 828739306377019400) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346069) (lf 1026920777309929496) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369543875) (lf 125351037157428) (lf 15369543875) (lf 15369543875)) (node (lf 128108608643239) (lf 1130507969201946632) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211601) (lf 8560262102494514708488) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 12214255668) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 1035927978309894198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15973810352) (lf 1103500666028621846) (lf 15973810352) (lf 15973810352)) (node (lf 3441021) (lf 1044916484390305812) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221798021) (lf 105562444922932) (lf 8560262124484747264048) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 126459138850916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 1026926276613275712) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975096895) (lf 138003206307928) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5435957257) (lf 1053962166686400523) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956087) (lf 9150593961442522431532) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101313240) (lf 125352782102614) (lf 15101313240) (lf 15101313240)) (node (lf 3440941) (lf 7969669054559328321544) (lf 3440941) (lf 3440941))) (node (node (lf 981871590588432522) (lf 105561572507672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687899719) (lf 128651317035060) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621353597059760200) (lf 1130484879725854732) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490139) (lf 8191020978444014092300) (lf 3490139) (lf 3490139))) (node (node (lf 125355869642884) (lf 116560447045686) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 1053952271081603130) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1130525562596212762) (lf 2056437) (lf 2056437)) (node (lf 1105944) (lf 792716003158392854) (lf 1105944) (lf 1105944)))) (node (node (node (lf 79174032212100) (lf 100064618299446) (lf 118759604551760) (lf 79174032212100)) (node (lf 1387172460461703204) (lf 7084369473998944649260) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 109959619199048) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 1130522266879852612) (lf 3514795) (lf 3514795))) (node (node (lf 5570256915) (lf 14227767320) (lf 5570256915) (lf 5570256915)) (node (lf 21475369008) (lf 100064014286900) (lf 21475369008) (lf 21475369008)) (node (lf 55531981545509) (lf 9150612004428334268512) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359035) (lf 8191102041038283653128) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 119852807929880) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 8412580088802280210486) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 1130485979774369812) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359079) (lf 972854491232206860) (lf 3359079) (lf 3359079))) (node (node (lf 58827026571307) (lf 15704342586) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916739) (lf 1008926169741606970) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 1103503965503078436) (lf 991349) (lf 991349)) (node (lf 125353386082328) (lf 8191327228716233981974) (lf 125353386082328) (lf 125353386082328)))))))
set_option maxRecDepth 524288 in
private def p33432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x466c325819522d2398a8f3c2470492381a8e3c0651c6638b48f3817f238d488618f8016a3eb0f7470a51e38206465a8ebc60523ad46ee32491e30b71442612480670c9206b48dd83cd0b72148488491f4a3af09d491346cfa3ae019c35086cf017e16a40f74de9817e468c36b46739bd248846b5408580a60212336c067049a02fc34f86730d9a1a6c33686e3245548f604c86490422085410b81a7237548ae9159178a47702fc91cd1db22f148de3d286cca46b368c6c18d33246704f40964de98446086c6f452318f4a1a22917c06d02714876033921ca45b160470c522b850a0bc417c8262a453019405f91dd0261489e13f81bf059148963e486fea447034417b52218432359a90fc0510101487601e8076a43717cc2f3818723360ab417b52199c3214cc74352178f6e1a4a8b9d17304c148561429178a427372c2998dd8a1bb176c32a90dd0f351b5634d86d5017e053410546838d06199a8c6c50b0bb646343b952118f6e1b5a8edd1db0d99483e03391f4a41b02fc050920b8d361ed434852098cae013c0288172a40f00ec33c807b03d21a1400a866d0e4a0d928e8c3db07be3a1a33dc72f017e19ec35246798d921b4433686790d0a1cb48e852058ce6480e34f80bea40302fc34d869f0cda19cc342872923a3474403d51ff817e0d9434f91fd8f4a1ca28fdc235042147e603380691c2947de0d38214a3eb06b40f451f3863e10e41b451f18c96132a8f7c031042947b6033864903ce45e40d382151c4947ae2c0831f09160eca8bbc09722ed47a6357812ca3cf03bc07b91971b99479603b80050259478e1e691748dcb027c12f86930f6e1b928f0c05100fd47668ec80bea3bf1e9435751dd8d5e476e3d2869ea3b31a848ebd10302591ba633c86e8a3ab474c6ef817f1b35474e0bb817b1b8547460048364a39f023c0488dcca39b038406e8d4e8d571ed435551cb8ad215228e4c06f00fd45c68b88684a38f10e409851c580de0a540f946c38f261b0a8e1c1cb14c147060dd8214a37f0c1c14a82f0a37b0a1417c91b6a377092403380bf22ea1a7c17c867305e21b3414281e6a31f463c364516fa2de3a9a8dcc177025946de12f910703cd46d63da86c8a36746848d8c6570c9246be1208245235b02640da82149d0b192c1e08e971d0a3a9c18c836d234e3abc8d5c3e3099546a63da8724a34f0f44034817b017e1a6c34f866d0ce61cf439483eb09560d8a8d2c6c123471edc34e51a1830e0c2c1794e69a33639a28b5c5f30bce01b403782ad22d5467e179919d818a09ba8cdc18706120bca8ccc0e300fd465e0c69158a32b1ac43c986cea32704b403b91918d56463e3da86848d4f1edc353518d8f921e6a8c5c6492313026410850fd813643f28c3c6790da14616027807ea3071f2c3c5c7bd0f15460636880bf0cf21a8a8bbc64b22ed077e324821083af075c00f81dea2ff0a5c8bec30905e145ee04b9176a2f306b40f351778212057a8bac25f22e702fc37191718f6a1a6a8b7c0e104be1b8c336869b017e0f4474b516d87ba3a5a8b5c0cd05ed45a64de89b1096e26ba8b3c0c505ed45960d981f2a2c7109c09051618c1a19948afd0d12181457630a86650d071f1c34187b98f7219528adc0e900fd45663259157812e057a869c60d21a5455632485b92263034417946fd8c160d0c21446818d021bf20dfd1310dfd06f60de81bf0bf5454e20c874d0c5a19fe33f87b0a2a30b448a7c60b0cb5453605483caa297183c2ac90c0a29318343785127a24e1bfa8a3c7a90ddf1ef437751458cda1cf41f651358c360d7c21e44d78caa135c89a87baa287188c30382b30c7545063b6867f0e320bf2892c607224906e60dc8036a27f1a0c389513d8c32199a89dc2fd051e1c4c37cc7c90df144e62b985bca26f134c3a391358f7a1da2378c6410ccd19f637882fd0cfa1c5a899c7c722631f24376512f850243fe32a90ff0de144b62ff862ca257181c32d512982560a3a3cfc79f0bb51d263d687488d7719fc35d47578e8a1f243ab51278f921e9a892c5670c6d448e076826ea243181c2b986368df719f437d828ea23f10f488ec7450ea31f243a8511b8f5a1bc288cc26d01a5445e30f844f025610fa88ac5ef0bc2437a889c3bd078544463d587ad0ed514663048518a21f180c22283f5082d08ce0da8233041d4436035910b81d601fa042c06b073e02121c5c38b1e6e0ddc797438b87163cec1bd8f2ca2130984883c6c90f6a1b8a1c5c38b06ea3cca040c06b01d20202882c72b22071e4c35851018caa1ddc87fc7ad0f7d06e60db81b90bf543f61f183be80030dd400050fb8b7a43e61f380d2880f041c2034f899f9a3e2421a8fbca1ef062426150f581d243ce035807ea1e303a4035839b010118f6238863ca1df181c31e50ed8c923082875c06b01d6020a874c06b21cf0e74041400187a20024000843109a20d8c1f590e58e4a1ed439e44c59a96122c6ab44c1898a034426050e385a6196a870c5f10bc6437e168865aa1bb1f243dc50db8376083a86cc5ff0c56142c86bc7a90eeb1ef43ba50d589461242869c62b0cca43463d390cf8f921f1a866c5ff0c22115431650cb8bfe184c31650c987fe100401b50c78c8e09e416b82c683f706ec0fd50c58946191425583f9091d430e8618b8908c62e8a861c44d08a22e32860c5ff0c51) (ReplayFast.packedGroup 6 0x23c876812302ea018c325864904ae0f8497392a525ca07a436887650d461cb405f92e301ae39bc6b8848b252a31342c08e2aa5cf095c03180dd25594b7612480d10c9216e429081e9220f441c13152d58246060c96a818925ba486c6ea52dd82464b5496b8bd501a20324325864925b64a9c9738249049e4b7495252e7a1da023c0ba80d100c6192473880df07a602fc34f87a50d9a07a429085b91cf24b962998e6ca5c70344064864b0c920efc736831708720f741b452e18c6a0ae296fc7bd0f3a176a953d0ed01ee05d403192df03ce1b443b286b3254e04c296fc0d10192192c3248249049e38e496ece2b042a4a5401a83bf078d4b6e091921aa5b34a541e352d7a43639d296acbd5024617cc2f382d505120ac496a4697811e095406480630c920b14719821504224a540d382171af6079c06b803b013e1a5c36852d593da4b4e16e89d8a57313341f851f58312377a5bacb75096e2d9a5eac12303060344064864b0be6179c3248dcb243606241588e0f1c422f545d9848b1c320efc70a80350872085470382c516ce0b7c5fe4bb38c962ecc16b82df18112f560c48e2123ea048c90d8e0f0be6179c15881831b96023c0ba80d10192018c325864917aa381c10a8211006a085c1df8e1909164b441348e0901ba4ae2968c64b16f631441718bc897ab062471081232436383c0c18dcb0c960b140cb8bd5179212dc5e352cf80c600fc03b52cda4621b9a965c2112593085c96350ed819219240d381ad21d901f6031807ca58f00ec04f52c58a4216e2961ce3525063812960c09f1ad14afe10b809ea57b09441238e38a577094473652b9849645d295bc2591c694ad61b98364a56714840fa51e581a219242a185b8a327018c8f287650da2079c008800723254796031868d0d6647928b6c3e122d9476e8ed81ec9767192c5d982dd16d14ac605f82e90d424abe3c9870ca55b02fc34d87b50dc6098a955d2951ac14aa61ee8db6a54f10e473652a59c720a246d351a3802e02fc8d1866e9bdb19246f691ad1c494a8e08092a0a53f4a7c6f15283836a4a0a09bc06d026d4a86036819302694a7e1628e34a52705e40479292a52f01b408092968e471e94391529d83ae076c94dc1b504814a660369297830a04d2397c7110e5d4a5604a864904620842949c2e702a21c3c3b286c4a417482c05f423580b208d4948c1b503a94a3e34e80bea51b0b148d2c0bf234a0542945c313057d4a2604c91c0a50f496417f528581ce09ba941c649013208b4109528184d209028e2c1b3238949fe31382baa4f7018c06b927aa4fb189c15f4d89827a362293dc09f00f249e69188694a4ef0b14102449189460fe42558490a4eb12ac680527380de4592938c18d05e549be0588242a4db024410248358bfe20d2935c5b50b7949a616e82faa4cf195c32482150485470632491c0a4cb0f4c1ee8e8aa4c71f2c380c7bd0e014986035805122b5442e03580512215497e3a187110d311a5e3b28696a4bb039c11c826ea4b746846e752598f561c5a92bc05902e5495626684c08cef1d9433b52539b8619846e3524d8c56490632a87a90f7a1eea8b8c0bf22e201e28f0c0c5019a47828b5c06d020204da8a9c5ff07ee118425291528cff19fc3a65111a222135286ac30705e120d6306862a906746848cb8163006200748d881d48eb31ef43ac466784b6154c316c5a50b7d177e32489ff0bbe284c53682dd05fa45ac38a45df8c5a177c6ea83091ba5177e31685df0c9619245278a6d106620d431f818302be007408181a1033a242c52c807f095a128c33384d5028204fc6914667895a1da43b687bd0ede1d643e890d50b96199a316c5df024619244ff864b149e29b42f985e705aa0b8c4f482ab0566242c53585ff0c1a068452c84ad0946119c26a91110c591eae3d687aa94871a8c05f45df8c92177c4e946ff9baa45dc6d745df8c9227fc3258a4f14da49442ef917722fe375416e8a130342490452c45df8c9227fc13a86050dfe4944140811504fe071c32b85df0be2366c0b18d611216045c51a842b14860c4c6d38245044626e2521c4410c9227fc3258a4f14da18fc50982dd249a290a37fc6ff24a1490626092408dff192453689ff04ea18fc37687c90dfe0b2416e8a13245627a437b871d0f6618141598a6b12161834316846703422962928cdab249f45dc6e9524d8c2e0fe425b843f0cce1d543b787d08e8f1ef43a3516b8f7a1c048b5524b8c0a09d4140516b8c9227fc31f916aa1db08547154b8385f219245c1924b21d947de033864922f2079c8fb8dcc98cf0c1c6e94b838c922e0c16b82e318cd2e0e3248bc105ba2e0a89fc2fb227e1bfa925c2df16e1492630b84af0ccd491e13a827e83bf025c0ef5245831a0bda921c55521b149062568ddea2ef062c8bb523f807600f46b881671b1548ae13c82e3059145ae164827513a545a63e487c72291202612d88090b81202e6e685811bb513162628d2a9013462c8b485e70be60bdc8cd922b055a45dc8e791e705e60be48b5864b137a269c4d8880b101248fc0ce80d2a47f0f341f283e7097245d40708ea31d32122c6ee44b9829a12e46ef522ba2d20bdc8cd916b2316192414f922b0b7207d41e683e70062465c8e791d505ee0a7c17982f91b5601947148e5b048e03848ba522b84b6489e2a185c4a2d3)) (q (ReplayFast.packedGroup 6 0x192c7158da31c6638d421c866119a10ba65c28189030a061c5ba80df05d24a247188dbd1ce20b1475392b51d452e160c48185030e2dd406f82e925122e147188d610c9639c475182c508722fd26b0c2e925122dd406f8e31030e39c4162818516ea2e1417491e50312037c06b80711d4635e4752848b08720dfc74c8bd907820e925bac18316ea37645ba818305d24a248e7817500c639dc0c28187031239ac6b080bf0d3a1edc3608db71c5a39b407b82c502ad1a9635280be9cef2dd40c182e92512473c0ba80d1019a03240318187031239b47358d61017e1a843c9870d1cee3a4a8b2cdc3091636e2749d2891c5a0b1432586491d2e3a4424586611d0e0bac1df828525a939de0c182e92512473c5ba81871cd605d403181891ac202fc34d87b50e7a47947498e8b071e0fb2735d2bb251238b26cfd2b71cd535fe96b92da9ac33a441e98e8a96eb060c1749289239e05d40318b751cee35846f18dcd25f2094c05f4d619b3e35845ba82e92512192c324818725d238ac73c8d7f1b5e10e4737858109163332735ce2b04a639e26cfcd611cee2dd40c182e92512473c0ba8063024606449548e2b1cf2094c05f869d0f6e1cd46bf91eb1cdd35fe0c182e92512473c73b817500c635845ba8e791c56094c05f80d1019a03243258649077e4bc41908e6a9ac339dc5ba92a503060ba494491cf02ea033403182d5256e02fc34e869f0d421edc3d287930d821b5c394876325f206140c4925302a24c1400880f301ee08146bf916502d6367c10f8d60a4a706240c282e92512060c06880c900c6192c324929f058a4bcc7188da31c6638bc1bc8439077e0c5c1b144bfa39e192c25f8c0902ae03dc92944bfa53e0b146d18e330cc210e425f53059c6a368c95a8e32a2cb17cc2f785e7036645940fa82ab0a920c4c2b382bea5f339dc5ba82e90306034406680c90c96192497c83bf25e20c846eb5303884e11f2980c13d025d4bfe29092fd83f209bc14282f905cd4bee21c8db8a5f30ba4944818325ef177c4058de2a5eb16041d952f382ea06140c48da31c6610e4330848b097d4ade12892b6a5e31a7c3d28729062e00d4031837325660d92977c28503e539de5ba83df07ba06247574b7596ea0f741e881891d452dd606886490b72148417491e503064a248e781750192018c73b8b751d4a0de497783ec96eb39dc06886490b7214840c182e92512473c0ba80c900c6192c1bf92ef16ea4bc41b3836508720c5c18f83bf030a36e2978d1cf02ea1ca43d2869f017e09441f68e3096eb018c06480d102ea0ba49448183239e19242dc85211cee0dfc97781891c663a8c12883f1017e1334352872f00c6192c1b2831f09822dd2977c64b0c921d043a187a50e221ca43528365017e0c5c18f825125db0efc7174e7785d2479497681871ced4bb606886490b721484031837f25d2061c73881851b5e10e41b392eba28a1c92974c189030e39d292ad25507e14b9e8df8e62a5bb48c43a052db8b020eba96bc251058a004c00a81570756082a96ac03503e54ad621c866117f94ac61bf920180c648025bac0d10192018c32586491d360efc748831706422dd2955c439245147a63d291e8a54b4a942e051d1a3a23a5c1eb8e9ca55339d40c98daea54b4a9417452a78d3602fa952d1e50b8947d695e824b1c550ba60c282e8a303473c6e6916f835a2f526f0c3dd1bb136ce2dd8ea49acf16ec6f04cf98b7639da626cc4d04ae09647074c4d9c46095473c4b75a56a3a02385c215034e07a2359d2c71acd1a5e3258e2b1c5e19842458cf485170a2c14390dc85d30624174818302ea018c6cd8da11b86023c34b92a90e16368c5ba8dc704ae1acc5ea80dd01ae4aac6d34b7585d2060c6cd81891b8603443248da125521a5c047817500c616e42908b8517aa09545ba4bd5a30207a2385c2e90312370c9548da10d2e060c6cd808f02ea03440318649049e1c2c6e385b90a4207a436887650d4602fc5c2c0df1b791c2e1748da1049e06246e192a90306366c32586490e1636e4245858119f219845bad21b1b5d1c2e34b81831b36023c0ba80d10192018c3258649077e36dc18b83210a6636cc020837306ca1c9c39487b70f4a19bc34f8017017e03cc06b8d7f02d63582359c5331b6d1a5e0648649034e06b410a8da285d317cc2f3812317aa4b5462682d505120ac48fa916f03120a2434b80f70512095406880c900c619245ba82c505d207b40f38521034e16e410a8e350cc2065c5c242e982ea192c36886cd0eca1e94359870b02620ba425784b725a2066c5d646979cc6392c189869716c545be5ea92d5189a0a2409185f30bce0b5415891f504aa018c06e92a522de0624757808f04aa4a9c71982c513b14a9e0ba80d10192192c3248215042200d410b83bf22ea0f6c74d516f80c6095414480dd254a47d4047818302ea03245ba916f0cc20f84958516f8c9245bc94f821704214a9606886490b7214848fbd10703d947d612a818302ea03248fa91f70da21b2436687650f6a1e94351868d0dc61c2c17486611bc64a946e780dd04c54a960c1817500c616ec6ee8de101be0f4c1c780bf000601ea5bac64b16ea2da2626c18325b637545ea90ed0246062496b92d500c64a9c0cb8c4d1cf24b9495280dd25b94b9606892e38c9216e42f785e70b761532626c1831baa) (q (ReplayFast.packedGroup 6 0xa2c73c808f02f6094c9588e71260f46fc72d52b1a5624c160319205817e1a6c3da873d0d470de41f6428b82f6023c162828b01be4814753428b84a245b403180bf0d461d943ca86a10f261c34037828b0cc20bac14293050b590a2e8b68063017e1a843c9870d0d361ed439e806f1d2e3a9c14582eb050a4bc4982c52103f14bc60318e85817e1a7c3d287290d361ed439e92f089133a1424492d581ba037c73891a11c89122601185c1004645b4047817b01463a1473c825300c602fc34f87a50d9a1a6c3da873d25aa4c14047817b04a6018c05f848925e54c16174828b25f339b417983071ca94b5696a8e8a8913122495852f385d2439670790e505e5122635187650f2a094c24452db850a0bda96ac25305d2018c70d8e71035a14cc17b828503dd4ac68d08e6c9d0b008c051817b011e0b149028e84a477039c1e552058cc2280a742ce8501be3a9a742c25122da018c05f869b0f6a1cf474b916d14060a2c7534d69a5aa0efa145c379095a0faa051c02301460a2c94488a91c550a2e7428023014639e414582e90afe35a4626824d04ae0bcc70490e5860e38326b4c6490136084410b916d02f6023c03180bf0d361ed43488d689cf339a473c4e858146008c8b6817b011e018c71a8e071c56095c2bf92050d5e0ba417b8285238e368c8bf8e288147008c2bf80a3251238b4740d2891c620de48b6808f02f6018c95b91448aff037406b80df1c62391494a8d788147008c16a8c4d0c920a2c04d916d02f6023c03180bf0d361ed434880a30afe084410b8d698b824a549638d791ad235cc1bc8d1b8a6648022bfc661004645b4047817b05aa313403180bf0d461d943ca8e2d1c0e122629985ac8147026c04782e90c9238d41088215042e06d47028e85007e028c6be43e9817e1a8c3b287950b590a2e2458e9901be008c74e8483091245b40bd808f05d2018c1f48e811c5e094c05f869d0d3e1a843db87a50f261b5c366870d051601bc2bf8e6f115346842e0457f9d3a0b1433088a901a603b42e0428b84a60ba470c828b1cde0bdc14280a6851738640d682531a3605ec047863f058a1984102820b05d616842bf828a9d03018c32480992382085470c81a704ae48645ea43e980460fa2053c06322f1008e32586490046029c04d83e5077e3a4418b83211d020dcc75183d101be19242dc852107da4394929414b81ba0f5c95840a780463a8c06f82e900c6052c0538e33247602e40bc91d31cea0bdc17991a1050a0a7c17c8e4b220e388291dc6490b7214840118e9b25b639d491d8e9123d70f3c031831f23d54b6e32485b90a420f3c06f808f00c6094405f869d0d3e1edc3d286c10dae1ca496b8e9124a7018c8f5c37906c9029e32482e90cae02641088215004e06d4069826b014e09120a5c0231d363a8c0658e91063e0de48f58e75029638cc92992bba5b6474a883d10722f1494e17482f306f2008c74d80df011e018c92982471c964ace1838e62a4a70f3c8a2523b9d360f3c06f808f00c61ca43d2869f017e091c910d1a11c95052e17482f7050a3a8c06f808f00c619248e082151c42069c0da8e01007e01ec34287b50cd6005c0a5923aa3d7008c748837901960f3c06f808f00c605e47498e3304a2451605f91450d353a4e03186492382085471081b504aa39dc7004b7581ba035c6b6414f96ea02fa011c2e90c96192474980230136053a011c6491d2616e4011848b1cde4aec8d085c50a86486a749c0231d26122c0bd808f05d20f341f28e871cde4aec74c82f722ca037c14280f7087248a412391ea9d27122c0bd808f05d2192c32492210b72494c04d92b5077e38c47158e2d00520c5c17991191d261714712854323cd494e17486491cde3a6471782f301be0f4c04c91c104223864134923d1c81488604780cb079a0f947378e991c5e037c8e08e19247a47ae8d08e4080470ba432586490046026c1f2814f877e00a48f54023829e0944929848b02f6008c047806322ca3a6407b80df07a646920a7c48b02f6023c3258649029e488404d83e500520efa929c06d00460ba432586492442094492992b2a5e30f4c06f92ed80c60de41f884ab06cd4ace047848b1d32037c0bd806307a602fc34e87b70d8201b4174815101de04d294fc063034e00540d6836525663862910c48b02f6023c0a792b5253e38b20a7ce9907a637e47434023829a053c01192211cea466c731520ba416027a96ac02901a5008e32480230136192c1f283bf06420f2c01492d4a54b086440440238046122c737919b1cad008e245864b0c920b149528027004600a4067821525d94b6e8bf8e62a4773a8c04783cf25b638cc127923aa5b73a8c1e783a9011e48f496c8e4aa443023c32482c51c6602648e092b5042a388474d81a7036a0954700803f1d46018c06f83cf017e1a743db866f24423a4296ac2e923c94aee737917f1cad4a9624582c5254a38b474392b58132192410a80350c960f941df52a98a422f52952c2c5029a4a7e1ee848b011e0ba432586491bf2494e04d83e5077e47ae19083cb23cb03940694df980c619247178e990132470406f8df8a34f08547184e93811e037c1bc91a69bf308541bc8e19036a09546fc8e77817e00fc5bac69f246201ea174c18316ea037c1748ddc9cd74a2471842e985d22dd406f8e8a9ac33abc21c8dc6970b) (ReplayFast.packedGroup 6 0x18c1b1801302a546fe031869d0d3e1edc3d286c10e5212e41b14ead87ca05e41e8808f00c63ab405f825104aa4b647034ead87ca033c1bc83d100460ba4031869d0d3e1edc3d286c10e5212e41b192530b7639fc6e2cdc50a4e388421c8da09b8b3ab421c8dc4a1cb033c73fc13502f2023c0778152897305e4011808f00260c7c0ab82c51bf1008e25c92d50045395e05f91dd025d14be17480630c920bcc17b85b905f20a142908e3d23ee3852011c0230c960ba429784ca983f0c5c18f86d51d31305614f82f68f8f468473846d58c961924314c09b077d14be01183e70b820ba425c92f900460f9c2e082e9097214bc73882f3060e396a297c02307ce170425c802307c643942978e6f237e395a297d23b21ca12e401183e71cf239fc1298379079a033c254808f00c6192418f858118422f7c8e58c190a4614bc2de856f0ae630540fa8c1f0c02069c8a4820b0daa1f1c36c87b50f921e9439e87a70e520fc4314844d06c5472e324837917be17bc2f391caa4770f3404784b900460f9c73c8e7f04a6018c0a680bf0d361ed439e86b2a1cb12e40118e7f07c60ba491d90e51cde0bcc1838e56a1cb008c1f385e70bde154425c8e7905d219242c08c190a66439291dc4b900460f9c73c8e7f04a60f8c1e6808f05d2018c0a680bf0d3e1e9439486cd25e606b429991eb03de4b6c7374e7f80460f9c2e084b900460f8c2988e7f252a46847154e7f897246846b84531813a0f1a25cc53101be12e47454bdd851216045b844b9804614c406b80df1af2025406e8e45253e0b1406a82e900e2192c2f785e72476131c95492e309723a9c2a88e1b078213742998e7f07462f72954c06f01a548ee01183e3247512e69718e991d4e160425c529f9af24a54718523b8a62037c06b80dd004619243858e991c8a35e494a8e31058a16044ff44b98bde179c32484b91c3539fe1be83731cfd14c6325802305d246ac2984e1d8136192c3248d7f877e0c84014923b01a514c601182e90c9614c41e684ca8a6314c41288179011e018c05f869d0f6e1b0436b87351c3a4a7c6bf8e86a53f3874011925585d2192c91084caa44f018c95440a382f2023c051522187ce3a5a70ec02305d2192c265853104a2023c0bc8063017e1a743db86c10dae1cd470e8d7f244e01bc2d2869f0f4a1ca41628e9906f24a7c10282170b82031c037808f02f2018c05f86a10f261c3434f87a50e521a743db86c124424bfc9295221811e4882913ce1d0a620944047817900c602fc34e87b70e6a1b5c3608d7f1c3248648b75221802605426bfc179011e35fa8fdd2270b7138762988251011e05e403180bf0d361ed439e80230d660ba432584cb0e170f9c75346b38c961c2a298c0230d6614c26bec3d11c611ace32582e9235514c6011853123a235f412c81790046023c03180bf0d361ed439e86b3251238b46c0d2890c963602708c2e923e13606718870b86f24952359cd7d04b205e470286b30e1605e4047825900c602fc04c86490422085c34d87b50dc609641308e3c8e17026412c808f02f2018c05f869f0f4a1b343248d811c3248643854d81811e018c05f831f23f6026434e87b70cde1a6c3da8685011e018c3248215003e00c40d381b51bca00fc00b807b01e60df41b98d811c3a458c70851fb8132018c3248533042a069c5ea46b38132023c03180bf0c924a0c94a8211042a085c0d386b30d361ed4348808f258e35ca359c08f00c602fc34d87b50d221acc01f92c10aff018c2bf46b38d361ed4348808f0d65381612c808f02f2018c05f869f0f4a1ca47178e071c5a14cc8f58e309afb008c29891d11c6a02648e082d5189a05e40478063017e1a6c3da86851d2e35f41bc8ea69afb0264031864900f600ec01f8d7d23f63812700c69f0f4a1b3471a80992382388c16a8c4d05d2018c32492c3035208540f3802700620a1414481331b8d35ee1449192915322a47438d1d879e3a2a454c3d707a23a62364c24b04aa3822336c0630c92385471680990e1514c632582e904bd1226325825f87ce132a051c0f7051248a2011c02301463a4412f8531050e39d495d8eaf0912094c1ef808f00c606b42bfc53317a90a1e298808f02f219b47578e9107be094c03180bf0d361ed439e83ed1d45097e01180a31d5e0a1c74883df0136023c71991c11c42095c299857f04be39d40bc866d24023a42336ce9106f23a8a143c0a3050e14c606f8ea28a57388475785ef0bce192474884b98aa20a2e2998c18850f008c0518eaf1d360f6c1438e7504be38cc2c0828b0913388497385c08517008c0518eaf04be38cc04781490c920a2c7258a6d0cda12e44ff428b85d24acc179425f85d2018c32480992382462c710821505ee0bcc10b8257034e0a1417c81e70d921ed4371825f24410a1e01180a31d5e0f6c047806302f2096405f869d0f6e1b0436b8735050e4a246bf8e32850f008c0518eaf07b6023c0bc806304b202fc34e87b70dae38841438e330b020b140d6820a850f028c71080231d5e0f6c047817900c6096405f8485091a0a2c725809904b202fc34f87a50d9a347431f864922e6085c10981a7036a2f540f38e010a6214ac143822521b90a2e04c869b0f6a1a44051808f0c924a5410892c91af5028e01180a309120a2c95880df115239c2958c0230b82008c8b680a30912)))) (q (q (ReplayFast.packedGroup 6 0xba40318e411bda0c7c01f807b0d0a1ed43928363087204d46d34df98c92032c17482f305f236cc108821700c602fc34f87a50d9a45d417482f7050a032c8f68e089b67018c7128e0704924ab2386c3e701960de4011808f0c961c3473a8e931c66307e16289f68e1b0f940658379050e023c0318649183e1c3410a81b51b02383c71c8df3049239da6c0c2870046023c03186c91bf21d8e05f831f0ec5307e1bc8287011e018c3e3d2bd22891c361f282870046023c17480631c4a38ac12580bf0d3a46fc3db84390d8243946d1428785d20a1c1d88e8b07620f341eb8e1d1d310ec61e683d1079e387474342878e1a0a1c0bc87c6850f0a1c3868e8a850f1c341d893070e1a0ec4944808f050e307c7388e29011e0ec4944870d050e45b460fc0630c9216e42dd8e310a4239c460f8ea504a20dfc8ff42878e1a0ec4944808f00c63a048e58d9f017e39c434e87b70e6a1c348e583b12512008c0478d81050e0f8c3858db31d31472e1f38ea29d031c341d892890046018c7408e710e1a45b6011864b22da0b1460486611d4d45b63868e6b07613a0604783e51d3239c4718831f04a202fc3b1c7630d3939fe2658d609c530ec494482e90c96132c143c2871c651c3638683b100de0ba407680d31c03025404d83c68e1b46843864db3863e4bd2009c36300260c7c0988db899eb192c6048bff095e2fd2386c70d1cda0ec49448cf50e1a008c32586491d2e36cc71682c5180a160474883e31d0d36ce944864b0cc230241628e2c8e1b0ec4174870d02f205dc6d98dae8e1b0ec49448cf51b3e008c0478063017e380434e87b70e6a1c3473a83e31cde381618f83ac8e1b0ec49448cf51b3e023c03180bf0d421e4c386869f0f4a1ca434e87b70dae1b0470080c700de008c6c082c502ae004c0089253040a148410b92fc9b034a24719869b0f6a1cf46c04e0186f233d41d88023011e0ba403180bf0d3e1e943948e011cf238146d9cdb31c9d381632586491b5e10e466683670b4e3342700c08f00c602fc34e87b70d82008c0aa8e81076136ce037829903e600c409d4cf587624a24011808f00c60f9c1f28d6119ea39b47168e8704a235ce05f869d0f6e1b0436b87351a3535860bc817b1ce933d604780631ac202fc67a8d7304a2393a6b9c3b1251233d47144d6199ea0de41f383b125121a6c3da873d07e2398c1f283791c52393c011864b237e0b142578c0899eb0f9c06383b1251201bc011808f00c6358405f85b503f20a6467a864b1b6609446b98dae9b67192c6d18d73887228ea6b0c37905d21a6c3da873d07e2133418981a499eb39d41288e3289731a7c3d287290d3a1edc36091eb24a612e473743b1a3420ec2625d1db017d236e127917887630ec4738802305d2192c46d83cd09960f34625916d1d5e0f7c91d4c4b879a4b8a46dc8db07623844011864b0bde179c32480cb07ce0f8c3858e8b1c363a642a8853319e2300c67a858105ba38146258cf984d2084246dc3b11c3605e4047806319f24b8c62680bf00460ba432585ef0bce154491d8d610a66236c6018cf5058a19848e58e329ac31a743db86c102f2008c04781551c0133e60bc83b10046023c031864b0c92032c67c8c4d017e1a6c3da86911d463a9c3308c09058a38c4965929e9a374b5c1d64cf982f20ec4047806307ca3a6470d8e8b063e095405f869f0f4a1ca425f836506fe36ca25fc5271b650ec625f83b1079a38421d8c3b11c1e12fc174864b0996008c04783e707c639b473c8e6f0a660c7c6b091ea8d671edc39a43b187620f341e883d525c63a5a1d8c4bf05d2192c2658179097e023c03183e7189a02fc34d87b50e7a0ec43598e148763023c0bc8063017e1a743db87350d361ed434883e30196008c3248cf906f2488474383b1075a16040048d7299f3023c0bc8063017e1a743db87350d361ed434285e707ce17bc2a883e3019e008c68d8e8719f20eb268dc08f02f2018c05f869d0f6e1b0401182e90c96346c1628157180603bc07b8533026a371a68dc08f02f2018c05f8d1b1c0112fe25f8e7f1cd94ace1e98e909cff39fc25f802305d24b8c91d52b181da034a0aac2c502a948ee3258e911d2e198460488e3058a472c71651f780c602fc34d87b50d0a01ec0038bd4a397192404c82111d5b09ac0694e7f897e39b425f802300c639fc011864b1d223a5c3308a529cff05e41e680cb011e19241f28e871c2a095405f869b0d3a1ed43db86910d821b5c39a83ad00124b5c6b9ce2d252a084495f8d7299f3018c004807a897f008c04780630c9617bc2f383d106f212fc9718c4d0aa239fc73a8e0f1cf205ec29980bf19ea1a6c34f87b50f4a1cf439483f1095e33e273fc4bf25c631341e8808f00c605e49024da18cc233d267cc36306ce0c5c18f86d524323a7225fc37907a2008c04780630c9617bc2f384bf1cea383c0bd8cf91cf231342a88533017e33d434d869f0f6a1e9439e872907e212bc1b34cf987a2008c04783e51cde0c7c6b091eb0a4e33e26b0c7270ec71edc39a83ac8aff35c494a8e2a897f0de41e8808f00c605e47568c4d017e1a743db86c1239612fc067802305d239fa25fc08f02f2018c05f86a10f261d8c34e87b70d82032c01181490c9212fc6b08e93042a10e40d3857f1b41472e34f87a50e521a743db86c102f20de41e88023011e) (ReplayFast.packedGroup 6 0x57c01292b100261bfc6ea864b012e0ba40af81031b1604f491f85df00c60f341f283e71cde39d43928e6c875712fc00982e90c960eac1d88ddd1807025c0af802525610ec625f83ab00260ba41d88c031bb2025c3e34c03897e0eac97143b1897e0eac1d882510122004c03183d106f238445d9c203228912fe00980d701be35e40b18ddc8757004c1f3820307ca0f3406780cb0762094404882e900c6192c05f869f0f4a1abc1d586e3097e37748e5917702be36f40778103115310e49808d948dc7004c17480630c9637648bb815f1b6e00c407781031b1a04f4977812c897f004c17480630c9602ec6ed8e9b22ee057c6dc80ef020610e49808d8e87570ec4048825100260f9c10183cd00c602fc34e87b70cde0f9406583ab0dc6386c25f8e988757024400985df05d2018c3258dd91c2a3a1c0af81ad075603bc0818017007a3632371c01307ce080c1f283cd01960ba432580bb1bb63a6c70c867ba2ee057c6dc80ef05124aaa1d8c01305d21b8c33d92891c6237341d880970f3a1f1e07692a88f3b004c6e691771b46192c04b82e902be040c6c1813d007a177c03183e507ce0a1c71986890e4b0eac386c379087201e41b186e7a3521a1210ec01305d2192c3248dd51c56025c10e467ba5c61b8c00980cb07ca0f9c33d8689050e080c12a84be8dc7035c06f929e897f024c1e6801300c602fc34f87a50e5202ec6ee91cb097e45dc8f98dbc8d13004c174864b0c92376410e8e2c8cf7004c174864b0c92372c10e8e06850f004c174864b0c92376c717821da3de057a101c17d0302370c8bb8dde8177024c982402380c6024c33d91ea8027004c06e80df1c8a468401140a79c1e39e432585ef0bce19242a88e6d0a6633c2011c01301be035c06e80230c9639147388c1f253d004e10e82870026029c10186890c920f3405d8023011e192c72284b91c3644244fb8201149d1a260aa8e448407029c1e682e90c96080c93284cb1ce9080e10182c50046192c4fb466d97664b42101c21d014e03fc6be8e2c81ff4ad445440a7850e170405380ff00260a1c17482f70406091c3368285011e386c14f84b91b7a3a2c8e580f702ee4aaa336c0ff0406091c17480a70a5f0bdc14282f305f2018c8834203814e03fc009815585d20bdc14282f305f2018c3248e31013247048c582151c36085c0d38249236d029e0098203011e018c07f8287014e4a248fa80bf0d3a1edc3608e6b1ce2008c04781548a1b48b4711421d850e1702101c1791ce1029e05380130046192c60f8e70814f03fc00986491c3638c47388255013208541088179034e085c05340ff80260a1c722401380260f441ea9255256503f6162828916d1004e14380130b81029e0478063017e1a7c3d286cd004645d40f382851765004e00982e9014e0bdc07e82951ca903f61438e3d01fa14bc1248e1481fb0ba417b8285011e018c1f38e151d2209240bd923d017e48e471640a780260a1c011808f00c6029c07e9289097247d41f383e51ac23a1c7368d731c5903f600980a705d2192c3448e7f002639b400980a70b4a0a1c011808f00c6192c31f8649049602fc34d869d0f6a1edc34286c10dae17142a9866d058a3014604820302ae0e1400880ff01fa081410e82190dc6300c27386150a6e1dfc3c087c90f7a1dcc3ce850d0bb6300468a85171a311b8e9138e148cdb023c0318013014e092c05f869f0f4a1b3434486490b72148433646898046023c031864901960f9c6b08e151cda095405f869b0d3e1ed43d286e30d9a45cc13182171766084414291791c59029e1438e3c80270a1c2e0801306f20a1c011864b0c7e19242d280a705aa16e42e285690ac2159c2a98c871906321430090d2814f0a1c00984b905d2192c73f80a6897319248fd40a780260de4143808f00c6192405392bd017e1a6c34e87b50f6e1a143608203058a383c96291f68407008c047806302ae001403d40a7850e029c10186c90492383a101c0a700260de404780630c9202fc10192b5258a12e2101c08f00c602fc34f87a50d9a1a743db86c10d361ed437186850046381c715807b000a001c0ab81e705ae098a053c2871c72389495a8d8080270a1c2e080a705d20f9c0098d61182a474a009c3e507ce029c9448379050e008c17480630c96192434482f305ee0be41428295053e1b9c00982470e1a33341018bf480270de4143808f00c602fc34f87a50e521abc009870d1cc61c9497d470d9c9610e46d346e79c6638bc6d1831f238e10e435a872f06c51a261bc8287011e018c3e383e5014e4a241438023011e018c7158e251c5e092c3b140a7850e170414382e900c60f9c05380b902f635847108e4b05e60bdc17c82850d12441c71946898196192410a8211034e085c8db40a787ce0a1c04782e900c61c3417b8285014e38847258249017e48e46fc40a7850e1a240fe80a723ce093c70440a78d120ba438682f7050a0bcc17c83e506f20a1c0478063017e1a7c3d287290d9a1b9c39280a71c311c960478063017e1a7c3d287290d3a1edc39a869b0f6a1cf41bc8023063e47ac1d98521237608041f884cd19e91b9e0318e41063e0d8c71b843922fe369a344c2e90e1a0bcc17c83e501960de4143808f00c619246d98215042200c40da82171bf21c941248de5007e01ec34487a50dce0992392c0cf050e)) (q (ReplayFast.packedGroup 6 0xba432584cb04051c360b18b748763192c04b82e902be009401891770c9216e406982150a42035426586c90026080c1d88e191b723a6c21c828913c10ec6031809307ae008c718916f1c35052e05d80131bb60b940098dcf05d2192c265801307ae024c12580dd00c6080c05f869b0f6a1cf43518ddc81770b9400982e900c6192c32480cb019e0f341f384bf04060ec48bb815f006203bc08182150dc602ec7438db71b1a024c09e80bf0d361a7c3da87a50d0a1abc90e812d25de385205dc2e50c92032c32582e90762057c01882150dc6040c8bb801307ce080c06780bb03ea14842a1814a8dc74af48fa8e2482971c347528e311d323914048814a81771924065864b05d20b941d8815f0062085408180ef22ee004c1f38203097e0f3403186c90dc6024405f869b0f6a1a1447580bb1c3236e43928d8e91d712fc70d8dbd1b2a1c9609e921c81770f3417286c900260f9c10184bf01750ec600983e7040612fc1e68dcf1bb637746ec824b01750b9600985df05d2018c325864905ca0ec46ea86ff1cf2025c0af923f0066040c6c5813d0e4a024412985811cde0efc73683cd07c612fc7388e7506f205fc8b84725843a0ec617282e90c9619241d8872525122e14344809b1afd1c9639283b105d22e1433d472587620ba432584cb0bce0b942f78551189a0ec400982e900c6192c32482030e4a026c1df8033062e0c848ac8dd71bc6377c909837307be19841b288eb0e521e9434f84bf017d1c961d882e917662e143924bb385ca004c1018c4d07620ba45c280df23a2004c6f18dcb1bb614cc0114b858c96300a344c01325ed0ec6172801307621c2c101868925124adc74580cf25121c948bb864b01960ba40af803101de1c2c1e681f3050a12fc7518dbd1c6210e404892288e4b004c6ee468987621c2c3448e8a8e17032c00985df05d2192c324870b07c6377474c815f0b0200c48d346898bce0b942f785510762004c7538ddd1c363a8c29991770cc236f421c8ce087630f3406780cb05ca004c17480630c96037c1d8868904061c9494492b70cf645dc0af803101de040c7168db71b1a024409e80bf101707cc34f828523d11c9600983b10d12080c1728c4d0e491a2606580130bbe48841f186890b023a1a392c0df079a032c17480630c96192433d917702be00c40778103042a38b470a8db71b1a0244144813d23b11b8e1e680cb00c601c41438e071b46024c14480bf23ba48d233dc0131bb10ec606780cb05ca004c2ef82e90c9619241d8917702be00c40818215256e14340fa85210cf60f8c371870d86f2037c1e680cb00c6008c1438db91b1e024401e813d22e119ee17283b122ee1434067864b01960ba40af803103ea07cc14285210c92085495b837901be0f34009806304061c3400982030c92032c32582e90762057c0188215256e040c077917701be0f34031867b012202fc34d869f0f6a1e9439e87290d5e4bb46e192331b2d19ee32480cb0c960ba41d8815f0062085495b80df079a004c10191771c6a38cc6d186610872235c978450d8c92032c32582e902be00c410a810301de45dc00985df0be6179c158867b07c61434371c17d1b8e36e4367c5811b45143695b80df079a004c2ef80630d9e1ac404880bf0d3e1e94357850d00c614cc6e38d99051248ca367c5e70bde154406f83cd0196018c0118e9d1c320a1c6dc8d8f035a0244367467ba2ee17cc2f382b10c92032c32582e902be00c410a92b7020603bc1bc80df079a004c03182030dc619ec386cb8501224512371c0130406179c2f78551256e018c7578e331c42370c6cb80910a6606b4367c289027a1b3c5df467ba56e037c031867b0d62024490246b19c6a14cc703467b8bce17bc2a892b701be018c33d80911d0919ee71a8e071b4619841448bbe87630de406f83cd0026177c0318de304b20ec494491cf10160f8c5d943b18026378c12c837901be0f342ef864b0bde179c2a88dcb0a660ec440583e31bbe0eac6d043b18026018c94a92071ac50eae0098de31b9614cc2f385ef0aa2096406f83cd00c6080c6ef866111d63a12172c01305d2192c25f82e51baa39c404b815f004a4ac400986ff1baa192c04b82e902be040c6c5813d247e018c1e683e507ce39bc73a8e6d063e1c32172c2e51c024b8c17487c685cb0eac25f801305d2192c06583cd07ca0f9c10186b1076237748e58e9922ee057c0498dbd01de10e46688bf505ca19ea358c01307ce080c1e680cf019612fc17480630c961a246ec809104a245dc0af80bf1b6e03bc081869f1b1a1e9409e86af025a1b8c1448e148763004c1f3820307ca0f3406583ab097e0ba432583b1050e376c74d809104a245dc0af8db901de10e46688bf50cf70b8c91443b187624a2400983e704060f3406780cb097e0ba4031864b0cf645dc0af803101de040c0fa852123d6008c39582510f2638cc6d18d830d6210e4980467b87624a2400983e704060f3425f8dcd04a202ea1d8c01307ce080c1f283cd019612fc174864b076238641438ddb1d360954048867a8763004c1f38203079a032c174864b0c920ec48bb815f006208543928251183f09547034725863e024c1bc84bf00c6008c05f869f0f4a16ec3948dc506c50ec600983e704060f3425f8dcb04aa008c2938d66875712fc00982e90c960eac6ea8e71012e) (q (ReplayFast.packedGroup 6 0x122c0c48e748207179c05b80d125c617bc2a880c90be619240818e191d3a48640c282b11b720a245b78bbf058a0b747178cf91701040e05b8189029602dc06892e302be4b64081414b830a02da081c1031c6502de96c80b681fb009c00f807e816f17bc2f38649016e03f497b81791cde383c7158e790b02154473680a70a66053460c40fd81fa37540a5820281fb052c6b040b7802602dc69f806b01d6087205bc5e701fa17bc2a8815525ee17cc05b82b1058a07fc70c8db91d3a48641448b6e83ff055407e92f70be6179c05b82b102be47c416281ff050e179c2f785510c920a2c7118581170638341898bd0851719241448db71b8e19ec1454287818e033c2f385ef0aa219245b88b6f0b02388c74b8527078e0f0c758804f21cd07fe00986491a62349c5ee8d5a82bf0b142f985e705620a1c24581ff1d5d055607e92f70be6179c05b82b11c5638bc7038da3051238d468b864b0bde179c31f86491c5a15443588b6f17622efc5de82c3091a121432e857d0af2437207ec5f30bce02dc15880fd1baa376c6e68dcb1b360a242ef85830af6344c325863f029637646ef843917562d9c5d0865f05820ec207ec0b702aa17cc2f382b10c96052c07e815f1cde39b473a8daf0872122c51d415f82960b14143916502be38647438e9b051210e45b342878c9619b45b48bf5062625340958daa82bf45942458e211d220a245b384351d560f1c1e1804f21e103f62f985e70562004c3258d311a4e34fc26280fc82ab17cc2f382b11c5638bc7038da30512368c325814b1c5a38cc21c848b174102de0aa80b725ee057c075806d043b482403f41ff8b0214aa0afc0130bde179c3248d311a7e352c6ad82c50b0215441458d46816f4b8c00980b7043a34aa09cc1ff026502de1f38013027202dc10e8d568273004c10e8d4a816f055405b91cf02be1edc3658139043b01b409a81ff803a456a09cd1f900da004c6988d47035a04e414281ef0a4e16ec6ac415f89160f3439a815f1c0a39b20afc3cd0e6a1b5c360848b1a3505560098d3300da48248ad41039c6a17bc2f38e2d0aa21ac434b408980aa022205dc04f233102de05b8251049e383a05bcc1f1c55004e05d91a1016e0eac00940b78176004c9448103077e058c8d880b7101220cc33940b7802602ec1df85c105d2040c04b806f05e60bdc0ce80d307ce0a7c05b8da702fe392a081c0bb00260ba417b829f251202dc8ea8689234212e2009c21d002502ce3c986a88027040c05b80b3017202ec00982e900c619246e58dcf02aa02648c58215042e0bcc17b81a72379055600980b7016602e405d82e90a5e37320a5c3e725c502de05b84bf02960efc1d5414b843a02dc08180bb0026018c2f785e71b9637646e782490e1639a42a883df0a664604418923c816f12fc05d814b05d20bdc14f82f3251201bc325815f017a0a1c04b91e3077e17040b1819d01a60b9405b82471b0605543ce813d120502de05b80130bbe36147128d6d1c7a391401e813d03fe0de493d42e59b4e091c6d142878176004c6e6824724b5057e05d814b05d20bcc03780630c960b9404b815f23c603bc0ce80d3079a120405f809101260a1a240c0bb05d20bdc14a828500c61a7c3d286af09023624096448181760ba417b8295002649421dfd1a101750b9605d814b05d20bdc14a80131ba5052e05d85f30bce052c17291770e1a49c4922830705590b9606e80bb0026496a0a5c0bb02960b9405d82e905e6004c6e5824918ce373a172d1772435052e0a5821da2ee486c05d414b8206004c6e78ddb1b96052c1e78ddc8297004c6ed809301760ba403180bf247a1a7c6e687a50d9a485417b41038176004c17485f30bce0bcc17b8307249e0ab205dc01305d2018c325864905ca02ec6ea86ff012e45dc0af870d006200cc0778103029639bc1df8e6d079a0f941f1821d042a367c73a809102fe120405f414b802602ec37f8dd50c96025c174815f0206362c09e80ef004a00c4172870d0bbe024c0a58e0f251238ac37185811cf21a4c286817f1cea12e61f384b88a1b018c28680be8d270f5c736450d80c6202a0a5c093002602ec37f8dd50c96025c174815f0206362c09e82e50e1a48fc90e86870f6e1a4c0b180a11ae102ee17280bb02960eae1d585c08903018c34d869f0f6a1e9439e86af0d4636f44548ea287570f9425c414b8c9602ec00982e9029646ac101414b85ca1b2432580bb0136004c174814b1c7a376470a80dd22ee057c081848082970b9405d86c90e161924325809b05d217cc2f3814b22ee057c1588033077e14341f18dbd1c363a9c75182890cc210e45d5414b8d921c2c00980631bc6373c6e5921307be03748c0814b0daa0c846eb837323ee19e400681e88297004c6f183df2426372c32585e70bde15441f1814b1bba0eac46e470b80260ba403183e5256a1b54019832122b2375c6e78dd9239e01041b980dd00f61a143da869b017e0f446ee46cf842e098233dc6cf1b8d02ee05d82e50b81052e04c801300c6192410a81a717aa07a4101867906f21c2a05dc2e5017612e40a544879352269c16e89bc82970b9405d814b0cf6025c8bb82e90e1a192c0af81030d92385439284819b6e23ac6c643b1890e120486e414b81760b9425c80bb029645dc17285f30bce0ac41d848eb851204f48c947258026) (ReplayFast.packedGroup 6 0x23496347658c8e475a3afc6472455131600984c48eab19048b047538c8244f231ec6070c7901ee031807a80ef018c03b407980c601e22c5c6430b15162632185888b0f190c2c345858c86161224bc645092d124e3228492891f1914247450f8c02143a288c6010a210546047815083cf019c0f342078122081a0a9c08f02a5055e047815686cb01a41b2409f811a027a1d7c093075d0d8e034836286d301a41b4436780d20d9a0f5c06703d507be03381ee83d3019c0f441ed80ce07b2098c065026104be032812e825b019409643ad81260eb2050c08d01410a06302828085071814141441b8c06106a20fc603083d1076301841c8833180c20c427f8c0a09fa105c09104150ece04983b28c5717fc31546638c82198a163c647058d12563228494859b191c16642cb8c8e0b2a164c647059118be2ff862e882f180c20b46658c821992334c6410cd1144e30085128a131804284450b8c02142a3a6c7ad0f3d1d0e3d687528d731eb435c473b8f5a1dda35fc7bd0d7d19c63d286708e6b1e943c246c78f4a1b1a399c7b5254d19ae3da866a8e631ed43c8471d8f6a1cca38dc71d0e351c2638e87088def1c7437b46bd8e3a1af2394c76f0ed91c963b7875e8e431dbc3aa47118ede1d32387c7990f1d1c363cc87828e171e6439846ff8f321de233ac7c90ce91b8e3e487888dc31f243bf46db8e221e5a36bc7110e851b463b287948d9b1d943c3466f8f6e19ba364c7b70e4119563e286548d831f0c32a46bf8f761952358c7c10ca91abe3df86548bb71e8c2ed46a98f42176a33ac79b0bb5005e33a80168ce319c400b466f8cde005a335c66b002d1a8e03388da8d4303dc03291b88d3f181492344918c8a124234ec641249108ce04c82328a37182428d41f380de07ca2cbc6490b2d07de03781f683eb01bc0fa41f980de07e210ac0990429083e04c820e8d37026486d42138132084a31bc6070c6d10ae305842a893b192c24e459b8c92166a24fc64b093d128632584a08937192c24d413b80da04ea043c06b010d04d603681348a3f182428f451d8c121472217c60b085d10a63058428885b182c21645998c9216622cec6490b3916563248594810701ac04146398c0e18e231dc6070c7502ee1d480ba81ff026407f420382f2080a34bc62122491a4e02990ea8d13015487841fb80de07ea33dc0131ab519de0098d568ce7004c6a9465f8026353a32ec0131a9518fe0098d468b07004c6a1457f802634da2bec0131a6515ee0098d308a5f004c697452b8026349a25fc0131a4512e60098d1e891b004c6954489802634fa243c0131ab1121627b803689031e6437043ef81ba48721dfc2cf04790ec60c2922e827301b40c2813887571cf41f742e98312132a172c4dd05870624264428b8eca1c3a143c17d232508762578ac684231c4439d42098f6a1afa05dd1a100ff02ec03f4133811a03641118045013d040e00b86770da103fe32482148177058c1e340a7802634ea03fc0a70176376c6ec806907ae040c6e78dd51ba6004c69580e92512373412891cf00de055403f8dc9003a00e4027821901fe358c6cd80d902fa482a081c0bb014e004c695806f01d6040a05dc0bb014e004c69f80e900de040a05dc0bb01d2029c037821c81ff01bc0c28299026502ee07f82c50176029c32585c113ee004c25c84c481ff029c944806f002634cc07481028177029c944806f0cae03b405d8d9f01fe08241458211230a090a108c0ed00de17cc2f3826f04220c4c00f801b03e607d415581852552021c2b4926a84130b1494491cf0026352c6a3831f0026356c2c083db01da0a1c137821704121b6c3b28739075d02ee07680a700de004c05d81031a9502ee05380ed00de03fc08180ba85830614069428b80de014c8ad40bb8176004c6a383c7063e004c6a38d4f0b7635641bb8069058a09440769289239e192c324828704de497410b8d2f035649dc36c87a50e520d9429085b907ce13144fb428780260c4c69d40ff814e4a240098d3301fe004c9448d33042303b48e44205836607620ffc0c5018e132a07fc04f00aa0f2205dc3d71a3902de6f4820a814f02dc053821125ee004c07f8d2a814f02dc6ed8093014e37546e586c90176373c0098d2b0cae055407f8dc91b9a08f410c8486817737541018dcf00ce377c6f080131a5601ac17c81551b9207fc05d8d62816f029c05b8e6f0b820814108c1890911081673a848b002634fc0aa80ff1c7237cc32b864b1c5608f410c89b081ff03a403580990c92055407f807e83ff088c06c917481ff007c0279267042502de05385c10cae029c32480b70132084410a81b5048a009c00f86c902f2023c07f91f903fe466432480990422085c8e6917283ff004c8cc8d36816f004c05b81ff1a9502fe35080be816f029c05b81ff878e057e027806b2331055602990f4816f1b240bc808f002634c46a78d331a6e019c07083cf058a06b405f869d0f6e1b0436b82050436347c0b58d2301e60542053c649016e03240ba80a71baa376c6e5809300ce095497292f71bc64a0c94a821107b637246b18217008a482c06d8ddc8297014c8864103a30a0f1a053c08f016e03448fc92e323a2040c7378e0f1cf239b4876831f0a6606146d780f7014e1604715857f250637cc02280170cde1edc39391f325d1029e06892e3014e))))) (q (q (q (ReplayFast.packedGroup 6 0xde41b1800900f147ce12487848cf319e40f4418b831604d28f7c31906de0d8a8f6c25703d147a61f587c10e81038e02780e2a3cf0eb419987230e6d479606880c70349478e06385b88e730ebc2d586d10e7147862458156a3bb05dc07b8130a3b701940bf8a42a3af0ca42fd51d5849e07ba36ec17d0261038e0718082840f081c36e86db0b55474e37186eca3a301bc0fa802d01a5473e3d487750a11472e23786fca3930cbc8e3c4e50a11172e2e585cd21a5470630690c0a37f0ef41e4456589d215928dec4a3095a123a1a6c2d30162090219dc33b069a00da8ddc2df05f944963029124a3731abc88d827ea36f1d148d3c751087d15962b28518a333026c04b849ea31f093c39951858ae618e2714ce2909a943b687691512309176e2ed918d8e22105a8c2c2d123030254015801b012e04840b951798b4a19928bbc7a90dde492a8b8c11722df0a048b6c6f70f6644b28b4c0950036026401681db048545962358428a2c3142c8aec6ff0de53a661678e98a2b709cc140513d87b60fa289dd11b0d3d44a6187865aa24b43fc34f51098c12196a883c7a90dde1a7a878c4e50a1543b6064809b05ee01fa874c2010b0d439e22d90e587ee1062757c09b012e3aba30fc61f2251436e1fa84490831434e20c901185023ac637b874e9d5f0ff42504ea7803600b40ea453d8a7a17ea752c70f0e093a8e35886ff0a113a7638785869a630f5c6984e9b803600b40ed4e99812a02649404e978c8e1afa737c6471cdd3a4e3098e928df71bec3e646818d020a3a73fc6f71cfd3a4e147912d0d031a043d94e9184ea44ba745c03b00f249e43b64e878c2609e416b913a9b17362c3574e859b92105a740c7750d7e173c2854e7f8f6618aa73bc1bb03e939d61c48505144139c632085a10b4e4572737c5a104021ee491282c6838307040e185fa9cdb06cc0fa466b80ce06a43354e6b81da0c4c1374e6981260f643994e6384aa06049014e5781ba037c8084e558c2a1992725c0ed1c8b061c0694e4181da0624069422d845a06d41074e3da0a2418c0c38e3986160bba1b0c0f702ee01949479203245219bc91b836103dd38de8b487a69c6b435c3154e3389ca1442718c5ff2482432a717cf5d02823d12716c0e51eb505460bb80f702a138ae96e83ec9c531ca43604c0381ae300a059c04b0165389607880f71e8d388e0328e569c43145c0ed4e1d80be00da70dc6250bf538661ef852306c906360c682ee9c2b446c38b4e1185c6432c86886f09c1f433c3314e0989c6142a703c3f508861062370c6e10ee53816271918c9bf31ca43e84df3868610ba6f6c32b082d37a621485f50a3137961fe86fc9bc30ff42144ddf88da370a6eec64b0cb5375e2b686369bab181c8714dd38bde196a6e7c2730dee09fa6e4c7110d81371e2568dc5894613526e1c3fd0855354e2cf8d529b7b0ff42164db985ba0b2a6dbc6490cb536ce2b785189b5f0d242174dab84e60b7c1474da7877a12826d1c4e11b430d3c28e4d9f8e06446c9254d9b877a126a6ccc32b0851365e1a485189b2b13bc01b4d8f8cc636362d285bc892712b42494d8b8e9210626c4c5a10b113616306912c9b071b2439f4d818f5244b26bfc11f085935f627784ed006d35e61fe849a892b129424a4d73a4b20bf26b8c19f0332034a24bc3f9092d35b616a82fc9acf19542e3912c9ac713ac28d4d61a48243026adc2690b810b3613a82cc9ab311bc8904d57836a084a6a9c0930122350a6a7d2412259352e248875b1a8f1eac8964d4389ca162224ac3f7092934fe033872d23fa461c901800d03d134ee04a91e49a6f00740ea46a98e1a1aa2175c2c505d534ce02d81da9a630c7c1bf86e786ca1b9c03d477980ca10e43bc9105026134be30481da9a5713c42ca4d2780820dcc1b286e700f1348e08481369a3f148c2d54d1d80aa43a268dc17d051204b268cc053073e020a68bc68500f534560c88134890b13e42424bbd80762ef2689c09104a24a3205bc09104a20b1405b4cf98622196a67ac2d304dd33c687a8185003a04d2668c1a9259e33368c781e699071a141e9873298cf01b40c880d2989b0c3432d4c4b850a48ba60fc03b070a2f5260cc38d00f21a3c36b83f0980700ec0504bf589d614625eec4a30d5d0b0603682c097ab1e4403c4bd189c614425dec691014108ee11d865a86070c0c32d4bb3832a43e23cfc1ab040e1e7c0e74bb186320d8a5c2c5b301a52e0e13a82c696eb1a7c0df82c696e346540f748eb8942132a46ec285056d22a639986a50d0a1cbc45448db8c6a11e2454c07b106700241b1480b887204c2059c4130235005e05980168f93009c0ea47c5850a0bba3e1c0130cb51f06918807a8f7f19d437647bd86320d923ddd2370e811ede29383668f6b0d1488a85188f5b145c1ab47a5832248ba3d1c6550e360bf2192c325064617ea3d0c6f90dd91e7e36386d88f3b05b432d479b80a243ca3ccc6c10e52134a3cbc2490dc91e5608091e102691b9606c804504461b923c9c10102691e46343921701411e3e91b81e68f1305c432d42af82de196a153c2a70bda0aba286c06f0a191b9604686e48f0f0234905478580ce2f523c1c06718951a0e320868280470f5c011467980d219e23bfc09124ed028e12a80a28ef30f648f947778c82434a1c5c55307151dbe1e892528edb) (ReplayFast.packedGroup 6 0x79a3cbc06f1f2e092412b8f9d0b763f023b5c08d01263d5c1e08fb68d733ef4092454f8402431a29ac6f705050e2e092838b1f7a3ea21c5c38b00d604941bc8fbd1d910e2e0928fbd1f490c36308912c824b06c4254806f00da01ac0138125213e14d4186854f07ba0e2c35c8f0b1e6e3b7c77e80e104920db421c8f290fba34cc8ed8ef3230e06a40f382891e46137c06680c3254d1ae6254836b09be1fea2a7c06b095201b47968f2f1db6134421984df119d0c36036830d0a9e0e349158ff28a9f153c3b584a9004e42a482c8385213a34cc35c84df0f2d0c362548027061a0dcc1be837921464174699902309be3dfa91ec62b228e0a02916c0dd04921ccc7118685000a01da915c433103d466e3398d510cb53eee31f865a8cbb033c01486d5233601fa29ac5350cba3eec1c68fb88cbb0df41bc8fc48a6b01ac29a8ecc824b1974092909ea17710e440f509fa13e35066a0837d201b0de483f4d41a0ea1f0e1c69072871701ac186838b0f860dd479d465d86d619747698d411e7e0de41b9837d21453cfe744881b870a39ea32ec65d0cb50c361be830c8f8701ac1c58f3e861b0de41bf90ba8363206c80681b1061a05b43e1520f835a1e12859c5a303960a0c73ed15d0a251f0e1b5837306fa1f0c7698e7ca01b06c4186881b00da40341c6922d1fe540360098e8d0f393dbe127920e9ddb0374037900d1ede00fc111929f0ed935ee0be8d7a90370c340d8881b1dda42cc0358d450f3942ce035881b1dda42cc6a8879ca167206c7768375216547c671b8834a16701ac6a6879ca13f01ac7898f1906ea3c5a1aec2490352088c3c3809f06ba1a5491b81e89a8301ac6a88d4506de3502776c0cf019a47c275dc06b004e085c1078eed1d6e086475d4eed8436088c7764ed380520064305860906ad206e03586771aaa1e72186c1b1061a3b4c84f90b306da206a8b6c7330755206e035881b1f7a3c4240dc0250032458c40d50e5a54a15f240dd0e500d6160c40d8f2aa1cb009400c860b02411976067806b00521b5405dc0bb0cb942ce0d8830d1da6427c035865f1a9a3c5c79d881b8c6a206a84fc06b06ee0dc47de8f269da70c340d8806b1e5a3b4c1c18fbd1e49407e25290e49da701ac1868f131e6618d40358f1300d6351431f881a861b0c34769838506e613748554ed383623b4c1864fc7a2da492a7dec42724553b4e012801922c63b4c1bc84dd213d3b4e26e90a48f2f033406181a502d60be43cb8f7a9da317341404cf58f521bbc8ad476b80de40fc91e903c8d7340841c6901e8a9f153c1c6838f2165153e8548391215906c618681b100d63b347dc838d1f7a13747dd430d861a209a0d8c30d104e06c41be83791f8e13747e241b180d63b4c1b581b1232a1fec23d8ed0836301ac2a741af836206bc33a466f886a1fd22a7c4dd0a6b3b441ba8ece861b1334186452d86e23c9a26cc4e50b3e142a186c54f2492465495684d90ed61ae40a387de824b0c340618cf481f7196c18682be81f30924030928f148647cc33791870a6a14b407c80fb03ce19d409287a72182201240dc65b05a20afa2a7d27b0a9e154c924881b06fa4b0a962c4e30a11411612a8d7a9eff01bc8228249019a030c0d2816b05f21b947bf5221a32a20da699c5171a65206e8ca881a8a9f153c9249195258a4b24910881ba55a206a910c37d244242fa964d2c506d6465498192c7a15a0dcc85352c586d646541c8837f08f6206e06780cd099242c22a7d2491036153c1bf8fc890471bbc141454f819e03342648fbc8a97153c2f4854a903749248ca92c5255a154c41b862f0f5e1ec438587290726134c19584a70946206c6de8822a58b49241be85532587465441b862f0f621ca426c52c186e641ba3d6c02900321eb28fdc51723f54a7e34a923100ed492694f838d24914afe8e7862ea57b1f5c39952bb8c1a198a959c3bd0b294a7e8ca929f255b118c22588d2a53f4a7c035927b1e5d4aae05883caa54f0c240d2514985ba45221d6c31f07594a7e1ba9249a4f6492294ac7a925071bbc13f5177a2ee18ba940c1cb0b46144a93dc36b232a11ea93cc06b011a024c75f83c11e2949de8368f12a4e31d1c3b49267894e1352373c015000e1b9a771c06d00d63b8c1bb8edaa4cb0fd489a4ecb9d960de41c28fb29d9701ac766836d1d9549762518682a4b7181c86f4125824e04948d1506d86f20e1483652558d0a46a41b152538c460acc31c525186f20ddc7a0524f822e107a924d22100d63cf41bc90b083cb4b3c34281e50e65491e1fa8416a47f129c20b4d278632349a91ec06f00d60dd41c68ef88f7f1efc13f523ba2ba09fa91cd2cd04c11fee3fd9239119e11944575239889e114c45947fb8ff61fc422587f4a46b0b446ee5233819a030c0d2522d82821f7a770c06d00d63cf477084351e61488606780cd0991465606780cd099248820f7c1ef232a04c2915c02500320482913c13d1fc9488603586770c0e486a90ec0cd01860b440d2521b819a030c86f81a4a23b129c88e4e0f9c1e1d9a90cc6230c71485616f875305f6484e38d87d2a4170b4c0588244a4131bbc1405207a3fe0d5a449c89310aa045c3f652059d62492a401c8030fe20d7c3fa51ff80de13a42a651fb8032009c0ed511d87ea47e488e9116a3f3045c70351f7873e021a8fac68b0e56)) (q (ReplayFast.packedGroup 6 0x3ec18782af05a6059475c8eb71d7a0ae475d8eb5009206a40708249050a1f641b040618a620dac76980cf00521b5490d801100ea0e44337869101b6010c1bc836b1da603c4035846d00c21374928843919050186337801100ea0e44348846d0052033c36a80db00860de41b58ed301e201bc035806123f6137432d8c8301f610e47868eff1dea0b4c11187e3035209243c3835d0d2a049c3c7469180860dac46d8690990700a406786d500d6137432d830f02ca028415c8695050a477c8ee813102fe3ba2348c36b1da60de401480cf013a0f1c36a921b01b602341bb83d100de01ac03080271e02137432d925102fe0b4c050820f0d22463c7844c0383aa147246ec28503191f6e18382f48f8b1d1c20b47ada32a2012337c66f00221a2e09e87de8cdf00443458075027e19ba38cc7290e311a9e2f585f905611a2e1c8806b1aa219cc894807500d6004479b868b00d6466a345c3d100de01ac77e80f1019a0184013816f02ca0b4c7618ee7041e023402180db02ee3c1c12781ad1a260d843e28f228723004403587df07221a2c09e813f1e311a2e1c8807500da01ac76b837d1fcd0e4600887df00d601d403683911dae0de4913439180221f7c09e8d21072201ac3ef8011027a34e405380751e2e0f44345923309ba3c6c0bf92790cb601bc0358ef700c2009c0b782d31d7e083c06d80a11b223c0a345c1a10fbe004490e806b027a34e41f7c0a70cb50e4603587df002204f469c80a700860abc75f41e382ca196a08dd0e304dd01de0bf8439025d01d60f1807500ee41b4839407783c601d403b9079071e41ca03bc01100da01d47f181e3027a0064013907301be01dc34292cf1c42405203bc07503c600440368fe3027a03c403b907301be046c26e907702fe0f4c3ed82d50d5604b41428e3d00de40bc03082492579046e0f18075002201b47f1813d20e6037c037902f00c20e4483b817f07a6046c828824907de4af4342411b80ea078c008806d1fc604f4078907301be0e4483b817f07a61f6c066830b02361f14096411b83c601d41b58011007a01b47f1813d20e6037c07886ad22061a9c345811b259e10243d690148fb701b47f1806f205e0184153906304aa0a243ed91d8872301d483984a92492209a03bc1e31a8201d60f18d9300ea01dc82c838d20ad01de03a836b1d8e3b4c00881e300d618fc15788dd027a01bc03b8c8319a20e44601904299a304f4037903f18070fbc34392171805320e7be83911ef501de46e80f1027a037401e80cd00ee1a1434386ab242e47ec77682491a3602847bc8f6906121f1466848dd80da3fd41c68ff280eb3b1c00881e31b2601b4641863523f61f7c09e80751fba3f3c46e8d7b1ec92376036806f027a3f5c01e86e583520924372878705f21a5491b88dd03cd35ee1b58ed300d618fc1574c839b2603340378ecb027a1f546bd830924661374641838f207a415c855824901ba05fc3e29192990704f40378061208642b482d90b70492037c1f7817f190535ee765806f1d9a410c856905b212a092406f8d7a9d9b01bc1c7903d20ae424412480dd1af53b2e0368ff3071e3fe2763c1e31e7e01ac31f8ec1855e0f2a6c9c36b1b263b4c79f4e7b9cf60e141c490ac9cf7426c1c790a08f9308dc3e44d9380d618fc699c65b05a639aa3fdc2dd23e11f2600c87c883c700440f1806b1a8a18fc90d806b0ff63cbc0368edb09ba3cc40bf8d928ff701ac0368edb027e1fd20f1c01100d601b476d80f100de3be478981e31e5e04fc22287fb1a663c7c68d86ad0d4e01ac0368edb01e205bc08d80431d8134ce18780cd05e5078e03581e3002201b476d8d330252364e0358f2d09ba3cc41e9806f1df2351431f8061004e196c0b782d31d82083c046804301b602847828d91a31e1a42699c06b1e5a078c266806f1df201b476d8061004e1f5426e8f3102fe0f4c3fd816f05a63b0410780db1e0a093c8b647fb80d635147dd479d8bea10b23cbc34f0d71078e0358d450c7e486a0d8c52d1e560db479d401183c600440d8806b0f2e1fec31f879d1d991fee26287970f3a1fea690c06b1e263c441b68f16919f01b40358ed906da3b72296c3770a591fee0358ecb1d9d131625480cf019a01b40358029004a192c29586d522b210e426288ca8f2f01ac01280190c16048469046bda1c210b20f1c6bd070a078c0088fb91e7e004c3ce47878446027a35ec1e3002600447d98e7b0f391ae6274851887171ebc31741e386f20dcc0d8801100da42ec7f8412588721fd2008c125004a00648b1801081f318bc46940118d7a1ae40d8806d002210e47c340118d7a01ac25f81b10d720f741c5836b1da60494220806f00da1e5c1bf8fc90c6a3e1c7cc8d931b2205fc3c38f5b07823f0c18f87fb1f3e024c12480dd06fe0184916920300e647f407c83690022078c91447fb8186313411d826e8f0f01ac25f836b1da600ec06b87fb1f3e31340378f990186018413785bb042e3f2c12b87868ff7035c01d806f1f32018400c802704920d743c38f91042e145c0ec479780d63b3a3b5c2d322111af635c837907160ddc0358125036201b4763843900d63b5431a84410fea234c0a386bd0f6618ba35cc36b1da606c4035863f0d723ee43b584cd24351dae0358ecd071e3efc3cb806d1f0a05fc1e980df00c21dac8b647dd8352) (q (ReplayFast.packedGroup 6 0x14d432a510f8ada16f2873c1c720b9436e0e58282865300d40108328a177031c71e50a589ce169c2c24dcf9b9e195284fc25b0b8938f61378f0086530ca41908c028b97172c71e50958ad2152a82ec4e90ac2146a82dc5550c55107637a86f70e2219542e8841c9e7f159c79f50598c0a353a46dc4af24e2236a82bc4af1c5141464e889d713a6169c72a5043874201541d3503f87ca16e281ec59f0d7d408e32184e50b3e4056880850a9ff709cc94a4ff988a225a27fac7a90eb243127f9c55914bd3c26784912c9fe3047401b4fdfa28e18ba7eccfd919123f7623489949fb3118c23389689faf12bc6654fd186a235fa6a3c60d1a8d3f3e167912a9b3311046cc4b558bfe18045aa4fcb85ae3b6a7e1c011117922ee00888ba9f830b7c76d48b9802222e27dfc5ff0c0a21d2703c6111c0d3ef601882149ed303447b447198e320bfa166c14905993eee08a82809f6f0d149554fb3822e0a027cfd28722593e7608b91529a87167c6a14f99857e37ba7cbc61905be19927c8c033004204827c3c115029205ca768c64309ce183c96f8ed0837f06fc5c14e918c8e18147484f8585ba20d47bfd12717053df6925914710693de61f28f69842a00d43144ed59daa1f327b3d1330cc915961a285649c7b44b43d486ef0e8e38f27b2d2950c5d3b2e3208eca9da31ea431547e38c1a1f8c3c646b98d7e1abc3d4911b1da218aa2b1c5630d7137266e4841c9e7f18842a44f0da2360a0a785c4ad095e326a75cc45b1d713c2641187a89e0f0fdc8de4f05882e10f41b684d28eaf0fdc3ab84949e07433c34e47578eae105a780c3e50b813bfe16681bf0d3d3bf671b912c9df715b428d458b89ce169c2c54ef9865e443a77ac5730b893bb623884de9dd30d1428e4ee780be0f2a771c34707953b7e37b828099eb33d48654edd8e1e1f3c3324edb9ae6432a76cc56f068a0e9276ac7ab10693b4e2ff8603166d3b360c180d29d971afc3d488349d8f149c337476585ba1d92762c45708b2323a761c41f1d633ac41414ebf802222b275ec1bb04293aee22b8459088631f275cc4570886258a75bc44d12e13ad660685a71825398e93186649c7b10642ec82809c6719043068d4e9c4349043174aff8c1a184c57f4e11856e3972703c44d1a9d24be22c845b125d378e26290de9bb7037c8f4473987b61ce26ecc6191c21344e0bc8d12816f05e405b40618aaa01826e6c0df23e9372e07480869b27019c731477982fe1de2175c25105d5347e1ef8d1e8047037c0114d91894e47e2296c37f0a5935ee25290e69a8305ec8f04d218b3e472268dc0db0141124e2518492983f036c60f477f84a21dfa3bbc5ff0eed0e5e0c7839699a3167c7194c15832230520c5c1090315320e16f875291b7129c703476d81ae1db2462c08f0126376c6ec80911b9a4a246e592b51bc617bc2f388c4898b0334035863f0c96033c26284cb0ced0e4629f839091a314cc33c48cf811e024416648c58a66154441848738886105a401c1cb04511ffe23584de8fc71eac31547df822e436a373c46d0c75076e018801d03b507ae37381ea8fb317dc2a6478f8bf20ab233cc6e70cf11e1e0d691d48dcb0de473d46c7835209540f346bb87fa1272348c5fb064a1a2e27a80368cdf18348af86628cbb06ec109463381d247da21dc04d0706141419a439787c61264263411b81da046a1c8c5e90bc217bc2fa81bd837a07d20e7cf9b1d92052c7c641b18702011c06d83d1063206c48f7872723fa1b243a0833308b60faa0d8c381008e036c224844f0666360c1f54125811e03dc0bb91a281f311242278455196d01d607591f680c3183c27191cf0c5500a629991ec802301b403a8029002201841be83791ff50186036806b1dbe0dd476e403d8d2a1b1c0e7401180da00a403580111dba0e4403a8ee30c6a0ddc22087df106e207c30890c10f621aec0a2401186d601d4014806100da0e44008803d06f20dfc7fe863500da3b4c035852b23f63f4407d8fdf01ba01b40378fd900d614ac15786e51ecd018603688cf06e60de47f8402980ea19bc014806106e60de407c84dd024a429207cc66f00ea0184008813d06d603e2092c01100c204f4092807480c300a4337839100ea018432e836b08f2182c760406180d6018207cc78708f5018631a81b080530044345836b07221974014866f0c6a154c030832b088201d403583970e161ebc21d84dd1e7210e407c443b9da6486a187c4a507ee105a014c0610cde0e4403a8011087604f432e869100520dac769806f00d63bec293921b09ba234421c8f3880530dac769813d0c66197432d878f00de0c3c2a684f106d63b4c09e86330cba196c3c7842108f6033c01484dd055e05941e387c5893a18a2187c625061e0ae2319c02900320d5c3e291ff0c6611e23e2c06f00d61a443e285271df51f16462811710e51e3e23690bb23291a460358f3a887719bc03a843b0d2211b43c34691872219bc21d863306d601d401480190d211e1e09291948d23481c401443b86d619bc402843b08f114c63d484a507ee1f1221dc66f088201d41b5806f0fea0d3c401843908761ffc2a5855b0b4a43043d390cf0cc6201a1b0c66321a244b21aec1a923e50186030807506ee0de41b58ed30cde0e44008806b0cba0d741578ec486bb3b4c8fd86350cba0f44037806b0cb6) (ReplayFast.packedGroup 6 0x41608281070bf5236e08b88daa6d309f41545367830e0bca0dfc69f05ba06fa9b2d10710694d8e16e8e54816f06b405b536180da033417982a6a6bf101424e535b85ba27029acc2d31b6d3b5676a92ba92bb257461c495592aa111c4aa846112ad458630686011c6a103c7654c2d839645824bcc979088e11844c34955985a11544aa4c43a6b64d6422f844918f92576621844912b925c622e846912e124669af8ab108d224629afc45108aa24523dfc6130f7d4d769ae844708c224629aecabb08aa245a4bccca308aa25e2557caaf08ba111c5584aaf9576114455743c59bca0f129adcca512f6114c638535992da11144c4535795862b2c22489209cfb39f413f5355874e410c87943c586861bf421783ff09be05ac87e83c4a597072c96548478022211a9a8c1fd26a14d4e93083a2a6a30ea42c4458589ca16129a7c3e51ad14d360e589aca697188c8b152d9a4261992964c62108e215ac31b529384e64b2496c4e078bfe381a079c0f325254b2622092c9085546e630091b8a5930454897468ba592142a279c4f30d154d261a183c2933b11544ce5347867a10b26b3c6011acd3bf63068efca68b0e2c28551a7894e28b26a3c69d1a8e1f326ccd1a70f4d1efe0e585a30c021efc1f981cb0c2609cc13f86f30dee1bfc3d985111b3244b291dd23b19a14cb639d911b050609fc08a85d7265a10b29a1c32b085d4cde2cf93369a9711346a55341889a119c4bf533f87520f0a99ec5a30b3e2bb299dc0e107d9359e0e58d6687171bfc1c550f1a1e218ba99cc55514ad36063098d80a66f4304878d0d721e14cd6230844713014cce3a887a699d718842b386388f7f09cc3df4cb999d632e26b4c09b1ad13ece1398fb2a663072c4de4caf894e128c657532f88de18da29ac4a7022e14d2996c32b0a21383e70784d4a657129c55e421d895a0872994cc83226644a2993c4ad095e25fa76ecedd1e192a9e2d38aa69e1b13942c3422983963c3411453258bd64482880c64322014c8e25384a319552cc625384a316614c860e5923b21e13a7635884e51d394c7e17e931d9c2a0a02193c3e5064e18a28dcc1cb23714c6e2ab8e08a633128c8ff53178b8a052c1d250238c02408a808c11720214c3e28c805f03a946de1fa91b6a61b4c34635844f12c1259e9878c770892259a98ad12d21a21992989c46518e1352e3088d4aa5a34b448624e338bfe38ca6c7c7cb1b1d4c461d4832b078533062b08cc0a61f111422f8980a61b112c2328970a6171d6c3a4830e9b1f185c2578d8ea22f0fe42559116a337045c8cd5309818e1322688c6410c863442936c1171af51b660d586710db249b2983cab90ab22baa70dc60909d2386a6b3cd670dee09fc2e985cd1a9d4c16519855914314c0e97b845b08be322a980ccb908ce25f297fc4a7094a33a297ecce907ee32da97dc4a7094a311a97bc99b12da115c4bd52f5876a0f0a3f8c0110fe11d5e25287569d774bd475d92e512f603e465252f5a5ee473c97a52f9895e447297bcc9d196e114463642879fce40d478c90551f56419c12a8289027a037414352f59916111466c52f38c1a184c3078bbea5e304d41534c03806a00842768c02a5df113459252ed88f610a2974d2e9169612ac5a052e9895e12b459d52e7a5ce24ac22a8b3ca5cf119c22689289c4317fc71049919322113c66752e588ce11342318962a5c74b8c22a846918ed4b8e4b38451130144be302912ea5bb05cc07281a49acf1ecc6b34fbb87e617647dd52db8c22114482c466f895e11343374fbb9f7610b2786cf0d0dbd4b663099058a3ff19148ff52d7895e134a46dc44311b532b625384a319594b560308ae6a5a31d0c3ad4bc18c1a184c5e052cb906a4a0e86c87a90bae4a0a964c5cd2475335e66b845513314b0e226846318f54af62d180609b9f168c6e74fd7895a3f5a95ac5b90b794ab60e589b29b9f072c6e752a78c4a13d42fd52a5839626ea94fc4b7095a33625a7cb4f09462d1a94ac0af06a20f2a5d7cbb509462eba944c55b14094a1e0e589b09ac317fc6b05111a22244b293dd0d721811f8e2ac87e3214949e608a915aa4e313a42b08518a4a347546684aa58b3e2a928b0d161050549261f285c2a4870b7c7e084cf05fa484c3a946918c4a1a428c1c05b0859373e3028dce9967169c85291831ca92af655e84a3157d32866508cb29c6b167c71a91c699431134650524184b60bfa916d0a52306481a8c6c5a30d7d34861978d21231a1dea4d4c1cb13513fd67fa90c0a20344048e3522b83e61542913c1170831339e25284a719cd48763e59206a437183c82c52078b4e185433151ff87ee3a126c0c27325be36028fdc5a522a547e625284a7168533ae25284a719d547de2238cdaa3eb15cc8774aa58b422a928f9c4391ebd47c630291b8883f404420f51ed8d9a1cb28f4c4af0cc5478623c84de8e9b190c30185850f1a1c3c88d874d0d62103414051dd8396476e271860f24851876139861d0ce9365628f851b06a636528ebc5a522bd47568ae82829e0b113459747218e521c84388861707ea12bc78251cf888e117463b4e858c063a128d1c60323461b028e4c1cb1ff73fec86551a38e221f7a8cdd0110fbd463e2ad8d20a2c711c4890505b8c1e416a8afc25b0b85454e2b485bca28f072c894c27304fd0c9e19391d68a6b)))) (q (q (ReplayFast.packedGroup 6 0x466456c938f260a080c4238d850f4e433c3d4878b0dde0ea41948aa11b2a071c65482dd17be129c2accc0d0ab22f6a56cc203101211cc15f90868ff7202411291cf01e634541e4832b0ff636143d48747260a0c3c9c786ef08e6087c0e38ad9082e17641fa827f16752b6625391f90d3e2ffa10fc21f0a351fee8e782251012345407983c90656080c3fd8ad388e6417c7c08223043640946ab904e8ff736143d487470ff62b4c56c8aa29a2b0ca492486289167129c51c421f89de084c45990491ee6087c8094cb9894e27ca404c0f310120f1a654cf0b20a21a7c75a869d13e922ce459821904463dc2459cf6b0436403a404c809076a158411291cf116529f616f82dd14f920260798809078d2b4e31787a7219e1ea43a387fb15b22a5c5698ed326c52b6618784ad157d257616e82c8901308948e78d688fc71fec5098a110fc62812298c57f00fe34542974225a39e171407983c70406154c31787b30e361ea43a386ef0ac203cc1de8809044a0cac1e542258a624b4c4ae869f044a2b141878ad892bb30241878bf290130ef42a991cf040603cc2e085a506c20f2c1958cb9101232a425284a712b9353e75f8011061e22c2607c0c304dd2d7e5898b5b16be29ec27382011b112f7e6c287b10c1a19042ff8d4f0b42303c5ef872117f14a7e34882b708e6421a550ccb71542284c50882010b154a3e07681a499274c1c649855914d149960ae935ea42f132424f51cf8406448a8dec201058d46c602a808099e733cc3e58759146e3c1c528519789d6146c98a805f0a3120266c283610f5232a43a3830f082e0fd451d44bfa60a11648e7448da3c609ba120c0c704dd080e0d082d101e61824246865b0c92080c13484bf0482074410a42038c120b4432d864b0c9206740cb80870972465c101857f101201fc6b4cf01065218a2404d18b1012086c2be4203811a192c324822d234201fc244934f1ad24adc31f83cd07c6197c2de80690406036c28b928f0b06485c68dc0471a35465e2f78da0891b0b440798609232e196c246869384d246c2246c64908fa12340aa86730afe12e4557821b1aae15f2246c693091906de2fb81b7261d34de0188d36a32f0b440798609097e196c324819d08fa021c33984b90a5e2abc10f91890af943961908036954f488c2dc44bf84d20912079caa705a2182425f865b0bde368455380e302d603ca6e9d2f31ac13456324918921c912fe55381a1154e0b4407186090cb611f4246cebb0ce503ce11a805905a2182432d80a70afa03cc05881d481e712fc17c81b30af6093c68a848d06120aec244828501e5345601a80310c96455c8cb80d119ef1b5403f4ce9855a34541544ccf8c12374c28e4c0799e61f2c377875913aa296c34f91bd180d2d2694f8ccf095e33a256bcb4915ae301c0df8cf68cfb19f413f4ed395aa169c5694e3d8c0a3b4a601cc1d17e62f8c9328bfc954f38f460180b1154e49c405483c3076a09bc45940f3858a03ca459c5b90b81211e45988469c7b300c0588aa709d614741de9360996f2f3c2ac8bc495434ddc550415982b206140894c03996e300c0588aa7015238f29c2d385158536ae30c8daa9c7b0f0c71e86289787308c16b8bc2a7330b7417e5133a2661a7a9b0c4eb0b3606d49b04c0381622a9c601539787720f0a3f1c5a10fc54e562d08a6c8f4344a43d08daa96e70bc415b8b72a727056c24e53918f961f343a387ab1b0a3efa9c7d37713551a0630686811b094e1661c8bf1198a2cdc0dfc201037d2a9e0588aa70ac24e129c6c5eb0a994e2e31293130bf54e265968ffb17254e1e5b08ec3198d4e1694285c4a4370b745b24c9398e6325c6498c8d165a129c32185a124363262981d30313d54b964f68a0305ae285a969cb39061e2d2a4edd30325a6276a971d2e525c54e0e74293818b4229aa91fcc3905ba2fc265cc62f0f521d1c3bb8361197228bc1878c4705ba2ffa65cc4ad247e2f9c16e8c2e995f32bc65c537f821a17ea7dfca51061e28da45cc0c505e522ce75f8fc31f7e0044455888f116e22cc45c84a726330b74738422585fe28e452e8a53044a4c629bed055203208648264aa781624a145535377a6ee26ea9bdc377071e3c4a9bbc559136d4c1e9838af0a6c3083c2cd531589d6166c948851a954f0f0455347fb8ff60d82989c27b26252b360379360954f4ddc2e04a99958a4c541fa8acc8ff72a9c3fd8a990b4e2a6a553caa715514dde65b860926ed4de61f385b8a6ef16e406882f300fe0aba98aca9f15e22bbc53d8aeb04ea17fc7684cb78c1219241574aaf955e32da570cae115b212ac566531384fa00da981c2df05c627ba97bc011103145568aa807e9e17183498a46698cc619a430a8c1b05ba31821b0c60d06c132a67858ca8996f4c0c97b9313196d4dd60ae84a085970b743789263059506460c882f29d6b3ad4607495d87ea3322473c8e711c612ac46a495592aa25729b9c3f9096e44d29b8d0c9006e04742154d0389523b52679c6691caa33cc2568d0296e72dcc8334e6381620f1a628c2dd1cc60b2a5b3c2dd05be2d9a298cc6918c630ac61d8c510a62452a993c2dd058d254616b89509953327425b8ca8a61b4c9c4c684b713013ae675c930ca6df12bc2568a3aa6db01740904b7385be0b745b9536b82b612829b4cc4f095a3162083c62326d1) (ReplayFast.packedGroup 6 0x3bf46b483df06ce03c40be813d0e56440c097486d9bf21eb641386c510da238c257844f0f59238e0088cf3115e4484469486d8d8a054c06780cd099233cc43688d300224484457486d904e01b425791951dc23ffc7c4813d10091b160a9887911aa209c403844f0d8a23bc18687a90f621d1c3948d911192370c4738dc511c51b1646a828b904e34548ca415399e604540a9887911aa004445e828b0d8a448447746c591aa18447e388a48517209c227880682a7009400c8121104e3ad4473919502a6219c14588d285cf345c81b428b8c1a045444b8de31f8d054e75a88e7019e0334264922110da185c413844d00de411c0368fff216210dc6a78115019a030c0d2816105f240240bb80f71d7e054c3628efd05163f1c12a82e69d7f113430b8ebe90db185c8ca882710ea21b42268ebf8946444275ac0cf019a13241fe8161093937e66fc88269d03484c9cc4cf399e648ca738c06f00da411c1448ffe9cdf0d0c23d4e378e02373270dc06b1e6214cc7a14df9889a378e23387f49b9b09d41644d89889a0c343d487470dde36444648d891b3304546cac3430859362692588a49ad314cc7634d4f9dfa0a246cc830c9a2f01b41448fe891cf209c47384af095a232a688c0111a213456257883e9a2322bc25788bc99e717746f14cc1869236ca65bc4a708b24442654c06f205e10e481b4c938c8e09d433a4c698dde191c13a8fbb0ce919ae01f866b1a2d051606f8144851b09e416b828c98cb1ea43a3924698c301bc0368625040617dc158479d8f3a14720cac19505ed313e0e08214820706a408186c698370f446e642eb82f20baa607c0b1079116162cf8584981b167c7864c098b223de2603c59f238d300e32084728c5b19043164b558c0a2d520f2c06703c92f7e049913c97a701948ec4bc3870a010403c4b7380a606e25afc60123192d762698df90de12d663008e8084cf099c0694b238fbe09d48084b1388f23972588ce5d0cb52bb66b9862a95d3154c2de4ad9a63a4e6256bcfab1e3204f47f34ad39c6e4702555c4ad0ea52a862cb869b0aa12a6604a89a181360f221ecd0bf21620dfc79e43ad87b2122c1d6495d8bd617b4089434189da0d0428c4931894a47fa3b5c5470bf50fbe16e8930840718942a640f389de074428d4027804e0b4c10180f3057e0fbc0e98081014e1daa1f7c609048a09ac04383ee908f060c8ab4809978631a23f1c21504851e662578798891b4c2c783422789ce43a2112c2dd1ece1a7a013c027040603cc70083c72176067c0cc92f701a5087e1008226804f03cc1128ebb040603cc013821f0ac238041e385c52176303c6b8421f804e080c079821f07960f1c1a783a923c212a424685530fc629bc71e88090c5e1ea43c58b5f04ea211a246c48d0b79211e5348a3914da291c1fa8ed0901330745f18c032666452a3f1c7e313764e04533922d14d51f8e306912d06c21ecc2d2871b0b7a17042a9825b05fe1f8a246c48d0b891d368e985868dc709d44ae421f843e3f0c01380f30dc5087e079822501e60f2c01384eb040603cc19583c7077a1d344ea8a1514020b7453393911f7e39543a285a5244a087a3a6c3c7077a183489687a90e8e353c371c3c7076e38046b8466984320bea316c6470c863082274c647162511ce32286471811105e1a7927086a716c42cb432984322e0a013c02701e608961a783ca843f165c0fe8b82836f061c45c81a4804f009c5378027043e34441018e3d0c120ca420b927120ba13a41958353038e06dc0ea9385036618b4112874d0c964e34953847316e518b654e8aab14f2156616e82750cf9105e1948027043e344410180f31376156428f83c9038e0ea420b45599a2238f41958a5b142a28dc253862d0bb24e0a194c0f306520f2a20bce3d270a105c2ac84a70cd22c445ac931916b919a653585a10f721abc371911b214a1a7c60d43298ac2009c10f8d1104060cac1948a5b0cd21fee2538a368e9b31945918bd318b2168434f84a721fd19a650a8e3d0c5a17649c1923f198a39c4660462d940229ac16e8e6e8ab330445a881bf1a0d105e6328b2318c22f4c2d082750c2a139c2d3874c865338f454e8ac315be29e45748aed094e09d430a84e70bb60fd45654225a70a4bfc9c183f715ae313a10fc027040613ac10f91970a3614641d483bd038e0cac02f92910b2e16c41128b61198e32bc9c38117134108962d2822506520b745004329980e33cc97e422596464da45e991330cd1087e07983c7043e145c1e5421f89d614740138203224617042c891b108fa0afc9be907520fe3c641bc8ab6805b026c8724027a39e080c07982251012009c10f83c720ba49c41a981d5036600b40db8d37038e13a47e186091a2a192c9c68e1b253e0adc9c4847320ea0ddc83f421f804e202411291cf01e6324c5698a98804f202411291cf040603cc10f905d1aae0f1c82e927106a607540d9802d004e06dc69b84e90c1234542a5864b271a169494f8e1b06c23c2c15b84730302413481a907520aa3ddc83f809104a2019c1e8837701b2451210fc809239e087c254862d06c1087e56c938f260a1fec1018d850f521d1c3778809044a473c079832909360f2423983f30656087c20b81c7094e211c55082dd0ab12a8658e869f196d211e6c287a7219e1ea43778ca88653089440487fb24ca)) (q (ReplayFast.packedGroup 6 0x393205cc3cd0c12181c2dd85751b6202e434292ce8173181c30485750aa60f3435587311a4e14842f085dd24560a1409680b902fe05f42d68ad31d060de440d4e838c0e289a693c5211d06349c74a4db18a4236c2893d101007e0f341b58e2b00f138463038e109b0f181c15f8d8682b30564069511f88820094015901109be39041f18e629833037c60c5011a0223efa880c01d04d609a488050118c0e447c808844714b5447e303860b0886113451b51119ca610e47305101a1e6439287fd25f07d943a673b8e6d0485439630382bf1a7122c6304860b00be22c21f7c3ef12652dae16e82df16d5131e26380c901a542fe16f921a988b2ff45d582d7188942ee4e189a9141d1c6638c84d49a23375413748b586f20db479548b186ae0c841e348ad8b8a22ae0758086911f0ef41e347c98f9216f42d985c51c023902430c01f006a0d5a413c10102411f260088649225622f42e288b1104e19243e4846d11551f262de85b1116e171443084e3116a1f246b14861915a22c445e88af07ea180c30b86410b7a169433187cb25be218413a888e9157096c303863721de188c6268883242a22aa458c8b10c72004445788bd0c2e192430385c50b7a31342d288ab2092223a458c4a90bd6366c00888bd115e12dc4584827a32a34444135095a196449c8635087869e2a6271bc46b1b5d032e71b8c828193032c064809b012e485a2f6c5ed0bee15227d0c13d1f412b6613a8ad89cf7154c1bf8e7a8fb317b43ec505f9e9214147aa468385c61a0a82ac09b0132166a828c2df1e1d413e2378df29e0f15b478385c48f3b0d3c3ce4edf980e38d43be85cd1dbd413693d8c069da3156c7684c058c963012824c2dd25b24e62823ce770722165a820d0d70a1d3a361db85949b6b0de47464db19b7636d46d880df1a4d390e06f80dd1c85098e96682629cff184c73f9128a04b4ab452a50138bae09fa808c60b145d3dde2d18f76a01f46a438f4bc381be2f0a804c1b510a93ffe2cf910095db184c5764ec5997a3b1467f4fe988ba3fa27fbcc891d8a31ba7f4c46319613f7e22c8461132d3f6e09d803103ed3f367b885bc9f8711844c14fbf8c0e182c4808a2b08c229127c4d0391fd60a248354f818c16438a5bac27516e93de608a924b08823f7a7bbc1cb0d153dce1a784289ee30f9c7204f6b8cae08f42984d8981ba36227b3c60d0b464b2a7a1c60b1bb93c3625692ba9e0f0d1476c814b0a3d3b8667b832100fd3b4e3068e349da3463c22e927a9d8f01742144ebfa48e0fd488f4eb585c609e4163435389e20d4a631c5b11a552f3e831852720552e066318bcf05c62e02468c3df11a13a7606b807a9ce3431c16b913e9c6f484c8dd412f88da18da022ca63254a275201ec045044600f409940f781ee04ba0e0c1c1041d386e0dd8df98a8607d26f1c5270cf1371601d80789b330ea424d42c984f20b220c9c193245d362612382629b0340bc14490629ad303a40c281a49a9f06ec0f94d4781d2069268bcd3f06ca345600780150f0933ce1f085ae85230194033829098c3045c904468b98c217243454c61a50618aa5e9c0dd247201ea5b8c4ab1b892afe3028d8092430f3c1f6491780be0772473c44d1a8d238e30785a70cc5232e3a7871b213e0bfa452c8a51236116448b48bf95862b7c22d8920914b119c2308abe912f4d749ab48898c9244aa354c6a90a6d21e6864842890db3c042d985948f9f1c343e7485b8dee1a7a42ac05f0059207e23886369017180474e47a18c321e820a7c063029d201e117865a8f5b038413083ed0dae1baa391c3dd23dd1b161e8843523dd16a61eb831f06c5070e8c4820f03861652182c3050cb514a60bf880a898b13ac2cb44379c6e1c521fdd0350512419a145c0dd00f5054e3088fc6819f209c262815308820a2c31386c5061a1e9c86780cf10f21a7423b860b10aa0b7486f885a85cf0b5463040cf819e33cc0a9828b0d8a0b9c2208827061a1e9c867862700de01b415d883f095e1a741b082d50b4a0ac42fb8551105d033e2948cf302a60a2c36282e7104e189c06780cd09920aec41f8441061a1e9c3a890cf0f521bbc30885ff00de01b432084af0d3a0d8416a85a504b216a41588271086e14cc70d8ff7087a05f41fd90ab01be1c8c09e82808e471f545e9452999e6054c14586c50e460b9a21bc06f00da41047ed8529086e19d2391c28b050a49fa37dc72306690b9e2208827061a1e9c86780110c4e033c06684c900da1bec17388bd08ee201c0958fe911ce0ff46c446fb8882209c00886110c4e033c06684c900de01b437d888d117a11dc15688a50bf236647e346fb861a1e9c867801100de01b4257869d06c241dc81b82d50b4a35a41538889212a220a173c06f095e0b9c34e46c58516054c22088670d8a045446a860d112d1b160a9828b002222bc46a86fb104e189c22084771b0a1ec439484d509461b1446546fb802222bc31388e708ee1b161fe8d948517207c1458836835f185c37d869c82a7054c06780cd0992209c037806d0d8a19043d685ff0c1a21b46c287a7219e22fc257869d1dc242c48238fff1f1239c412a84371ad203c40be813d025a06bc5b848bf8f5a1b14436860d02a6033c06684c910ce238c4738dc3117e1fd408b88979f8e225a471c01100de01b403590b1208e3ffc79e8fcd06c2) (q (ReplayFast.packedGroup 6 0x3b47a741eb86fe149c0f540fd81d643cc7b0803900a6015482f8f551ec23d6c1c180eb1eae0f4418c80fd0abb1c9c3648334879f0de470c43af83e600c409b414b81da0b02092c3cf06360eba03ac0751ec205547ad8f4902963d5a03acf5700ea3d8c09285bb1e9d04963198f5d1a4603a468e8f550dd63d2c03a8f63183215748f781250e5a3d148c38139050a1f720a5c14b1d2a392a3eec7dd02aa3d2287bc2c502ad07be005800d03dd43967a2829f1ea5347e68f80e91d65347e7ab85431ec2035401f837f00f61a3407686e91e9e091c68f50a382164dfa7edc4390d8907ee8d48e2703f63d5c290854306ce0dfc7b048eb8b2223aa7cccf51238a3d2279bc57704293ca60488251240538761e88f56864b0c9470e4ead9ea23a6e14c8f4481fb0d9429085271e9603f40fa4e699e8a386e0c58f469833091c124824d1e9a3d2c70d8f62924306a412480e107ce0f947af8f5901260f440348e7512421cb48fe91872406079c0bf817b050a3062490c31f12420d942938f60813f39d40348f4f01c200fc03d8685236a027c7a582490352361c0f38f63050a0f9c1f28f5f1eb239a4741c17f02f6306660c8f44813f39d47a780e1007e01ec34786d70d1a1ba434291a9079a3a0c29082611ec60f9c1f28f5f1eb2024c2d484391e8a3f6c0c5829f1e8e3d4c0bc809e84c33d3c070824d1cee098410c8f4c9d070f3407091eb1eb20f947b184b189620fc26c1c0e91c5a3acc73a803f1c310c1e1838f508d8b04ec7a241258dd63d2c12480e900d218cc68e8f5d1eaa0c647a8815521ea3d2401c81a91eb60f4407086c5024a1cb47a3918703ce0a141448f5306120632375c0751ec6150c0fa801f21e901d66998f4f01d234747aa807507be18cc0438f5d06d647bc3758f5a99e30c4c7a8407599e210d47ae80751e9e3a0c7ad49218b5218cc7ae843519e115762ae892119e333c47a24921886a10e47ae8f5f0d120e7c26e90f71b7a11d22aec0d107ce3d7c21884391eba3d141cf8135003a02020a5c3191cea0f44700814b1a663d3c070855d06c63a6c1f28f591242360c21d4e9b81d201ac16080d31e8a06248f9455d8632157270cc0df00f5157e2af83649a673d44366cd5f1aba34ca2aec7270d9210ea0a5ce951eba1a247aa83191cea3d8c10285231c323d3c396814b0d9a417c2ae862725163d4274ac55301d2110474a83a1010d3a5602a90f49d1703841f84e83840a18cc7b04e7586f20dd41b68eb31c973d743448f549a3f0864130473185323d42258c37907be1dbc8f583671a3e3d6425887311ebd157e8f6855e840f094c1034e27852a3d426e8c0670d4a1e141088015076536d6048920e9b63361c0aa8eb29b0f038412b8d6f86f22342693c1891ebd1cd61ea8f5a860b05d41828f5302f205f47a38f45093245ea182c1751abe357418282f28e630f44398824d07a216ac2bb873502ea357c6ae831721fa12647a3817902ee3d4c7a28305053e0bd268fc00f049a03841e8806922890816291837707a2081439ac3650dd747f4375420586ee0f4410286eb8e824cea102c3191eaa0054004824d01c21bac13082170a460ddc1e89231246e1cd403d81e90abe3acc7a584fb00aa08147a482191e9a19742bb8d1f0e631cc439e933a8dd70ddc1e886eb0dae4cea691c3d11eb530666918f468a8305d4917453d8a8214f25e5cbcb1e520de48514bcb86da0dcc79b4bbf88c2119c6584b8194722dbe16e89f296272e0460e82d7177d29f65dd8c5f05ae305a4afc95f16fe0b8c5e6495f85be0b745b6495197020b7c16e8b6e928b251453f8a9105c62ab24a2ca7d151e0b5c54f48bf87de25444af43ef87de2512404d303101122c68658bba914b2df41718bca9037229445f409f8496053a03bc26900ee43943038269057e027c34c8e5c813f027c7df92991b5210d4729469982be056634483ca80ef181c13482bf02b21a6404f86070c1609a40b58d87253236a403b90110f8311dc72e4077899a04f401f8e5901be01dc72e8c1907a2394a1d5cdb51d3d01de26684dd1cc20f4c1d58e6101e21aac03b8e5282b31f0434c803f04d2085c69380d702b11f0630382691ade181c1b5860b04d20e3415f8b128d331f0440d88b10f8209a46938db10f82206c3048e9b013e09ac13482170796037c303860b1d161db434c82bf26da361c36b813d07da36a41e682c09b6309a43038d6f857e3962693c607057e35ba689c3ed0e7e1acc1d748b186d622c41e5481b84d208c23e0c269047208c63038f9882b31db43e08694813f181c13482bf013d02e650c8459143d027e880809f01be396204fc0250056056475680b9220218240ed8def007e09ac1348217006600741e686090c1605ac0d28d6f099a027c72c86990dae0fc41b5838506ae39420acd1010c12076c6f7803f017204046d48025005600c42ee85e5042e0344725816b055639346b781f301ae027c7058695051248dc36340b9804a00ac2f285e304d60564118881b220209a430382bf0c12076c6f7911f1cb2037c0778033003a00c4305912706ae02e47288e751cc908c60848185004a00ac75683cd04d2181c15f8dd12202396406f806301de1964118481ba20209a430382bf1b0e396406f806301de00ac32c826b027a36a408482c1030a37441e6823182e608c471382f31a26) (ReplayFast.packedGroup 6 0xcc00e8025005600c46af8d5d245210e421a8f5f1eba044c7a781f304fa4e2c15590c90c6a11e41cc8cf0822700a47a285211ea602fc7b085431ec601947ab83df02ee09440478a430da200c40898f4d03da083c75e82170aee16bc7ab83df00523d140bb808f00ca094416e917483db00a47a2808f02ee03bc12880652349044e0148f45011e05dc077825100ca4a3205fcf571a4600a40a4855302261e1c2a28f4502ee023c7ab806504a203bc019801d004a00ac01880a31abe357405f9103029a14a47af83e7099610149c581f2822725742f685490bea044a0abc15700f506561458157800e079a0a6c0310fb902de175853306ba3d246d88f5a80533d5c05b8f6300560094051802901a60a947a5825101aa01d4716810b9cea234475940b780560094051802901a6035405b8f53054a3d2c03381091e8e023c086810b04a2357c6ae81950aee07b47ac8157182a17ec2c782f71e9a0a140d686a30d9648dc90886b32406082c0a68d1e82af028c05b81571ea507b62c681570bf506560158025014600a406980d5016e3d4c1528f4b021a042c08482510066357c6ae85b90a4214f47ab8f6104223d643e281951eb60a141e8837707da1eec0f6421180560094051802901a603541528f4b04a20f5c03a8e2d1cea19e4759415785460bda014cf571eb60a947a5878702ae3d341e6806702123d1c047825100523d8c1f383e51ebe3d640bd848b0ec500a60d683cd02123d1c128801d005214cc3698db50e5e05ec1088f5f063e08561f18f5882af02dc7a981571ea20a5c2a04211879a031c1b2876f0b55055e0848f47011e09441e682a51e96019c352821102ae00c418382148b573acc1b58082860f3d8c1e6808f04a2019c52186d10aee3d5c29985aa82af0f3401883e707ca3d5c7af8f5909160c7c18340b7854a3d2c03381091e8e023c12880ef006205e4398878718961b0c05b83cd07ce0f943528f571ebe3d64108848b1a820c7c1628735076502de62586c30e621e1c0848f4702f20a947a5808f021a094401880a3016e14847ab81571e9a085447585770b223d7c7ac83dd091637420abc17904a203bc01981ad058a36d47b7815707ae1b2c23f8f59242218a42bb820a91d723ac10a40b798961b0c398878702123d1c0bc82a51e9603bc0198031182a33cc74a8f59016e085487e8f4d08fe43da74ac73119e63d5c3c381091e8e023c1288179054a3d2c0338c150d4a084418f85b9014615dc1d98e1d88fe132a679c7310f0e04247a3808f04a205e41528f4b00ce00cc0868c150d4a084462586c301de00c47af8cf31eb2122c6a082c51e9a085468fc57707660c7c7ab4cf39e8e1f1405bc0670aee164405b8f4c98971e1c0848f4702f20a947a58067011e094405f8c159c3a3d6a398c7310f0f157c7ad47358aee08547a647319ec604247a3808f04a205e41528f4b00ce1cd452186d1230e1cc47af86db0cc20a947a582510062028c6798577042a3d3462587868e631cd47ab8193054a3d2c29981091e8e023c1288179050a1e0a152c73105490c1e79b83b284a300c418381f3182a3d8c7ab8251060e02f407780a31abe3574142827d1a3e14842a185b70ed63d8408684051e8a132c7af85290d6a1cbc2d683771eb5347e1838c4f806207d260ac307006207cc12c8f531c4e0c1a152c03103e50946183803103e60c1c1288f6304b2069a098cc150261094618380ef0062347c1f383e51eb63d5c7af8f5904a207dc1428e75054a3d1421c8529182b44142d442a580620c1c12881f71abe357408682a5053e3d4c6278e9484a3347c29083e51eb20f9c7af8f57060e03bc01880a3042a3d341288f5305ee305414287798ef23d1268fc307004a00ac01880a301a608547a682511ea607d468f8f98a0bf07d43b5c5450ed50c1e7a582491e9e09541834e6982fe05ec7344e9584a23d3270dc17d1e8a05e470d4e25814604d2678c0a300ea03b41d184dd19e20692693c0a30fb51dfe3bf8181060f3d4c1838d5f1aba046a3bfc3790abe0f7c034825301221ccc342877f1a4e14cc7a58e6d1e9200fc03d4d278122094c1ef855f06f248023bfc55f06f2148490046ad812208648b9455f81be08fa051cf57014606147a2417586da2ec2051cf5b07a205d47a58075030606240c38eb31e8e3d7c7a980df0872028a1d7cf590b220852175c0dd047f01d4759417582ea0ebc7a8417580ea05d20d3ce271ea505d60ba8f6305d63aca0bacf45018a05d40fa81f30a42150c1428f57047e3acc7a881830312061c7a38e251ebe3d4c0d38528847f3d84879808700a601541b58f5520be0c647ad83d10abd05d6062801f21e63acc69381b31e9200fc0dd8f4d012205d40c181871e8e3d4c1628251047e16ec7b08f5b071e037c1e9814e847f3d347a48f4f047e08644d341a78d5a1ad4908872f1d2a069c0d981bb1e923d343bf8217043239ac7a74e9583ea14842a18f571ec20f741bf85ac8dd708b47a646db8a663d5a175c735030a060c0c481871e8a3d1c7af8f5305d63d2c36d86eb01450ebe14c83ae85d7019417586db81be3d6a2d6c43906cd0bae0c38f5304b206247af866107c2060c7a3808f02ea02fc35292af0db616b429081f91cee0a141758f4c9c97003c7a683690a4239da60ccd4f01223d323eec28503e51bae21c8f568c67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47aa09dc0751d66157c6b741139eae357c6ae813b0226090209dc217016e04441e68f6100ea3acc6af8d5d0b763d8c7ad865b045e08dc7a68f4903561dfc1038f5f0b020852089cc4d1ea104460888f4b016e3d842dd86db1ec504467ad8521016e3d8473b8f4d014616ec7b191d11eae01d4759839106f21dfc7af83e30b363d642c0811104820b4c87441119cda3d241348a2513a626e42b791c2816f01d4759800f01463804088852102263d2c05b8e6d0f0e3d2401f8f570a460dfc7b1807b07ca0f9c3428f591ebe46a42d48f5108723a6c7ed41138222149c7ab4111822220bc088806f00da154c3ec81130c4a1b3415641139ea2044469380751d6601bc7a58f570f0e3d4c12a8d230225044608885530276152c09d81111c02154c05192a91eae17b47ad80751d660dfc700800f1abe35742af814d1e9249cc0d98625064a3d5408580410e5e1a3c70c413b9c0204ec7a580b71cda3d243c38f57029b01d4759837f007e0f3400780a31a6201ec7ac868507c646a47af83670b5a3ab47ed413b82223d8c03a8eb304ae1e1c7ab83df02270dfc33c41119c0201d475980a31eb6034c2af83e51eae3d648f5872d230e0444698803f1e9239b47a58f6f0dd504467008f5b00ea3acc1f28f591eae47ac397868f0e5a461c8fe809307ce3d7c1e6838f0abe04447a585471c3201d4759800f1abe35740028041007e3d547a4927303660c94142829d0ef1044603a8eb30146364c0f58f53050a38e202ac05521e5043e9508f5e82170f441b687bc813f3d5c7a5810b1e92027c7b18d87047d042e12480690abe0f34063800f014636c47b183e507ce3d647af8093063e39d47348d1714861ccc9018527230e1a148fe8f6106c63f6c21882851eba055c68c8eb2813f096c0518921013e3aca07ecf6307ce3d7c034855f079a06cc0dd8f491e9a091c3568e83017f05fc0c090e4816f028c3e34085801e028c21a8f45053e04ea014c1351e89008e712800f9eae348c7ad80b71ec60a5c0078f5f0f0e02140118f4b1eae00a47a2806504a2009401580751ee239d47598f4f115202fc396872f230e1a3c0ca812700f902fe7ab8e75016e3d8c0078f5f00ea3acc0148f4504a201940428787052e22a42d483051eb102de7ad8f5700463d2c3c3825100ea042a042c7871eae00a47a284351eba008c7a5800f1ebe0094015808502fa3d4c03a84dd04163acc7b18f5b1b0e3d3c720830b23c9021605f80291e8a03f40958285010a3d4c7ab806504a2480c918810f00463d2c05b8f4700523d140328251006236d43c28f4d0352083c0c68f49045a085c17c91751e9d043e1af807d047d03f67ab80291e8a10d47ae800f1ebe03f41058f62810b3d5c0148f45086a3d740118f4b00ca094414480fd1ec60a5c9019231246e043c293835f1ec21b1c0ab80851e91043e12880230f063d2a042c0851d6503f60118f4b1eae09442998783017f003c7af80b71e8e009401580a301263d641f1849903fe034a011c00f1ebe02dc7a38111021e00a47a2825101de009401580310146357c6ae8787004602fc7b1876b052e0f9c0fb80d3050a48a40be8f530992068c17940bf80463d6c7ab80291e8a03bc01880fd1d660de4627852106ce1cac88181f3050a1b740d340239eb6003c7af80b71e8e3d5c0148f4504a200c421a8f5d017e04a40898f6301fa3acc26e83971eb207bc0114113816e3d1c088810f0062357c6ae905e817f02fc11f40fd816e3d1c0888f5700660074012802b0062357c6ae81f303ea4e2c29f8f6101fa08147a740bf80523d147ad878704a203bc01880bf0a1a05f47a98031022502fe7ab8379001e3d7c05b8f470146024c0018f5900f20f8c24c868f09861b5c95c400f806202fc7a587dd017e3d2c0a680291e8a05fc7ab8439016e3d1c088810f04a203bc0188d5f1aba14a435a872f0f0e48a40488093001e3d347ac83690a423af40fb8593054217ea0f7c52103e905367a98f5701de00a47a2814d0a521ad439791df017e3d2c0bf843900ca09443c392291e52392a0a6c0bf029a3d2a05fc0291e8a07bc14480bf1ea507be7ab82a31ec614cc0148f4502fe10e412880ef0f0e07bc91440bf817e3d3c05182850fb63d42151c0bf1e9e00a47a2817f1eae10e412880ef01461e1c14b9229050a0a2471c8f52817f02fc11f429780620a8a05fc2eb00523d140bf8f570872094401880bf0a66149c7b18f61052e0a8e0488093075e3d3214bc0291e8a09440bf8f511eae10e40778e23245238bc14282891ea60c2497040bf9a7e34541b440b7817e009401580a30f0e4ac405b8f6300523d140bb808f1eae019412883cd07ca0f9c3528f591ebe3d6c397831f087239d41b140bf80523d1405f8f4b052e3d441448f53050a028c6af8d5d05de0c0432d42979eae348c7a782eb016e3d8c0148f4502ee023c7ab825101de48a421c843504233d7c7ae820b87ce0b920f6c3b308fe07fa05bc7871eae0f7c05f8f4b00523d140bb808f03da02dc7a741ed80523d1405f8f4b04163d441448f5303da349a105cf5707be00a47a2817704a2023c05f8f4b0a661e0a0f6cf5707be02fc7a5853300523d140bb808f04a20a143c38782817f313c01880bf0227389c0f940bf8f0e02fc7b0853f0a8605347ab8f6307be00a40a4895d1e8a05dc047825101de) (ReplayFast.packedGroup 6 0x12bc5ae430585ae0c121d7d1cb0bd635621cbc34f068214642fa84ef085a3f447f843918ade17121b4c4af0d050c96095832486cb12b45ae435d85a23d0a192c2e304f206ba190c4a70e410c1e22d9266838b07c40e2430584f2187a180c61705ba49a490986f085d711b4215410188da04d4080810d08550b1e2ff8eca854b096c7cf42a38ade009a042c085215107562b7805984ca06b41a284ef03aa01641e5409f859e027a150c0610656416c3d48c690f4d0a7e0e58e088537167c2d18aa8852f139c2d38538852718043018c6e851713ac0138265868a36ca131cca708c2262a130c25108a225c2128c25108aa1184635425192c2111c4b1424d9f9a171211fceb912ce31b44ba8453193908ce21381a8845f11b4877422d8c06362a10ac613042317fc926420f8c8e09e496f420b8b46072c3ba86ef2026142a102c4e10b9245e42cb400b801617d46d341ff9b0a07be0f787b283f7119c6c241ef8e364e620f5c6050a6907a68838d8483cf113418641e585ba1a720f1cc99191a113463f41bb88aa22ba0d9c2751cf906b61a2851e81fb0f8c07e41a980ba3e441ab41a785ae0b8c61541a3879e0f4492a419580b6495a0c6c6af0b9e14220abc5871d4a0b1a0a7c2cf1e8505365b38b78827712b4707413196923422096c035041d04a622c8d60824f13e4005411380a60202088c2690b89043e2d8915281fb0c8431440f98c2228ea05fc0f9017e11842338c9c81833f7c65040bf81f2336407c845b194902f67f28fa9027a3c5a05ac0b5133625ec2218988816f2b5c05b8f8302863b5a05bc141027e3b2205ac0b5266a25d205ac4591d6d028e2f585f90555027e1348314810b2f2c1c28f2e80fb052416284a1075232ca03ac5f51b6500a62d284c480470b8c13c812b08aa1a02007c2011d6900362d2915f05f5002e1de859a80130f4c0c08732800f437c137400587de22fc16f82e3128d000e001800501da3d3c1258f53048e3d341268f6304923d2c05e80231e8a01d47598f57000e1a140fd808508720842003c00501da3d3c7ab800304963d4c1248f4b1b063e62001cc15000e3d2c0018f51052a45f2003c0031ea20c2403a8eb3000e3d240d4800501aa000c0048685236a079c142800d03d2008c7a2800b031a07940bb8f46801b001c7a481a900121a148da81e71ea2000c00280d500ea3acc03180290e660c240064009816e001e00280c300ea3acc007807d1c5a028c342809b1eaa001c36992370e5e002404880931e9a40247ac400980ea3acc0028e2d01aa018c90180091eae0de441983ce800f00140118f4500fa38b40518685000e079c014812b013e3d5a003c0751d66001c05f40a3800601d4759807d1ea20c2400280d500c6357c6ae91b5001a1ccc01486a31e9a08cc32d400d811e00347a388dd03cd01f600280d51a663d3c05182f904c601f2051c00301460bca03ec0051c5a035403a8eb300fa39d47ab400b80463d1400280d500ea3acc04780b51e8e23748c94003800a18cc00280d500ea3acc03180231e8a3d4c0be800b240648dc399868500063d2c1449045032a3d6c03980bf879e3d5a001c00300463d147a9817d00ea3acc031800501aa002c399868524e602de05f8f488017000c0118f451ea6002c7a582891021002e60c80039ea6000c7a580b701823d5400780911e9a06ec0498f59000a030c42a8f49011e3d1c005828500463d140be80d500ea3acc07e8e2f017e1a143558f570a523d7c26e8396817f02fc00240fd825a464496740c1800a38b400280d500ea3acc1c28e2b00ea026c75940b780463d140be800501aa01d475980630e661a147ad80b701363d5205bc0231e8a05f403a8eb300c6001406a87330d0a030c060800f1abe35747a88293053602dc7a480bf9b063d5a05bc1b30649000e14280231e8a3d4c0be800501aa01d47598e2d01da3d3c7ab8379016e000c0068ccd0515027e00280d500ea3acc0318f5b06f222a400183ce800b00147ab409b80820e1470c4029850a003c05181270d89002600780a3025200a2002cf5b013600147a5824900ea3acc17580a3013e0de41e880091e9a0264069806d1e8a02fc3eb80b780c61ccc901814f11521a1491b800700fa04ac0f34009800a026c04f800f00123d4c05b80bf1e8a319c04b8f4702f6043a05fcd5f1aba05dc0f18f46816f00147a581ad01220f4403a8eb306f2026c12482eb00c6003c0518733240622a4342923700fa079c0958028801300147a581ad01220f4403a8eb3013609241758063001e028c70d9203246e079c1448028800b3d6c037809b00ea3acc05180091ec238041c780d3016e3d5c1028f6301fa0f9c1f281f71ebe3d6414280bf1d5a10e409885a9000a1cbc34783ce816f3d847ab8521079a01d4759838f01360bac05182051ec60f942db8f5923d61cb48fe86e90e823a2c26681a505f236241328f4d042e1972004c09b1eae02dc29085431ec6093408882eb00ea3acc1e780390012010401f876f1eaa3d24396851703661ba436781d882230f4403a8eb306f20bac342868f23521b5c25840b79eae026c12d80751d66028c7368f49007e0f3c34686e904c207d407e91d081373d3c7ab811100ea3acc7ad855f06f20f4404d814d1eb1026e08980a301364aa47a58f57016e3d842dd8f631eb6095c09d414da5d6)) (q (ReplayFast.packedGroup 6 0x4dc2334c001262516de0008690891f000469d4485800235c221fc0011765101e000911887f7000487d40d38002034a01bc001006d0fae00090c886673ac43ef42fd90b61df217ac2fb03fa096c1a642e789e22a82143c2d1111109ae2238b888377155451141a5888e2f620a9c0010909048636686ca805307f401441198c8e27c206ed14109b5033e19e8428819b0004058920b04d605cc2038e63076e0ed43f18031108d030e851813480df0c64199400180020684067406d8aa61712012c1171f8d00461fa853e8003004440c80cf000200942388836804b01b4012882f0ad24bda012c06d018620fc0368011004a22ec3f888b7037601bc2a585a50022205436b8f0b05ce220a061c0110d2e009445b406d907e033406180dd0c6e188c17a8011102a01bc03680250fe2220c45782df02563f547f685271fdd037600088368187000441b857325ed01ae139919a804b01ac1d3401985ae19a48634001a4fa4bdc00080190fe6033c235802500f34d4c1f5402580024bdc00c83430fe5006600c80010fcd006600092f70b6e205400c80cf023204541b5806f00da009422088050fea184418683f50f661c6c09084a902a6037403c8ca91fa501e63ea806d00f20f747f180c305f9037606e8f9e80f301e49188d9305f9054e036806b1dae10e4789412188820c343d9871b0f4e1d44308843f05fa030c26e8ca8804b201401287f4818701bc03682d505120a9c3f540258c22111c18687b30e3601bc036806b1f3e0bf412d82d5050d006620480010b6e009400c80c302a61fd409084471f55054e2db80011009030e22088050fea054c3f64001a5ee16dc40a806d00d6009400c80c30812048405b923309ba000443a88d3022e3e0c7d284391f590006036806b003200942048121016e137403783fb034a045c0008f94834b01b403781a487f701b40358019004a102409080b70882432c3d486ef1f66219c0958f831d0e224a0d2c85110ce0a9c86682d51ae5030e97b85b70186231c47781a5091e222c1fd88d2891f01bc036848e87f72054066828505be0bd435940c3902a030c37241a588d6033a061d2f7019a030c037806d034a11ac374828505ea1bac1fd8fe68dd70334374828505ea205422a806d00d6235482882df02823f82374c0cd018601b403592f7034a11ac05b8115102a1ba4428888d15b221fa374c0cd018601b497b81a508d601bc247c48f0df91b96037806d00d6009400c8121119202dc3068441225a3f043d988850e3635b415346dd884e4db2359c06d0d663f8421a90668b6f2b342db92f68d6701bc03686dc8b6f15cc35980cd05ea16dc40a46dd9b023fb22dbc06f0022220c45e82df0b6e18e43108bcf116d1ace31e80ce8b6f01bc0368f888b574acc2fa8d9a8b2f289c531855714cd16062c092c71e75160637285ab1e65107620e82810ba617646e4455d8ae24cba27cc12b0f4113462f48d96887740944e64407812e3b32201d2e90dba2d0a085c04706da0c642ae810a87db18442db43eb88d610ba05fd0c9085902d605f80b4875b10142018036839f062426f414b884a101a084c6410c8e308a04dc4f9041a165a04ccfa11e1d000e04c90f880033eb47d483d306d63e940018ec901be00040848f9b0492378c7d783991f4638ac04d410981be0f4c1b583ed00ce1d0439f873d23fa1acc0e784391f064a6401581091f16023c0bd873304ae052c7d883e5075a3e9a0e7c36b17620d9c7d1852707323eba000cec901be0f4c7d584d10002376a001cfa51f520f4c1b585810e4e47f43648741039e3eac26883eb01b6057c00141cf80e20dac1cd839f1f463ebc18c843b2676073a2c0c3d30dd23e8c08585810a4e3eac1cf8fae8dd30dac1cd839d1f563ebc21887b68dbb2d4c25b8b3c8db712b42558c7e8daf432c8688f968da74cc44eb46d19682111c59c46cf8d9e1b444a1844712711b46224846117511b3e49b8b9508aa2e7a366d2e31916113c4b6468388b2277a19dc56f0d0603cc19d46cba5c6262463e846519b11b160c783e322b200cc36a46c3a67a2b8c2d08d0c8ac341742b082370b891ae61de8d2a8d6b3dcc2fa8da0886f052421b46af8c8a191c58446ad8c023ffa352c5ff0d711a8e2e692088d3b42fc5f1468f85ba1a3a2f6c4ad0bd910de21b82fc8d1f0bf492c88348d071a0c28c468da512283a341cd7d03a6147a340d205203d19e616b82c88cbb0b744ff4633986a169c61b461f93f6167c4ff45ed85ba3bf22edc95f14f910f61fc84b70879173e171869c8b6f184c3068baa8b5f2d2467d42978c2a0a5a190c445064116b630b91e88b570ddc45a421f8b42087a2d4c3d526750f1623583c482eb0f440ba45938c9237522c7c0d71b890efe13483be8b1b00ec74e458188621c8a2afc6491809151e2cf91608a8301ac5b9453f8c06176a29ec59f1db91076301841c8a6b168499045298b46200a114c5a30451145e9a0899084c30984621450d88b24cd2279c4cd265513be13d92a6898b156c7f944c3814a3b8a0dccc75190e12bc640405b80b606e207bc17701ed12c62c88d56891f17ac3c743e9830219841f44085810a2f2c1be837506de3c9a042c085091e0e1c1c08f2c891f426c1c68f24810b021484e43efa4ee41ca1efc46d09bd0f3e08f811d09e507ee9cc925903f50f3699f848e8767) (q (ReplayFast.packedGroup 6 0x4443f3829304a203f42e285bd04da10fc0034251852609448d880a50c16154c14e84df0f8a4b8c33b9085189a171214ec2930aa602943f3811104a21eec306860b088236143d390cf067a17142de826d0b4a16d4332862905aa001e03f8006852709446e180a50342189c23d42519be60a4c12880a50aa604440eb860b0c4a0a74176860b1c02154c19c834b08421a2436b926b0daa462c2038f6a852737cc128860b0c4a0a4c14ecdbd269210b48a985f10bf216c419342938c161894700855306720d2c21086690bf649ac77042518bea3652052c7d715d2094405285b50312132c14984c8814b4d9c3eb829d07fa4e4c1288ae90fb20a7470085b503e2029214ece010c4a09443eb862715d20afc3ec85450c160a742f883ff014610cc061429d8c4a09443eb862715d216d439887d9057e15143db85a5053a0aac2f983a1088244b43ed87b10e521f8c52e8b7114a50e863058e010aa60e8482183390dad0a76305829d0ed63b84053879508591f6631382bf0c4a154c3ec82a88fd7014421644c38c160fac36b4433830a10cc15540a5a4ca034c05284c3077200da3f1c7e306c11f9e2d885bc8fc712dc2578a488fbb1c6c17d450d8a1a28ac2268a2e8fb7291c5048f0b05ba27d23ebc49f0c4e11dc1288553074e410c87a47d582be0e923dbc60d0c22291a2dbc45108d224022a4c45508d22f62128c5490bee17e424f82510c4e380415f847b25da0cf43db45498a921eec2d2849f0b6e12a497183608f8f1304264818f0941152624f82510c4a189c23d8e010aa615243d0c5f5079e10aa2dbc49f04a2182c3138e01057e11ec97187c71cbe1f1493283fd1bc21e842db47c78c4e0afc23d92e32109127e7008ae90b6a1212052c49f02b6029406947c58f7606942ad82a59fae2952052c3c7093602941d6425184a21eec306868d0aa60a942e242518f1e09423dfc55b13f51eee3dd8a288f7b12942538bfe8f77156c53247b78c1610ac3d0921f014e1b5a3d0cec7085502e63c780b885f7427c17d478f8ab61e1e22e8a308f0b38042a9824d09bd016e02d842c8eff11a463f477d8efa249c22a8b2e8efb111c230892884c7098c3bcc44708aa25f2398c7ff05260ba234ec69d19b6119c4c5469d889a267233fc4630ab63f7227ec64707ea111c2ff830d0f521bbc13a869f09fa4b7a27cc3f5022e184418687a90e8e106c2828f08886717e4334834b1afd0efe22a844712ed0a4e2358de484d71a7c70a926880030474000414f895e11341b04119829e008c647860117222f8464c82e30c320b441358c8b0232182c6db8c950b3e1e0c7a18c848233323c595811918e2129c1498ab70cfe168c892429384d23264171834d241607f40e38b7484d706840a7420f8c923e020a7c0231932323c5c88be105c60bc41078b2b1852053c4b682b91c9e3e0433f84f918f9083e2cf85a3192a2adc15c864903c73934871414f80462cac64c8c2917c20bc45c8827905c6323c1498c850c960ae472690e30cfe19f2011c023077e10cc10781e32186287c2268bd918f20b443058db7258613942cf82e308ce18342ff8119124a1efc3c18915029e2592107c2d1041e36143d390cf0d3a27c41718731143e2aac16482e31b0a1ea43808b2703d247245c181c704d62aca34ecb8f1e862e346c287a7219e1ea408c8b8b0efe3c345af85a51ab62a02107c2d10c1636dc2ff811917c632445c98c8d192e184c2cf84e5225a1ea410783f3165a47249498ab90946053c6434433877e02e41df843314521a746c287a7219e287c2e78a1a8e6336143d390cf1912173c63c469d877e10cc514861317b62f5c65b84af17b110ce1df8b930c1a2e345c38cb7095e2e221dfc1a1004509ae0fe83be834b06e425684b718ed008e1358779034e069434e82f10866254c0118c2688671df40ff82b91c9e3e043988785122a258c0e587a108664ca23c2c27900462ac40e5867c8efb25a40118c788ef309ac34e8bc512921df44a490cb0f4e1be45ec812b1b562c0a34ecc2b17c625bc7e5845518fd06960d2826b0d3a184c3bc8c25162a00944a9477984c207fa0d2c26b0d3a2f5c5e281a51f811a765f18c73165a184c4b7802588c20092135cb8f05e2069c5c98b6504d6182c15c8e4f21c61de2135c60d15ea2e1c135802512690b2617190cf244a0b243a941af825606ba164c4a90d3a0b223c1c4ad24b91a760a486ba8a97353c2a5429399320b8c13c8619191e31c4149811907ee129486e86bf0f7213943e59225192a3ad40fe820484d709ac5c341a78d3a2ddc34e81a717891a7634e82d7217e2e4a150c4e30c1e17fc150477f971a128c5c5477d88aa2f623bccaf515022d943bc81cb220d1de65c88935219a2e223b7c2011a851d8e30585fb064e10841e1473f84ea14d239ac84702e51c8e39189c489af12ac26b47319656249422a8b248e5f323c4b4845518f11cb689481c70e411cae19587279f762afa391c1cb13551c86920920a8dfb43c44e9467f8cfe2caa375c2d324dd19fe0e58ab6817f364433f81e68003000405f40038002000a1d6c0010759016e000805a8677000419d43cf80020f3a126c00104990e5e00083968dd300045c246e58002391236bc00127151b360008d7c898f000426346cb800221e2133c00104cd1ace0008f70805b000401646918002) (ReplayFast.packedGroup 6 0x301c32186ef09a21e9c37c8701102213fc40ac7f3060a2702147c00d0c2643043d48775051e205240cce111cbe438a40aca0f21761362147c00d0c2643043d386f9102a310458f895b025609cc2ed828e902b003439548118c261cae86087a90f161caa405c2010b4e3032402c11722ed068e18c81a2900709e458047ff8b3e432c3d386430c2609cc33a90588e57167c99b84e5209a1c9e0e3865786561fc205fc78b0e02003499b84e5209a071c19587f1017d165e55d854f17c915c64968305161913fe006872b017d13b60e381150f3913467fd832b09fe1c9a21ec6051925033616980cc8337066c2cb43cd8c2e10f20f1c56f03c50c8e2b884d082970c8c0a5433f89da0cfa121c3ff268d014632b80ff0485013e00e86570c96013c0288734831b128c1e641038c020632033c067020504ee251813a8253129c09441a386f2068a30ec6050c391fd63239124872f421c1cb47f39222153c49147f18dd64d44607472b8c5e1ea437787750c8613943958c068fdb4d0c60347e3a48e2a523eec46908a2261a3edd06b0fb3176c2d189448ceb17fc2728e35081619d23ebccbf094e34023eacb9b094e2ed23cbcce70f2d1f1627987c519ce08043de47c58f2e08043ddcbe709462fa23dbd32319611e5e6568cb48f2b129c52a4683826e45ac200842a80b31a0c02c4779939a1164782468d933e24fc16f895a8c3f0d0c3ea83ca83c70d2428f411186860f2a006c00d0aa6001c08882f10d1a189c15b8e4f03c51586980845923ed156e3bc8bfc893f01dc32d43a192a22c4a05fc9d316322c1c53b854f15ed016e62984a71865016649e846117310036006805b0aa60162006c0bf001a016c2a9849e817f003415480bf001a154c6c683a0817f068400680be8993283c2aa8a10893f13249a4400d801a016c1a1914d252a154c87983a487db182486f400d801a11041f684df034212a400386270d9e2554065826287db1434006c49f00190fa662d84a7187500361f4843307da1a342a98f0b1b0a1ea43d987010e36003400389ef1412239c4d98b7d001e315a219c8b314b90fb6700805b0aa6454c2e285b5032e101a1f4c49f00b615948a985a507d218b41f68a5d147211643ca8e3087db016c2b291530b4a14341f4862d0c3e38c21f4c62d000e0fb4219855b0f1e202c2b043e187c20fa23c7c78f1512167c545478f8b42168c5dc473185362a9462e468d800e1cc4972455b8d1a0fb4100855a8e63001c4ed461f9e160b8c30f468d800e27622b0cbbb176a1164719455b800e2692219c00713bd0fb600389e880b7016c11d819a80b7154c1f6879700b6001c01140a585be1e8a02dc3ed000e189c70085530ac20294938905d01e6016c0e383eb057610cc2de85a50f1e109c2db82f120ce276c3db40a58ac210cc2ad8731014a1a341288fca8f1f10ac220878f0f6d14b673d852d1e4a0e0c796467fa6f63c5c1bf90728ac3154c2b0879707d915862b084410f0a19fa2b0c5610f751efe30686648f6f27b47fd89d68f2b4e544de478f93b63c2a1f6c23b07d9008e313802287db1e3c1f68a208a8b080484a43ed8f1e001c1f68545120d1e3e00386270ab6008a3b5c61304e6045c230916e8ec7133c0654731800e27922a2c55b0f1e15144e78a3104e645c22b0c0070c4e008c2ad80a50a8a273c53089b505c608047bf8d848a8b001c4ee855b13c913ce2798abd094a2b3a19fc33f0a3102ae05583c6877f42941aac4a91b310d0652b84a71465001e00385530472001c2a983bf0b7a17141a0826f0aca478c27582648683154c00387b5077d08ee313802680b700741aa85450aa60d043048e010a3217d42f785e900b508e630485bd0b8a08e411d83e5256a358c11b8db6847709a41e39155047508e62e282690b7a1824938905d0b6a158419f865b047233da36acbe5089a2fa22f9d14d21e5151670085530a3e146c1aa86cc89fb044c8d8851e89f30d3c6f444c9a07e16f2262c4ab1a0910fe73585c48867154c0884425a5ea13221dfc627004e001a11cc6d505e617141e3823923390ca66c287b30e361ea438082dd03d20ca4934426d877e3f0c64f41c38b46167c5734007800e070c136890713f6297c307819b0f0a11ac5188025139d09b600381c3033615544fe85550f0a11ac1368a330c2213f44e843a18aa60e8430689fb141e0b7433287dd0fa50e86306855513fa4124508434b920e119c52a4339806a00840ec42a9855229920e1c00715d216940e193390552053c13641c394ca28fc0a78a54817f070c19c8a3f120e273c52a80bf14610ce62aa826d1466274427c890885db028c0de42a98aaa29a2136c5551481070e060855503772efc483419b898a06ec2628a208173070c2cc40a58f7e27c2003c0a5034202942a980070b7a16d42e2826d0172066c2d28627016a0ce41d087ba8337154c2de85b50b8a09b405c82ed1c02066c0b583ca8337182c312805d084a0cf47708669189a1dac15440b99c02034a003c0a51c02154c2e285bd04da16d4069819b014a154c2e2826d1c0216f42da80d30b4a001c1a587bb01720e861b084a90f8a43849c9434b814a154c2e2826d000e189c19cc55308ee4d5214ed28713950a4e0629308800f18942a980071b7a10bc21685bd0be217d42fc87e70ec509462288a3e800f182c0528e010aa6)))) (q (q (ReplayFast.packedGroup 6 0xeca402c27304ea2762081c1031681119e66b844d08ce261a401c007106a1ea43208b5e8fff26d42aa89b68fe736dc4e9431585a20c523f6c9bd14ca451c4eb431585760c523f4c5751cc91f160e589b68f87192c75783fd0dad1dfe3bf845508a225ba3bfc77f131504762fa811d08591e7e231879e8f6f007408f8734838b09ec0e2479f88a2336a0d2c4c1210a41d483f8f1906f20692094c9cd0252271a3cbc64b07d91df607582448e5f191c501472d8e5a118c977424f849e1e7a396cb3d08a22ca2395cee9004d1c9e5c08a068db7154c6b1800c8db326cc25389ac8dab49841d346cf8d962434522844f14b51b3627885508d971b2c233844d12011b2e51e845512091a0e3228647152d19fe2a98bf5001919e631382510e5d18761ce84288b6f18443078cdc8b5f19e42b890c6801707f400545978daa111c22c8bf68b0b0e6488942d784f20b5c7494581894e302a2a5c54b16d622922b8c1fd0292002a292c4a90b4a16aa27bc4e30a6e1b8428542e5a3ca0b92096c4f7025a14922a5cc1318b60b5c5db414d988a05341718b67178d15267fb8fe91d89151630090148a5b49d467745258776166a098cb49026216bc2558ce28a3b02dc3e28d430f2d026604c8fe089db3b841e542899fca4194144903286af00cc1ab43558b62152c1a942e78b620b9a18ec31d09d906e60dc8ef682430d5409044618b6e11821aad2e306a913fe27f85250a4e41ea27fd02f0a4640ea0a7c9bb136626bc0a789bc89db41d48068f18837340bc1bc9032834b06940dc86db19191346296858088c324342298a4487df197c2c1836d0c7d0c6e33f831a85730fbc15c92c11e2d0d561aa8465089626221aac99b08a6336218ec31d1e2e0dd4789431d86fa1f0a18dcf1d21060de483c42b9a0da0db4788429189be0f0c0e791aa849b137c2b4824c84a7139c2d39207086214da10ac7750f16301c988858483a7350c606831b07b6479a0e8c653214a0d5490341ad9b8639bc6de41038c2211346b040f58c561ea43d58775020502fe2728e350e4e136205bc7b72646129467240b39aa616146a182530db1005e1fc861c800b190c2ff903c800302fc0008005128211545d340058002001405f898712f21f74226896b078a2662002c0bf08c211a422a80010c2611040068627194631ec341862b0f521bbc22082b913a6456c08a813f085e02dc1ce8fea800302fc31380010d9e001400080bf1272113449e8451078a24d2002c0bf0002189c36780bf00021154234846717460f145c440018c26003431587a90dde00140008643017e189c44b85a1042a005c208915b0ef9005e00288ff0002001405f800d03a6118422a86130c561ea43808596800b02fc0598017001a01d422080051cfe071c35a401781ea02cc00080bf001a13fc1e280171ff2260a00bc613001a18ac3d48701002e1fca07ac8fb016702fc0d6800d0a3a152405f84ed00eb11041a480750851005e309862b0f521bbc8ad8e7f0f4e1be41398291002d001649284511251000605f81d100021df400684d10009005e024862b0f521e2c32185ff09ca354c71a81c925be03d418e80170165134630984d10c550006309800d0c561ea437784410c4e15143f48571000224b22b8c00d0c561ea43c5859f09ca38d439390d88a8b182c8ad8115085617c487144ffa5ce184c31587a90dde1dd4220915b022a10bc97187ed06920d2a0e8c0bf03a213fa28ec2d715d913fe23084551455074605f846908aa184c00680050c561ea4377844109da13fc0e881a715d9074671b81d1022a456c43541d1869238dc8b2811f0bea1b2c0e8851c89ff119c234845518ee11046d7927925cd13b605f8469001a189c27683c5023113b623384550c2618ac3d486ef0eea11049738cd322b604543f640058c4e02fc0e989550c4e0ae430590e305e2001472741d3817e189c4aa81ad817e119c22a8627035a30fc1e28026835b13b405f846908aa184c0068627023206b40e944ed84e6200a0e9c0bf08ce115461f41ad988218ac3d486430bfe139471a92df065606b205fc0bf13d213b40e9800d0c2643043d9871b0f521c0437780bf13a644a44dc801913fd13b605f89d303a6003427f41d3942602fe05f88f703a602fc00684ed137e276440289de89db00342a2800d0c5e1ea437789bf13b2492c276869e8a8b27944d28f77137d074e0e9862706773edc01341d3801a02fc31787a90f161dd44f2859f09ca4d143938c06835b0fcc8b240f38ade06b205fc0bf0c26189c15e800d21821ea437787010a8a03cc0e391290ae2270a079c0bf0c4e003415e85450c2643043d487010dde03cc0e9833b0ae23ecc4d6854f13e515c64d1854f13811516304881921c61ffc013411d823e0474366433b91f2151447941d3801a184c86087a90dde03cc50388fb1f66270a079c0bf0f3a368408f811d210e1b32000c0270ade078c19d834901e6074c000428fa55600b473140bf817e0a3c006861321821e9c37c872b0ae22cfa395c28f017e003427f861321821ea438089b50a9e27ea27fc613218213463d486ef0f661c6c39640bf851e003430990c10f4e1be43d4870109a213fc05f872b10291ffe053839f1ccd02fe2cf80be89ff184c86087a90eea13640e386ef22b6451c3ff8115019a26b2268c00d051e184c86087a90eea) (ReplayFast.packedGroup 6 0x182c27d85f10bf24a54700802307d607c40e283270aa1071694a8e0107d6398c8c480ad83ae071204dc02309e241542d88c6306a64acc1dd809b0d361b343058fd103f5026e278864901360b4c05684c28d9b17ac3664851800e008a296cf151e36122c77242a58a5a0a9466f483f801a183410846b1889a3fd227ac59f0c021ab481186b10656071c38787f0840b175c27a8204906f0d1401347d1888612bc25385ad0fa21ca426a46af8b8a17042a986ae9033072c5e847db839609d491d452d854a14b2224c449089e28ba3ccc9db25c9047e532811f14711df63ed817286af00741ab463b8c021e62160c9e3025628f2069c15f0efa021a051c0d30582061c051461d8c4618ea211c39f0c39052e211814b07451dde00387768b2316442dc47eb810634743f548158ad21532330c6610ced1ffe0d080b4823b0d2408e85188d230b4c7c08f430d211fee2569137203d1fb63258fce8fb7060c94744d78c8a135a373c6230dcd150632490de867f15bc30480f304ca0cfc69b85f50bde17a42a08ed8831b0cac0c647d98c22183c66a47b78a2a04720eec1dd122e460a3cfc605139d1e66301860516691e1601683c68ee70cac8df472f998a129c68347278ff6296a0f5c1cb03d51b963658a2f094a2922365c4a3234d1af61fe84ef019d047e5238a69023e29b2352c6150c2e2902348c4c10ced0a7e50384a714190a4e3278653053e27345178a3d14ae0a4c4fc429f8ca6129c51c8a2b138e0a7c3938f030ee5170e27d843b094e170c36c46838c821cba149c2750525170e0e589c68b0b274c0e589b885db188c30382ed054d1576320905686370c6c47940b981a61ba478080b8868f34242538cc6815f0d1c05791be823f155c26440cf819e1a441a8811f085d15165a884a7166d132e61c84a718b1115e2d1845689930fd42228d2085270fd414944c78c821e6222bc1cb0a89100e22b861506be12bc75f431596a224bc59b42938c360c520add2b31b4e366c2d9815b0526131a18dc1cb11e90c563008e0483a708040e9430b876e02e217bd2fb06150b3e5a984a716710ade61b84a718ad0aa6807806e83f719242ae41a5838e045406640ad815a1eda0cec2f30145008e04f80170002192427d802301620b4c90586832539008e03b90e2802f027c00084fb002e154c2aa80230f0a1f9c4e884410ffe47244f34023802e027c00085530fce155427d9339055213244fe81fb1211005e313809f0002005c15b8e0109f6067401181a518c60edc24241a589f615d42e288ab0635067604f8001002e1a94700819d0882073c315819f0f521ecc374871b0b82096c17f8815103229ca0cec017013e000408786270d4a0adc70090c10f521dd437782f7033a069416785bc834b38040d282cf8b6612120d2c5c10c92132c1cc8ec0833b0bc427d8e4d13b61fb44f640178c4e027c15e8001059e1ea427d80170046161418a819d252a020423d81a4833b13ec0118315013e0bc4313847d033a1f6483340178c4e027c15e8001059e1ea43ba84030d960bdc00b44038c4e027c15e80010b6215a420185c3250a044200bc017059d16161de83c718c6038c2ba831a8807027c16787a9000213c42d8856925661af217bc2f109f6444c19582f720d60e843ec92c485ef13ec0eb82f10b0a419c80c89db0da5005e04f82f10f4e130400b82f720d10c5623484630f3e24ac7b3891a802f100c7bb801715c10bde601809f09f61f644a283151c423ddc17b46bd813e13ec17887db03391a0e0578ee68a3b02bc77143159c42476c3458b4e861730bc2518c3085ef1ecc38d87a90e020bdc2518af91612006458d42f78f661c6c3d48701163a2bec00c8b0a833b1a0c2798f77032b47e45988b3281830d0c35e409f8342027c00686490aaa0b44313914f1b6e0aec23b8e5d1d76043c060409f813e0b4431381a1033a453c8708fd1032a0d0c04180a706120c4c03f8f011dc10656216816b02224bb204fc2d105ee02c404f830b23660d3490590e3248a06d40ca8d2e813f0bdc313809e859f20d4317862b0c260b3a17bc1a105ee20fc28e819d21da0c542cbd2230dc914763138597103601643bc82790a690c560cb81a121da0b4431382bb062a101c28e85b522a611f472f8b108a3b065c0d082f721da20fc2cf819d0c5a13ec97990c10f521dd43c58c0706560f0c41b83a90a3a374a41fc9d317823ddc48f8ac1004a2a6a41bd2f501a520ce1de80a9078d005e320821d002d0bde419819705ed20ce88a9055033a189c18a81970dd23a3420347559eee2a4a167cbb7089a2eaa055c2cf015514963aa852515a510966f2846b084920be7cb85251905201e32485b106a6170403b8806903329fc4d48e7e8997467412084cb09bd205610589c28d4b183430986a515fd1abe2d2821481570ef46ee85e30bc2126c25092b3031e02ac374401795ba2a1c5648017159d1a967bb8a8e8d07180435f8b590d5e072c341409f8576027a212c3bd07fa0d0c6bc8da7031e10922e4c3fd0b8f4acc6cd85a51a0501e6235807881670ea4059455d89e21b5a27ac1fd264d03d62ff80f50b92171c751401789c6005a14fca33053e26b21ffc6a50b8e174c91e4333822e0cca126ce010499071627a81c4819f0ffc067432386461572408c64101490da630b836887c309641f043b38c2e)) (q (ReplayFast.packedGroup 6 0x13fc38f86b3235240dc0ba843925323f4a0a3c05b010e0e7c81a81b1205d04a635b814681cb0f541e9903b0d6640da064d0f300b703a40728f6d205e3bdc81983d100b60354715858c816f4a5c7e9407da462163202dc0e9037100be0948267019202dc03e854f00b60804738802f0e121f4c0ad825b0ada16fc2d28f97059d032602d80c8805f04a4142802f05260004393415b84ce04a405b807d040239c412d854f0e0a1c3c381873b00b6194c16684e5181a16942df855302b6142a03ec05b0526274a02dc293053e01f4094826704f200bc14980b7044e016c10081cb228e14d4379855309021c3c10f91d718190a7e1a3807d04ce04a405b854f0e06446c0ad869e80fb00bc14f80b704ce0a4c3728347086601f40df90e706810a4e372812904ce10cc1de82e3097216942d58599095207f43a992631d6904a609484ec844f00bc15b41298252089c3118637052600bc05b821722450a4e77a8474844f089c0038726825304a42a98227805e10cc39382670d1e0a7a094c5530ace15b40ad83f3016e085c0178292801737748df809d02d2002c29440c9867600be1d686270dca0b4405b8217019204a400383e11bba075c0ad8e030ad200bc23e8dfc82b702dc10b85c30876129c5184129875a027c06486e5016e189c32582d122120bdc3ea87d7093e169435c800d07d2003c91291530f4e15248e040c98dca032488a90e102520ef441992b326d61ba2094c6e5075a056c32583ed016e193c32982670682183c26582270252169c7bb8a64844f02dc329860f0c561ea43c58227099702dc32983e923ba274a24fc6e5016e0bdc17183ad0f7e12e43e583e90e02003a0add0e102b600321f0c7970dc90eb61d6849f0a890eb6372864b07da0eb41f0849f8dca1016325925a87e71e5451843e999fa129c65d43ad816e072c1d6415ba22a056a1d6c6e521c244540ad82d10dca192c8958ddd016e085c1d6872f040246240eb8de6868f29642538a3484cf32e44fc4197843e44ec36f40b78dca0d1c05b86d9019202c41688197235e099c1da8e62868f02dc36c80c901550bde2c08bea859b2d342538b34837702c4349419582e607f416640b7832a02dc1a386d8816f0bdc0ca86d9037602c405b82d307e60fa40e3920b00ee377437243e98ca61a2c1f48b3087e71b2c169864b093e194c345877887d318bc86b840485ef065452d81950db206ec05880b70ca60fcc17b83e90c1a20d43d487750f1602fc62b83bd237e318c195806118a9127e0e3849f24150fce4fc819507e61b62202c6530a261dcc07e43f3816e1a3c2b083eb16a506ee11c80b700b60f841f98c0b169a08e40dd83eb84ea18bc7b283eb0f650fce25384f287c332f42538cfe816f02dc1a3c4cb05a615141d683e1068d0eb65f884a71821055e1d69375006d02de00680b705ee02c444740b7800e055c11c8023016d055e00680070472008c3ea87d7248620bc60587cb0e0216ba03ec27505ba193c32986510c2a169c2738e5502ae1f2c38092df0dc60fcc03e415d82ba10146d344f384720b4c02d87d717d60f8459a44ed93be129c4f144c389ca194c29e85cd02ad0d3690591ad0699065630384c309da375432581950f7a1eea0cacdd50c9606546ea864b195e0bdc278c2dd05e913b66ee84f289870b4c36c44b98c320b8c33287cb0e023ad42b8875e8967071c36d43bf8ca60efc471433b962e129c58e4239867615b411c44379ed2456220ec6050f450fae0e3871b0e410bd61f5811524961bb437792250e2a0bd45c143eb81620b4c21b8172840f12cc10343918722009a1f0c2dd01624e6438a86ef0e02492c7c38dcc879f180c20e428f8a3a0a3a1b2c4a306c90f062b7811c858b18641718782834f182c2a041198c0a3a5a07fc8090046176a041c5431cd901b62299134806b11fc260402f8ef206ec7bb881a80430084017808300da00d403f91670b2d00d60108033006a00b41f7406d8042020c05389f10042020c01a81190aa607cc2bd85ef0bce01b486a80ff091215f431f81a7058a153429382690bbe080455a406d80da0466010808307820464243856713ba00840418a2313e219245128a290b4e0b8c73c8aa70911020e0718083018e459c27643c1804e15b427e8486877709cc16f931e835f0b8c0d7433d8dde1d1c19e438b9d02079219ec2810bb2489a19cc5a104021d3492543278aaa1a3a101c0071ecd07ee00682c683e313c479f41d9856a188c15f41c58c464482056c39d2361026e428809b0176189405640fd8d161bf205dc09f000102b604d860b015a192c1fe835d1d5e3f4400080bb0dae0cf49cb40bb815a3abc325860b01360d7400086bd07fa13841e7842d0656438c05d40ad815a17d42708e010f420f3c220842d065602ec06681c7208218ba05dc441013602ec2d192be817711041c58c07137102b60e28fd1013613ec01180ad03e207ec07e85691cc602040ec80bb0a6107c670081c51fa2008c30586d7067a090c3c483ca81fb3f4429081f11d7a07ec2b485430b8202042be865f014e19ec0488295091203f49558e6a81fb18fc03480fd078219dc25c80db07c107ee243910d0b8907c627d82030aa215a460485b50b7618a41a6833d04860ce490f852f07de1c8a056c60b006a13bc0f880ad0c5216d42a840ad9cc6462c05641c58136) (q (ReplayFast.packedGroup 6 0x49447c89070b460bf498d42b7a3aa0a7a08fc02f023e28bc51c84af059a110415b84750ae6427c38c42cda2860b34503411f805e188c30382cf0d2e448400b82ef05ee243c532811f13ae192419990e326610bde17b890711b6273a17bc4af1df20cbc3a384030ed20c1c48442cf859e00bc177c905139a0b8659189f8859f00bc15b84750ae60b3c17089d711961f7a170c7d10b4a44e2167c573121e12bc2e2825b060223e2166c38b13e50ade23a804711f600bc4e18a07164627ba157cf07041211d2154c64b086d0a8e30886b0853f168c40c40ab9d3202aa0c1cefb0e5505d63088ed0818f183c0ba403382c646cc3258847003a192487a8489006633dc063818300fe4d3c33d86c50cc10a4e321867484a7185412942798c161f0a0d7c7c907b1005e50d8279143e23f44e289f104ea005c1498a0505a2372c51481af13ba0acc053912a852709e450f89f114360e2c5144279945227c450d89c5002e185c0d088fd140a0b7456c9399022a045c3898a19219e377c37884b71439009e08a80a0802f0a4c5148a27002e08e45108023000e02c4169860d07960cac71a8a25100e36dc15f87e8802f009c50f8a27135605dc510801704062712013c4cd138a289c14f80270546105c1a78a230c1e18ac3d487a70dde3eec13c89f08547287c151844d14350a8e14f82a31409009e513829f140a287c50c8459004e0a8e5108f7713560fac4f8429f8aa6001c00689dd00460d5414f8a208527289c4e282930aa6001c00689dd013e0d545108177053f19fc36d834f038e12fc7fd429394520a4c0138a208527289c4e288350f523ddc4d5826905250a5e2cf80be852713ec2e286af0b8215d42d88a2484f31a7c21e81c71b45099e003883481134d947be87a9038e0454044421f84d23bd209ec13d1ff905e615187b5004d0476151811d004d036614589d28097072c27285a104ea080434f8eff24761bcc376804b09021c3c9128529043e161c2c48b8301b209641ed81792419097e3118d58847f466c2e991a2846f3ea431a8fc4844f372c31f421ba5a2445a109c21b0426241c428821b83c6086c48341e38ade078c1a4931684370d0c10d84410c5e1ea404d92ab11ea082c48f891d1226167c150421b8436110431787a90eb2089c9a483a9077a262c8628992844f069c10d84410c5e4d2421283a9044e252c4ab85ed12fd089e3d390cf0f521d64862894d03ca256210dc46b0436089c4ca8851088211ac4c0830d0f52086c1138995022202c448d820b11e9089e2758cc0843711ac10d89950ffa0f0210dc46b13021844220800d21821ea44cc821b132e47ec10a421b88d6266400689810c22110486087a90eea1364603850711ea0a844a74213869219fa0f8c5b103e108262b6839683f7458c2b981d90c7906e68df83fd1b7a059c6d341b58796057c1d141b18b4207ea0cac25f0b8103261518027106e03220bbc0ed0546171411c81a1224503b62b681950a32443c2e280ed234201fc1f28ee081db15b42e280ed02ee18248958cf9046e09ba0cac56d02ee17bc2f486390b8a44ac11b8e6a82ef046c2b685c501da182477d85ef19f234420bac6150c36338a08dc3912516046c15185bc82370e442dd851b02ea17bc304811a82eb05d41c880ed00aa0c44053910882eb0e441888cce82b715b4151415394ce29141af8a2682a3481c3e78296828f1b4c53241258636241a089d1b70fbd042e22186410c06415a07bc2dd0a4903ce0068e3481cb0ff40ae85c91fa2054a06dc60b06d6196c1e580e307dd035e10084c281a7457c93440c9a62e03ca05bc4b7189102860f48d85038e1ea4044c70100df0b4c05881950dd5016e08980d2808f0acc021c6232309010616e8776807b31940f3401b979e41aa00ace0b1c1a00541578f6c802b005481a903300823e54021902f06ea00f200ad02f206601047ca804307a20054816836d0035005600a805b0736022200ac0411f2a010c00a8ef70372011a020c0a124c201040b081990342400405b8ef701ae018c0469033019201bc1e8902e81933bdc06b8bbc80df05dc00a86ab04121ccc350815105c20a14177902a80bb1de418a40478b1e035c3c8404180820324816805d104e3f4c81980db206a0324816806f205e10d4072839d008e3bda072c0db0daa01ba064d2612066032477b40dba06601bc1b580db205a0e6c8198ef701be00540b58f6d00762f5206dc0c924c23bda064c01502d6307c7b6406f80de010411f903480df11d4020c041205d011e00a8c1b220603dc0b090008083010481a903306ea011c0378a1a808f010481a903308120dac1a1902d205e01bc02380a182d63db2023c175008e0aa2037c431086a40dc9518fd2808340cc204805b084e40b4020879b1ded0106050801500822f0c34386c900de40ba050c36d205d01f609880230549014e0b6914e802b40cc00a816f1c16383432d401580b6005481680551eda3bdc01d902f037200f61e8801b81b643fc050401580b600541b58385010e3bda00acf6d065600544d080e501b643fc68d4015802a3bdc8148f6d00361a5439b87410eda04cc2d482170436402c81d9027036a12c410990310aee049200dc07d1ded00567b680470192006c00e80532016051c81c8505021640a4099803d0d2a005437d410ba05e011c18c810b066a) (ReplayFast.packedGroup 6 0xba072c45502560b5a067c44d238212bc3d387510cde2b4c12c83cd05464dcc1ac873880b3016407285a3042e008c0038f77139a033c195810309462d2c6f081b908821b4c07e40cf8046001c7bb887d042e182c2d192bd01ea2d6c2518b4b0c960ff47e884ef019e110431787a90eea142460384e113a604b413c40e581ca027c003860d0c82168c10881d101ca027c1018059139a0b4413387a90f16182c2518b090fe6128c405809b168d0746072835d00b1039602c81d10046001c10182670f521e9c3c590cf03fe273442f84a3163603941fe89d3077e026c59041ff9006008a0e8c8510c1a18ac3d390cf0f521e2c2d1864104223d9c02c89cd0946026c0ff885916122c3c07283fd03a2274a0ffc1ff099e452202cc02f0b4601642b08d6700b200bc2d189cd168213a47034059805e168c313805900ba38ca02cc641005e168c1018dcf00b238ca081c2c7042a2d2c3228102842b37842208e210c86444c4e9407380e6005a0e9c2af139906d694d8244835f44bc07cc275140102fe00580bf035e03e40d0844881f302fc00581af08a6005c07c9325085503e605f800b035e114c00b80f9036a450c1d8852b22a106d605f800b035e113c8a181a1058106be92d85e70ce6013c31b80ad0be504868ae92c481f3442c77a40f3a362487c21740bfa4b602fc2f39120817f496c6e580b51436089c1ba865e816b372c3394075889e0eca030c1d9025d0136300879e8043008467b400d801a0184026834b00ea4b8a026c00d009a0932006c00d0fba0a44233804d878a0182006c59f0c860134006883f0d3900362cf8061009a003416386ad065601e43bf4061809a00344bc806104da167c163826280c3189c0bb80b4809b003403080f9035e06d4090800d00c203e40d78263106a1ea43c587750c4e09840d080010c1a0dac079847f0ca638d426c80bf042a013455d81d317c906be22083fd1bc237947b9832b05221dfc769825081f3018422089790fba379414840f3888211742238a1b01f203cc204826c81e7102400689790822103c20485471dbe1b42030c1af01e6048400683c5052211a4030832b255623d47bb891880c3048407981af078a0a4423484510ca6018404d89848523002c22a8a1a835f03cc2208121078a06bc33c40f381e606d6220862704da098407cc345036903ce4bc800d01e6103c25280f91c6903ce515812108821844079832b0521094e2288cde849b05dc33c421584ce1e9c86787af0e1a1ea40908611088e110400680f304a60cac70084df049a1abc0e792f5042a12a45f6825b080e0c0431941218c4e048401782a1088200341628455068637cc9558115139a2b244fc8f7704ea0d2c91e85650fb10b16017800d1302184431587a91be61bbc08a88f5055f492c4fc42a18882189c2518463089a286c6f285168427045c1e742098d3e27e2102c9d3001a13620dfc4e308ad06be1a78f73085e0f2c2f8817122110496003862a8113184c88d87ab225212cc315400f8566029a005c90f004e02240d78907001608241d782cd1216372c00b89090aae0b3c2d3846d09be0854254921c801706bc013808911fe181c25289030c96438c09288f311ea241c47c82750ca609fc37986ed0dfe12048679225001e242c143800b11f60cac16e82050a21003e47a808911fe06bc48380270c0e23e413a84a51206192c871812504fe1bb491286f30dfe23cc26c81bf001e154c47d925311ed009e4878027035e23d448380890ca62434487821312120a8447c4027804e23fa109c90d035e241c013809b11fd009e48688f5035e241c01188f9000e080c4808f7d11e6111c013408991ea06bc483808911f6084c4868023000e3ddc47982af07d623e2157c213121a06bc48388f50046001c7bb88f301620b4c1578115058a05cc47f81490826111c3568fbf0bbe196a157c08911f6084c48681af120e23d4011800707fe0abc47c42c5888237cc2308016855f06bc483859f121623d401180071eee23cc4038909064e243a109c607035e241c10985a30b3e23cc9ac890a8427243c04488fb11f2190447a82dd0839022647a81af120e084c143890d0046001c0448f7711e502260d78907050e243447c8023000e23d448780891069084e47a81af120e242c2cf8213024a1fd447c4213842606844824213835e241c48584e50c8613d40d789071216167c3008553001a243492987ed11ee243c48182c511f106be0bb8213055e06bc01788ff042624142b689010c6e0fd422185e9121e363c28c87471bd906be4808905121e0bdc1098323002e12bc183862112120abc177856d121613f40d7430784260abc6eb42f784260c8c00b890508962402109c6cf121a0bdc10981c7121a0bdc47a83110f521bbc183421384261ad2188d12d0c5e184c00388f6860f0a0c08a834f085e084e109847a85ef243c486850d11fe241418382f7002d0c1e6c287b10642240217ec0171b960c7217bc7e104720cfa177c56d055e18dc48785e9240e14643e5832b0e8e13e448288ff005e0fd443942cd875e372c00b8567059a1342167c9051202243c25788f50c16128c48188f9246a1a4447d88f3024a06fa166c69708da24144878901082e159c104890b0656109c16687751b1d0b364838cd1038e03340924209875e23d40f88909002e19246ea820911e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2603b80e11c86018c0a7836b0176181c3058477099a05d46d48da51b76370415f83d306120fc46d6873d049600220bac6070c1611dc03b85c50ad2182494c803103b607d40d082bf0462068c00a40e180ee053c1b580bb04d2181c3058d351a9a35546928d5101c20f4c6a2806908ee062c69c84cd1a5245fc1f8817b1a7a1cf41258210829f09a407cc6070c16089c00b86070c1611e41d540bb84d202ec0e380f90c0e29144e48a4703d227d207cc0770b8a170430480bb03ae085c04180f91d4235547248e8f1c3e09241bc83d10f5903e6032817f087201dc7448e3b1c2603841e9824903a102ee134826d024601dc2e085a50b8a154c30380bb02ea053c53384e30c0e048c05d8a6700ee171430485750b82196453780f91d5237fc1cc80450786093411e40f98c82186c3058607146e0fd44ea80770b8216942e285530bfa10e407c86a8829f01dc2e28553024602ec2e085a502ea01dc2e085a50c0e09e402c920b029d09e630381a1057e44420bac6090c0e182c5318a31139e297c2db90c114ca1ea43d783610e1a10e429b800b0bae318205dc0770b8216942e285530c12181c2d885b50ad2150c00b80bb105a298c532866f090a295205dc6070c1602ec51b883b14d61324242802e817717742f2860b01760ac416a8f0b147205d4536426d8c0e01dc2e285530c1228fc52289c9148e3d9c90589ae81c301dc72180e11a6909a622084df2021099e02c81d0844f11e46a841a3807e0dac1cc84dd0346394c72c8e511cc210e406f83191b52089c077929880ef099c03b912284cf181c305831303421ffc3e041a38732394c72c81a31ca1098e11c82d322d236dc2f0807710da1212117c0b107720cdc1e4400f8c0e372c00790de840f167c71441eb8b4607aa030c061045d072613a8292834b492c0d2869e819b071c0664041801a1e9c86787a90dde001c34f91491f0a010419381c9040d09861fb84ad031a0c3a12cca9b0b0a1a7a127c2d306ae4db405887348033425400c824f051904f609e8f3a841310ec1044251805e0b84517420984122732126cf010b2109163228bdc80b70b4c02d422da25e176411642298fc62a4a092c00d0f52001c2ff86bf058e11ca006c0070c5e04943078611106a0034670810f0efd01b63aa8b04801301b4004406780da019a113c06d0cd5086e036916c842b01b48a2421180da1cca0f2c06d2405077e036867083a301b48b941b982ee15d205bc0b718bd05a62298a3a8207155c52640d388da02fa055c1170679024e844852720ed012e036804a812318143238275087a14fc86e86ed0a0e1a7a037c11500dd023e1348db7069901b642080ab0f5201b440988350aa6023c048809300da183462885a501561c5406940ab81561c04467881281571c04049808f0122215c6dc887a8127205c0818093015601b2081c177020601b404788251052352c41041038c96205c03683ed012602ae04f882a8127024c03682671081024e40b87a902d2024c380810300da027c380878b1aa602ac00392350bc617840dc88cf0b8e229a0dcc06d0b8e21ea049c0930f5104b624989f881271e2c38080930206354c0d380aa820721c4467889e81271d64380808f0126040c0dc88cf025906e63ac8701112a233c0814169902618240bb87a90e02233c4e68759011e024c43d8493246a21ba096c4951135040e047809310ca125443740ab93a6233c450408b8e2a1c82036c83900da022c05540fd822e0eea055c8171052210405587cb1026079441040ab811e02443808db9102502361bc80168117022c2c98dd50126023404888c5016235ac0558d7681170234048808b118a077c0b18d6a811701b407e847101163bb40e7819f0ae60fea07ec80d037244ac0968169022e040c448845f01f905a6096881d042207440b4889908a62242108c08f0126212442288cf02061c1c08a87251bbe212c24b81ff8952137a0b4c1d10d2e224444c808f011a20c41af8f7b02d2401a0e8c08f01223bfc0e58177105506e6220846d103a03f60478093012203f442e886310d2215c0bb8871065e1d5c437887b0c2e36e41658c510e0a12a42d2870f0b56354c4e940fd825a045c081884502ee03f2096c08d01221f943f788cf0e0a12042948177100103f60468091022e08a4081889e80db068403640ab9f7a0aa2036c829015601b4470808f012621dc47884930ec21c2446788a280db023c07e81b903a201b43fb84910ec21c24096406d83720744049808f00da431424988d680db1d6c3b087430e12233c0ff8831042222641fc84ab00da2242108c0bf08de22520ffc0bf012608440ff846f0ad62304929821b110d07fe0ff8a1a84230dac44c81ff817e024c10d8475110245446e5800e83a302fc047809311ea2194237886910c60fe4255849104361d6c4298743056601b46758830837302fc220808f0126024424a87570eba0cac38781b9050e274c6a9887b10e2162c2b188308373024c04784950ec21c243ad874924da04b646787ee81fb03f446641039b3e233a07ec7f910de023c04880fd1186226c4678eff0e061c140e3911b0e1e492c08a82d111121e7446f8d5311b103f62538b23113502ae202864b10ee02ac47688a3119e1c143878d5307da23a2055c79711d221dc04680911146233c38284810a5202ac42740f5823a) (ReplayFast.packedGroup 6 0xf0c1db83431532453415f80a280f70444001807782e236da02bc5f90cd2015c216404b80960ce2024c793026a1004216402584760092023d26904324c9a012c0230033011c00c8025002e2dfc2ed8bcd1882317c228830d1dfa1e9c16480b68033011c000801700ee01ec5ab82530c2615dc0658ffb19ea1ea43d387b300921c0437c871b0032305a03dc077002e002c2348fc080ef01dc00b8bbb15122bf45b6807b065101de0128047041e0002012c047002e1e1c0128b57008e005c3c3802515fa005c3c38fc1008e005c3c38b1f004b01dc012893f0d1a3b6c4ad40258c1a032c3d9871b004a281c8dd8b9a804b032c3d486ef004a3ecc5b640779776267c3b58cbe808f0684001809f016a01dc7ec804717762ebc71982d11b6e1e3a023c003013e011c03b80b5001e3f6406587b10e521ea43d585ff01ea09146e38ae50b420b446db8d0e81eb1bbc89487011a022b6c4fc8eb50ebe376411084830231032e6c288b0816b192c052c00321bd01ee2288ba480ef000c31382bb1b96029c8714047813e273a007c07b001e282a010c2b9002d003e0238077017e003c92d8dcb014e18d424380a524d60c2401040a580ee03b402380170206292a007c077008e003c03d8a0a808f03d403b804708e247d4023807708e202fc9a582b4808f294c02380a51676273447a8af9064a2c22052c077016a02fc2378047014a294c32080cb175a2e8449d8b970fa207ac2d28d5b1509032e03b80b5017e11bc0528a530c82032c4bf8cc9193607ac10f8ac68197032c98684af04a1032e30c802f00ee02fc22080cb145e263409581128197032c97c800a819725cc1928be6816b011c529807b187a311c5bd8959064a2f22023c07b00ee02d40238958816b294c03d80cb01f202d42578c4681f301ec07c8076819701ec03b80cb01f3011c61e40cb80f601dc05a8c471636032c12f8a068197113c2538d910e8e1da426a40b5808e01da052c07b00ee312466580bf08e211bc4c78cab005e2d145918c0080f701ec4e540978c821814052407b812e01ec52981cb0ab227da04bc0f9024a294c03b84c1016a051c065809726de05a204bc07708de025a0b4cdd51b9619da065c14714a6032c0e3814f17420e2c5b4414f84e60b7c33e40cb81f204941698a5305f2032c5d083bb022a053a065c14714a612bc1c580cb16d1051e07c8a48816b03e45248a5301f2130417c812505a6002c05a8147174209cc16f83bb0cfa04540e3814f81621df4905414785a601dc22784af1d5644aa05ac0f900ee025c09280770016188c169912b1ab202d4098c465002d049607c8a53159e2b1c1c58a9681f326c403b80f505f20b4c03d80f9002e04946e5912b0ace01841278583065e28b2092c00b00f6005c03b82d32256372c08180a7090e18d40b480b481f301dc9a580f905f207ec03b40f980060be4871866d05e2372c24440f581da01da03dc07701da292a03bca5301f2294403b800100f60a2c525407b94a2008c03bca5100ee04c40a3807714a200ec03d817702b60e5c017407b80ee051c03d820114a2001c07c8c491f0a2d1203dc14700ee1684528812500f6227407a8c0080ef01dc0a78175047230020bac07714a200343d486ef034a053c03b82391689053e03b814714a200343d4878b0eea001c306829680ef2a5c07c8aa314a200343d390cf2292087452881470aee2b3c0bb807715a1051e528800701f2051c0a78aa30d1e2a5a0a7ca51001a293c145814f0263001c07c820302622c220a7c0f9189207bc60041478006051c2af90e2828f051c528800d0f521bbc0d2414794a2001c07c81318d1e2c6a07cc00305a236dc0988a5101f2027c00687a90f161dd40038a530c1a0a5c52741318006294407c809f14a60b446db8077801a1ea43ba800709f60a7426c80770409047e0e3818281f305e452540e180061502047c00305a2023a06ac4e50396012c39f81970cce0ce205dc5a3237102a61978016812f03b408f8a3a81071b6c35a8f790f3901ee0bb8c0080ef2b541018cec807f02ac3b4403b8aee06c2001c00301d2057c02a83ca80130e0400b40038bc6000c00484a10075002601d80770b8202ec2f085dd0106205400483bd26f100ee00480770b820f9c17440038012000c24c818f00ee0652001c14701f2053c04180bb0bc2177440a800900ee17041f385b900ee02ec2e085a5012e154c041836b001212a40018e3b1c2637d4124803f17a6085c070400380ee15dc004818f028e170400180971c8602a405d836b0012035401d831f00f500ee01d803f1ac901ee1eb807b0d0a1c740f640d5810602ec1b580771c7e385c6fb8d75049200fc1118bd2812f00240c7809701760dac2f08d451a920f5c18f81310aee165437480d51a263532098c083017617842ee8815026200220a7c235078d051e05d85e10bba020c40a80090b3604c69bc80770b81020e05d836b001212a403b86590b8a17042a98569010616940fc8e77047a03846968dfb1bd637d472b8de71bde018c1e8824705320a546ce8df102fa0852070c6090c0e038402240f980ee1712070ced5028d02ee07c801701760df41c68e88817703e400b8d4d06ea3512004c07701c2390c03180bb04d2182430385e30012391c72e84df1d3e3aa46df917f07a6062c739849d0302092c09882670549)) (q (ReplayFast.packedGroup 6 0x1ba20a3c045028e00ea04ec1cb0b3e494486d832b0de60f2c37f8481013a13641158553213d00ce01980db01120da403b41478fea0222000c00114c501e60008078825b00040d7412b8002054a093c00114cd01160008044824b000436141098002042208fc0011099044600088e481ef00045fd40e580022cda070c00114b5036e0008a6e81b3000456140cf80022b7a066c00115e102e60008c22816f000467140b580023422059c001198d02be0008a9c814300045f8409f80022d8204dc001151902260008a0081070004565407780022912037c00114f100f600089ba807700044ea403780022852019c00113d500a60008a36804f0d7400740258aae005a00cc00114d50036932800e800f0ff40074005809228d2000c001099a001400c802513f6001c0178a3114ca11642e58d85022a1ea43a38759014209844da800f0652192c0528a0e800f00940028a650002012400b8027000e0064002802513f600343d486ef2496045426686270bfe28fc0d6800f0222033a013c005004a27ec00687a7219e00044f285cf147d00360008627001a079c03b40258472075411d40198c4e0064012880f0239009600289ce803300144e789d70002133401786270472268c01d80d88003000400280250032283c00289fb024a299200cc1a1003100960bb8019800a295411c801914b229740028a550002273400687a90dde26cc4fc869f0076071c041802e8033001452a8001139a00343d486ef09d627e408f869e800300140008019139a29544d989e313f2297440282e301121c0c3e691bd1d6a1efc0148a58803305dc0028627003100060008005034208e452a40198032273c4f2804914621dac0134001806600042758265004900ce0028627141e279401389fb01ca28fa011c1bb1f01001604d8023001a1ea43c58775000e00f400286530d16071c05784e5013d001601b809b004600343d487010dde00f4019800500de2fe2002c023001a00143d440338066005c04d80af0c86167c96d40af806e026c011800d0f521bbc05a8023001a1ea401b809b0dde02bc34f89fe815f0454066803c806f1924065803c806700f4024809b004600343d487010dde01bc16980b10f661c6c3c587590eea001c00580b30c1a0a5c01b8823022a045c0b98bef029200cc05781b5051e398c0ae83a904c604b400740af84b602dc17f8a06806f008c00687a90f16001c01e804901361c04377806f0eea02cc306829700160b4c8c081c70dd627fc4f98f9d001e02bc117820d02ba00da059c09b004600343d487010dde00f4037800b00920b4c8c0878b0e8e1dd40038bf30ab6045c351901f052e003c61080af045e0ef40598156816b492c4ff40b3841a049a04dc03d0006026a04fc657180d026e0118007001a1ea43ba89d3180e0cac10281c70f16167c01e84e50fe100f604d803d013e00343d480070166082c07089d28167026c01e809f001a1ea437780b304b2274a059c0e10079028e05a800e8137026c007803d013e00343d4859f0dde1eac27d85ff0146068401e409b816a00f202cc49b001d010635d800e807b02e40118007001a1e9c01e804100b2026c059859f15de07bc54d40b380b2010401e862d004600343d3800701721e2c3ba85ff0d7e036c54f8a9b108629c4549860d180e1364149832b065a0cc413b80b30785036e02080b900b217fc01e862d0d7e008c003800d0f4e026c3778775025604949258aef158a1054603409b8c5a17fc14d8aad152229cc5548a070d7e18340e440598172008c003820b007a1e2c3ba89d3180e0cac1e183a90ede2702020c03d0046001c05c87750c4e026c02480170082016410589d3252a301c357832b21d606e426840418092005c04d803d0046001c05c877501ee010419583cb02de036a095ca71025629ea07bc4fb0b3e070c3988aef064e2a6a036c1710795010660392d4807b01b401e8059137900f627d806d004602e43ac87470dde051c0248209029600bc02c8577000e00f422c8040807b00f400785ed04c2281a01ed11301ee2824195803d140d052e017805913f22a4c22c8261001e444c1958228828f01b402c89a700da01640118007028e2734539872d0bda03dc007414789f6008c00680b90dde1a7c0f790ba8257008c5398125800e1a3a036ce0100d902e63d4800d004501b60cc819f090a090405c4041940e001c53a8ac5008201b2089c445002d044625186430f521e9c3ac86bf219e43142bc85ac820b0fd45234085810a0e8c00b405f80be0d5c3c2410383960ada07fc00f0c96032a037c69f2496071c037400380064d6207dc003037903e60018ddc8187000c06140f580060702065c00321c503060018104816f000c67c407d8006196a03dc0030bf501261d7804880f32d8413a8c2280930d0c03c81e300f602dc02484c100fa030417882bd01fe41a204ac15b072d01ee08883431b7a37942359349076a059c16186ba80ef29140118a3e80af000c6db40498686012405b8dbc809304440b5800300ee04449a480cb0c52034404a83430092015c1d7807b085a17ac2f880f50b820c0c07d82aa81eb0afc0ce40cb848602de0b5811080f7187c03b807a81470914104407ba69216ec2b48f010b7101de03d811102be028c06080768147413c0a591ca80ef04440518003068601dc21640a38686) (q (ReplayFast.packedGroup 6 0x11c46a3907303e6061c18c801520ca0a24033406180e201841d880bc80c3000472d816d2255012e000907f0c3a012c7d4916b1fca05049308f168097050c09f8f1702723f92007d1f50001001e00080ed13ae299400580071472045c035804b1406492c37a800f0e2202a40bc81050835003e0008a03000e28e408b8471001e05ac2528e908097012c52340078092001a025ca39005e08fa007c0cb007a00045018275142e1b4c13f86ed0df21bcc37f89bd148e0c144f686230c6e154c29a8e0914da0b9c5344007807a000400380610aa611b40798a4702e219cc27d806b0196280c0eb86d31de606cc0d19020800f000452e806b000e012c251816b1baa280c00789bd04ea29b43ed81810a6901ae00085a30b3e26f42c98a6c809700f450b8a030fea04640e3808b0da5001e01e8a17148e18140b4816b000e012c51c80010152032c4de8a0302061f6c53481f114d9012e01e8001009611b4030842905d6154c19581152166032c4de404b8002297441e8dd514061a0c4de86d304ea02ec2d1827f0cfa4cb425186f305b20b6c38b878d001e1bfc17f8a6d09b20974272804b0ede00945ef406580020b7c64187d30e3615cc17d404f800203b451840458016278c0358a3c807b000401e80bf008a029201ec00124b615cc01e4045808a00f601e804f21e900f60009253007a179c31c83b1090e14ac000816b017e11c401a867702fe01941848313091201fc2bf824b239a18fc1ee843903ca47f40de81bb062e148c67b83e50cf501b6675800080b305ec0be8f2c80af015c0cb818100b1015e02b8f2b035e3cca02ed0ad03463cea02cc1ad1e49015e0ce808d2141011631a8dcb014d00f66e581d1090d009e0e0802720f100ee08b80ab025100de2808ec2806703049b6401b800215cc00d40298ace0002013c19720e5008e34b8000800b167c00240198ae6000200bd0ab2172067c79c401181da000600880950001003e00785b30615000600082d30022012400b8dcb057e029c8a740018112036c01d8001007a072c34f86ed219e004400c8017006d006616e8765029201dc30b86f1095212dc02040178342005c00880230052105c00085a3006618941738019028e009c4e6811101aa27e2019c011002e105c01480010b462d54019802701c100ce01980e0804f0044251802680530044011803c801f001c00787c7001e00a200bc08f008a005c753811d0021011608d80168053001c02c40178022069c0088023024a00640228127018e000400b819b01b604ac2d384f6802f0124008c029002201b4037401180ae04240178e3d0022027c07289cd0d821c9402e801707ee12b40c68930802f028c00b406f9c7a004402b802f021201bc3608711139a039400b82d1001635ec07c406f80ae042401780110259015e0d08016808f09dc0334017807600dc03c806f00ae005c71e8011005e191c3dc922502321c5413a87f5010602cc02380d8810700bc00887f51c7a191c36087110f72489408c871504ea020c92384431036011c05a4083816e011c041406f80f2004405089f900de02e202bc011002e01e401780570426002a02bc03700ae028203cc029007600dc00b8e3d002201e437986f70dde1bfc38a80890c8e1954252816b01964e640bb8001019a1f6c940829f0032154c3f3812680f30224925806d822e002a00bc037002e00a202bc4f10165005e01d801706564aaa00bc32b002201e400b80910002075c00582bf022e3e3402b828300321bcc272809d0dfe142c06680af0aa6427c135405780da015a048c17701c101e608484a70656005c8f887f500f201be08580f6802f071c022815b0a3d00460ab8017012201bc06480010b3e00642d186530c9a03640668aaf019e02a404d8c63024e138c30a81eb0022020a04dc3a9091a003a00bc09100de032400085a302ae036406680170226020a00bc001099a167c00c85a30ca60004054811f0106491c3a29225002e0b9c1a9862503fa3ad404d4017800202a4923874b0e1a1c2c30b81270336138c0b78ebf0a7614dc0dc8017097612f412b80df0435024606480010b46055c057406f819200042d181570106033430b80af0b3e0064087812709c6168c06c808307ea194c03788970121055e06480010b3e055a0f5c27500dd06fe0df852d011a41dc801848b20e107a652084b7098907060e08195035a3c5a0e0c1c11e3904f61198fc90d1204f20f3cecf1f9206547dc41e39fca41fc0a0921f1e2d07568378f17034641ca081c117020506fe0ea907c82a7138c0a981be83b73dd48298223202d0756840848b2009074631f81ad0cbd0726003842a81a7034c03041c382c201020e0c08d210506f61b5836283770dac1b34017872a005a0dcc393002d06d61ad801683630d6400b41af86da005a0d6c377002d06961ba801683470dcc00b419f86fa005a0cec385002d065e1c78016832b0dfc00b418f870e005a0c1c37b002d06061c1801682fb0dc400b417b8712005a0bcc45f002d05d61b7801682e70e3400b417188a6005a0b7c35f002d003e1de800e82d7192c007411d81da04720b4c4a309ad059e3b188108217129c085415f894a1fea0aec4230fd5055e001801880df01bc0ab801880df16842cf806f047200020abc649051600042d180cb00dd03e607c800e82a7194c616414ba0aa) (ReplayFast.packedGroup 6 0x2c402f8050804306b40ca8f38803b070c0e4401b80e2003200ac09b011e28ba007c00d010a01bc02b804a801b0054007809b00da006c05380cb015a0054007809b00220034067802106ae01b400d80a7019a02540158ce9003a17042fb8027005a06640a5402d80da16e2010c00f002a026c036801b004100ae00888611bf21702013c00d012a034401e8026802b01b400a402781860a9a00fc4b5097a28f200ac00d012a0324006801b001e11d404a8015003e00c413d8ce90042108407d401f83ea007c0068027001e11d400d804303164a840208021005a06fa013c00f08ea006c1a88020803f0184006401d801a031405192f0803700340438081018a007c00e81f5026a020c1534015801a17c405380e902ba0332006c00f004e00ac09b8193013601b400a801b03d2003200dc01500561e940c9806d016e41a200ac00f004e00ac09b803100da07dc00a80450f4a064c00c809b0036024c00684ab018d0116013802b00da04dc01881f70f4a2904060801a805700ac0078027011e00bc03f8045013201ac044805500b64474005405b80f601d4591805a813300ac013807f008a003c047802f0882002c26a87690e8e02644df89e10fbe277a04cc00f088213543b390cf1906001a03fc02b004e01fc022c00f011e28bc4e6802f008901fe0078027011e001c257806b0016278451580fd1391009e05f807f004e035404c40bf8d32003a04cd063011a3c3a015c00f013600ac07181588057009c03f800f0016029c04d80d51e1e02640cb819d20d600ac830400f801e0bf2030c0bf054d0176030805d02e6069478f40619e4242440cf909680bb3c8c0469092801300248499097035e423a004c009212205d48464009801206948454017802e017479881a51e7901760b9808d2161016625584b714b9012e02c80d28067012c03080db0065016602c805c81b7009c037921f0cbe004406585c504660f2c07380d681a73c9c8538195213500ce0258061004e487c32f805301b6487c042809703521454019400181a6000201ec03d2261037e01e877c81bb07c400040db807a076206cc03d036d035e01e826e81ab00f43cc40cf8dce0002066d219000103268c28000818f00f42a540c1807a053205fc03d26cd02f69a5800081770f7c00040b98202000205bc03d074102d601e90ba816704bc00040af903e0002056c03d2245029601e919e814700f445c40a1807a479204fd2c9000102768908000813711c400040978c6e000204ac623000102463108000811f11bc000408b807a283a044c03d140d020e01e82f280ff00f4178407d807a284a03dc03d126501d601e8af280e700f4508406f8c6a0002033c46d0001016e01e8b628097000400c804b0c46207c030806f08de00bc01384410016001c033805b00ea01f43ef406f838a0002030c00100de15cc003803d00020184039806f004e016c1fa807b005e07648908441083201f63a787470dee1da496b81d280f7000401e806f004e076440f40378a0600da030c07300de009c003806100eb00f40008a2b00160ad40ec934b224200bc51e8441007e136a039c001209e01be000806f1f9208dc0398fb9033e02b47674073800201bc7e482371f6a05d47dc406f8aa63ee40f3818302fa3f143448fb480b7013c0138071007a01bc5178a0700c2016c9a6855913e5016e000934b0196016c32f4071807a0ad2037c03d00c2281c30284cd005e01bc0388073098e025c5ca4073807a01bc03884cd005e281c039861905be0d941d9804f0b4603fc55d4073800203b45cd85a30b3e2a0c0018b9c80e301bc030803d140e18144ef8167029e0044518859f269a000c51a406f807a281c266802f00de2dbc06e406f801600042208623224204c2030c06111ea01d4038803d00c201cc03a806f140e425c16e8b0480df00f450384cd005e110403784da80eb23d403084cd005e116c03b807509b61dc438d803d14124e645834079807a0b9203bd35b00a901ce16a8061099a00bc47a8075007a23d4266802f14122cbc22d80dc80cf018447a806708b601c62278b2e80cf00f408a8061099a00bc03384ad02be134c503806f8ee21c6c9cc8b0480d700f4504406782d605b403e4061939a0004025862322c6271c030855311ea05e402a88ad0cbe00040768553139e02a401289d103e2018e4e9800101da273c2cf89c907ea190406589a313823a1416e8d8d01ad0186000804b00aa188c000803d11ea05e401380ed139e270405482dd00c218d40e782f3212d018600080270c6e4264853917f0279015601e89c2809700f415a80268087000401e827d0062188c0fa82ad0322041a01cc9c9147e072c4d74027804e002a015c6dd009608ca013ce5b00723c5c021802b017a078c0ea86dd0466009c025c0010c621454060402b807a00040c280391e2e010c03980631cb6062c94b813507623ea4018802b01de043413e8623028601ec83f804b08da4794947848f20a64b7483980271eea0b4c3db81dd01ea405c0ed904b026626bc0d586950362077a025c0010c46396c13e807b008600e490c81d50a2a0d5a021c00100723c5c02180608073000472d80391b960154238804a80ab00f40008dcb1a8e35a40c392190ad60bb201cc001007a03a493081391b96055487980551f523f9480b801f007241bc09f80f120fe)))) (q (q (ReplayFast.packedGroup 5 0x3401b800b022e00cc00c85c5013a110400380af000618542718521015600343c087cb0a6e14e4021866500d20f4400f80230656141c007931722163e4a011c25505aa078405586b7022e3b0c20f86c704e248dc15881e502460512010c117000618542718025015205e4927874b0e8a1bfc38690cf0a1e14dc29c81cd036a107c0238664803b02a420d804b083d005e02a8007002e270401489d10c2a000c82440178012004401189c7139e001c05489c90226185c010801d248e1d1486785bd0b4a005c33240218012271c4e480070c2e008c08980550022273c05489a30b4624c4010816b13a2037403140238022002431d8055139e001c01189d10006009c04d80bd137e07fc03240278012001c4e489c70fa22732011c009000e19044e4809f01ba008c01789cd13a6110425782068043138c012800302de14243708536803b00244e384a501fd005e03b8006801b08b42e885d321a5002602480170012003401581c88013006c04a80b3012e01e40044017803602546e58021002e02cc00e4017800e005c6e58001001a009c0c48e1d007a0f9c02e803500e60b744fe403582de000c85a90af02e63cd200bc0210036372c00080951482005c03380b309be073c015855301723874215803d07ce0f8c2fa805d0d4e078473b859d000e01ac16e815117f1005e00b8a3c8043005c25480bb00b228f200ec035003a008485581971e61007685e8f41011a42da00bc4cd0142372c1618039003a005c25680068073001c00684410002133405082c30d4a00246c6813a80130034020816102ca058c06f85c48007002c6c6800300b6014400881d7001a05c401c80090286063c0cf8f8f203a00ac0d440099b1a000c004805100b600440b880390b4a14840eb8053208e015a02dc0191b1901466c6801900a2000c00881d71b1a00344d389c113f6072c810816f13e90146001801103ae3634006805b05ba02d4028902080b71694029805b014a170202dc00d00b9014e00c88ab0b81000e00180099b1a006402985a713a6363400685530c82017c005805b001200440eb8a61137216140a98eef0286406a02fc5a713a6016c03e82f513fd016e2d3865d00f9002600691b10011014e2d3805280af3bac2998ef080a70b544e9807d002229844ff82f513a616142ac403f88b600fc933405182de01aa025c653081a102c0908280808b0a1400d40438d4a198a006c06f001900c604e802d812a006a015d21f00a619cc32f81a50c7d009e05d8059002d0006014800d000210fa007c3a5001d000600080a101b24aac77080ca8003024400080af1b9600440078027015a1712013c8610196) (ReplayFast.packedGroup 3 0x45c01480ff005609d4925841f0de61bd432986ff0e22106c2ea87c50a2100ae00189fc8053005c08b817900061a044fe40278006297a004c009145d0096004802e8047002451540218012022200fc009146500760048cc2801f0024518400d80122fb2001c007001a005c30a8003001e00440058117003a19943e586ef249627ea00ec01101160b744fd400f8012013c006c009001e000c30a800d0112005c4f984f1269a0892007c00d001228e2006c009002e002c016801b022e003c0068653005e02f401280a9258a1dec388801d0bb2106a007c441013a05e2006c0170016045c00d802d000e0114010809d0882)) (q (ReplayFast.packedGroup 2 0x9c00b800f000a004c0088d05000f026c0034011803a129c0658aeb0b46072c3fa8c1c801f00446854005800a1104003c02700320e9a002c0290022009c04d8017009a000c012800b000e00ac00a8023003e003c06e80050ab900ae012803a805300c4013c0110002000c00f800b004e02a400b800302f2) (q (ReplayFast.packedGroup 1 0x404a8019013a0e6c2e280eb2556035a000c001000e000c0028025001629040048a57095e00fc00b4009804200241c5800c800f001c01340058006) (ReplayFast.packedGroup 0 0x1b004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33432 : (runProg 6 (evenMask 217) (s33432,get4 s33432 0) p33432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h80 h84 h87 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s33432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4027 u76 76),(R Z7322 u28 28),(R u1 Z3 1)⟩,⟨Z1032,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z5560 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6392,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4315 u93 93),(R (R Z7760 u28 28) u104 104),(R Z189 u76 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5210,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2297,Z5680,Z2297,Z2297⟩,⟨Z3339,Z6620,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1633,(R (R Z5327 u90 90) u93 93),Z1633,Z1633⟩,⟨Z2572,(R Z5842 u127 127),Z2572,Z2572⟩,⟨Z3591,Z6816,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4869 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,Z5438,Z1829,Z1829⟩,⟨Z2735,Z6120,Z2735,Z2735⟩,⟨Z3786,Z7032,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7548 u99 99),(R u65 Z23 65)⟩,⟨Z1083,(R (R Z5132 u20 20) u84 84),Z1083,Z1083⟩,⟨Z2164,(R (R Z5583 u93 93) u127 127),Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z6440,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4407 u93 93),(R Z7801 u99 99),(R (R Z269 u14 14) u38 38)⟩,⟨Z1385,Z5235,Z1385,Z1385⟩,⟨(R Z2346 u110 110),(R Z5756 u107 107),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3386,(R Z6678 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4782 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5347 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z5958,Z2613,Z2613⟩,⟨Z3633,(R Z6851 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z4903 u76 76) u127 127),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5473 u107 107),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u62 Z2781 62),Z6184,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3839,(R Z7128 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7615 u99 99),(R u1 Z39 1)⟩,⟨(R Z1126 u118 118),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2242,(R Z5619 u107 107),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6512,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4555 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1458,Z5273,Z1458,Z1458⟩,⟨(R (R Z2448 u107 107) u127 127),Z5781,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3443,(R Z6724 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z555,(R Z4809 u76 76),Z555,Z555⟩,⟨Z1746,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1746,Z1746⟩,⟨Z2644,Z5998,Z2644,Z2644⟩,⟨Z3691,Z6881,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1957 102),(R Z5505 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6222,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z3877,(R Z7157 u99 99),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z88,(R Z4266 u90 90),(R Z7733 u28 28),Z88⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5179 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2258,Z5645,Z2258,Z2258⟩,⟨Z3231,(R Z6558 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),Z4643,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1564,(R Z5297 u127 127),Z1564,Z1564⟩,⟨Z2507,(R (R Z5810 u107 107) u127 127),Z2507,Z2507⟩,⟨Z3531,Z6761,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4839 u76 76),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1779,(R (R Z5417 u90 90) u127 127),Z1779,Z1779⟩,⟨(R u120 Z2693 120),Z6036,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3741,Z6899,Z3741,Z3741⟩⟩,⟨⟨Z917,(R (R (R Z5093 u20 20) u84 84) u107 107),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z5530 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6288,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7248 u28 28),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4121 u20 20) u84 84),Z7392,(R u1 Z7 1)⟩,⟨Z1047,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1047,Z1047⟩,⟨Z2136,(R (R Z5565 u93 93) u127 127),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6408,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4350,(R Z7766 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨Z2308,Z5687,Z2308,Z2308⟩,⟨Z3353,(R (R Z6634 u99 99) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1638 80),(R (R Z5332 u90 90) u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2581,(R Z5852 u127 127),Z2581,Z2581⟩,⟨Z3596,Z6827,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4874 u76 76) u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1834,(R Z5445 u107 107),Z1834,Z1834⟩,⟨Z2744,(R Z6132 u28 28),Z2744,Z2744⟩,⟨Z3801,Z7050,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4163 u20 20) u84 84),(R Z7578 u28 28),(R u65 Z27 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2183 u110 110),Z5596,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3092 u64 64),(R Z6456 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z4420 u93 93) u127 127),(R (R Z7823 u99 99) u104 104),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1389,Z5243,Z1389,Z1389⟩,⟨Z2401,Z5761,Z2401,Z2401⟩,⟨Z3417,Z6690,Z3417,Z3417⟩⟩,⟨⟨Z500,(R (R (R Z4790 u76 76) u90 90) u107 107),Z500,Z500⟩,⟨(R u65 Z1704 65),(R Z5356 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,Z5966,Z2625,Z2625⟩,⟨Z3645,Z6859,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5060 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5479 u107 107),Z1871,Z1871⟩,⟨Z2842,(R Z6194 u28 28),Z2842,Z2842⟩,⟨Z3859,(R (R Z7132 u28 28) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4219 u107 107),Z7639,(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R (R Z5165 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,Z5626,Z2246,Z2246⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6522,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4586 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1470 u30 30),(R Z5278 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5789 u107 107),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3498,(R Z6738 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z599,(R (R Z4814 u76 76) u93 93),Z599,Z599⟩,⟨Z1752,(R Z5395 u90 90),Z1752,Z1752⟩,⟨(R Z2660 u99 99),Z6006,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3710,Z6887,Z3710,Z3710⟩⟩,⟨⟨Z873,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z873,Z873⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5513 u93 93),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z2939 57),Z6240,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,(R Z7165 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4279 u90 90) u107 107),(R Z7738 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1223 120),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2262,(R Z5652 u127 127),Z2262,Z2262⟩,⟨(R Z3235 u64 64),(R Z6568 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4687,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1578,Z5305,Z1578,Z1578⟩,⟨(R u121 Z2535 121),Z5821,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z6776,Z3550,Z3550⟩⟩,⟨⟨(R u78 Z686 78),(R Z4843 u76 76),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1791,(R Z5423 u93 93),Z1791,Z1791⟩,⟨(R u120 Z2698 120),Z6052,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3759,(R Z6952 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5098 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5544 u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2955 121),Z6356,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7254 u28 28),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4131 u20 20) u84 84),(R Z7517 u104 104),(R u1 Z15 1)⟩,⟨(R (R Z1073 u87 87) u93 93),(R (R Z5122 u20 20) u84 84),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨Z2149,(R Z5570 u93 93),Z2149,Z2149⟩,⟨(R u57 Z3021 57),Z6420,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4375 u93 93),(R (R Z7777 u99 99) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5222 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2318,(R Z5697 u127 127),Z2318,Z2318⟩,⟨Z3372,(R Z6644 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4768 u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u80 Z1646 80),(R (R Z5338 u90 90) u93 93),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2585,(R Z5871 u127 127),Z2585,Z2585⟩,⟨Z3613,(R Z6840 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R Z4881 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,Z5452,Z1838,Z1838⟩,⟨Z2761,(R Z6149 u104 104),Z2761,Z2761⟩,⟨Z3818,(R Z7090 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4171 u20 20) u84 84),(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z5151 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2194,Z5610,Z2194,Z2194⟩,⟨Z3105,(R Z6476 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4482,(R Z7827 u99 99),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1393,(R Z5249 u107 107),Z1393,Z1393⟩,⟨Z2408,Z5768,Z2408,Z2408⟩,⟨Z3427,Z6712,Z3427,Z3427⟩⟩,⟨⟨Z519,(R (R Z4799 u76 76) u93 93),Z519,Z519⟩,⟨Z1732,(R Z5374 u90 90),Z1732,Z1732⟩,⟨Z2631,Z5980,Z2631,Z2631⟩,⟨Z3656,(R Z6866 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5065 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1895 u38 38),Z5483,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 Z2852 120),Z6202,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3863,(R Z7136 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4254 u90 90),(R (R Z7690 u28 28) u99 99),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,(R Z5631 u127 127),Z2250,Z2250⟩,⟨(R u62 Z3189 62),(R Z6538 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4602 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5286,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2459,(R (R Z5795 u107 107) u127 127),Z2459,Z2459⟩,⟨Z3505,Z6744,Z3505,Z3505⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4825 u76 76) u93 93) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u102 Z1756 102),(R Z5401 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2665 u99 99),Z6014,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3716,(R Z6891 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z897,(R (R (R Z5083 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨(R u7 Z1984 7),(R Z5517 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),(R Z6254 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3885,(R Z7210 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,(R Z4291 u90 90),(R (R Z7748 u28 28) u99 99),Z141⟩,⟨Z1235,(R (R Z5194 u90 90) u93 93),Z1235,Z1235⟩,⟨Z2285,Z5670,Z2285,Z2285⟩,⟨Z3321,(R Z6584 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),(R Z4731 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5312 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2544 121),Z5828,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,(R Z6799 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4859 u76 76) u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1821,(R Z5427 u93 93),Z1821,Z1821⟩,⟨Z2706,Z6068,Z2706,Z2706⟩,⟨Z3764,Z6978,Z3764,Z3764⟩⟩,⟨⟨Z958,(R (R (R Z5103 u20 20) u84 84) u93 93),Z958,Z958⟩,⟨(R Z2055 u56 56),(R Z5549 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2959 121),Z6366,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4002 u76 76),(R Z7267 u104 104),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4142 u20 20) u84 84),(R Z7527 u28 28),(R u65 Z19 65)⟩,⟨Z1077,(R (R Z5128 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2159,(R Z5577 u93 93),Z2159,Z2159⟩,⟨(R u57 Z3031 57),Z6428,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4387 u93 93) u107 107),(R Z7789 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1375,(R Z5230 u93 93),Z1375,Z1375⟩,⟨Z2336,(R Z5707 u127 127),Z2336,Z2336⟩,⟨Z3380,(R Z6656 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z460,(R (R Z4775 u76 76) u107 107),Z460,Z460⟩,⟨(R u1 Z1663 1),(R (R Z5343 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u118 118),Z5922,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3618,(R Z6844 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4885 u76 76),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1858,Z5466,Z1858,Z1858⟩,⟨(R Z2769 u118 118),Z6168,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3830,(R Z7102 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4183 u20 20) u84 84),(R Z7595 u28 28),Z35⟩,⟨Z1114,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1114,Z1114⟩,⟨Z2207,Z5615,Z2207,Z2207⟩,⟨(R Z3119 u128 128),Z6500,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4498,(R Z7843 u104 104),(R u7 Z314 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5257 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2417,(R Z5773 u127 127),Z2417,Z2417⟩,⟨Z3434,Z6718,Z3434,Z3434⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4804 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1740,(R (R Z5381 u90 90) u127 127),Z1740,Z1740⟩,⟨Z2635,(R Z5990 u28 28),Z2635,Z2635⟩,⟨Z3668,(R Z6875 u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5069 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1902 102),Z5495,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6212,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,⟨Z3873,(R (R Z7153 u99 99) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4260 u90 90) u93 93),(R Z7714 u99 99),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R (R Z5174 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,Z5636,Z2254,Z2254⟩,⟨(R u126 Z3206 126),(R (R Z6550 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1555,(R Z5291 u127 127),Z1555,Z1555⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5800 u107 107),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3521,Z6756,Z3521,Z3521⟩⟩,⟨⟨(R u78 Z626 78),(R Z4830 u76 76),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1767,(R Z5410 u90 90),Z1767,Z1767⟩,⟨Z2674,Z6024,Z2674,Z2674⟩,⟨Z3735,Z6895,Z3735,Z3735⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5523 u93 93) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6268 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3907,(R Z7222 u104 104),Z3907,Z3907⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4310 u90 90) u127 127),(R (R Z7752 u28 28) u99 99),Z163⟩,⟨(R u57 Z1248 57),(R Z5206 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5674 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3326,Z6600,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1606,(R Z5319 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2551 121),(R Z5834 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,(R Z6811 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R Z4864 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z5434 u107 107),Z1825,Z1825⟩,⟨Z2722,(R Z6084 u104 104),Z2722,Z2722⟩,⟨Z3780,(R Z7002 u99 99),Z3780,Z3780⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2095 57),(R (R Z5555 u93 93) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6380,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4019 u76 76),(R Z7276 u99 99),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4030 u76 76),(R (R Z7355 u28 28) u99 99),(R u1 Z4 1)⟩,⟨Z1038,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),Z1038,Z1038⟩,⟨(R u121 Z2126 121),(R Z5561 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6394,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z190 u84 84),Z4322,(R (R Z7761 u28 28) u104 104),(R Z190 u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5212,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2299,Z5681,Z2299,Z2299⟩,⟨Z3341,Z6626,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1634,(R (R Z5328 u90 90) u93 93),Z1634,Z1634⟩,⟨Z2573,Z5845,Z2573,Z2573⟩,⟨Z3593,(R Z6819 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4870 u76 76) u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1830,Z5439,Z1830,Z1830⟩,⟨Z2738,Z6124,Z2738,Z2738⟩,⟨Z3789,(R Z7043 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4158 u20 20) u84 84),(R Z7557 u104 104),(R u65 Z24 65)⟩,⟨Z1088,(R (R Z5133 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2166,(R (R Z5586 u93 93) u127 127),Z2166,Z2166⟩,⟨(R u121 Z3048 121),Z6448,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4415 u93 93),(R Z7808 u104 104),(R Z270 u38 38)⟩,⟨Z1386,Z5239,Z1386,Z1386⟩,⟨(R u62 Z2351 62),(R Z5757 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,(R Z6680 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z493,(R (R (R Z4785 u76 76) u90 90) u93 93),Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z5350 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z5960,Z2619,Z2619⟩,⟨Z3635,Z6852,Z3635,Z3635⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5474 u107 107),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u62 Z2790 62),Z6188,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3840,(R Z7129 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4197 u93 93),(R Z7616 u99 99),(R u1 Z40 1)⟩,⟨(R Z1127 u118 118),(R (R (R Z5161 u20 20) u84 84) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2243,(R Z5623 u107 107),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6514 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4559,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1459,Z5275,Z1459,Z1459⟩,⟨(R Z2449 u107 107),(R Z5782 u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3446,Z6727,Z3446,Z3446⟩⟩,⟨⟨Z561,(R Z4811 u76 76),Z561,Z561⟩,⟨(R u102 Z1749 102),(R Z5390 u90 90),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2646,Z6000,Z2646,Z2646⟩,⟨Z3696,Z6882,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5508 u127 127),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6224,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z3878,(R Z7158 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4267 u90 90),(R (R Z7734 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5181 u20 20) u84 84),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2259,(R Z5646 u127 127),Z2259,Z2259⟩,⟨(R Z3232 u64 64),(R Z6560 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4646 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1566,Z5301,Z1566,Z1566⟩,⟨(R u57 Z2509 57),(R (R Z5816 u107 107) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6762,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4840 u76 76) u107 107),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1787,(R Z5418 u93 93),Z1787,Z1787⟩,⟨Z2694,Z6040,Z2694,Z2694⟩,⟨Z3754,Z6900,Z3754,Z3754⟩⟩,⟨⟨Z932,(R (R Z5095 u20 20) u84 84),Z932,Z932⟩,⟨(R u71 Z2018 71),(R (R Z5531 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6292,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3982 u76 76),(R (R Z7250 u28 28) u99 99),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4124 u20 20) u84 84),(R Z7491 u28 28),(R u1 Z12 1)⟩,⟨Z1049,(R (R Z5119 u20 20) u84 84),Z1049,Z1049⟩,⟨Z2141,(R Z5566 u93 93),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z194,Z4362,(R Z7769 u99 99),Z194⟩,⟨Z1359,Z5218,Z1359,Z1359⟩,⟨Z2310,Z5691,Z2310,Z2310⟩,⟨Z3355,(R (R Z6636 u99 99) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1640 80),(R (R Z5333 u90 90) u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2582,(R Z5856 u127 127),Z2582,Z2582⟩,⟨Z3609,Z6835,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1835,Z5446,Z1835,Z1835⟩,⟨Z2745,Z6136,Z2745,Z2745⟩,⟨Z3803,(R Z7058 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4167 u20 20) u84 84),(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2185 u110 110),(R Z5597 u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6460,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u102 Z289 102),Z4422,(R (R Z7824 u99 99) u104 104),(R u102 Z289 102)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨Z2402,Z5762,Z2402,Z2402⟩,⟨Z3422,Z6692,Z3422,Z3422⟩⟩,⟨⟨Z503,(R (R Z4792 u76 76) u90 90),Z503,Z503⟩,⟨Z1712,(R Z5361 u90 90),Z1712,Z1712⟩,⟨Z2626,Z5968,Z2626,Z2626⟩,⟨Z3647,Z6861,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5061 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R (R Z5480 u107 107) u127 127),Z1888,Z1888⟩,⟨(R Z2848 u56 56),(R Z6196 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3860,(R Z7133 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4223,(R (R Z7647 u28 28) u104 104),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z5166 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2247,Z5627,Z2247,Z2247⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6524,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1471 u30 30),(R Z5283 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5790 u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3500,Z6740,Z3500,Z3500⟩⟩,⟨⟨Z612,(R (R (R Z4817 u76 76) u93 93) u107 107),Z612,Z612⟩,⟨Z1753,(R (R Z5396 u90 90) u127 127),Z1753,Z1753⟩,⟨(R Z2662 u99 99),Z6008,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3712,Z6888,Z3712,Z3712⟩⟩,⟨⟨Z882,(R (R (R Z5080 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5514 u93 93),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2940 57),Z6244,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3882,(R Z7166 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4280 u90 90) u107 107),(R Z7739 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1224 120),(R (R Z5188 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2279,(R Z5663 u107 107),Z2279,Z2279⟩,⟨Z3317,Z6572,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z366 71),(R Z4707 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1579,(R Z5306 u127 127),Z1579,Z1579⟩,⟨(R u121 Z2538 121),(R Z5822 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3551,Z6793,Z3551,Z3551⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4845 u76 76),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1818,(R Z5424 u93 93),Z1818,Z1818⟩,⟨Z2700,Z6056,Z2700,Z2700⟩,⟨Z3760,Z6955,Z3760,Z3760⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5100 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2052 u38 38),(R Z5545 u93 93),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2956 121),Z6358,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3990 u76 76),(R Z7255 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7518,(R u1 Z16 1)⟩,⟨(R Z1074 u93 93),(R (R Z5123 u20 20) u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2151,(R (R Z5571 u93 93) u127 127),Z2151,Z2151⟩,⟨(R u57 Z3022 57),(R Z6422 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4382 u93 93),(R Z7778 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1369,(R Z5225 u93 93),Z1369,Z1369⟩,⟨Z2319,(R Z5701 u127 127),Z2319,Z2319⟩,⟨Z3373,(R Z6648 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z436,(R (R Z4770 u76 76) u93 93),Z436,Z436⟩,⟨(R u80 Z1649 80),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2586,Z5890,Z2586,Z2586⟩,⟨Z3614,(R (R Z6841 u28 28) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4882 u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1839,(R Z5453 u127 127),Z1839,Z1839⟩,⟨Z2764,(R Z6151 u104 104),Z2764,Z2764⟩,⟨Z3823,Z7093,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4174 u20 20) u84 84),(R (R Z7592 u28 28) u104 104),(R u65 Z32 65)⟩,⟨Z1107,(R (R Z5152 u20 20) u84 84),Z1107,Z1107⟩,⟨Z2196,Z5611,Z2196,Z2196⟩,⟨Z3107,Z6484,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z304 7),Z4486,(R Z7828 u99 99),(R u7 Z304 7)⟩,⟨Z1427,Z5250,Z1427,Z1427⟩,⟨Z2409,Z5769,Z2409,Z2409⟩,⟨Z3428,Z6713,Z3428,Z3428⟩⟩,⟨⟨(R Z540 u76 76),(R Z4800 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1734 u38 38),(R Z5375 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2632,Z5984,Z2632,Z2632⟩,⟨Z3661,(R Z6867 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5066 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z5487 u127 127),Z1897,Z1897⟩,⟨(R u120 Z2854 120),Z6204,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3864,(R Z7145 u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4255 u90 90),(R (R Z7692 u28 28) u104 104),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2251,Z5632,Z2251,Z2251⟩,⟨(R u62 Z3191 62),(R (R Z6542 u28 28) u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4614 u107 107),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5287,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2475 u64 64),(R Z5796 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3506,Z6745,Z3506,Z3506⟩⟩,⟨⟨(R Z621 u14 14),(R Z4826 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u102 Z1757 102),(R (R Z5402 u90 90) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2666,Z6016,Z2666,Z2666⟩,⟨Z3719,Z6892,Z3719,Z3719⟩⟩,⟨⟨Z909,(R (R (R Z5084 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z5519 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),(R Z6256 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3886,(R Z7217 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z156,(R Z4294 u90 90),(R (R (R Z7749 u28 28) u99 99) u104 104),Z156⟩,⟨(R u57 Z1239 57),(R Z5195 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2289 u107 107),(R Z5671 u127 127),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3322,Z6586,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5314 u90 90),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z5830,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6802,Z3568,Z3568⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4860 u76 76),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1822,(R Z5429 u93 93),Z1822,Z1822⟩,⟨(R u120 Z2709 120),(R Z6076 u99 99),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3775,Z6988,Z3775,Z3775⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2083,(R (R Z5550 u93 93) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6368,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4010 u76 76),(R (R Z7273 u99 99) u104 104),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4150 u20 20) u84 84),Z7535,(R u65 Z20 65)⟩,⟨Z1079,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨Z2160,(R Z5579 u93 93),Z2160,Z2160⟩,⟨(R u57 Z3032 57),(R Z6432 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4391 u93 93),(R (R Z7798 u99 99) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1376,(R Z5231 u93 93),Z1376,Z1376⟩,⟨(R Z2342 u110 110),(R Z5753 u107 107),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3382,Z6664,Z3382,Z3382⟩⟩,⟨⟨(R Z462 u14 14),(R Z4777 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5344 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u118 118),Z5930,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3619,(R Z6845 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z794 80),(R Z4887 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1859,Z5467,Z1859,Z1859⟩,⟨(R Z2770 u118 118),Z6172,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3833,(R Z7118 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4184 u20 20) u84 84),(R Z7596 u28 28),(R u1 Z36 1)⟩,⟨Z1116,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1116,Z1116⟩,⟨Z2209,(R Z5616 u127 127),Z2209,Z2209⟩,⟨(R Z3120 u128 128),(R Z6506 u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4506,(R Z7844 u104 104),(R u7 Z315 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5268 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2418,Z5775,Z2418,Z2418⟩,⟨Z3437,Z6719,Z3437,Z3437⟩⟩,⟨⟨(R Z545 u107 107),(R Z4805 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1741,(R (R Z5382 u90 90) u107 107),Z1741,Z1741⟩,⟨Z2637,(R Z5992 u28 28),Z2637,Z2637⟩,⟨Z3670,(R Z6876 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5071 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1903 102),(R Z5498 u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2911 120),(R Z6214 u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3874,(R Z7154 u99 99),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4262 u90 90),(R Z7716 u99 99),(R u65 Z69 65)⟩,⟨Z1182,(R (R Z5176 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2255,(R Z5637 u127 127),Z2255,Z2255⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R Z6552 u28 28) u104 104),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4630,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1556,Z5292,Z1556,Z1556⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z5801 u107 107) u127 127),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3524,(R Z6757 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z629 78),(R Z4832 u76 76),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1768,(R (R Z5411 u90 90) u127 127),Z1768,Z1768⟩,⟨Z2680,Z6028,Z2680,Z2680⟩,⟨Z3737,(R Z6896 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5089 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z5525 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),Z6272,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3915,Z7224,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4311 u90 90) u127 127),(R (R Z7753 u28 28) u99 99),(R Z164 u20 20)⟩,⟨(R u121 Z1276 121),(R (R Z5207 u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5676 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3328,(R Z6602 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5320 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z5837 u127 127),Z2560,Z2560⟩,⟨Z3575,(R Z6813 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),(R Z4866 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,Z5435,Z1826,Z1826⟩,⟨Z2729,Z6092,Z2729,Z2729⟩,⟨Z3782,(R Z7018 u99 99),Z3782,Z3782⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5109 u20 20) u84 84) u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2099 57),(R (R Z5557 u93 93) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2964 121),(R Z6382 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4022 u76 76),(R Z7283 u104 104),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u76 76),(R (R Z7357 u28 28) u104 104),(R u1 Z5 1)⟩,⟨Z1044,(R (R Z5115 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z5562 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6400,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4330,(R Z7763 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,Z5214,Z1341,Z1341⟩,⟨Z2304,Z5685,Z2304,Z2304⟩,⟨Z3351,Z6628,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1635 80),(R (R Z5330 u90 90) u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2576,(R Z5846 u127 127),Z2576,Z2576⟩,⟨Z3594,(R Z6822 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4871 u76 76) u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1831,(R Z5442 u127 127),Z1831,Z1831⟩,⟨Z2740,Z6128,Z2740,Z2740⟩,⟨Z3795,(R Z7046 u99 99),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4159 u20 20) u84 84),Z7562,(R u65 Z25 65)⟩,⟨Z1089,(R (R Z5134 u20 20) u84 84),Z1089,Z1089⟩,⟨Z2171,Z5588,Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z6452,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4418 u93 93) u127 127),(R Z7809 u104 104),(R u102 Z286 102)⟩,⟨Z1387,Z5241,Z1387,Z1387⟩,⟨(R u62 Z2354 62),(R Z5759 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,(R Z6684 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z496,(R (R Z4787 u76 76) u90 90),Z496,Z496⟩,⟨(R u65 Z1695 65),(R (R Z5354 u90 90) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z5962,Z2620,Z2620⟩,⟨Z3642,(R Z6856 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5058 u20 20) u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5475 u107 107),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2825,Z6190,Z2825,Z2825⟩,⟨Z3854,(R (R Z7130 u28 28) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4199 u93 93),(R Z7623 u104 104),(R u1 Z41 1)⟩,⟨(R Z1128 u118 118),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2244,(R (R Z5624 u107 107) u127 127),Z2244,Z2244⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6516 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4570,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,(R Z5276 u127 127),Z1461,Z1461⟩,⟨(R (R Z2450 u107 107) u127 127),Z5784,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3447,Z6729,Z3447,Z3447⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4812 u76 76) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u102 Z1750 102),(R Z5391 u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2652,(R Z6002 u99 99),Z2652,Z2652⟩,⟨Z3707,Z6884,Z3707,Z3707⟩⟩,⟨⟨Z859,(R (R (R Z5076 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5509 u93 93),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6228,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨Z3879,(R Z7163 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4275 u90 90),(R (R Z7736 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2260,Z5648,Z2260,Z2260⟩,⟨(R Z3233 u64 64),(R Z6562 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4665,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1568,(R Z5302 u127 127),Z1568,Z1568⟩,⟨(R u57 Z2512 57),Z5817,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R Z6769 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z4841 u76 76),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1788,(R Z5419 u93 93),Z1788,Z1788⟩,⟨Z2695,Z6046,Z2695,Z2695⟩,⟨Z3756,(R Z6910 u99 99),Z3756,Z3756⟩⟩,⟨⟨Z935,(R (R Z5096 u20 20) u84 84),Z935,Z935⟩,⟨(R u71 Z2019 71),(R (R Z5542 u93 93) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6352,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3983 u76 76),(R (R Z7252 u28 28) u104 104),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7494 u99 99),(R u1 Z13 1)⟩,⟨Z1056,(R (R Z5120 u20 20) u84 84),Z1056,Z1056⟩,⟨Z2143,(R Z5567 u93 93),Z2143,Z2143⟩,⟨(R u57 Z3019 57),(R Z6412 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4366 u127 127),(R Z7771 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),Z5220,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,(R Z5692 u127 127),Z2313,Z2313⟩,⟨Z3357,(R Z6638 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1643,(R (R Z5334 u90 90) u93 93),Z1643,Z1643⟩,⟨Z2583,Z5858,Z2583,Z2583⟩,⟨Z3610,Z6836,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R Z4876 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,Z5447,Z1836,Z1836⟩,⟨Z2757,(R Z6144 u99 99),Z2757,Z2757⟩,⟨Z3805,(R Z7085 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4168 u20 20) u84 84),(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨Z1103,(R (R Z5149 u20 20) u84 84),Z1103,Z1103⟩,⟨(R Z2187 u110 110),(R Z5608 u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6468 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),Z4474,(R (R Z7825 u99 99) u104 104),(R u78 Z290 78)⟩,⟨Z1391,(R Z5246 u127 127),Z1391,Z1391⟩,⟨Z2404,Z5764,Z2404,Z2404⟩,⟨Z3424,Z6704,Z3424,Z3424⟩⟩,⟨⟨Z514,(R (R Z4793 u76 76) u90 90),Z514,Z514⟩,⟨Z1720,(R (R Z5362 u90 90) u127 127),Z1720,Z1720⟩,⟨Z2629,Z5974,Z2629,Z2629⟩,⟨Z3649,(R (R Z6864 u99 99) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5063 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u38 38),Z5481,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2850 u56 56),Z6198,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3861,(R Z7134 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4245,(R Z7648 u28 28),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,Z5628,Z2248,Z2248⟩,⟨(R u62 Z3181 62),(R Z6534 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4591 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1472 u30 30),(R (R Z5284 u107 107) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R Z5792 u107 107),Z2454,Z2454⟩,⟨Z3501,(R Z6741 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z615,(R (R Z4818 u76 76) u93 93),Z615,Z615⟩,⟨Z1754,(R Z5397 u90 90),Z1754,Z1754⟩,⟨(R Z2663 u99 99),(R Z6010 u104 104),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3713,Z6889,Z3713,Z3713⟩⟩,⟨⟨Z884,(R (R (R Z5081 u20 20) u84 84) u90 90),Z884,Z884⟩,⟨Z1977,(R Z5515 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6248,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3883,Z7167,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4282 u90 90),(R (R Z7741 u28 28) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2280,Z5665,Z2280,Z2280⟩,⟨Z3318,(R Z6576 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4715,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1585,Z5308,Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z5824,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z6794,Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4847 u76 76),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1819,(R Z5425 u93 93),Z1819,Z1819⟩,⟨(R u120 Z2703 120),Z6060,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3762,(R Z6961 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5546 u93 93),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2957 121),Z6360,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z3994 u76 76) u93 93),(R Z7258 u99 99),(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4138 u20 20) u84 84),(R (R Z7524 u28 28) u99 99),(R u1 Z17 1)⟩,⟨(R (R Z1075 u87 87) u93 93),(R (R Z5125 u20 20) u84 84),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2154,(R Z5573 u93 93),Z2154,Z2154⟩,⟨(R u57 Z3029 57),(R Z6424 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4383 u93 93),(R Z7780 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,(R (R Z5226 u93 93) u107 107),Z1372,Z1372⟩,⟨Z2320,Z5703,Z2320,Z2320⟩,⟨Z3375,(R Z6650 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z4772 u76 76),Z440,Z440⟩,⟨(R Z1654 u128 128),(R Z5340 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2589,Z5898,Z2589,Z2589⟩,⟨Z3615,(R Z6842 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),(R Z4883 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1842,(R Z5464 u107 107),Z1842,Z1842⟩,⟨(R Z2766 u118 118),(R Z6152 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3824,(R Z7097 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4176 u20 20) u84 84),(R Z7593 u28 28),(R u65 Z33 65)⟩,⟨Z1108,(R (R Z5153 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2198,Z5612,Z2198,Z2198⟩,⟨Z3117,Z6492,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z308 7),Z4490,(R Z7829 u99 99),(R u7 Z308 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5253,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2411,Z5770,Z2411,Z2411⟩,⟨Z3430,Z6715,Z3430,Z3430⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4801 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1735 u38 38),(R Z5376 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2633,Z5986,Z2633,Z2633⟩,⟨Z3663,(R Z6868 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5067 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1899 102),Z5488,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2857 120),(R Z6206 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3866,(R Z7147 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4258 u90 90) u93 93),(R Z7693 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,Z5633,Z2252,Z2252⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6544 u28 28) u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4618 u107 107) u127 127),Z334,Z334⟩,⟨Z1553,Z5288,Z1553,Z1553⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5797 u107 107),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3517,Z6746,Z3517,Z3517⟩⟩,⟨⟨(R Z623 u14 14),(R Z4828 u76 76),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1758,(R Z5406 u90 90),Z1758,Z1758⟩,⟨Z2668,Z6018,Z2668,Z2668⟩,⟨Z3722,Z6893,Z3722,Z3722⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z5520 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6260,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3895 u76 76),Z7218,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R Z4306 u90 90),(R (R Z7750 u28 28) u99 99),Z159⟩,⟨(R u57 Z1242 57),(R Z5198 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5672 u107 107),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5315 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),(R Z5831 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z6803,Z3569,Z3569⟩⟩,⟨⟨Z705,(R Z4861 u76 76),Z705,Z705⟩,⟨Z1823,(R (R Z5430 u93 93) u127 127),Z1823,Z1823⟩,⟨(R Z2716 u84 84),Z6078,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3776,(R (R Z6996 u28 28) u104 104),Z3776,Z3776⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2086 57),(R (R Z5551 u93 93) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z6374 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7274 u99 99),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4151 u20 20) u84 84),(R Z7539 u99 99),(R u65 Z21 65)⟩,⟨Z1080,(R (R Z5130 u20 20) u84 84),Z1080,Z1080⟩,⟨Z2161,(R (R Z5580 u93 93) u127 127),Z2161,Z2161⟩,⟨(R u57 Z3033 57),Z6436,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z247,(R Z4392 u93 93),(R Z7799 u99 99),Z247⟩,⟨Z1381,(R Z5233 u93 93),Z1381,Z1381⟩,⟨(R Z2344 u110 110),(R Z5754 u107 107),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3384,Z6672,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z473 78),(R Z4779 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u1 Z1668 1),(R Z5345 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2611 u118 118),Z5942,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3620,(R Z6846 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R Z4888 u76 76) u127 127),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1860,Z5469,Z1860,Z1860⟩,⟨Z2771,Z6178,Z2771,Z2771⟩,⟨Z3835,(R Z7121 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4185 u20 20) u84 84) u127 127),(R (R Z7613 u99 99) u104 104),(R u1 Z37 1)⟩,⟨(R Z1124 u118 118),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2210,(R Z5617 u107 107),Z2210,Z2210⟩,⟨(R Z3123 u128 128),(R Z6508 u99 99),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4510 u127 127),(R Z7846 u104 104),(R u7 Z316 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5269,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2420,Z5777,Z2420,Z2420⟩,⟨Z3439,Z6720,Z3439,Z3439⟩⟩,⟨⟨Z548,(R Z4806 u76 76),Z548,Z548⟩,⟨(R u102 Z1743 102),(R (R Z5383 u90 90) u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2640,Z5994,Z2640,Z2640⟩,⟨Z3689,Z6878,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1905 102),Z5499,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6216 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3875,(R Z7155 u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4263 u90 90),(R Z7723 u104 104),(R u65 Z70 65)⟩,⟨Z1196,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1196,Z1196⟩,⟨Z2256,Z5639,Z2256,Z2256⟩,⟨Z3229,(R Z6554 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z340 7),Z4631,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1557,Z5293,Z1557,Z1557⟩,⟨(R u80 Z2487 80),(R Z5802 u107 107),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3525,(R Z6759 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u78 Z632 78),(R Z4836 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1771,(R Z5413 u90 90),Z1771,Z1771⟩,⟨(R Z2687 u56 56),Z6030,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3738,Z6897,Z3738,Z3738⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5090 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),(R Z5527 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z6276 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3939 u107 107),(R Z7241 u99 99),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4312 u90 90) u127 127),(R (R Z7754 u28 28) u104 104),(R Z166 u20 20)⟩,⟨(R u121 Z1277 121),(R Z5208 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2294 u76 76),(R Z5678 u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3333,Z6614,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5321 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2564,Z5839,Z2564,Z2564⟩,⟨Z3579,Z6814,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4867 u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,Z5436,Z1827,Z1827⟩,⟨Z2731,Z6100,Z2731,Z2731⟩,⟨Z3783,(R Z7020 u99 99),Z3783,Z3783⟩⟩,⟨⟨Z1023,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2965,Z6386,Z2965,Z2965⟩,⟨(R Z4024 u76 76),(R Z7285 u104 104),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4046 u76 76) u127 127),(R Z7379 u99 99),(R u1 Z6 1)⟩,⟨Z1046,(R (R Z5117 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z2131 u107 107),(R Z5564 u93 93),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6404,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4331,(R Z7764 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1352,Z5215,Z1352,Z1352⟩,⟨Z2306,(R Z5686 u127 127),Z2306,Z2306⟩,⟨Z3352,(R Z6632 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1637,Z1637⟩,⟨Z2579,Z5848,Z2579,Z2579⟩,⟨Z3595,Z6825,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4872 u76 76) u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1833,Z5444,Z1833,Z1833⟩,⟨Z2741,(R Z6130 u28 28),Z2741,Z2741⟩,⟨Z3799,(R Z7048 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4162 u20 20) u84 84),(R Z7568 u28 28),(R u65 Z26 65)⟩,⟨(R Z1098 u30 30),(R (R Z5136 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2177,(R Z5589 u107 107),Z2177,Z2177⟩,⟨Z3071,(R Z6454 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4419 u93 93) u127 127),(R Z7810 u104 104),(R u78 Z287 78)⟩,⟨Z1388,Z5242,Z1388,Z1388⟩,⟨(R u62 Z2360 62),(R (R Z5760 u107 107) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,(R Z6688 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z499,(R (R Z4789 u76 76) u90 90),Z499,Z499⟩,⟨(R u65 Z1703 65),(R Z5355 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z5964,Z2623,Z2623⟩,⟨Z3644,(R Z6858 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z811,(R (R (R Z5059 u20 20) u84 84) u93 93),Z811,Z811⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5477 u107 107),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2836,Z6192,Z2836,Z2836⟩,⟨Z3858,(R Z7131 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4206,Z7627,(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z5625,Z2245,Z2245⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6518,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4582,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1469 u30 30),(R Z5277 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2451 u127 127),(R Z5788 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3491,Z6731,Z3491,Z3491⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4813 u76 76) u93 93),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u102 Z1751 102),(R Z5392 u90 90),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2657,(R Z6004 u99 99),Z2657,Z2657⟩,⟨Z3708,Z6885,Z3708,Z3708⟩⟩,⟨⟨Z864,(R (R (R Z5078 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R Z5512 u93 93) u107 107),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2938 57),Z6232,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3880,(R Z7164 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4278 u90 90) u107 107),(R Z7737 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1222,(R (R Z5185 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2261,(R Z5649 u127 127),Z2261,Z2261⟩,⟨(R Z3234 u64 64),(R Z6564 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4670 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1574,Z5303,Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z5819,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z6775,Z3547,Z3547⟩⟩,⟨⟨(R u78 Z683 78),(R Z4842 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1790,(R (R Z5422 u93 93) u107 107),Z1790,Z1790⟩,⟨(R u120 Z2697 120),Z6048,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3758,(R Z6912 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5097 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5543 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z6354,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7253 u28 28),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7508,(R u1 Z14 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5121 u20 20) u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2147,(R Z5568 u93 93),Z2147,Z2147⟩,⟨(R u57 Z3020 57),Z6416,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4374 u93 93),Z7772,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5221 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,Z5696,Z2316,Z2316⟩,⟨Z3359,(R Z6642 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u80 Z1644 80),(R (R Z5335 u90 90) u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2584,(R Z5859 u127 127),Z2584,Z2584⟩,⟨Z3611,(R Z6839 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R Z4877 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,Z5448,Z1837,Z1837⟩,⟨Z2758,Z6148,Z2758,Z2758⟩,⟨Z3806,(R Z7088 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4170 u20 20) u84 84),(R (R Z7590 u28 28) u99 99),(R u65 Z30 65)⟩,⟨Z1104,(R (R Z5150 u20 20) u84 84),Z1104,Z1104⟩,⟨(R Z2188 u110 110),Z5609,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6472,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4478 u107 107),(R (R Z7826 u99 99) u104 104),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1392,Z5248,Z1392,Z1392⟩,⟨Z2407,(R Z5767 u127 127),Z2407,Z2407⟩,⟨Z3425,Z6708,Z3425,Z3425⟩⟩,⟨⟨Z515,(R (R Z4797 u76 76) u90 90),Z515,Z515⟩,⟨Z1726,(R (R Z5373 u90 90) u107 107),Z1726,Z1726⟩,⟨Z2630,Z5976,Z2630,Z2630⟩,⟨Z3651,(R Z6865 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1894 u38 38),Z5482,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2851,Z6200,Z2851,Z2851⟩,⟨Z3862,(R Z7135 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4247,Z7683,(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R (R Z5168 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2249,Z5630,Z2249,Z2249⟩,⟨(R u62 Z3182 62),(R Z6536 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4594 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1541 126),Z5285,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2455,(R Z5794 u107 107),Z2455,Z2455⟩,⟨Z3503,(R Z6743 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z618,(R (R Z4819 u76 76) u93 93),Z618,Z618⟩,⟨(R u102 Z1755 102),(R Z5398 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2664 u99 99),(R Z6012 u104 104),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3715,Z6890,Z3715,Z3715⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5516 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z6252,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3884,(R Z7208 u99 99),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4283 u90 90),(R (R Z7743 u28 28) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5192 u20 20) u84 84) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2282,Z5666,Z2282,Z2282⟩,⟨Z3319,Z6580,Z3319,Z3319⟩⟩,⟨⟨Z387,(R Z4730 u127 127),Z387,Z387⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5309 u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2542 121),(R Z5827 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z6797,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z4848 u76 76) u127 127),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1820,(R Z5426 u93 93),Z1820,Z1820⟩,⟨(R u120 Z2704 120),(R Z6062 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3763,(R Z6964 u99 99),Z3763,Z3763⟩⟩,⟨⟨Z943,(R (R (R Z5102 u20 20) u84 84) u93 93),Z943,Z943⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5547 u93 93),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2958 121),(R Z6362 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z3995 u76 76) u93 93),Z7263,(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4139 u20 20) u84 84),(R (R Z7526 u28 28) u104 104),(R u1 Z18 1)⟩,⟨Z1076,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1076,Z1076⟩,⟨Z2157,(R (R Z5576 u93 93) u127 127),Z2157,Z2157⟩,⟨(R u57 Z3030 57),Z6426,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4386 u93 93) u107 107),(R Z7787 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,(R Z5227 u93 93),Z1373,Z1373⟩,⟨Z2321,(R Z5704 u127 127),Z2321,Z2321⟩,⟨Z3378,(R Z6652 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z456,(R Z4774 u76 76),Z456,Z456⟩,⟨Z1659,(R Z5342 u90 90),Z1659,Z1659⟩,⟨Z2602,Z5906,Z2602,Z2602⟩,⟨Z3616,(R (R Z6843 u28 28) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z4884 u76 76),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1844,Z5465,Z1844,Z1844⟩,⟨(R Z2767 u118 118),Z6160,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3825,(R Z7100 u99 99),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4182 u20 20) u84 84),(R Z7594 u28 28),(R u65 Z34 65)⟩,⟨Z1113,(R (R Z5155 u20 20) u84 84),Z1113,Z1113⟩,⟨Z2204,Z5613,Z2204,Z2204⟩,⟨(R Z3118 u128 128),(R Z6496 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4494,(R Z7830 u99 99),(R u7 Z309 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5256,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2413,Z5772,Z2413,Z2413⟩,⟨Z3433,Z6717,Z3433,Z3433⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4803 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u102 Z1739 102),(R Z5380 u90 90),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2634,Z5988,Z2634,Z2634⟩,⟨Z3665,(R Z6874 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5068 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1900 102),(R Z5493 u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2863,(R Z6208 u99 99),Z2863,Z2863⟩,⟨Z3868,(R Z7152 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4259 u90 90) u93 93),(R (R Z7713 u99 99) u104 104),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,Z5634,Z2253,Z2253⟩,⟨(R u126 Z3199 126),(R Z6548 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4619 u107 107) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,Z5290,Z1554,Z1554⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5798 u107 107),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3519,(R Z6754 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z625,(R (R Z4829 u76 76) u107 107),Z625,Z625⟩,⟨Z1762,(R (R Z5407 u90 90) u127 127),Z1762,Z1762⟩,⟨Z2669,Z6020,Z2669,Z2669⟩,⟨Z3733,(R Z6894 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5522 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6264,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7220 u99 99),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4307 u90 90),(R (R Z7751 u28 28) u99 99),(R Z162 u20 20)⟩,⟨(R u57 Z1245 57),(R (R Z5199 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5673 u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3325,Z6596,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5318 u90 90) u107 107),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2550 121),Z5833,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,(R Z6808 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R Z4862 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,Z5431,Z1824,Z1824⟩,⟨Z2719,Z6080,Z2719,Z2719⟩,⟨Z3778,(R Z6997 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5107 u20 20) u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2089 57),(R (R Z5552 u93 93) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6378,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7275 u99 99),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z7547 u99 99) u104 104),(R u65 Z22 65)⟩,⟨Z1082,(R (R Z5131 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2162,(R Z5582 u93 93),Z2162,Z2162⟩,⟨(R u57 Z3034 57),Z6438,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4399 u93 93),(R Z7800 u99 99),(R Z268 u14 14)⟩,⟨Z1384,(R (R Z5234 u93 93) u127 127),Z1384,Z1384⟩,⟨(R Z2345 u110 110),(R Z5755 u107 107),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3385,(R Z6674 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z484 78),(R Z4780 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u1 Z1672 1),(R Z5346 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u118 118),Z5956,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3632,(R Z6849 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z4893 u76 76) u127 127),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1864,Z5471,Z1864,Z1864⟩,⟨(R u62 Z2777 62),Z6180,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3837,(R Z7123 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4186 u20 20) u84 84) u127 127),(R Z7614 u99 99),(R u1 Z38 1)⟩,⟨(R Z1125 u118 118),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2212,(R Z5618 u107 107),Z2212,Z2212⟩,⟨Z3124,Z6510,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z317 7),(R Z4554 u107 107),Z7849,(R u7 Z317 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5270,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2427,(R Z5778 u127 127),Z2427,Z2427⟩,⟨Z3441,(R Z6721 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z550,(R Z4807 u76 76),Z550,Z550⟩,⟨(R u102 Z1744 102),(R (R Z5384 u90 90) u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2643,Z5996,Z2643,Z2643⟩,⟨Z3690,Z6879,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,(R Z5502 u127 127),Z1923,Z1923⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6218,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3876,(R Z7156 u99 99),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4264 u90 90),Z7728,(R u65 Z71 65)⟩,⟨(R Z1203 u20 20),(R (R Z5178 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2257,(R Z5642 u127 127),Z2257,Z2257⟩,⟨Z3230,(R Z6556 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z341 7),Z4635,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1560,Z5296,Z1560,Z1560⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z5806 u107 107) u127 127),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3530,Z6760,Z3530,Z3530⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4837 u76 76) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1773,(R (R Z5414 u90 90) u127 127),Z1773,Z1773⟩,⟨(R (R Z2689 u20 20) u56 56),Z6032,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3739,Z6898,Z3739,Z3739⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5092 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z5528 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6284,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7243 u104 104),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4314 u93 93),(R (R Z7759 u28 28) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5209,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,(R (R Z5679 u107 107) u127 127),Z2295,Z2295⟩,⟨Z3337,Z6616,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5326 u90 90) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2570,Z5841,Z2570,Z2570⟩,⟨Z3589,Z6815,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4868 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,Z5437,Z1828,Z1828⟩,⟨Z2732,Z6104,Z2732,Z2732⟩,⟨Z3784,(R Z7027 u104 104),Z3784,Z3784⟩⟩,⟨⟨Z1027,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1027,Z1027⟩,⟨(R u121 Z2117 121),(R Z5559 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6390,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4026 u76 76),Z7287,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33432 ok33432)
