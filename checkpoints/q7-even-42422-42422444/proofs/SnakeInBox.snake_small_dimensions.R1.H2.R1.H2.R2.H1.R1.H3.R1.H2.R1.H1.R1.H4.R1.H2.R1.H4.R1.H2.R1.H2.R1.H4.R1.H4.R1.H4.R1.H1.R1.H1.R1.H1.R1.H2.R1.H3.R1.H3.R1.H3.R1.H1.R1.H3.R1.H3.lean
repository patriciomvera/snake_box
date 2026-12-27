import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s27267 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117004867103031372) (lf 90117) (lf 90117)) (node (lf 7046750245) (lf 8486511196778003169364) (lf 7046750245) (lf 7046750245)) (node (lf 42336231399437) (lf 101165002719252) (lf 42336231399437) (lf 42336231399437)) (lf 2039929)) (node (node (lf 900803498022609030) (lf 9371846792941266337816) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452263) (lf 16443179096) (lf 16040452263) (lf 16040452263)) (node (lf 53332287234073) (lf 909817289648668704) (lf 53332287234073) (lf 53332287234073)) (lf 3244315)) (node (node (lf 12013756563) (lf 9150593961442522431532) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 7231889363602151653384) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 7453277332776530870314) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 1279072873855795220) (lf 954865382698156090) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 125907840344261) (lf 76971719786508) (lf 125907840344261) (lf 125907840344261)) (lf 7315693645) (lf 900803497418096664))) (node (node (node (lf 1204359) (lf 123154631311456) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 9150612004428334268512) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 7453223278585886048278) (lf 5436465227) (lf 5436465227)) (lf 2007261)) (node (node (lf 918813498284261508) (lf 8486529178191163850776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550856883) (lf 5682263782215928414216) (lf 12550856883) (lf 12550856883)) (node (lf 6510321741) (lf 111056580591648) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 116558434312324) (lf 837769593363054646) (lf 116558434312324) (lf 116558434312324)) (node (lf 11732412989545260630046) (lf 7305793433487435923464) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 130307497435301) (lf 909831590682116158) (lf 130307497435301) (lf 130307497435301)) (lf 3244383)) (node (node (lf 12819095707) (lf 8412634141893413404744) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 7453277316283856453644) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16040911023) (lf 1035922481624170540))) (node (node (node (lf 4630683653) (lf 1144040758250029158) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 134700107522068) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 909809595080851478) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204243140798)) (node (node (lf 1695883) (lf 7379535393577343860780) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 693629111553441800) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843423) (lf 7453277329477995986980) (lf 1843423) (lf 1843423)) (lf 3424565)) (node (node (lf 1253401) (lf 8265096208204882935862) (lf 1253401) (lf 1253401)) (node (lf 12819341489) (lf 5534689831825006821388) (lf 12819341489) (lf 12819341489)) (node (lf 131407143526567) (lf 104460584681534) (lf 131407143526567) (lf 131407143526567)) (lf 3441003)) (node (node (lf 11476983971) (lf 8486529204579442917448) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 675621313871790100) (lf 48933703852103) (lf 48933703852103)) (lf 1007667) (lf 900822189384204346))) (node (node (node (lf 1122439) (lf 7527091320773662916632) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 1103472078725873686) (lf 4228259887) (lf 4228259887)) (node (lf 16577716423) (lf 828755800259641370) (lf 16577716423) (lf 16577716423)) (lf 3195149)) (node (node (lf 3288604689) (lf 7822338316140471222316) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 7305649318299359805448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018385) (lf 891813892429758502) (lf 53332690018385) (lf 53332690018385)) (lf 3309887)) (node (node (lf 84122707067016) (lf 1116992771199942710) (lf 84122707067016) (lf 84122707067016)) (node (lf 15235342531) (lf 8781316788803793485836) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 6980042832) (lf 7047274569) (lf 7047274569)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 8412724216084984234060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 1071938082556870676) (lf 110514274869385) (lf 110514274869385)) (lf 8523817079) (lf 1026930675263766600)))) (node (node (node (node (lf 155659) (lf 1026937272333533268) (lf 155659) (lf 155659)) (node (lf 3288637449) (lf 8486529211176512684116) (lf 3288637449) (lf 3288637449)) (node (lf 100344237589254090412032012) (lf 891794097059708948) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 206716307161176)) (node (node (lf 352267) (lf 9150503878454858579992) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 16442523728) (lf 11879702701) (lf 11879702701)) (node (lf 12691900403601361141784) (lf 101166478606368) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3391773)) (node (node (lf 204821) (lf 9150611975841031946284) (lf 204821) (lf 204821)) (node (lf 855787295844221082) (lf 828759097586614280) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007363) (lf 7453340383171314171946) (lf 15504007363) (lf 15504007363)) (lf 3260753)) (node (node (lf 1302559) (lf 1008908578226700346) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 828752500785184780) (lf 125908377247941) (lf 125908377247941)) (lf 1941709) (lf 1008889888475185176))) (node (node (node (lf 1335435) (lf 1144037459983581280) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 9371981940512506298464) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 7453250300183650320406) (lf 5302214727) (lf 5302214727)) (lf 1810621)) (node (node (lf 385041) (lf 9371981900930087698456) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 828743704423596040) (lf 12550824083) (lf 12550824083)) (node (lf 761933) (lf 6980042784) (lf 761933) (lf 761933)) (lf 3260715)) (node (node (lf 10256632912558071889926) (lf 8265042165009354391606) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 17114325179) (lf 7453376393276635529224) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 111063023091786) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440993)) (node (node (lf 14966841503) (lf 9371864833728054919240) (lf 14966841503) (lf 14966841503)) (node (lf 13490512067) (lf 101164465717260) (lf 13490512067) (lf 13490512067)) (lf 1144045712428351662) (lf 837769595577647158))) (node (node (node (lf 11074084997) (lf 139647305891946) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511141) (lf 134699301928968) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632368042000) (lf 765696601867157530) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3260675)) (node (node (lf 1433759) (lf 8412553061706957799468) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 7453178234893030866952) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114603743) (lf 101166076330020) (lf 17114603743) (lf 17114603743)) (lf 3359031)) (node (node (lf 18143619768329) (lf 9150539923744552026166) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752224440) (lf 6124985642184786214924) (lf 12752224440) (lf 12752224440)) (node (lf 131407143297191) (lf 107759119499332) (lf 131407143297191) (lf 131407143297191)) (lf 3309935)) (node (node (lf 15235113123) (lf 1035937872572366920) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 828747003763834900) (lf 48933166964745) (lf 48933166964745)) (lf 13651140118577370775602) (lf 1008908580441292858))) (node (node (node (lf 1122313) (lf 8264979098121896673304) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 1103473179177041956) (lf 7449468971) (lf 7449468971)) (node (lf 16510599366) (lf 855785094605422618) (lf 16510599366) (lf 16510599366)) (lf 3211535)) (node (node (lf 11879456909) (lf 918828889097732140) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 6494001586253917896712) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517712) (lf 999900283486847014) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195205)) (node (node (lf 101165338624136) (lf 7822320309438543102010) (lf 101165338624136) (lf 101165338624136)) (node (lf 55530505183301) (lf 6125012663782550487052) (lf 55530505183301) (lf 55530505183301)) (lf 8121032777) (lf 3416479)) (node (node (lf 1368103) (lf 9371954907919625748556) (lf 1368103) (lf 1368103)) (node (lf 13490503816) (lf 7453232284685629177876) (lf 13490503816) (lf 13490503816)) (lf 8523800631) (lf 1117002667811340360)))) (node (node (node (node (lf 548883) (lf 116557561544788) (lf 548883) (lf 548883)) (node (lf 1333122667527847972) (lf 1035944469642133588) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 121509793800333) (lf 81370840432660) (lf 121509793800333) (lf 121509793800333)) (lf 16712106168)) (node (node (lf 1400971) (lf 954846691000483864) (lf 1400971) (lf 1400971)) (node (lf 1450157) (lf 134706147213416) (lf 1450157) (lf 1450157)) (node (lf 14966939803) (lf 104465953177632) (lf 14966939803) (lf 14966939803)) (lf 3522845)) (node (node (lf 696341) (lf 9371981911925203976236) (lf 696341) (lf 696341)) (node (lf 1548475) (lf 891813890416492552) (lf 1548475) (lf 1548475)) (node (lf 57731139018789) (lf 93465468338218) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 6375612447) (lf 9150611983537613340730) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167502018) (lf 738667311682322444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906480301) (lf 837764098019508268))) (node (node (node (lf 1597603) (lf 1117018060974129252) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 9150621013826612281444) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 909828289865531414) (lf 7449862223) (lf 7449862223)) (lf 14093884496544902529118)) (node (node (lf 81605370723245044590002182) (lf 7527091331768779194412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20669939732) (lf 666607517547266056) (lf 20669939732) (lf 20669939732)) (node (lf 15101305045) (lf 7453232293481722200100) (lf 15101305045) (lf 15101305045)) (lf 3457325)) (node (node (lf 10268893331) (lf 9150485880549023481910) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 8781541966586139164680) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616103) (lf 12348883032) (lf 61029942616103) (lf 61029942616103)) (lf 3424613)) (node (node (lf 10625756950164884619280) (lf 954873079279550536) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503777987) (lf 909804095912099852) (lf 15503777987) (lf 15503777987)) (lf 1949872) (lf 1008906381149601846))) (node (node (node (lf 13221601413) (lf 7379472332187444281368) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 1103472078591655956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544200349672429731860) (lf 84668301180954) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3514795)) (node (node (lf 1187857) (lf 7527172396562072010796) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 891787497707929608) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827023) (lf 828755801064947750) (lf 1827023) (lf 1827023)) (lf 3359035)) (node (node (lf 48930482233365) (lf 1008906379203444790) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 7010429357724455305228) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 108857557385286) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3252619)) (node (node (lf 6778363941) (lf 1144024264971468872) (lf 6778363941) (lf 6778363941)) (node (lf 44535120437257) (lf 8781343814799604269076) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 102263910383674))) (node (node (node (lf 79791760533807327459983364) (lf 9371783742546483036184) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 134701180977188) (lf 11879702699) (lf 11879702699)) (node (lf 135254830006422) (lf 7453340374375221149722) (lf 135254830006422) (lf 135254830006422)) (lf 3326223)) (node (node (lf 1543675923) (lf 8412670155297269645356) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 7305658325498614562824) (lf 1531963) (lf 1531963)) (node (lf 15101313244) (lf 7453376409769309945894) (lf 15101313244) (lf 15101313244)) (lf 3227975)) (node (node (lf 12550627475) (lf 900822187169611834) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 7453178237092054122508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 109412288176133265261609034) (lf 3539325)) (node (node (lf 127005875298467) (lf 9371972922318135263308) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 765693307493105684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2040055) (lf 954875280517398604)))) (node (node (node (node (lf 1204357) (lf 1026943869403299936) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1144030862041235540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097464460) (lf 101165136347158) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1007725)) (node (node (lf 5167751181) (lf 8486511163792654336024) (lf 5167751181) (lf 5167751181)) (node (lf 450611) (lf 6272523563778688778248) (lf 450611) (lf 450611)) (node (lf 14765605018) (lf 909831583300042784) (lf 14765605018) (lf 14765605018)) (lf 3277089)) (node (node (lf 954846693886673028) (lf 7379535399074901999670) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148527) (lf 101164197412872) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134550210374361710628) (lf 7453340386469849055280) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3277145)) (node (node (lf 4228112407) (lf 1144016568390074426) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 747674510937079820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13503516619794991923246) (lf 1008900883591462956))) (node (node (node (lf 2483101701) (lf 126450951569419) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292772) (lf 9372063007504822370404) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 855766399552307222) (lf 14966972615) (lf 14966972615)) (lf 140204310388927)) (node (node (lf 1433745) (lf 8486322023603420708908) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 828744803935240200) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701903) (lf 828755800930730020) (lf 69825498701903) (lf 69825498701903)) (lf 3244337)) (node (node (lf 10671546515) (lf 8412634131997808754742) (lf 10671546515) (lf 10671546515)) (node (lf 140200551866551) (lf 74772696924168) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798886) (lf 909831584239665214) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 11208532131) (lf 8486511190180933402696) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 76972793987084) (lf 44535120453701) (lf 44535120453701)) (lf 974931) (lf 1035927979182309430))) (node (node (node (lf 73735) (lf 774702705905336344) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 1103486372243030036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134155184283844) (lf 7453223280784909303834) (lf 134155184283844) (lf 134155184283844)) (lf 3227913)) (node (node (lf 5435957261) (lf 8486403088396713525292) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 6272631650169745866760) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587295) (lf 792724799788285990) (lf 17114587295) (lf 17114587295)) (lf 3522875)) (node (node (lf 84122774184073) (lf 9150611981338590085174) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 666609716033650700) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 111056580640842) (lf 66527500755045) (lf 66527500755045)) (lf 3449251)) (node (node (lf 125905692565667) (lf 8486457149184428113996) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 855765297221861396) (lf 57730333810761) (lf 57730333810761)) (lf 2040053) (lf 954873081494143048))) (node (node (node (lf 684626317392527492) (lf 8412616101106624823320) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452199) (lf 134701315325990) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 909811794104107034) (lf 66526426865737) (lf 66526426865737)) (lf 3293463)) (node (node (lf 10403094675) (lf 9371900847131911159852) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 747672311913824264) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843420) (lf 909818391173873702) (lf 1843420) (lf 1843420)) (lf 3195211)) (node (node (lf 1812111373) (lf 918836585679126586) (lf 1812111373) (lf 1812111373)) (node (lf 117111747289283) (lf 765688905285763084) (lf 117111747289283) (lf 117111747289283)) (lf 1941613) (lf 3441023)) (node (node (lf 1035927981531652230) (lf 1117004865827848268) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 927853687049044106) (lf 882806691967041556) (lf 927853687049044106) (lf 927853687049044106)) (lf 17114783927) (lf 1035940073541779532))))) (node (node (node (node (node (lf 155653) (lf 1144026464867303500) (lf 155653) (lf 155653)) (node (lf 3288653833) (lf 1008922871877861460) (lf 3288653833) (lf 3288653833)) (node (lf 44535388872717) (lf 7453340371076686266388) (lf 44535388872717) (lf 44535388872717)) (lf 66528440295513)) (node (node (lf 1138699) (lf 7822338305145354944536) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 16443179112) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769369) (lf 765703198936973344) (lf 66526963769369) (lf 66526963769369)) (lf 3277083)) (node (node (lf 801725406134829203) (lf 9371954890327439704108) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 105015911211163) (lf 7305676339897124077576) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 792726998811541546) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 1279072873855795212) (lf 9150539925943575281722) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 125908377215173) (lf 76972793528332) (lf 125908377215173) (lf 125908377215173)) (lf 7315693613) (lf 954846692946640920))) (node (node (node (lf 1335431) (lf 1117015861950873696) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 9371972933313251541088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 828753600967917590) (lf 5436465223) (lf 5436465223)) (lf 2007229)) (node (node (lf 7527046280383705464964) (lf 9150611964845915668504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 666607513789169672) (lf 12282388643) (lf 12282388643)) (node (lf 794717) (lf 999910174259494944) (lf 794717) (lf 794717)) (lf 3457321)) (node (node (lf 1237015) (lf 9150422830154240180278) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832476190) (lf 882780299124572168) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1099008066820260036) (lf 108863999836230) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277151)) (node (node (lf 14966579355) (lf 8486421118188385828936) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 792710506137124876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114718415) (lf 94567328989228))) (node (node (node (lf 4630814725) (lf 1144040757645852683) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 1103463281693196296) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 82470352060438) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140203706269886)) (node (node (lf 1302663) (lf 7527109346167288709164) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 6051225685288554807304) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321423) (lf 792723700276658212) (lf 15101321423) (lf 15101321423)) (lf 3473717)) (node (node (lf 18143619768341) (lf 8412670160794827784246) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819308721) (lf 5682263784414951669772) (lf 12819308721) (lf 12819308721)) (node (lf 127008828350631) (lf 891820483728162884) (lf 127008828350631) (lf 127008828350631)) (lf 3457387)) (node (node (lf 12013854883) (lf 1026930673317609544) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 675621314945531924) (lf 57729796874311) (lf 57729796874311)) (lf 811091) (lf 918836587893719098))) (node (node (node (lf 1237127) (lf 9150404799263056248856) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 134700241584150) (lf 7449485359) (lf 7449485359)) (node (lf 14966907031) (lf 7453250302382673575962) (lf 14966907031) (lf 14966907031)) (lf 3244301)) (node (node (lf 5436088337) (lf 8265060173910305767468) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 738665111585325064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018337) (lf 909828290939273254) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)) (node (node (lf 101165338640532) (lf 1144014369366818870) (lf 101165338640532) (lf 101165338640532)) (node (lf 15235375299) (lf 828744804203675660) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 130849266532432) (lf 66527500738633) (lf 66527500738633)) (lf 3219847)) (node (node (lf 125355399856260) (lf 8486511192379956658252) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490503876) (lf 738671708655091732) (lf 13490503876) (lf 13490503876)) (lf 8121147495) (lf 1026930675532202056)))) (node (node (node (node (lf 286731) (lf 1026937272601968724) (lf 286731) (lf 286731)) (node (lf 7046832165) (lf 1026937270387376212) (lf 7046832165) (lf 7046832165)) (node (lf 100344827939109294114947084) (lf 909808493958610964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 206716307046488)) (node (node (lf 614411) (lf 8265096191712208519192) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 16442523736) (lf 11879702701) (lf 11879702701)) (node (lf 103972048137830297449857048) (lf 909820588183601184) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3440925)) (node (node (lf 5704458261) (lf 9371972904725949218860) (lf 5704458261) (lf 5704458261)) (node (lf 855787295844155546) (lf 7453277314084833198088) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007331) (lf 891806191687614506) (lf 15504007331) (lf 15504007331)) (lf 3293521)) (node (node (lf 2214846491) (lf 9150593969139103825978) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 7453223273088327909388) (lf 117111747289221) (lf 117111747289221)) (lf 1941677) (lf 1116976279532273688))) (node (node (node (lf 1597579) (lf 1035953267681312868) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 1117015860944126048) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 765694407004733462) (lf 6375989323) (lf 6375989323)) (lf 134156258083004)) (node (node (lf 385035) (lf 1116976278525526040) (lf 385035) (lf 385035)) (node (lf 837769598262853778) (lf 7305577260705321746440) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843421) (lf 130849266532384) (lf 1843421) (lf 1843421)) (lf 3326251)) (node (node (lf 10256632915856673923078) (lf 8412616117599299239990) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819292335) (lf 891787498379329544) (lf 12819292335) (lf 12819292335)) (node (lf 1099008066820014244) (lf 111063023157322) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490145)) (node (node (lf 999903581552459926) (lf 8265096218100487585864) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13893181639) (lf 101164465848332) (lf 13893181639) (lf 13893181639)) (lf 1949932) (lf 900819990092513334))) (node (node (node (lf 13221568645) (lf 1144050653854679160) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 134699302060040) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 101165404782618) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 1695903) (lf 837764095804915756) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 765686706262507528) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321375) (lf 101166076461092) (lf 15101321375) (lf 15101321375)) (lf 3408183)) (node (node (lf 48930482233367) (lf 9371900852629469298742) (lf 48930482233367) (lf 48930482233367)) (node (lf 12752224432) (lf 6272559594774731063308) (lf 12752224432) (lf 12752224432)) (node (lf 135805189808295) (lf 107759119564868) (lf 135805189808295) (lf 135805189808295)) (lf 3342703)) (node (node (lf 1351717) (lf 9150620998433449492552) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 7010456383720266088468) (lf 57729259986953) (lf 57729259986953)) (lf 2023669) (lf 1026922978950807610))) (node (node (node (lf 1677860873) (lf 8412553050711841521688) (lf 1677860873) (lf 1677860873)) (node (lf 4228243495) (lf 134702523777060) (lf 4228243495) (lf 4228243495)) (node (lf 14899789974) (lf 909828290133966874) (lf 14899789974) (lf 14899789974)) (lf 3244303)) (node (node (lf 11879456905) (lf 9150503889449974857772) (lf 11879456905) (lf 11879456905)) (node (lf 136901614297241) (lf 828753600028393480) (lf 136901614297241) (lf 136901614297241)) (node (lf 12986944728738600517664) (lf 101166210678822) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227973)) (node (node (lf 1269787) (lf 8265042167208377647162) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 6272586616372495335436) (lf 55531042054213) (lf 55531042054213)) (lf 61030211084331) (lf 3441021)) (node (node (lf 3691372583) (lf 8486529206778466173004) (lf 3691372583) (lf 3691372583)) (node (lf 13490487432) (lf 747678908983590932) (lf 13490487432) (lf 13490487432)) (lf 7986798647) (lf 1117002668079775816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009264881107028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667527847944) (lf 9150621005030519259220) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1062970472097464516) (lf 81370840498196) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1040507)) (node (node (lf 1663115) (lf 9150539907251877609496) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 5460866824533992112136) (lf 11879686289) (lf 11879686289)) (node (lf 14899970250) (lf 111063023042592) (lf 14899970250) (lf 14899970250)) (lf 3178785)) (node (node (lf 117108257235091) (lf 1116987273641803820) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685107373) (lf 909828288926007304) (lf 12685107373) (lf 12685107373)) (node (lf 59930162274341) (lf 93465468403754) (lf 59930162274341) (lf 59930162274341)) (lf 3490133)) (node (node (lf 2080595991) (lf 9371972912422530613306) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 6272640659568023879692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1957999) (lf 900814492534374444))) (node (node (node (lf 7158066364012550996100) (lf 1117018061242564708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 9371981942711529554020) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 101165136805910) (lf 13893198023) (lf 13893198023)) (lf 14093884496544902529086)) (node (node (lf 1187979) (lf 7822239236948668891180) (lf 1187979) (lf 1187979)) (node (lf 169328146415636) (lf 666607518621007880) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101305037) (lf 747687704002871332) (lf 15101305037) (lf 15101305037)) (lf 3522861)) (node (node (lf 100615985504407) (lf 9371846809433940754486) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325151) (lf 909801896888844296) (lf 17114325151) (lf 17114325151)) (node (lf 57731273252903) (lf 130854232637544) (lf 57731273252903) (lf 57731273252903)) (lf 3457381)) (node (node (lf 1335331) (lf 9150539933640156676168) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 909804097522712588) (lf 15503843527) (lf 15503843527)) (lf 1933488) (lf 1008906381418037302))) (node (node (node (lf 11074183301) (lf 7527046284777389129752) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 738671711003901972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544200348022960848916) (lf 84669374922778) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3547567)) (node (node (lf 1140957193) (lf 7822320301741961707564) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 909801896485847048) (lf 105015642841239) (lf 105015642841239)) (node (lf 2089183) (lf 7453250308979743342630) (lf 2089183) (lf 2089183)) (lf 3391803)) (node (node (lf 48929945329673) (lf 9150593966940080570422) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 7231790286609372577804) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 108858631127110) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375481)) (node (node (lf 303109) (lf 9372062992111659581512) (lf 303109) (lf 303109)) (node (lf 57730333745221) (lf 747678904554356756) (lf 57730333745221) (lf 57730333745221)) (lf 2023603) (lf 1116994971498381370))) (node (node (node (lf 84122371432581) (lf 7527172385566955733016) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702695) (lf 134701181108260) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332425) (lf 891797395594592282) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 1812111379) (lf 8486457131592242069548) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 7453232278088559411208) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101313244) (lf 909818389563260966) (lf 15101313244) (lf 15101313244)) (lf 3260743)) (node (node (lf 837756402512576650) (lf 9150485882748046737466) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115943860034904068) (lf 693631314334793740) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 109412288176133265261609002) (lf 3359103)) (node (node (lf 819750800901554310) (lf 1035940071595622476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094859710474) (lf 7453277320681902964756) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16712130743) (lf 1008918475777507404)))) (node (node (node (node (lf 1335429) (lf 1035951068658057312) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 9372062998708729348180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 909809593067241494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 893021)) (node (node (lf 81000834017446539126980612) (lf 1008889886529028120) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 483379) (lf 6493884492663606050824) (lf 483379) (lf 483379)) (node (lf 14899822746) (lf 104460584468512) (lf 14899822746) (lf 14899822746)) (lf 3326241)) (node (node (lf 116558434312338) (lf 7822257256844736544822) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576148511) (lf 1071957875511640072) (lf 34638576148511) (lf 34638576148511)) (node (lf 13134568224772871192612) (lf 891809490222497840) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3342681)) (node (node (lf 6375596055) (lf 9372062984415078187066) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 828755799320117260) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13503584176538181550126) (lf 1008900883859898412))) (node (node (node (lf 4630585349) (lf 126453166194790) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292748) (lf 1117019159479009382) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714439) (lf 891795196571336726) (lf 16040714439) (lf 16040714439)) (lf 140203773386943)) (node (node (lf 1695889) (lf 819749697295401004) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 7305586267904576503816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1576312652513787934) (lf 7453250307880231714852) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3309873)) (node (node (lf 12282159251) (lf 8486421108292781178934) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833775) (lf 74773770665992) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214755541699262988326) (lf 8191264200311683235902) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539303)) (node (node (lf 11476967587) (lf 1008916274808094792) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 675621310113693716) (lf 48933166964805) (lf 48933166964805)) (lf 974899) (lf 100064887128118))) (node (node (node (lf 188423) (lf 9150359763266782461976) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 1103490770289606676) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 6272640667264605274138) (lf 134155184283796) (lf 134155184283796)) (lf 3260681)) (node (node (lf 2214731785) (lf 900814490588217388) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 6493992579054663139336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587343) (lf 792724800862027814) (lf 17114587343) (lf 17114587343)) (lf 3211583)) (node (node (lf 101715094462613) (lf 9371972910223507357750) (lf 101715094462613) (lf 101715094462613)) (node (lf 13624713411) (lf 666609716570521612) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 111057654382666) (lf 7047274597) (lf 7047274597)) (lf 3473785)) (node (node (lf 125905692565637) (lf 954875278302806092) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 909808493555613716) (lf 48933703852041) (lf 48933703852041)) (lf 2007269) (lf 1008916274136809479))) (node (node (node (lf 7379382255801213173892) (lf 8486403077401597247512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819226795) (lf 1103512761730449446) (lf 12819226795) (lf 12819226795)) (node (lf 48933972287513) (lf 84669375381530) (lf 48933972287513) (lf 48933972287513)) (lf 3326231)) (node (node (lf 12013707411) (lf 8412724198492798189612) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 8781397851398063046664) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 8781559997477323096102) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 6241345549) (lf 9150503897146556252218) (lf 6241345549) (lf 6241345549)) (node (lf 125907840311491) (lf 101164465258508) (lf 125907840311491) (lf 125907840311491)) (lf 7315742821) (lf 3473791)) (node (node (lf 8486322024707295297670) (lf 1144026463994724428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 891813891221798932) (lf 1679437) (lf 1679437)) (lf 2023655) (lf 1035940071326973963))))) (node (node (node (node (node (lf 286725) (lf 1008922873824018516) (lf 286725) (lf 286725)) (node (lf 7046832167) (lf 9150593983432754987092) (lf 7046832167) (lf 7046832167)) (node (lf 59928551661581) (lf 855765300040679444) (lf 59928551661581) (lf 59928551661581)) (lf 1693419988264484952)) (node (node (lf 106507) (lf 8412634115505134338072) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 134702925938750) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 101166210138144) (lf 66526426767385) (lf 66526426767385)) (lf 3293467)) (node (node (lf 1220629) (lf 8486529189186280128556) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 7453250292487068925960) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789635) (lf 909828291207708714) (lf 15369789635) (lf 15369789635)) (lf 3211601)) (node (node (lf 1279072873453092876) (lf 8412724206189379584058) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111478853765) (lf 6125057699778824273932) (lf 117111478853765) (lf 117111478853765)) (lf 7315497005) (lf 954846693215076376))) (node (node (node (lf 1597575) (lf 1117015862219309152) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 1035951066711900256) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 7453232285785140805654) (lf 6376005711) (lf 6376005711)) (lf 1941725)) (node (node (lf 918828891648401546) (lf 9371972893730832941080) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388627) (lf 6124985639985762959368) (lf 12282388627) (lf 12282388627)) (node (lf 6241820749) (lf 111057654333472) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 84022336846697872777953286) (lf 7527172402059630149686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325111) (lf 882780299661443080) (lf 12819325111) (lf 12819325111)) (node (lf 1099008066820260004) (lf 108864000032838) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3318163)) (node (node (lf 12819095703) (lf 918844282260521032) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106405347334) (lf 855785093665898508) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 17114718383) (lf 1116987274916986924))) (node (node (node (lf 9463472261) (lf 1144040758518464614) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 1103472077786349576) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 82470352125974) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1148553160883421374)) (node (node (lf 1433735) (lf 7822257251347178405932) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 6125012661583527231496) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114603743) (lf 792723701350400036) (lf 17114603743) (lf 17114603743)) (lf 3506485)) (node (node (lf 13745439023113) (lf 8486457137089800208438) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685090993) (lf 666609712812425228) (lf 12685090993) (lf 12685090993)) (node (lf 135805726941383) (lf 891820484265033796) (lf 135805726941383) (lf 135805726941383)) (lf 3539307)) (node (node (lf 15235080355) (lf 9150611991234194735176) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 6125012668180596998164) (lf 44535120453641) (lf 44535120453641)) (lf 811059) (lf 954865384912748602))) (node (node (node (lf 1368199) (lf 7527109335172172431384) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 134701180551200) (lf 3154468903) (lf 3154468903)) (node (lf 16577716375) (lf 765696606027989018) (lf 16577716375) (lf 16577716375)) (lf 3326221)) (node (node (lf 5436219409) (lf 8412634126500250615852) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 738665112659066888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332689952801) (lf 101166210482214) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 828746454143238280) (lf 9372062982216054931510) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 7453160222693544607756) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 130849266532440) (lf 8121032805) (lf 8121032805)) (lf 3375485)) (node (node (lf 1026915284114751620) (lf 1008918473831350348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514207752328) (lf 6494001592850987663380) (lf 110514207752328) (lf 110514207752328)) (lf 8121147447) (lf 1035937874518523976)))) (node (node (node (node (lf 548875) (lf 1035944469373550603) (lf 548875) (lf 548875)) (node (lf 7046733833) (lf 9150611997831264501844) (lf 7046733833) (lf 7046733833)) (node (lf 100344827939107644646129676) (lf 8191264177221939052564) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16712122612)) (node (node (lf 1155211) (lf 8412670144302153367576) (lf 1155211) (lf 1155211)) (node (lf 1450159) (lf 8255242328) (lf 1450159) (lf 1450159)) (node (lf 14967087259) (lf 909823886718533664) (lf 14967087259) (lf 14967087259)) (lf 3473693)) (node (node (lf 5704458261) (lf 1035922479409578028) (lf 5704458261) (lf 5704458261)) (node (lf 846779546229620890) (lf 792708307113869320) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1035953273856082082) (lf 909820589123387434) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342673)) (node (node (lf 2214846487) (lf 9371954898024021098554) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 738667310608580620) (lf 125907840311429) (lf 125907840311429)) (lf 15906676941) (lf 1143997877296545816))) (node (node (node (lf 1335443) (lf 1035953265466703883) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1144037459111002208) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7453277321781414592534) (lf 6375989319) (lf 6375989319)) (lf 2089087)) (node (node (lf 385055) (lf 6863008545114027376684) (lf 385055) (lf 385055)) (node (lf 3422855189) (lf 7453151213295266594824) (lf 3422855189) (lf 3422855189)) (node (lf 1810645) (lf 6494001601647080685604) (lf 1810645) (lf 1810645)) (lf 3391789)) (node (node (lf 10256632915856606773254) (lf 8486403093894271664182) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292319) (lf 891787498916200456) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 111063023288394) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 2214797329) (lf 8412670170690432434248) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 7453340366678639755276) (lf 127007486189767) (lf 127007486189767)) (lf 15973843120) (lf 918834388602028086))) (node (node (node (lf 10000375941) (lf 1144050654123114616) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 1103463281961631756) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 855768595756744730) (lf 48933972254741) (lf 48933972254741)) (lf 3350935)) (node (node (lf 1695919) (lf 9150422824656682041388) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 792708304429383688) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862863) (lf 909817291662245924) (lf 140202833862863) (lf 140202833862863)) (lf 3424567)) (node (node (lf 48929945346057) (lf 8412724203990356328502) (lf 48929945346057) (lf 48929945346057)) (node (lf 12752191664) (lf 6493920523659648335884) (lf 12752191664) (lf 12752191664)) (node (lf 1108016365720846534) (lf 909835983359918150) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023)) (node (node (lf 303139) (lf 9371981927318366765128) (lf 303139) (lf 303139)) (node (lf 48933703852101) (lf 7453178241490100633620) (lf 48933703852101) (lf 48933703852101)) (lf 2007267) (lf 1035930175722176523))) (node (node (node (lf 4899086345) (lf 837753100688637976) (lf 4899086345) (lf 4899086345)) (node (lf 7449468967) (lf 101166076616740) (lf 7449468967) (lf 7449468967)) (node (lf 16510599318) (lf 101165405241370) (lf 16510599318) (lf 16510599318)) (lf 3260687)) (node (node (lf 96766755176584) (lf 9371864818334892130348) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622809) (lf 7010510420318724866056) (lf 16711622809) (lf 16711622809)) (node (lf 12986944728738600452128) (lf 1071957877524906022) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162439)) (node (node (lf 10404224882845061103626) (lf 8412616119798322495546) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55531042086981) (lf 828747003226963980) (lf 55531042086981) (lf 55531042086981)) (lf 59930564976683) (lf 3473789)) (node (node (lf 6912663591) (lf 1026932872340865100) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 7453250299084138692628) (lf 1663051) (lf 1663051)) (lf 17114800375) (lf 1144024265575612488)))) (node (node (node (node (lf 1106053) (lf 1117009265149542484) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 9371981933915436531796) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 7453178242589612261398) (lf 990904631520952460) (lf 990904631520952460)) (lf 1007723)) (node (node (lf 1155085) (lf 9371900836136794882072) (lf 1155085) (lf 1155085)) (node (lf 1450129) (lf 5682227753418909384712) (lf 1450129) (lf 1450129)) (node (lf 14899970202) (lf 12348751904) (lf 14899970202) (lf 14899970202)) (lf 3211553)) (node (node (lf 117108257235077) (lf 1144008871808679980) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548461) (lf 101164197216264) (lf 1548461) (lf 1548461)) (node (lf 13134568226422340206660) (lf 909828291610361904) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3539285)) (node (node (lf 4228112411) (lf 9150620990736868098106) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 828753600296828940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438324327) (lf 918828887084204043))) (node (node (node (lf 872488965) (lf 1144039658738401380) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 1117018059967381604) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 101165136936982) (lf 14966972619) (lf 14966972619)) (lf 14093884496544902398014)) (node (node (lf 1187975) (lf 8264961094718503436332) (lf 1187975) (lf 1187975)) (node (lf 20669825044) (lf 675614713043927048) (lf 20669825044) (lf 20669825044)) (node (lf 14832804045) (lf 747687705076613156) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 10671562903) (lf 7822338321638029361206) (lf 10671562903) (lf 10671562903)) (node (lf 105015911309487) (lf 8191264170624869285896) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808136231) (lf 891817186803892286) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 2885984291) (lf 9371900862525073948744) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 8781559983183671934988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1007735) (lf 1026920779659116598))) (node (node (node (lf 13221666949) (lf 7822194189957278826520) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 1103473178103300116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544200349672429617172) (lf 6272631660065350516762) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3383707)) (node (node (lf 2214731789) (lf 8265042159511796252716) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 74772696530952) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826975) (lf 828759099599880230) (lf 1826975) (lf 1826975)) (lf 3440955)) (node (node (lf 48930482233353) (lf 8486529194683838267446) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 7305577262904345001996) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 108858631192646) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408249)) (node (node (lf 827429) (lf 8265096220299510841420) (lf 827429) (lf 827429)) (node (lf 48933166948361) (lf 765693303332274196) (lf 48933166948361) (lf 48933166948361)) (lf 1859763) (lf 918844284206678088))) (node (node (node (lf 110510650499205) (lf 7822320290746845429784) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819243183) (lf 134702523793446) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 909811792493494298) (lf 66526963769429) (lf 66526963769429)) (lf 3227927)) (node (node (lf 1812127763) (lf 954857686116761644) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 747672310840082440) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101313244) (lf 909818390100131878) (lf 15101313244) (lf 15101313244)) (lf 3342663)) (node (node (lf 2214813717) (lf 9371846811632964010042) (lf 2214813717) (lf 2214813717)) (node (lf 117111478853827) (lf 693631315408535564) (lf 117111478853827) (lf 117111478853827)) (lf 109412288176133265261412394) (lf 3383707)) (node (node (lf 1035923583015338118) (lf 9150621000632472748108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 792714904183635988) (lf 13893214411) (lf 13893214411)) (lf 17114783975) (lf 1008918476045942860)))) (node (node (node (node (lf 1597573) (lf 1035951066443415563) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 8486529217773582450784) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062970472097415308) (lf 82469277925398) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 208915397443676)) (node (node (lf 112711552868493) (lf 9150593950447406153752) (lf 112711552868493) (lf 112711552868493)) (node (lf 417811) (lf 7453115184498247565320) (lf 417811) (lf 417811)) (node (lf 1810525) (lf 108858631045152) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 954846693886673028) (lf 8264979114614571089974) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 7453340364479616499720) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134568226422339960868) (lf 909823888732012592) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3162463)) (node (node (lf 6375858207) (lf 7822338331533634011208) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 7453250294686092181516) (lf 1630279) (lf 1630279)) (lf 17114718439) (lf 1026915282100977708))) (node (node (node (lf 2483134469) (lf 1117019159478976523) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 1144040757645885542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 909809593470238742) (lf 16040845519) (lf 16040845519)) (lf 140204243271902)) (node (node (lf 1302667) (lf 9150404810258172526636) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 7453160220494521352200) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913288357932668928030) (lf 765702102512386084) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3375413)) (node (node (lf 12282224791) (lf 918834386655871030) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 1071931485487497224) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563847118569510) (lf 909831585313407038) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3359083)) (node (node (lf 12013838499) (lf 9150593976835685220424) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 828744804740546580) (lf 57729259987013) (lf 57729259987013)) (lf 1007715) (lf 1116992772206690358))) (node (node (node (lf 319495) (lf 6863008534118911098904) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 1103503964429336596) (lf 3288719403) (lf 3288719403)) (node (lf 134154714382484) (lf 828753601236353050) (lf 134154714382484) (lf 134154714382484)) (lf 3326217)) (node (node (lf 3288473609) (lf 9150485875051465343020) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 828752500516749320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587295) (lf 855785095410728998) (lf 17114587295) (lf 17114587295)) (lf 3244351)) (node (node (lf 101715094462601) (lf 9150620988537844842550) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235326147) (lf 8191020978444014092300) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 999910174259609674) (lf 66527500755017) (lf 66527500755017)) (lf 3506553)) (node (node (lf 94569074278532) (lf 9150539935839179931724) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874249) (lf 81369766297620) (lf 57729796874249) (lf 57729796874249)) (lf 2007253) (lf 1008916276754251848))) (node (node (node (lf 900799099506311300) (lf 900803495471939608) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 134702523826218) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 765702099425329184) (lf 66526426865689) (lf 66526426865689)) (lf 3490073)) (node (node (lf 10403111059) (lf 8486511174787770613804) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 828755799051681800) (lf 103916399648923) (lf 103916399648923)) (node (lf 6913040483) (lf 91266445148198) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 2214764557) (lf 8265096210403906191418) (lf 2214764557) (lf 2214764557)) (node (lf 125908377182403) (lf 855760899175350284) (lf 125908377182403) (lf 125908377182403)) (lf 7315742797) (lf 819738704125280280)) (node (node (lf 3288653861) (lf 9372062994310682837068) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921925) (lf 909828289731313684) (lf 44535388921925) (lf 44535388921925)) (lf 16577781943) (lf 112159515033676))))) (node (node (node (node (node (lf 548869) (lf 1008922874092453972) (lf 548869) (lf 548869)) (node (lf 7046750217) (lf 9371954912317672259668) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939109294114947140) (lf 891794095985967124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 206716307161192)) (node (node (lf 221195) (lf 8486421091800106762264) (lf 221195) (lf 221195)) (node (lf 1369121227842879504) (lf 134703462809670) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12691792317210304249880) (lf 909818389160312864) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326235)) (node (node (lf 172051) (lf 1026915280154820652) (lf 172051) (lf 172051)) (node (lf 855787295844221098) (lf 765686708812726280) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789603) (lf 101166479114282) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 1279072873855746060) (lf 8486511182484352008250) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 125907571875973) (lf 6272631652368769122316) (lf 125907571875973) (lf 125907571875973)) (lf 1941733) (lf 1008889885857349639))) (node (node (node (lf 1204363) (lf 1144037459715145824) (lf 1204363) (lf 1204363)) (node (lf 837765199746654346) (lf 9150621011627589025888) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 828755799991205910) (lf 7449747535) (lf 7449747535)) (lf 1941693)) (node (node (lf 918828891447050372) (lf 9150620972045170425880) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 6493920521460625080328) (lf 12550824099) (lf 12550824099)) (node (lf 761941) (lf 6979977248) (lf 761941) (lf 761941)) (lf 3244331)) (node (node (lf 10256524826167014998022) (lf 7822320307239519846454) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325103) (lf 882780300735184904) (lf 12819325103) (lf 12819325103)) (node (lf 1099004218327990436) (lf 1071965575314260038) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342687)) (node (node (lf 14966579351) (lf 9150503904843137646664) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 909828289194442764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203773452495) (lf 1144008872681259052))) (node (node (node (lf 10000343173) (lf 136348770959466) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059277) (lf 134702523547656) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 747682203089240090) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3252619)) (node (node (lf 1695879) (lf 8264979109117012951084) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 6493947543058389352456) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321423) (lf 909828290805055524) (lf 15101321423) (lf 15101321423)) (lf 3522869)) (node (node (lf 48929945346069) (lf 954863183674900534) (lf 48929945346069) (lf 48929945346069)) (node (lf 104466222612656) (lf 6051198665889813790732) (lf 104466222612656) (lf 104466222612656)) (node (lf 135805726941351) (lf 107758045757508) (lf 135805726941351) (lf 135805726941351)) (lf 3285391)) (node (node (lf 12013887651) (lf 9371972920119112007752) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 6272586620770541846548) (lf 57730333745223) (lf 57730333745223)) (lf 679987) (lf 1008908580172857402))) (node (node (node (lf 1630343) (lf 7822257240352062128152) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 16442523680) (lf 4228243499) (lf 4228243499)) (node (lf 16577519767) (lf 7453277323980437848090) (lf 16577519767) (lf 16577519767)) (lf 3162383)) (node (node (lf 9731940489) (lf 8486421102795223040044) (lf 9731940489) (lf 9731940489)) (node (lf 12416639129) (lf 6272640657369000624136) (lf 12416639129) (lf 12416639129)) (node (lf 53332287299617) (lf 101166210547750) (lf 53332287299617) (lf 53332287299617)) (lf 3178821)) (node (node (lf 101165338640520) (lf 7527172404258653405242) (lf 101165338640520) (lf 101165338640520)) (node (lf 46734412161093) (lf 675616916899020812) (lf 46734412161093) (lf 46734412161093)) (lf 7047258185) (lf 3391869)) (node (node (lf 125355869642884) (lf 9150593979034708475980) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514207752328) (lf 828753600833699860) (lf 110514207752328) (lf 110514207752328)) (lf 8523800679) (lf 1035937872303685643)))) (node (node (node (node (lf 286739) (lf 1035944471856726100) (lf 286739) (lf 286739)) (node (lf 7046832137) (lf 9371972926716181774420) (lf 7046832137) (lf 7046832137)) (node (lf 112713566560397) (lf 909808495569223700) (lf 112713566560397) (lf 112713566560397)) (lf 136905708437688)) (node (node (lf 1269899) (lf 8486457120597125791768) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 134705073422430) (lf 11879686289) (lf 11879686289)) (node (lf 14832722075) (lf 96764002959392) (lf 14832722075) (lf 14832722075)) (lf 3490077)) (node (node (lf 172037) (lf 9150620983040286703660) (lf 172037) (lf 172037)) (node (lf 855786745484361882) (lf 792708308187611144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 909820590197129258) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 4228128799) (lf 1026922976736215098) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 8191093036038052151308) (lf 125908377182341) (lf 125908377182341)) (lf 15906676909) (lf 819749699509993516))) (node (node (node (lf 1597587) (lf 125353654567012) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 9372063005305799114848) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 792716004769005590) (lf 7449731143) (lf 7449731143)) (lf 69826438225983)) (node (node (lf 647215) (lf 7379517379178834346028) (lf 647215) (lf 647215)) (node (lf 20669939748) (lf 666607517010395144) (lf 20669939748) (lf 20669939748)) (node (lf 1810637) (lf 828753601907441700) (lf 1810637) (lf 1810637)) (lf 3440941)) (node (node (lf 100615582834835) (lf 900819988146356278) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325175) (lf 891787499989942280) (lf 17114325175) (lf 17114325175)) (node (lf 61029942616135) (lf 12348883024) (lf 61029942616135) (lf 61029942616135)) (lf 3391845)) (node (node (lf 6509830169) (lf 8486457146985404858440) (lf 6509830169) (lf 6509830169)) (node (lf 15503794375) (lf 891789699013197836) (lf 15503794375) (lf 15503794375)) (lf 15973843120) (lf 954863185889493046))) (node (node (node (lf 11074117765) (lf 6862963498122637312024) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 134699570495500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544200349672429731908) (lf 909811792090497050) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3449251)) (node (node (lf 7600842271574581133446) (lf 9371783753541599313964) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 101164196823048) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862815) (lf 90166933520420) (lf 140202833862815) (lf 140202833862815)) (lf 3522871)) (node (node (lf 18143619751945) (lf 8486511180285328752694) (lf 18143619751945) (lf 18143619751945)) (node (lf 12617973936) (lf 828743704692031500) (lf 12617973936) (lf 12617973936)) (node (lf 1108016365720846502) (lf 8781560015069509140550) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859)) (node (node (lf 368677) (lf 1117002666804592712) (lf 368677) (lf 368677)) (node (lf 57729796874309) (lf 693635712381304852) (lf 57729796874309) (lf 57729796874309)) (lf 2007219) (lf 1035930178205564986))) (node (node (node (lf 4899151881) (lf 9150422813661565763608) (lf 4899151881) (lf 4899151881)) (node (lf 7449600047) (lf 134701180911652) (lf 7449600047) (lf 7449600047)) (node (lf 16510402710) (lf 101165405372442) (lf 16510402710) (lf 16510402710)) (lf 3293455)) (node (node (lf 1204243) (lf 8265096202707324796972) (lf 1204243) (lf 1204243)) (node (lf 136351858475160) (lf 7231871349203642138632) (lf 136351858475160) (lf 136351858475160)) (node (lf 12986944727638820388896) (lf 7453340380972290916390) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211591)) (node (node (lf 12550660251) (lf 8486403096093294919738) (lf 12550660251) (lf 12550660251)) (node (lf 97926090784102505085681668) (lf 7010456379322219577356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61030076604459) (lf 3506557)) (node (node (lf 88859811120685952352403462) (lf 9150611993433217990732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 765693306419363860) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16712130791) (lf 1144024265844047944)))) (node (node (node (node (lf 1138821) (lf 1144030862913814612) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 1117009263874359380) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 693636812966674454) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1007675)) (node (node (lf 3020038157) (lf 8412724187497681911832) (lf 3020038157) (lf 3020038157)) (node (lf 1466419) (lf 630578716770140168) (lf 1466419) (lf 1466419)) (node (lf 122060556288154) (lf 12348882976) (lf 122060556288154) (lf 122060556288154)) (lf 3244321)) (node (node (lf 83572884127876) (lf 9372062976718496792620) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 101164197281800) (lf 1564735) (lf 1564735)) (node (lf 13134568226422340206628) (lf 101166881767472) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3227993)) (node (node (lf 6375596059) (lf 1116994970223198266) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 7453232280287582666764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826438291503) (lf 954857688331354156))) (node (node (node (lf 1409359877) (lf 1144039659006836836) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1144039658134257764) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 7453340372176197894166) (lf 16040714443) (lf 16040714443)) (lf 140204310388959)) (node (node (lf 1302673) (lf 8412535047308448284716) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 6124994647185017716744) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 8781397866791225835556) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 12282175639) (lf 8265060179407863906358) (lf 12282175639) (lf 12282175639)) (node (lf 105015911309471) (lf 909801898499457032) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563847118798918) (lf 909831583702794302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539301)) (node (node (lf 2886000675) (lf 8412724213885960978504) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 76972793921548) (lf 1646665) (lf 1646665)) (lf 974947) (lf 1035927978913873974))) (node (node (node (lf 13221798021) (lf 8412490000317058220056) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 134702523645972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510330671253) (lf 828752501724708890) (lf 121510330671253) (lf 121510330671253)) (lf 3178761)) (node (node (lf 3288473613) (lf 8412616112101741101100) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 6125057697579801018376) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587343) (lf 7453277330577507614758) (lf 17114587343) (lf 17114587343)) (lf 3473723)) (node (node (lf 10330573015638421438472) (lf 1026920777712959542) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033746499) (lf 7453151215494289850380) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 1071965570348154950) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 6778363941) (lf 8412670172889455689804) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 101165002129428) (lf 57729259970569) (lf 57729259970569)) (lf 135256306630834) (lf 954873081225707592))) (node (node (node (lf 110511187435657) (lf 8265042148516679974936) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468655) (lf 101166210834470) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 909811793030365210) (lf 53332287332377) (lf 53332287332377)) (lf 3277079)) (node (node (lf 10134659219) (lf 9150539918246993887276) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 8191102041038283653128) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843422) (lf 8191264187117543702566) (lf 1843422) (lf 1843422)) (lf 3162443)) (node (node (lf 2214813709) (lf 8265060181606887161914) (lf 2214813709) (lf 2214813709)) (node (lf 125907571876035) (lf 747674506507845644) (lf 125907571876035) (lf 125907571876035)) (lf 109412288167125515646877738) (lf 3408255)) (node (node (lf 1035927981061849222) (lf 9371981929517390020684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 792714905257377812) (lf 13758980291) (lf 13758980291)) (lf 2089207) (lf 1026932874287022156)))) (node (node (node (node (lf 1138823) (lf 123154362876000) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 1026943867457142880) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 82470351667222) (lf 1695823) (lf 1695823)) (lf 2007277)) (node (node (lf 774698310208405636) (lf 9371954879332323426328) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 5534689829625983565832) (lf 3959873587) (lf 3959873587)) (node (lf 6510321749) (lf 111056043720736) (lf 6510321749) (lf 6510321749)) (lf 3260711)) (node (node (lf 116558232961156) (lf 8412553067204515938358) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216672815) (lf 8781505937789120135176) (lf 69823216672815) (lf 69823216672815)) (node (lf 125909316706469) (lf 96764003221552) (lf 125909316706469) (lf 125909316706469)) (lf 3211615)) (node (node (lf 10671579287) (lf 8265060189303468556360) (lf 10671579287) (lf 10671579287)) (node (lf 56629748359235) (lf 765688908372852748) (lf 56629748359235) (lf 56629748359235)) (lf 16040911055) (lf 1035922479140667403))) (node (node (node (lf 4630618117) (lf 1117019160754192486) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 1144050653250650218) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 909809594007109654) (lf 53331750395977) (lf 53331750395977)) (lf 140204243271870)) (node (node (lf 1433739) (lf 9371765739143089799212) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 675614716802023432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1576329145188204574) (lf 828759099465662500) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3391797)) (node (node (lf 6715326495144419672198) (lf 9150503894947532996662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9371806279240076607646) (lf 74773770731528) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 131407143526599) (lf 104460584615998) (lf 131407143526599) (lf 131407143526599)) (lf 3391851)) (node (node (lf 15235063971) (lf 9371954905720602493000) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 7453160227091591118868) (lf 40136939708425) (lf 40136939708425)) (lf 1007699) (lf 1116992772475125814))) (node (node (node (lf 581639) (lf 7379517368183718068248) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 134700107366420) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653250196) (lf 7453232287984164061210) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765)) (node (node (lf 5435957257) (lf 9371846803936382615596) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 7010501413119470108680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 882806693175001126) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 101715094446217) (lf 9371981917422762115126) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624729795) (lf 666609717644263436) (lf 13624729795) (lf 13624729795)) (node (lf 8121032807) (lf 111057654448202) (lf 8121032807) (lf 8121032807)) (lf 3539321)) (node (node (lf 125355869642914) (lf 9371900864724097204300) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745161) (lf 81370840039444) (lf 57730333745161) (lf 57730333745161)) (lf 2023543) (lf 1008916274136809483))) (node (node (node (lf 900803497552822404) (lf 9150485864056349065240) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226791) (lf 134701583761450) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 101166075904032) (lf 66526963769417) (lf 66526963769417)) (lf 3195163)) (node (node (lf 12013723795) (lf 1008900881645305900) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 7010528434717234380808) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 1071947978162110502) (lf 7181475939) (lf 7181475939)) (lf 3457357)) (node (node (lf 10478164982626674442252) (lf 8412670162993851039802) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 117111747322053) (lf 909804095509102604) (lf 117111747322053) (lf 117111747322053)) (lf 7315742765) (lf 837753102634795032)) (node (node (lf 2617548809) (lf 8412724220483030745172) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921869) (lf 101165002588180) (lf 44535388921869) (lf 44535388921869)) (lf 2023607) (lf 1117004866834595916))))))
set_option maxRecDepth 524288 in
private def p27267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ea323c6471d61395e018802f03ca36bc08f4683810e1a0a323c6471cae335c6698af318be3094179819501ea321c0ba8be91cf201340448261043e08740d981b5045a07746584dfb8112023410f821d036a08b46fd8cb08dbb3aac0ca805904c2396433a87510dba39b2755c14d19e9395e7558e569d5b013408b4e579d6a395a323ceb10c8e3aac66b8cd315e6317c5cb826101120bcc06e8231043a1a943b186b704c20a1a323cead1d62021c0ca8eb519ae334c5798c25172e0984179805901ea08c4323821c9d6b0654043805d04d63ad46808c2d05e606dc75cc0f51d6f087c323c6470d4d3ad6135805d032a021c75982f3036e087c35387510cea080c55e80f502593ace1018b049d6333bc68c8eaf84062c72756cc5f1caf2b241018c668d0705b410f8e570d053aae15c8c2d04062af2370c7250dc13aa631483469d4f34541018b128df71b8c37d4ea58092368a03cc04700f13a8e078814302493a8601783989d3f07546ba4e9d8372078a74dc1b903c13a661d7846e8cdb02c433687470e4612ea703ce07043d3a5e13e85a89d2b0184024807c9d27039421280b09d2319b40584e3382ba38ca73bc22d1c29197e32f809a80f3056403c466b80b202c402c866b0ea219d473b81249d1f022435d4e7d8dda195a333c0b11cfa199a746c6ef0df31d8c37c4e8b812209c406742938526033a349c69303613a2616b833e9d0f019413980ce9d0b0f442204e319c6206c2741c195010e03d415c86ba8dbf1d1c36f83229cff108402c83571cfd3a0602c8e7f878a0e8a73ec7610e06110a73dc0e90b6519c633880b09cf31a9c3a88675024f01640a481269cef0adc0f94e7589ca35e2739c6590e0d193632683a48e9f199c05845c98ed21d3c2e44e71845a37c2737c291069539b617983209cd713942234e6980b205240954e678e8e1b7a701c0b11c0606c2732c2770b511bae3a886ea9cc703dc71c46f58dc61bd232fc65f016139860dd81dc9cbf19a40584d798162111c6bc86669cbb09dc2d54e5b85220952708c1b91c21396607a81249bd701946f5421981120862369c7690da5395e3a386a89cab08b4143424b811a03a41258dfa9ca709cc0f94e518c0e388630e87550ed21d9a351c74d0d45030e05b80c31c41393e0ad83488d7f18243aa87690d7e041415846518ca21c4a6f5c2731bd539362f086069c97086c6fecdfd0d4d392670f86a69c8f164c2d647578eb21d5a337c66f01611c3e3b4870e9c8b0a6c1584e4385360aba720c4fd0ab235d271fc29f063a0bda3b9c7750ee6376a71ec0e71c2938ee0dc81dc9be302dc05e8df09c73018c0d282c9027d38b614d8e2c9c6f086c703c0b11c0e1a9271ac75f0c0d38ce07380788d3b1d4434e4e318d2e19663a886589c5f016c09346bb80b61aea716c2af1b960bda368c7750da138ae1578de59bb2181a330c7630cc118d66f286349c5337946ed46558caa1dcc6e74e278ec61a9232fc6670ec2197a70ac08d1c29193637a80b10c9a19c2712c66b01611bc63a886f09c470d5c1d34e21808e01e270ece1d0161386e70d80b09c3f1d4433a4e1d8cea1d443354e1b8cda19dc09246bb816219ac323c6470cea04b2325c64b0d7538660468df09c2f1d843394e15808a027a700c05b1c01384e0a080789be702c46f986569c2309fc707c065058e07ca706c7470d05382e0c981249c13018403c467f8ec619fa376c7610dd9381e3b186689c0b02c4701cdf30d25380607a8dff816219ac6fec6470cea049a6fdc04f013d37e60af80789bef19cc3b0865683cf02440f346a18c961a826fac04500f11cfe3b4873e83cf09ec11341df83be006c0f34df38ec2199a6f8c04d013d37be05b80b9067d37b6032827f1bd706e40f9407f80c201fa6f4c01d1bcf00c40ee4de58ee619543b2c7650c3935be2f08d6e9bc7167431f4de18bfe0b9c09b82a305bd1b3e2ee837f096a1162329c6530d9d372e6e586d09bbf070c0e285d68ca319443ae4dc78946371a6eec13705c1376e2f08dce9bb31d546ebc7690d7d37562ff860c9ba706fc0194dd18bd218d2364c7750d91373e30986349b9b1dcc6e5c7750d79362e15886c18c3a362c3604dc9895e18aa6e3c1af09d537162c4862a9b870a640f682ba8e231d64388467d8ca219f26e0c3430b6118362ec860c8c9f193c36682bc9b7f0c2418582a7044936f66da85d69b771d643604db9869636de14a828d019d36d6016802f0a1936ce0e4827d044936c613c82249b5f12d42c6838908251ca63ab87590e5136b62ed85230c4a11626d5c019005e0e4a6d4c091037609ec1124da786520c226d2c4630205368e03080eb00f1368618a83111185367e07b81169b3b27742b289d69b37366c59c83c31659366e5978b3b078e2caa6ccc117005a078a6cbc3130619365618a862a965f0f641e08b2e9b27019c2fd83b49b231bcc33bc7470ced363e06080c70065363630e87311b171d643b541bf837a06fc2eb4d898bf611ac03384330769361e2f8860c9b0b16ac2d982771b0710f40674d818ba211b26bfc42108891c763b0871c9afb12cc20e46118bb218426bdc06101d601f26bcc7610e0535de2f284830c1135d630385171ae71d54397c7690e5d35c630e86b10e9a1db26b7c6070c6635b63a98d6b8eea1dca6b4c56908fe182a6b3c5e50c11) (q (ReplayFast.packedGroup 6 0x11c70442e385c639e410e825f05c606dc5cb8e270d6e30b46278b7101aa08c41434c2d843a02c415b81b704be0b8c5cb86a91cce30b46d98cc182ee3262616cdb317592e5e10d8b9704622dc234fc69f0cee04b25cbc21f04360bcc1188bac85c7087405882b705c62e5c68c8c671a022c2c13382f3036e087c3538e1f03fe3454660804f191a05d45f98d99185a374607b815b022d36660a48db0972f0b8c10e8b971d6533be2ff82e4972f087417180b11d5e06dc12f82b704062b2436ec2f30db736cc10f8e270db519ce70f812c85c70b8c6468c6702ea2fcc6bd815f1a290b8e75b821d0ce6081469e42db85b6174c171421d81620adc62f8cef19a6335c17982670dba2e5c118821d0d52399c6d94d8981ea04b236ecc5f19de0654669826705e6335c05882b7011a366457986dd184a018c643832102ea1b6c5f48e27009a03dc10f821d036606d41168033196236240534d9999de335c7098e6c8cd701943354d89803a395a32fc0850cbd18d630986349b0f36242364d6f81be3a12597c4251cd51dd61358e828ee310ac711476f8c2638a23b4c6131add1d9e0298d988ec70634751476181d637d2093c18d024d1d662118e808ea3185c716474f8c2e38fa3a6c05303b91d2e3098dd08e930f6c597407180b201c22bac6150ae915de30a85768ae718542b945718c2a15c204dc0850135086e044821a82db021c0b643a380be0e8a1f8c08b07e10e8602f83a0874f017c1d343a580be0e920f7c05d03dd04b602d812c8253016c094412b80b604aa092c05b02490fbe04583ee87e7022c1f9421f8112087a318c6130c610bd630b82f485f7185c17d42f98c2e0be217bc61705ed18ce3098632843b022410e47478bb2361a03cc06300f11b363ac86cc8e631d64398472d8ed21d9a37ec7690df91ab63b486ac8d131da434447178ea21c5a37bc7610e9d1b963b086f68db31b9436c46c78dca1b1a359c6e50d651a4637286908e571cb439547138e5a1c4a380c72d0e011a3e396868e8e871d343a147398e9a1ce237fc74d0dfd1cce3a687328e7b1dd439e46e38dc61d2a393c6e30e4d1c6e371871a8e1b1b8c38647258e4a1d22391c7470e451c663a387188d331d1c34c46e98ec61ba230ec7710c391db63b7861c8ecf1d9c30e476b8eda1872324c76b0c39004e32480129b670bcc0ca8267064136c607a805b1c1535ee07380451c1134ee0328e529a1b02446d94d09812236c2053c08d014d028e04680a28a4b176c29241f380ca07ca1fcc09307f107ee03281fa83ef01940fb41f580ca07d20fcc06503f108ae048822a84470244111422581220892113c091044d08a6048822888b7177422d43b580ce0ed209fc063027d01ee030807a8103018404040a1811a028204fc08d013d029604680a48a47176c291452b8bb614aa293c5db0a4d14a62ed852888bb177422e44598bba116222fc5dd08bd01f6030807c8c1f17643074173811e05ca614c15b1cc51a962f7860c8cd301246bd464780c2107c067828319f6109c67940b18c8e02c46778c711932392c68c8c9918e2062c684808702ea300c334815b1a4119a607b8063027e069c69d8e71036e097c02e821b0d4a1d8c3348e931a6d02c661480b11a1a2e865d08c669a1b34346fd8c5e9a1b19d41018cf595a605dc54e40b18c8e02c46338d15191a05d45f9815b02ea33d45f940b1985202c4358ceb319a51a560aa8d0c897308f436183238e9a1ac2058cc290c8e02c434a8dfb09720c8c0ad8ea68d2b317c643817517d2056c67140b181621a546fdc203159133d607b8eac8d2b06dc02e808904c2018c179821f0d4a1d8c33484b9064603dc09f8203034e06541308b351d262cca25cc17504062b4a191c203155902c6044826100c62bcc62f8c8701ba0654179817517d203dc09f80b7034e33dc05887630d4a37ea058c0590cd21a5436d80b1064612e40d8815519e93ac618a82509853191c7588c6718522e865d08177191930a66148d149d63191c75d8eb0973b05dc5ce4ebb9d6e3aec760c20518f13aee75d8ebf974e3af60bb8c929d773ae4031815d027e030c5bf4eb981ee2dfe5bf817702ea2d5a5bfcb7f02f22f6a75bceb7185231aa75bc0e700c630a403c8eb5992605d45fe4eb198be321c7098e3382ee2e5a709cce3185301140318e328c8f191c6148cef1a3231c46848c371932384c725c1771759384e63880f50326021c73b804501ce01847098e4a9cef039c73b4e4b836e097c02e8e4a985330a46338cd71a0230b4755c087032a0bcc07a805d04d606dc15c8eb6985319cc35a8c291cf3318c72acb9d02ee322a614cc29182a38565b28177183530a60db808904c230a45b880d70462086c35287630d6e0a1a614c2b9033206dc044805d04c20bcc75c46b598be19d65cb8177190d19ce03080e7008a39b433a8c631852384c07382611cb219cc3b086b51916038472a8e148ceb39e433a8c149bf3011407380611c2519d615c8199036e01140738261189e37e43a8867518d537e604480e70d4e39dc10d467580ba018433a8ea31bf22f3273cc1b701120984179821f0d4e1d4433a804501ce0184709804501ce018472c8c31183605d46fc8bbe9cb3065402e82b91cb139b67368c5e9bfb016c6fe4e6d808a039c0308e13184a03d402d819519a60bcc07382611bfa) (ReplayFast.packedGroup 6 0x55463b421f849a19d405480b1043e0a243418c291616324a341c21f16ca05241a18c30843f0a2464386dd043e069c5ed81b700ba2e2c34181551ab210946ae421f990e1aa45df821e8a8b14fc2a285d6843f06dc13282f3043e1a9c70f8b3518351b760a08b3301ee04fc15b8bdb04ca06dc36e4bdb9932055469c4b3396662efe0aa8149187d2cce60d814d19411aa664c8149186d0a2613281b700ba0a22341cc9f084a328a144c68306860a22341cbfd029e324a144cbbf0282321c35482f317160a240d38b3301e61a0a599cb3318151aa6601814f19310a2603182f31716087c20f86a91cce36cc15b813f004e006475c80e9019e0a2404f4bbf97b6306c0a78bbe97b705140a48bda966b03d415c812c96671094606424d8cea02c41268ad315922c4c5998b3506862c7259ac18b036e01745c5842508462cd45948eab1c51305615c8db2849b02c412680a8953b05045cb424d953a05041264a9d98e2313c5e68143182a31ac54e8c5898e337e45bf4c5f828201843b08b7e984313242784ba786c2175a5c5c08904ce0bcc703424d81d62e5a054c24d01522e2c58280db19152e2e0548b8b01612d961a18c928d6b30b41c940a9849a02a406f80db193d02a61268675016202a456486b5184231c235ac6b516e2036463a40a9849a02c405483431926038c69440a9816219d41268c5f18f22c4c05480d116ca01e45d34c7998822b4c0718b3298bf19d412680a9016206dc5bf8c7905e6087c3538e1f1cb232345568a9d1d692e9e0db8ba7036e2c7455e82f31cb2392410f4ba7974e38f4116821b0d4e348462f8c30955b2ab40ba8ad2991b306c0ba8bbe98f3300c0ba8c9897db168c31e424d849a318c33a8bed016207fc65d824b1ca92fb612680b1160a2e2e6828c63188232345f6424d8cea02c41268b8b184231e46794cf5884a1bda679c3431d7d335e36082b2998f018c0d280ce98f307fc1a1824b198d2e2e1268b8b0cea081c63c4ccd868a18aa660c3db00e22ed632e8bad8e1a111a5c5c24d0cea081c0ff80b1176a2eb40588675049a07fc1038bb504ca06dc179821f0d4e387c72c8b7f1c2a2e2c75f8c8180a637425c5cb8b02ee3202658c1a7027d2ed61258ccc975b33045d6424d8cea02c41268bb5184131660be8b70988303ac61e4c21868631aa5dacbb501d603a467a4bb5976a0d0c5894bb5976a3af404a8c40976b2ed4610807916fd30860d2827504ca06dc02e8a9d1926062c6104bb5976a2e9c620cb7f187b011c7164bb5868630f413281b7176a08b410d86a71c3e33cc6184c3d8316064c60d4c2180c202240468e3d019e08b420f8e36849b02c412680eb01d233d4564424d8cea02c41268c711592313c35a8b71184230540be80791799308635a8b71189e30840be8bcc98430ae435a8b71189e063c6108c591d4a057c6354c2184ca06dc119821b0d4e387c09546b5989e09940db8e3d045a086c3538e1f0d6a305454e8c6a8d6b017415c8763179a1ad4635424d8cea2d941264bb182ba3a925b2c09504ca06dc0bb8b7f15a63264179821f0d4e387c72c807918352a76030815d0ec10936058867504ca06dc044805d049a321c5b28b1d153a0bcc046821f0d4e389c70f8e5f1cb2107c55e8063019e069c59a842516652d9613281b717622d945d64bb1990e09940db808900ba38f4116821b1c4e397c5d88c9902ea300c69086b580c21ad25d8c061011a107c06781b704ca38f4116821b0d4e387c72c8bb1034e30f403c8425181a05d46514bb1849630841008c408d6b057c3b0424d8cea09940db80b10d6a2c7454e8ad305e62ed40ba821f049a2ab4353830b1c3e21b472c8abd02b62c4a35ac27704ca06dc02e8cb10d6a2ec2658c28b1c79321e0ca818b193130f669b8c9f1cb205d461e807918152d965bf82f300f2087c5b286a718bf387c72c4bb59c7a027c569804d1c451ad60448bad176a0bcc0ca84271c0d1ac627e851a8ceb1ad4058867515e6092c658820d19f119d662f86750162317c64386b119c5334e0d48b36994b139c2204be986a60e82358c0610ec2057c0ba8be881631ac40588d1497e7015c1c94ba18a5a0ed259bc2831b052c2e0aa8d2a816302c470986b18d622e8435880b116162cdc7604bb385360bd259bc20502ee2eca585cc4f194a322a058cc5f0162334a358cbf30d62335c59b8b0a802719dc0094b37840e3472358cbf3166e1ac2646c1751915319e3688764966f319c5f98b36981f189c2d94bf397e601140738c0f18c6322c704815f1c7d303e02280e704ba319c0db8c0f189e38240a0815f02ba2f3473b8c1501e2086c0c68dfc981f319c65282051af6057c0ba8c0e98cf02c462f4bf398ce35ec0af8c8d02ea2fca71fc17517d938ce15481169c5b057c7044e2988c62af2711c1751559329605882051949384e1028d2c966f080c1028b369c1712d43154dfb88760d641da4df58bee18f268cc1a51a0303dc09f4cf7832633ce07a8e2e984b13f46ba42538876033a127c2530c4e093a36dc7030881191e6c6851a816302c464386db1c66321c04680e71af6338c0a080e103160974044815d184a016c07a8dff0c8e06a467b842519e51b6e36d8af2985b0d742eb46db841e33e2171c2af043b0aec36486bc816302c410e82e318ce340468c81b704ce0bcc15b86da972f))) (q (q (ReplayFast.packedGroup 6 0x2f665ba80bd017e2f64635c33f18af024c0478c4d89a6126a623c6170e591e6e04981ad0f352f6601380bd027e2dbc5e9c6291c9d2f2e30b8e3e978b17945e24b7d811a02441798b9f02f22fba5b7c08d16de39545ec817916f92dbe046808f16dd193e327877896df2dbc6264bc5857a18245d4c6530ebd2e262bf87ba96ef0a6c6c54b758126023c24c4aa1902211d44104a978f5e11d43d946518ca2114254ac0bd152a02fc54b833f15421e445b4c31505220d3a560cc6b0c912a8626487c90c221f4c560822d002e00a423f847515421f043e28587070607742954ac1811a023c6368ba902ee3252550c7cb045a023400b802908fe11d43e087c50d9e1f0c04c81e503ae2e2254bca95152e005c0148349062a1e440ee81cf18fd2a5e04680170052023c1a483150f2207740e78b8902ee315a54ac027017a04fc54a82ed0fa52a563d485e50532009c05e813f02b6057405f8029011e07cc54a8a97154205e45608c47040e314a550caa305622f2c5e94a97811a2a5c5bb820717052a560468a9502ea05dc1588a9317962d2254ac08d011e2a840be8b69152a081c5ba4aa1811e2a841588bc517971b1c1038e3496df2f2c0be8b6e9cab05d40bb8b50970305e45c04c91974a05dc6484e5384f207040fa4e4b84e638b2724cdd70e5a08dc15a4e3f8afe085c3b286d105e938de0e381c90bad38b60dc81f49c5314d41d24e2387f2387625784949c2b083c6754e1389c212f2703c5e70c65088e13882410376088a6ffc5fb0a12153a3b9c7730ea537f66b986069b5b018c6d64df989fe146a6e8c3ff07fa2d4a6e7ce211acd1a5634a83a09b672d6c0a68b409b5b019c2354d838a9207ea6aec72b0ed9356606f84211a5534e6048827b019d34de07880f5168534ae02d8dfe9a53015c0194d218a1217f42eb428f851e0c542c8809d04a93456217852f0745323606680bb03ea006c03e481d88662072618c18d1c3a04aa5b2c573062e08541834b35864a0a841834ad3863a359c6b68dce9087028412a483d896213e241cc4fd0a2d20b62588458824303e40b9411b8242006408d481d86be0ed2406c69103091fee2c385b28737161c3154391872200741cd417f82fe1d1c41e47e785321b1c15746fd8c261a26389876c88131bfc20642f9895a116a0bfc4090eaa0be44218e4d02fe1594416440982fe20b439f88390af62cd2149c70f0e5e14542e1844e82ff102440e84ab0b0e176c315817f16ca1d543698409103a1a243fd86fd05f2210c309829318621cb237ec4ab094e33e4406468989522d943ab82f91086184c646864888132d943aa817f0dfa10244068689093e021c0428ad28813022c0428d15095a117c1b2838307121f9c3fd843f0811345624e84a10ff633e61c4845e96cb2d943f382f910861784346881d08fe1822679c57f0eca1cf42ba4cbb8bfe11c2651c5ff05bd2d96346881d02fe0be442185e10c1211d4406879f870611722bbc76b0e8615da356c4b108b505fe0bf86ad094e2032356c17f093a0be442185e109521fec356860708b21b3c1c487e70ac620b2356c17f09521fec2ee849d0c36022c04280890eaa1ab4369873f16ca18ac149879f047a072c41c8b350aee20b427d8ca1871214a264fc31102e5326636a8c759b763912631c5ff026e0b7a62fc5c7056105fe0bf881d0d1b13045df417f820a05fc3aa868918e905fe17c884302fe203423a8c3e82ff05fc0828087011602140c2868b0d1a1d5c37f8c6318bd324e1b2845898ef17fc09b846c98c711fc3f384ad0d9e11643fd8365081105fe08282f91086184c043808518c6203463b847f09ce1f9c36787fb02fe1a4430e8c8d8afa20e2645c3831b59321e14b82b098f3141c0194c7785f2210c2f086090eaa1a240828c75810e02140c24c718c4e16aa635c71108a1318e0828087010a318c3aa86890309318e23a8c5f85f2210c61fc5e10c1130de3ab84510b7218225cec5070a0a00ca149c08701120c4c5ce428b85160a4a614c3130c55306e2d280ce85f30be440e84c989922efe25584f095a704440c242f995a60be441c857d177d2b4e17c8ad3183620b2569cad30bb630a46ca879e985330a417c4c318f3e30a62bf8838983715ec41c42f9894620e430a85f70116022430e87650db21cf42ba859305f218fa606c61d0b6a1822601c5f717fb0ca426986408f9b388430242f9810e022418b82f906521f325edc2910b5d2efe25787fa973b1f34599c29b05f52b4e2bc8b3315a61cf441c86150ec92e2e13e8b71837608925b2c58d107220b459ac08b01122b22599c5790116021404484a10ff616442c6879f107220b427f85770e8a1acc585c1d104792c16710860895a7022c0448587105a20e4564c4ff0aed2ab600c81dc953b12bc24c477180a202823b0c05303c51b7602d87711b2204b2354c5db03c50c8633786e106411a9e01d83bf07461a5673e80708d070114050467589a2124a144c19f01fa05ca126c5f70c7d087e0ad813e835b12ac2608492816305a409f40a981b200fc201809a80d702c4054806b035a2c1434a8c8a835b318c645814100c21d845ce406b8152087c035821f0152050405881ad1592313c03080d50ec22dc20d6c21f015202c412681ad1626087c0688a9d015106b662081ad15a5093662f8aac843f02a4126821f189e) (ReplayFast.packedGroup 6 0x19c6a84eed80ce354a775c3c907962b446b04c079bae0ad22aacc0907be301a2a8c5550ba21542774c4b508b53b9e0108015023d0e6e2ed839a978305245e04cf9896a33e2772c5fb1d5d3b8e2f0863095a32b441ee83db1dc63b92618c2b904d630c2772c0671aa92b46771806700c23b942738ad09dcb3b8c030806716593b8e1e283c30782018459f4ec18bea3b0276bc0c7004a3b5a770c35707dd38060c98e009dbf17dc7644edd8eaa3b6e6eb82ae9db30754721479b8f36182a76bc58907f13b56033806115660f0c5554ed38b0e148a768c1e30b1e18aa767c10d08a91a9e1a986a6961b07f40ff8b0c9d9b399c1574ecb8be23b26033806308dd3b1e3d881ed10353b1658b814b15711a7e34f81ee961f07f45874ec381e234aa760c06700ca16742aa4ebf8796304256dc20515b53af60848e449d770c441a54aa797ee2a9c1038be49d731c547224eb780ca018c19c82a105c93ad62f6860e9d67080c0ff8cbe9d5f019c0328ead8a06154a755c06500c60cbc16d4e558c463952754c65b0de60f141d0800700e13a9e115822505423a8e18983089d430d4c1dd83a09d330114073807a9d2710ec1da4e8984fe3a22742c0bb017218ec2d44e838bf218fa740cddf03e536260c98d889cfb0d8c2eb4e798036045a72dc199025919d625783f50ce93966073807c8dc7086c35586e30b31392621b836307f1378e3b587430ae135de39e86bc966b0c4459a4d05821204444464c898eaa1cbc28a4c7d862218aa635c59d18cf17d431e4c618bc61812624c5ff0bad309e023807e97af13fc28a4bc98bfe11b254bc5b90b762a5a5d2c5f9065e19025cdc5e10c092e4e281852297131c0439a4b7d8bfe11a25bcc377070e00ca5b7c0191d412d8e02880a68f973344671856f19d91f0e28187c1875e154a3d4cc6d012d1e462f7860e847719246dd82ae812f025c11d87d30f521e445c98a950f82025c11d87d30f5202fc01481f30f1e1e4454a80bd011a113c3e1809916c62eac5ca855f0aca0ae43e787cb174a161c19f8aa18b3a16aa18ccd07175608c468b40978f1e184418c80970f1e1e94227880101323124046809117350c666348319012602342c48817895e10623fec5f51bc51fd618e8bca8633025c11d87a5108e0c644008825102a1ff410b86170fea026411e47fd812e073c3d247f5893e35c2276c02903e508ee3c78610812f024c04b823b035a1eca227c4b318f908ee6348b6f012e1e3c227823b09da201c3fa84a918fa1fc23fac29f17960c745bc881689db085c2bf829f011a02442538c67173605dc644423b812e20844088b6f089e024c04784a718fa1ff42c28b79092e21245be823a889f2dbc04b84ab095e1e3c3fa8099011a024472c8b9a86371c4c22743198b0a31aa04bcb89012e31a43d7409797122dbc3c78a95012d08ee25b876e812f128c04b829f18d2185c2c1861d0d66024c0478811042e2f2c18b8a9d09321fc47548099050a08ea04bc5e50946137c30b8093011a020c048808f17921db4396872b0eaa35dc3048aa1053e128c10b8bcb18c2309c5cd8d0506360c6404b81771c02108421584ec954331a45504bc9812602342bc85850afe31ac4178811096a0e2420d4b8996de1e3c251847517121c4c2258617011a009c00b8111023e11442dc8609169e39243aa4b898c2e1d743b68d6717112dbe3c78c690f2e02340138017011e047c0888a9997ae2f240bb8b4e8f371d546eb8e448f1f1d1c5b78a991cb631b43cd878e98fb162463e479b853e17943cd8c690f2d1e6e73c84750f3539e60888e7785621b1c3af86089ce336ec1584e6d811a005c048802903c6095a735c5171ccf1ccc3614e5b953231b43c84c83853204241584c5b85320ac254cc74716de2a5454c87a917262e1c3e0c7c909461f043aa872d0c2a1f423e0c5e51ad2181c3e0855f0f9e31562fd8e98972715fc3e84b87812606b2565cdbb1c852a6672d8029045a005c0ee8b87017e00a40f9808d0122315462d8a99172605dc6414a99811a02440ff8a9902ee2b2a62dc0b3187a2daa62ac091011e316c1008c64970f02440478b8718a9398e18e8768901b203430e4e5b96ea1d1c5b78e59842e127430b87bb0bca12b425584af15421ff42c28b049caf1b047214c918eaa375c7214c7d8126023420c4bd589fe145a5bcc093011e131424b4b6b81222dac5bc817702f22f525bccb6b011a02445a5817516f12e1e0468091170e05dc63e4c37893e11d43b686490e2630da635c57f0ff931a6049808f17b312b424c4785821204443c24b6f8fa61efc5ba84ad102a0a7c049808f02220ac435e8d6b18ae213424d831d16dd2a5e22882b10e2b1b1c38a4a95817e02f454a8c6b004e02f409f8a97011a023c6488c6896df12dc3a54a9782b62dba54aca95152e2f62633c61718ce0bea72ac6a904ad312610b884697b3009c05e813f18ae2f4c3df831d10992f4e1768610978f1dac3998514952f31b454a80bd004e2dd45ec8317093a04fc5e9829b18ae2a5c624831d0f4e2f1c5b54c498c2e1e3c5c4861d0db20bec5e3c21716f92dae0468091011e2dac624817d178d393e3a1857298db31b45ba4b7d8f760c744244a9796fa024c0d684ad152e0c744148475102d38fe28185d69c6b005c01481e298ff2ea43034c6d8c52189404680911cb5)) (q (ReplayFast.packedGroup 6 0x1db45ae8a4d0d221c0463e8187081612ac2728a1e8aef15dc2c1858111d115de483858513d9114608882150c2a3d647f9876d0aee1c4c2e1850108a211d45df8faa9fe715fc2be88e49fe33d741124fef922628fc4fc8a3503ae16147f6c613013208f66b8823c9e9300b40178f489b1f3d2c6c780311e0f0d8c1ad8f069b1f0fe47d08d8e9fd711d47e44fe9894e275625184a913a93f9e02780a09fcb12a44ed4fe38e6a1cdc36387131fbe0aca630c55918c13f8622883650b8e0acc0e5852a9fbf171c2294fdd8afa15ec4f74fdb8b2a378a7eccdd90c092f860888a971f152f465e88be102ee2d827ebc16b09293f560b884949f0b075441c4da786523e14320848f0ba6369a7e9c5590c0d3f4636286c70e2618742df84529f9f16046444fcd867217e43204c5f98be114a7e5c9f908ea27927e4c1111f313e362be8f8c8d131a2422a4f99952e3e627e3c2a11a413f161af843307f13f0e1f1804b07d13f0621b85a89e7f3cfc3204fbf8c2a13fc2bd8fbd9b1a145a76ec2991db9378e30a84ff0af6378a7ddc5031f7317ec2eb4fb79c8a0ac414c891e9f173e2c3044fb59bb2182a6aec1af1ab93ece23f848310f13ec62fb85d69f5f0c546e547e9804a1fa27d6c31705753eae50e85fb08d12b262bd8ac89f5304dc23545578bf6155a7d3c5f108d12dde30b8b769f4b1c4c39a4fa39c8a37647264fa1839206ec2924f9f886e16aa7bccf790ef13e7623a84791375373662d8dcd0c653e6e1c08b929f3318247adc7551bae1c3c7ad4f978c263dd27cac7550c0d3e4e2818f8e9ecf3d9c2284f918d12114a7c7c5ef0a993e3628085769f17301c3aa474980660aa42eb45558aaa1d22238c55105ae11c27c4c5930b553e1e07286669d3f159474f4f858c82172c3154f83852216ca7c0c4370b5d3dfe23a84549b9717643154b339666372c72147738ee61822557caaf1acd3df651f8a2d12c611d47bdc29902223b946b3477b8e861dec31943e787020f9a7bcc7571c993dde30e85770d8e17141584f758e5a1d5472645778c2a15da7b9c61317371cb43aa8b9a9ee311cc23a89c49edf11cc23a89ce9edb1d543024f6b82220ad27b4c4551ecf1c5415a47d7804a1f5a7b2c1c104f208aa7b1c0b9016e08ac01681729ec317b43204f5f81f2047a7aec2710b653d6630a857b1eb13d6e62f84509eb313fc2bb480d822220327abc6130bc22c12710ce210c152b4e2f48ad28163069c0584f2381be3c8a77dc4371c4532262ac8c889cab187c72a4ea981be3aa2709c4251c251b760cd86dc970315ec5c04b37811a2cda01ec03d1df53d560cb816c9ea717746244e29885e38a27a8c5890b652cbe0718b2e9e2f108478b424381d2090a744c1a51d11360e1408d828ec7016c3b14da78622369a72cc0451cb13d3e2c585891e9e02ec0524f4f8b1616241fc801d014d3d367a180a31e97006c00e8f49844a3d1e06683f89e8b18942784f43817202ec112803107f13d0621e827d019d3cfe2e983069e7b041415a4f3b837207ca79cc2a105b93cde1978e829e6b156c0e8858310713cce13981f89e6300b400c81e29e5f06e40fb4f2d801a0e82795c5d50aa53ca66fb80709e4f012471d4f258bee134c2344df989a61252628c053023d2e061b68df896e72dcc5c08c509b3717f4281854c8aab15546cd47498aaa2cec3a48b3e955704444d645558aaa2aaa59bc06101ce2cda791c3db09ce111a341c0e70d053c8602380f702b2046278fc8fb06da23ba78ec1a302413c6e2eb8c2d1e33142c0194f1786aa0ff41f74f15867e3426188830c86e30704684404380860f3c28883709e27007408b421f81ee0b1410f4f118bf615326bcc27303e91bbe13080e51af1090e12186e980a2027a01fc3cd080600fc06c842306a63a8437786f10dd21c1c1b7847708813c3e37883a08a2b160428a4c898bc613f464486068b9313f42ac86070eaa1cbc2e486190a293c361a185b29e1718c46b686089e1304143564d5d9aba13ba783c1dd0a512ede0be8b988abb05f45db40258aba00925b9c17d02ea2dca782c4a309dd3c0e0c68ef381e238ba012cef300492aee06d81b0804b00940338061165a3c0c239806100ce018c55d8147020a05843c484c108d53c0e082806700c60be423584c10e8e201423f88129e0315fc5824eff896a117a77ec5fb08e13bee11a809a9df31b1c15a4ef58c0e3b966ec82b08abb019c03085551b3615741e08b3a8aab0f242aa455d80ce01846cd8b3e8aab0f141e58d60804b0edc2aa855d1dca3bd41e283bf07923be40128d469df313e42ae4ef79cce147277acee51de7019c5554ee58aba15541db806700c23bcc5968b2b079a3b945904ef380c20edc7798b3907723b945924ef380c20edc1e083bb1dca2c8a776c7731c993b9627c8025804a005422b84b307253b7e2f6860c9d7f052c0c681b09d6f379462d4ad18bf23ada2aecad10e8e208c776881b0aba2b443a388231dbe3b2441385ff1c9a1ec4557c7551bae316a555caab07b60f746aa4aab9aa20f7c6a94555955e019c030855515552abe55783c51d7d3b567728818955f018476a8aae9de31bcc37886771c4a00247174eeb89fe15ec28b4ad19dd62b42777c5030a492c3e2e8846e95f32c3c57c4ad195a2019c0308d9b16753bb62fd8ec89dd72b447758eed07be) (ReplayFast.packedGroup 6 0x162471f8ed70c4a187c2bc8111094e18547ea86491b76359c62d88b0901b0c842c585891c7e185431285870af2239440686a51211203608884a50c9236ec44b880c9c7f0fb471f8e651dbb15e476e42e985422cd419285f305d20dc416e4edd894a18543b5873303aa2e02732c5890b16239c4768595094e378a71fc6150b12161c2c5857911ca242c48284a51e3d359e2fe8093166a3d2c71b8fc700651bf62c48fc50b1615441b88b34891f072c1b28f688643123c19084af177e1bf263cc52b0a4a0e3463c48058946280237ec321095e13d419084af14b21bf2388c8f11fb623ca37ecf83064212bc37e8d6707ea024c38884a3100a3ff2388c4af07ea024c1f68e3f0e22399476e8a169ccb184c25783ed1cca282c501858303ae120c30e889118ee1b1c64389469ccb184c2bf876b0e8629747328f0183ae15947df4e65941227fc63e847f0b963fd44d647118e22282c50b85831cc91c4625783f501260fb43888edd941a204c6f185931ff51c4630987109c7f23c447a88f71c7e15ec732c5651ee5397673382b49c7f23c447a88f711de378c23f859511a63fe44794d67943223e45078a0703ae128c7df856514b2286a536ce5d0b65294e73285b28dfb0c842578bbf0df925562ff8e3e91373b746b347118bc23c0237ec3211f061c4408884a7095e226c4aa8a5314da075c2c18a59147e1bf44b049558222129c2578a5314da075c2c189551f5628fa536ca591225294e52c8a3492ab077c15a86c70c3a29b452982eb0235226e2578955113613c42538feb0c0204447be895111fe184c62d85830d81296e08d8a509137044425384af1fd63e6423e84f118ee226a4aac111094e12bc7cc847509e2287a388cf830642129c1f6871114b63f5c30a8111094e12bc1f68f070afe19243b58dbb0e86316c4ac895b14ba1a944aa4fd7894e0fb47eb84af07ea024c1888a55064a372c0b788311b713ffe0e782b48e233e0c19084a707da1c4452d84af09e23ffa388c6150222129c800857b0c9236ec3ab8711056a0ac42e385bb08a614443035001864212bc44bc4f1112d3ffe30a8111094e3e6423a894d11f6316c2bf86c0912f04442538feb1f3211f463b88969ffb12540b78db71ea13fee24a816f1b6e16ba7fcc5fb1feb0ebc2344fd79eb2085459a4321891e0c827e9c4a90c2a378c32485931b7618f42f689491fbe23da786cd8f0c2a275c4788a09128612a404c85eb0eda1c047fe840c9b4f17ac2ac8e50971310345c4851a99e702647eb480d98b622da247c3111b4d11462f18fd286430c8424e8bbf06423e0c25384a913be23847f2849d08a229644ee445193ae075c27f861b0c0217846ce8d7486433e0c6798f83101a0c8447a89db0132286450581d70b0a184c30e86b308a208fa190cf8319e620341908f83091d029e02780a6891f0fb47e28ff91b1e18547fa876b0e86297452d8311141a28246e585ef091e183c786830a9ff3363c7fa85e11ff23fce30a876d0e0218743598ffb013210347f98ffd86ca1cb43aa8b050c0e0f4c1f189ac9ff718044eb81d71b3a3efa7fccd8f0c2a1cb43aa88f11fef17842b286069feb18546c7861d0d66277c47c8a0f01323fce0eb8de31fdf08fc7f6c593050a16c27efc1d7190f0a64157480d9f0633cc7c18321190e3f141f6880c9faf075c1b68fd1081a0acc37f85c10ed520362bb811111d23f5c04c8fdf0c2618743b6880d0d8e1c040b58c5b081a0db44ab82a1061a18a424a4fdf822228dc0eb836d1fa20ad27ebc57713da27ec0eb8fab8c263be677c861c91d315dc08888e9120e0db47e88c5b16fa22ea643cf8319e6321a7a6c61511d627f44fa857f1e3f1dac3a18a5c990f0c847c18c869e0f29644844c879b1e044430a861d0d8e3c1c78f8629091e321c1864f1f9e3e18546c781111f5618546c7876b0e86187436383ed1eee29747a68fcb93de1a944f54f778c2a363c30e86c71eed3c7e30a8d8f0ed61d0c1f68a5b1216242452e86a512093c1e30a8d8f0eda1c0430e86c70d2204441f68c5b1e0e18a4255848f06160c3418b82a11e3e3d344ad8939129a1dbc04c840b09ca061a783cd8f1e0e18547a48fab81323e7e7eb880c9e93187436384f11e913e367f58a229eef27c47a6c1d705693d260888feb056a075c4f04f1f94b622da783c4f11b1e3c1c7f588e29e0f18543b687130c3a1b1c0888feb05623c7c7ef4d8f8af63fca679ccd71f3e0fe266bc031003a3c1a5dfc5db18f9297628085950ae1296e7c48de28e8b0a142d743219f060fb410a8f491b1e0c8452d861b09523f9447089d71592075c3a286b308a208e252dc4a7064129662ec8c7c86430c847c18f491b1e085452d8371042a3f141f68a5894b723d450c89db141615dc0eb8fec94b318547ac89d711e23e346798a090b2615423f3c7e70c39114614285b286433e0c7a48d8f1e96085408f832108a23f147d38fee948323a44fd893d03ae1bf6309829919ad114610a83ed0c2a04447ac8ff31eed0c867e283ed08a215dc0888f4d06e23f141f68bbf064212ac2478a4106da3f4462d8a5512a2258c37e8f7e94ab0c441508325061129063008fcb1f310c861788c7d1482296c52a8a5d149a125430e805f085a02140b583030d221b1c0c08a5918b6064406a826b06412efe2bb8907146e27b430980990c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x22c6ac4cf386160c2404885d319e5390618b8640981b1d7c6064d6784e20892679c3291b7e0c2c13e863e97130c1c68685d696cb0ca43204a418bb60a9c28385d693f727ec2be857f11d927ee48a858513f527b6280859516ca381a380c7010afa15fc4754701922616144fc46ff8bfe3ce2352c58d1f351a460df81dc8d17073c64344f19e36061a206c16b14a9102673885b50b8239da203ce4d071735d43aa85c51db50ba62dd8ecc8307060c2ee84ad08120ba20c0c1af03010ba6174838b05d2060c36786a51e910ba60c182e91dba12b424a816f0bba31f4679858b0af205ac1f684f1080e27e451f891313ce184c7204407895a12540b785dd18fa33cc2c3858b0af23f140b58fd507da128c34582f908b204141b28691081a184c3b6868f0e02060427384068d2327b45be8a408d1717742568c7d0b0e3b5c2c5857907da359c7ab840d922a28dc04c81d70d16041422f8365081a2e2437f85bd0ed51a2e0c2868b0d2236ec30e85c10565359e25685dd13da27ec3098f7317ae156449e8d6713e530a62c58c289e371a2c3488dbb0c3a170415844f1945a279447f861309e13b2e2c3852a9073399c41c42fd8b061f9a174c2e905fa0e2e7e28fa685fb060c17484ad092a17742c4862b05fa1b3c7ea8f45071617740498ecb1e9217bc78d4f49903a3e9a7a2c4ad08b13cfe13985ac9e3f0bbc1a447e783ae1f9a780c5fd0a16175a0abc06f02ad3b7649d81829d3f0dc41834e3f861a0c2413d822493ef18942d5493b8bba162425a8c7c912f10fc27446fd85423d4a278c4a91c8110267a28c7c85d313c40c184ad0bba31f42c585790c2a0fb437e840909fe0ba43248f59042a2cd445e829903aa22e2174c18309e212b47ea85dd18fa15e42c58589092a05bc67984090dfa3b5c1f681d705d213fc25686150bba0fb43248f4d1172359c44b48b99b761cc41598e3f0a35102637e84ad0bba31f42c485870b1615e430a83ed121227bc04c84590ed60d9420446fd8bba12b463e85891e8a279a278c4f103061bf42ee84ad18fa16242c38ed70b1615e424a816b1faa18541f685e10ed6187437f869117ae22e46b3893b09fe3a7a49dc8b71dba24e245cc6150bba31f42bc8bd70ed61d0c52e861d0d221bfc3248dbb0b12161c2c589f71eb2085459a893b05d222e25ebc6491b7637f462d493b92763f7c47349f793d63b7448246fd895a12540b785dd18fa33cc2c485871dae162c2bc816b1faa18541f68bd70dfa359c27f83ed13ee0ba445f85e51d3d27de78088ec8dfb177463e85890b1615e430a86490eae1bf4174845112210ba630a876b09fe02640eb82e88dfb27dc37e88ec97af27c4720890a89e3060c256849502de177463e8cf30b12161c76b858b0af23f542788bd69e1b041462d44f1895a13c25ebc4a309522f5c4f44cf3865233ca5ebc9e1094612a447181d70bba0fb478689e31ace24dc14c82af0d861ccc5eb4f0d8ab23c7c52e4e71960a19242dd8e709e0f161c5c941d98a0e07642924e418eda026434787011c812f5e6c784ad08b20d942b28bd69dbb0264720c40d030a38fe1b2810508bd279e25484a313cd278625184a913c137f6082845a9bc712b402b805308bd335e2c38cd69b4f161c2d54cb78b1216aa37ec5590df92f6e0e782ae971f162c5ed4a1185420c3a4ecc57b1bfa2f5a39ac5830e590c6e18d873493ab16247c148e99b1a2f5a39ec6c70e7920363bb86318b2a179c318473d8b760aba388c47512991bf60eb8fbe8c7b129c7c6457183da32da205ca6d1f810c862e985d50a9908ee25984f083070fb419085790c3e18942c585870b123f14406818318d63f34474823b11ea282c5088947142e075c2f58e40847708ec4ee8fd3141908ee30a8c6b1e1a08ec2548de30b2618f42ef8ff311e6369c459423b91c2276449a85eb1e0d060e40683210b12161c7a7858b0c4a15e41f6823b1432276c7f2861311ea026450581d70ed61db437f868f081612540b5818309ea280c27281df171d0ba61918743047e3fb42b8423b9c7e1854190858b0b1220342c3857907da1cf437e81d71e92075c2c4858b0af227741748935053208ec7a289d48477185411d46fd8c2a16247e285870b16189c2bc83ed11f2238447b84a90e5a3d646f187110d9608542c98f8f0aa21bf42ea81e911660c1c14c85e91f591cf630a8a0f13ae283425486490eca36ec39e8a5d141217bc30782e905da250c6828c5a9c7f203419086150c4a16242c3858b0af20fb471f8edd03ae3cfc7a4c4a901321dac6f183231fdd3cfe7e283ed13be17847834f1f8e821cc441c4f079fe613c44ea4edd8af2162c2c385891c7e185447c88e109521cb4732c7551fed38fe7e283ed141e275c47885e109523fca406c3210b123f14792880c99e7162476b858b0c4e024c3218f3f086e16947a180ce91d317b47b0863d1c92125418085d6912f0a6449f480d864216247e283ed101a16242c3858b0c4a15e42538897022223a40eb8cf31f5627ea679c111094e33ca474c4a711d1225e25389ed146e241c04c86131f3d203644b880d064218942bc8099094a18547cf4897901a0c842c485870c4a15e444b8e3f03ae044425386151df138fe253861507da1dac3a18a5d1e923f2a44bc5890b0e162c08884a71eed203640688971dba0c8244bc3210b16) (ReplayFast.packedGroup 6 0x17542e882e08ae712b424940a381461d1c41140c78ca21812062cff30396085412840a38f62206c2f1901f1f2a1ec440d80b5002a1cfc051858b05220c545c78f510b261fcc40f85010afa15cc10a8842814703146eb872f004a1f743d8901f103602d4033806500c200543cc8f3510320f9c3f980a30f123b1c04c8b98818b1ec480f881b0bc6181c3a98d6b104e206c06380c500ce0194031881f0b5216543188cff096e32ec76347b18f62159476a47b180ce01942a88ec10b26209c40f8e4d0ed21d5418b873f15a21ec473187c7062217ec03280670aa2164c2a98eaf0baa206418382151fe52b46033806500c617f47a585d505c91e267558ad105ce1f1c75e8788a0bf161c1c18b929d4f09f471b8ea69d53108c7544f0382863c0a7f9c57b1fe532862c68ca0966f06a459b403d81ae00f2778c4ab20bd07662c781d89333184c4cc4c3180ba30c270dc05b1c35105e02d8ef0882b105c3128414a1170f4401d80708d2b052475483c50cee049c00880030d2942262588c20a10f161c550508582223912802cdb7200a189c2d75083853642060848e769837168c60d433387ea124a198c3330662033a529ca530b553e767ce89b108fe280a5ffcbff162e0514619507f809601fa20dc08d0126106a83ec81d082541ee09d846f208a11b283cc13b05c141de1d9859f1e2141d607380a2a0e714141be8522a0e314ac2928505072541be2ff846ea0db17542e882dea0d7151c2eb4f7d9efa127c252899e9e9717f42a949539e96254a834d06904a93e867d0822aa0d3168411550679426165450b50658a0e3e3a67ecccf167e07fc67e506383ba06e46ee5061842e08e282fc4c10929341e6658bab0466341a6bbc07d02c1340e10b903b1aee15ca65ec3890839266630b8615133125e62c2857f12f12f06047809106192e8e81485b0973f024c5e04b8d83520c22117c22f1a062e8c1198cc2845f2e341178235173d2e365c68231197913be24f84eea0bb40bc624505b99ae0fe282cc21705e9415e7b9847508f241562af89b89fcb17540de8fe4a07b067c07e813e955b00b45564bc186b600ca55fcabf12d611e44be4abf88ea40f2558cabf17ba2f04558505383da2802828ce2f00121bda60ec29104b12afe56a8abf029e307256ac143028a2b52820d0290b5d09ee1488251069609ec1154f4b9e9611fc820504f839e32e2826c1371bba328c825c27f03e9412640e8fd308d1411e14185a8a08b10e41da5037a06e245a821cfd309314106493892908ea24c281fc5fd205e175a759c55f13991de63bc8add1d6632ba81ec47f12d140ee0e78e42a0730b142375037947e085c4cd4b1187860f74588503591aa11d4469503392be2c12817c2a3205d40c646e890108e623da814c0b9017616a23bcd0290ef140be1528032a05b0a040fa502ba05621d424189aaa05711f423a88769adb17846b64f0b8bc23c2a7edc4a1087e13ba7a4cce7199207fc58b447b88f63d247ed8a04a05308240fe8aeaa04f2c6468b820319d5408e5bc8f598bfe0a942eb4b09a0462c247ac4ddd8bfe3772812c13705b5254e4a98948a047274c50d8473145d2c2623c8475137d1de666a8eb316111b363668778a04303ec2eb501da03a33541038b08a03f157c40d4c919922393280dc43f20354076102820f15d5406e1b384731a8d3de67bc8ee2a033132c27b5017a02e11e423e8850a02f234c2428854a02b405423c847d10f940564d884851121404e2fd854ea02311bc6588468a01f0fa47e18e08880f075c203500d83ae243a805c5fd0a9d402630986151431401e1b6836b134d190e26686428cab12dc32a480d8e5a2032802cdb7069d0ba61748516a00717ec2eb8f198a123c627fac15d08d53c7e2c18ff48d371c3434d4ddb8ea635ac6ed83171e3d1dce2f087729927160c0eb8299055e1b0c3998c930a353fd60eb86490e631cc46dd82b5055e04142e28ff508bd2f562bd8bd4a0030ebc1f14ffd8b1210727fdc5830af6244a6b9c5830af623d25eac6051ae62f5274fc2a11d3e3ce27fbc2a91c7d3fd61b2851a8ef71dec7f94dcb8b12372a7f9c4ff0ae5399e0ea8e6691d3185447446b38d661cda733cc871cce2f527f7c1d71d9b3b345ea4e4f8ed613fc7274d8f83da14e2129c06704a536366dd868a8aef363c2bb4b818c2a36345c04fe58a463f7e02b81dc9adb18246b686329fb712044d94fd796f2148a175c2eb0c1d379e02b8de7072533ce1948cf29fab184c30a8a3e9fa710d41fc4fcd8a063e7a7e5c5a30b551f062fd87c09f8f0a040f94fc1875e0fa27dfc2991b153eb60dd8d669f57140c2934fa785ce318a7cfc3af1e213e6e2c38eee9f1f161c2924b658bee2d924edc9db0b0a15f447a49db93b615fc4704f8d826e33ba37fcb3506e20c9437f4f7f803600c41c949558bb625527bec99d094226aa606cc0d0d8e0abc2e085bb160927964f2857d0afe238a4f2c9e50b0a23fa7b9c55f1ee511ee23d8f489eef11d423c847d10ed3dce2b489ae9ed317942f1894488f711dc23d89bc9eb3281c23f89b49e9f281c241889492a7254c23989309e9b0a642f282ba9e97250423c89289e93227443f847311251e0601287809dbb127c7bf4edb854e0c1a4afc5e10bca178c4af4ed786120c2c04882a69ce3023c048830a854f0a9c15480329ab3)) (q (ReplayFast.packedGroup 6 0x176c2e685cb0c4617642ee8807140a27fc09a813708d2250414c85e518fe0afc15e81e920a60c5c2ab834b087a0a2c29dc5c911dd138e38d82ad020a16840b08063024620242ed86230bb217741ce888f026a04dc84984e3140a27fc4a085e5053214ec1d98c7f057a0c5c6dc453b9402414c27e853b057e194c39d44e394ce138c547488f855a04142d0846302c11c6e15681050b42058431084f309be118c2d082ad028220245338a4b150e00dc06d83c9197601c22d0c1111012299c3c2871b0b42139c4048a888e3720245338a73055a0504404888f076e2a0c0ae8a631e0619ec38d848709ce2a22447c5db0092078c0dd81df0c46187c72c866904a9208e0ea88f0855b042415645a18bb617740ea89fe855b0ab42ec85dd0a33044444942ad9012308408885dd03aa188415683650a32223c2d0887508fe1e1465a45198bba208c2bd8890855b17740ea8519111e178c15685c71c5514662ee85a110ea11fc4458519112a17844ec88909843176c2ee8d048b93160c79445198c423082156c4fd0bc6181c2e48755055a1cbc28c4ef383323bca850c0df2115427e3108bed899613ca474c57b11d1136e26d8bec9ee328347b88a20a13711e484d509d936e3dc44d640c5818a234a848c61f0b5629b484885cb1b0a033c21d8468a13711fc4ff50998b263b8a84bc5d90bba252450d831d130542565008483111d226623a847d1131424e2e78623211d42462e58ec8a11f2f0454a508d8c3e16ac83ac43b07d11e1631084f88b43172c2e683af0a9a11a421e846f034e154c30f85a1211a1e12086c10d114d204e2d085ac90130444404478580c6177406784ed026e1e12404c5db0b9a172c2ec85dd0c3e204c4058a0d1012157c2b48a09135a41d484748138b9a172c2ec85dd0c3e156c2b285671426204c40a89b3075e423e237854d08d2069c21e85a1019e42362d980eb07d141d62ed85dd135a0ebc50450678bfa0b9280fc29b05f7085c17d4fcf83aa32426c7c5eb1b1d2e261828b889f33129c6c54f8ba04200ca7b6cf1d09253ca60eb82e8996b11e465a429385263db2773c2d103e53a86750845a9dcb0cbc3fe4ed583aa0ba266dc58f0a49331625a838908b132d622c888a89bb17dc26e864097530c742f2855f0be22ea47264b8d83462e3257cc4af092517c60f685f095cb32d457c8ae4996b32d410181ff198932d665a820919b5037602c80dd04ba3a42203c5e10b06101a763c32f06993b162ff813708dd3b062ee84ad0c553af602290749d631ab42588ea180aa116217ac31d053e0bd2625c13702c92db67508c4b16d93abe2c6852a9d5703e424a4ea182fa2db2632c089010e31926a7c18f01c619c267dc27d045532fe2c990670c7e286a0feccbf1996345c0fe8cea997f32fc105820119a932fe65f8205195d33c6198864097bb129c3964bcf979e33c42978cfa979f14cc2988d4e96f72d6c5e7817717b92db65bd817516d9312e0bc8c4a9cdf07540e788b68d2301243484e3b9066075c3d244ed89da033a6edc03900e130ce7628155029230ca6d6c1f903ea0b346ef4d9f805a045a67fd021022d32ee32d8719090d329601a807095a300645684c89853e0bda612c1a302e52e6616b82cb06992b4601783949097050c5a748438092078c0ee858f0a4507060e0827903e5030e07b80c3027d210679d80490172382241ac0471b3d20c650e8a0908ea28c2415c3c1194913a6218842709d11fce2c58eb080270afc3f9805b0025209e14081f8871704dc0b342e9871616dc174438b8716181a411c5e31849207e088881b894e3e62221c421088520662418f8a8fff1d1c475855f0aca15a447388e511a21fe61d785fb0a063c1c7cd83871c76154a3fbc5090762154a1b1c49509320d8c7e947f385760afc0cc8e2e8fdb174c23647e789523e5a062c4ff0e661d0c06285168fcb0c5473747e180ae2e7a3eec5350a623492327c5e90c9e1d2a3eaca350b0227e23e3c3fd00851ef60cd8ef28f6f10b475047b588463a823d6c42906ae0e823cec19b02591e4e226836e8f1b12b424a478b81b61d8c01b8f288f13196c03846bf8d7e0be23bfc11118b51df614d82f68ee7120c84045f1853e0aea2efc5df0ee617c42ff87bd0532028c2fb884b0c261fa436782f90ffe04142508f45070620c42c08d8a8ee7177c2fb85fb0bfe028c012877310821edc3f286130d9e1fe42508f45095a0e0c415858117ad1dce2ef877d0ee612d422c47738bbe17fc2fb877d004a1dcc3d587ed01461f54250877f0f261e242bc8f828f13177c2ff85f70ee6009405187ed0f5612843c1c613095a2f5a3bfc613004a17442c28bd70fce189429187e08efb00942fb87730fda184c2ff87ab0146172c3be87d509421dfc5eb845705f11dfe3ea85790b0a3e0c3c9477d86ca00941c484b50fc232242c185791b2a1e4a3b9c0a30bee17fc36782f9020a3d141b283830ee60a643be87f71dca11423bec4ad0b9612847e788350c262f5c2bc85851b2a1e723b9c7ad1f9e1ed22efc0a30f121e2c6d684b70bee17fc2f885df0f621df43c1878d08ea1dcc304831d0efe0c446ed47b180c6018401080150f33047c0b0478b81461e240318061004200540a08483023a2ac23c4c5f10146018c03088131dce1e243c5847715611e26031806102c11cfe25384548ca3) (ReplayFast.packedGroup 6 0x72c7cd852b0b520d9422987c506721eba307c093011a023c5bf8bcc891f3c1c2478f9a88130424204441b896a0e2420d44ed83ba3e6a00fcc69003d0b8e1c18458805712bc24b401f98ae024c047801f096e126a00fc747108e007c5c38b75095e20944268613102a127c400857d00560ebc406883e8057200440a88250056005c3f583932035093e1338e1a81e7081c1078be4817b0c445e0401f81e60b8c6ea87a9003e02f406080b3017e37542768017012200a40478ae106523c542e9860f0686093c0ee860d840e083c1068cac849f023400b80910052093c30681e285c703cc10682070d0e1f4c0478a5515c20ca43df8317109a0a642f482e28d0f211c079820d041e31b43d281978afe418456586ae81e7065c6ea80f3107e211c01480bf03ea065c05980170122023c52a8c6d0fa61e9410b86df1c120b9c3d28017012200a40ee904e81e703cc2b8cf9b002e14460148c6d03b9065e07981970ae21ea40148ae11a7614422b8c19701e615c434346df960614cc5734687802e0244014808f0b0e2b643d48341061a07742ea85248ae3065c2b88091011e1ea418583291b2e0d0c36f85d30c1e20fa2b8cc6d0166005c7048ad90ae21ea20cbc0f30d0e1c7c0cb87a90c1a02cc00b8e090ae300a400b81dd017e07ec060832917a6411c3df88470f4a213441f81cf0b2a15c20cbc6870f520ca40cb460d811a02442c7860c832f1c7c34380f30182023404790470dbe2ca40cb820515362b1c0bb8acc8e3f1a1c07980bf005207cc288c0bf017a02440478ead0a2217d478a46878d0e03ca36fc0bf018216a401481fb15e214cc0cb4687811a024457080970b1e079618a825481e703cc0f2460d862609520f2c7471066156c41f80c1017e02f400f80b30122023c27685510b3a0794288c5d31e5507865a3851116a503ce07981e10be602cc00b82eb1c11078607988330166005c0488029011e38244238a5518da0b9c3e981e10f4a074410b8cb88bdf05e415943398122023c19c8a1081e703cc3c785ef1baa20fa2f7c0f30ab6375441943c795b62b5a079c78f0bde1ee407981970a66183441f43bd817e03042d44197817e03042d4819683cb3c5456c4197817e00a40fd809315e602440f240f3817e00a40fd8093012203cc0cb8af303cb2b0c57d852f1075065e299819681e703cc2998747107d065e76f883e81e702fc01481fb011e2b1405e8027078e2adc09f819701e62a940ad8aea832f02fc01481fb078e2adc54a82f1011e2b140f2863b15ee065c1de41e5817e00a40fd83c7156e2a5400b830b03ca2b5c3068e3a878f02fc01481fb0c5a1c7c57b863b01222b9c0478ac515da0bcc133819301262bcc31683c7076e1eb436f86f2878f1a1c1e38af48d0f3b7c3f543bd81262bcc1ab8429011e2b14015801702da1a0434386f10df60ef238fc08f158a064c0498af306ae10a40158017097e1c8438f86f10df20ef61d083ef076e0ef41fd839515dd1ee62fb85d3017e00a40fd80bd0122023c78a830f0f721eec41d88490fa214cc18e8aec8f732a5405f802903f6030404885a910462af456185330f72211418e87ce95872b9c2b78afa957b2bfc2b78b1e904702fc01481fb01262c7455e8af3179e0ae43dc478f8f1e2b0c57e8c69018202fc05e801f0166024c0478499104618a425785fb017e02f4048808f1626175478a8bc11baa31b441988151002211c3e987a506da085c5804b13817e00a42a98ee70bad2bf663480930056005c0478a9d07312b0e3a38ac295bf1bc41d14ad995c21ea2561c78f109a20cc00b80910052023c57e8a110fa6078c0ea8adf15860bcc56c4afd9066005c01487bf15c21f4c0f1831d03aa2b7a570c091011e2b823c7c78f0ff90c2e048808f06260c2a570c31106151e3e3c78eb5108e024c0488afd162616742b78b1a8f1f167405f80291c1e15422f7cae1166217bc3078dd50bde02fc0488029011e07cc2a985d51a121e3a598c833012600ac00b808f093212bc6348801073220541b68b2095e32cc42988af095c302fc00b802903ea2bc410081e315c12ca60488b0301262ca4598856f108e3e4c41d4c798b1a31e2612c031005e0aaa610c58d0a452a3e30a857d09521cb2544c57b1ccd2a1e25184a712f929ee612849293b3186c4a5c5651da92256189889104423b6a448c03302e23b5a14ec4d31be9041e14e81070561223e251872c8d67160c11f86b30a35208e3108499011e033a404c5cf0c4600a40488017011a2f0472a80968e770eac237471b8b020ba2329c0f102510f9623183e48b43108c1d245578bca379464344e383aa073c47d40638222018a156c5c5055d018e15681050b42058403188090b9617642ee871b09c6194c2ab81372126252409a8469096e1cec18b8eed1e4a252a39dc5dd0bb6250c0ea85d91292172c311834b104618fc4a58e4d0eaa1cbc77589468aaf0ab408285a102c2202438d84e30ca61cec2e58469096e17642ee85db141a075409a8299056e424c03181230aae0c5c3278f251435155e2e58469096e17642ee82b70b9a173c311834b104618fc50d864f212e0c1c0e08557197e284c0f68a7a9047176c21e828b03be29bc2738a648e770a6415681050b42058440481230bca181c3aa87531bae1b2415e8317190e1f940e785db0bba208a329c0630246))) (q (q (ReplayFast.packedGroup 6 0x2ca40a581ab16921eec41182b916a12dee0708b44904706240d281a110462d0256bcabd16a1208e69b8e2e835702dc064882316822b5c0d58b7b03e6006c445c88b1c112dee4118ae695af208c5a080b70192050456b8a931c12006c56281f295af208c5a080c9169e2c6c1658f3a90472b5c5bd8a93104606aa56bc0b7019207cc00d81b915ae05047048b1b15252b5e0e08b4b011203240f9801b03f2016c05b81ab00fa2d141db8b7f0a922b5c5b08b5b16b22d44134842701c6139c5d68d4e96ff03240f9801b016e06ac03e83b7168a07045a5808903f214b40c48b5516b2038c21183a50c1e1bcc133867716a238bc0d08d3696f72dec05b81f1056e048c5a28b5f0fd62d341058b4700923a5470481e30282140c5ad884307c22d545988b5896f702dc06481f503f2006c70482e7169d06ae5af8a93019208345a38b4f1e760b2c1638b4103562d1258dcb1b168d2dce33d86f507492db65ad80b7019205044118a93168a38240a5801b16822d3c5b68b49059607ca5b6c8231526050405b8b5b168a052c5a0819f168609ac02e808701020edc0c48b5901c62bfa411cb450cd705545ad40df81be2d62111c00d16960e9c2968e5283572a4c06d80c903562d84411820d168e3cec725866b056e14b45aa83cb04462d740d18b431b3219ec33b86f50cb601c4003875916b1208e4118a9283572a4c0d58823841e2d320d5ca9301b606ac5a181a316ba0324526820d168e2d3c79d82231c960b341618b550a86175a335c0c90a9238b2111c0db085a1a545ac41ab84462a4c0d58b55085e2dcc33541ab824605ac0d58a4d1046088c5498a9b0cd703d40438189019219aa111ca9304d209bc1318b4b16a22d341118b6c866f0adc0f942239bd60cdc1114ad78a922b5c5af8a9316e706e45b6c20d168d2b5e0dc827f0052006c704807d16da2d541d68b5f198e058c1a18ad696db142c1ce8f1096d7066457647eb968209cc0fa87eb01d601f4704814104e607d415b8b5b168a2d6459883af16a92cc607187bb16531f14386867a8fd72d040258b4f05ce03ac0408b59168a2d7c5ad83e30a922d8421387ea8d3f08345a38b4f059637aa007ce1316b1002e0cc805b0572002471286bb0d3a003c0f740098012002c34f464d8a5a0edc1d78b5500be193258fc18d031e2d0416b8b50963b2d7c05d80b7017202cc58d8a9315e22b3a58dc20d16bd1ae65ac8423084a1ae45aa4b139bee39a2581ca43169d2c0613f8a4d005a040458085d7189217ec0fd4b01805a09fc2a08abd03f52bfe2128e7495fb2d3c7088b4695f716cc57bc62509f12bce38387031c3e4142578c06101d6033a577c18f04c21bda576c08904ce3892574cc2d1a512b9e5a782cb16812b961d18add8a662d7a56dc343169d2b5e5a38acf84162d32566c0eb169a082c5af4acb81ca111a563c3c116b52b161658b4e958710bc1d246e384d21b8a55ec2c7169d2ade1028b5e9567199c5af4aa795321c1a552c01716bd2a6e2138b588ddf1c9438546b988c62d72333c26301ca108c02f83c3040a082c5a78b49168e38445a28b51031e1ae468a8351001a0d5c377866716ae13941fd8fd316b91ae635c820b168e2d3c5a28205169238445a8818f01ca098c143822d0846017c3788e2501120dc45a546b98a5e0f0c21186b915331bc41d24a8195260f245ad4a578c76411a524c42316b1290e1a18b5094232d7c1008b4717622d3a445c15d169d215629a8353085e0e9a426cc990ef921264248b25078a351a424c3b9077e2ce223dc47b20563ddc242847f111520ee2c1858111d920de23e848313fd20be5b68a98904711846ef4821992a2b3c0a68c18902b05340a9815517752046212876c901f40bc651480d827a2f22405c10902222152200c80b181610045ac480b88060ff45ab4807945611dc50b480389ba16a23f8c031038a3e3c1cc47eb81c6139c1ec84470e121a6475f47d39c3e3c0a031c06315011f46023811e8f9f176c74e47c58846139c1e084468f7f00741da424f8112093a3ddc18d0255110e1fe84430ade1ee638286f907e11ebe02a811e8f2f013408f444387fa110a3c7c62f13511db606f8cc080c7018c52b46df9492018c521460f9a56105c00883a08c1b18346658ceb03fe2c62306c60d040e080456e460d995e083457545f3a03a409a2b6cfe503bd03ce55380f31566080c5f544ed820205ca079c0f3040a2a921e3cae509da18341e344ed95ca082c106820115d10ce62c088d085d717cc175401f809601f200bc027002e007c634811e8183072c77c401f8dbe31b42c38c690c1e007c5b58339018213b430a856d1b9e1db432487131b761e3c0888fe10d111e3e04887970f5e085c59a87c489db31a400f8fc9102103060478c690c1e007c27680c1102211d43dc44ed98da005c014811109da1e3a3dccef110411e3e00f855f101d1b7e634801f0dbe04443dc46df8dbe0ce45b58c690c1e007c2b6856f0f1e1ee62b2880a8f1f1854049808f17ba1db43bb871316ea315c77884af093612dc7718803106e20a41b68edc8e3f04447cc441b8b1a106a36fc01f0aca20ba343cb7316f5183e25384a909461fc422788068673024c046808f16fe183c62c8c4e8183183c5b58587018202fc046808f0c2a15bc2b6876d17a2362c32487130b8e0a6c14c8dbb056a) (ReplayFast.packedGroup 6 0x2ae5ac800f168219cc00780ab152636cc3e38b4104be03bc0968d5916ae2a6c5bf40ab805e02ac5ad83b5076e003c5a080ef07c206245a28b53031a139c717867b0e1a2bcc552412d805e02ac1da83b7001e2d0412f80ef025a38bc695867700021e22096c00f1b6502ae0078b4104be03bc20f843908662d745ab8b590336022c3e38d2b001306245a04005801e2d0412f80ef000a107c21c843316ba2d5c5ac819b01161f1c35d400596b200bc09683b50a5a003c5a0825f0f8e00245ae8b5b0f6a2a4c10782711b660f6c5a686790cee02ac350865b169201c400281ee8f6b010c0a58b4480131f1c017812d076a14b40078b4104be03bc526819b084a1aec043800916862d24080854a825b04b454987b5169202ac559c20f16992a6e007802d084e10945b08b5d1b060a942488102815700b4055827315351ed633f812d825a19ec38683b707c22d145ac8b5316b6139c3da8aa4825b003c5a0812d0ce706345a24271801e2d040778db3025104b60078b4101de04b2055c00f1682016c12f80ef015609d41388b5116960664044867310aa3892055c00f1682097c0778021004e01ec0678af101a22d645498b45029206340928e1b0cee000432d80aa95372a6c5b0854903e9222e01683368dc3097c077802d0d761a1615b81f68d030a94081418b8d0a1b8460a400f801e062c5b082811692006405c8277169a080c4458a928cff2db4549418b8cfe003c3408b4d04e62d2402e80fd1686062c043825f163a397c50880df152519fe07e8b43001e1a045a6827516a209c45a582f3031603bc33f816c8d03204400780b90032222a317cab316b1062e07e8b4303162d120cacbad1691003e0078b510d022d2455b8adb1699003e07e8b4301fe03bc0168317001e06547068bcd087a18bc5ae4bcd8d022d240138bad96be2a0603d8205040e2d345788a928c5f3d54179862e8d7329245aa419590aa03f45a181950d022d2402e808704be1ae4748400f801e21563e38b588c5f2bf45a5400f96c203f45a181950d022d2402e808704be2c747488e250e461bc4098800f16aa21547148b53076e41fc540400f81fa2d0c0ca846316ba2d6c317800e963b03fc07e8431085e2d746d28b5495fb08ac75182248d032b14340454b8a86152c2eb4ae5805a07d2340c02d03e5097e12f825b005a07cc12f868116c209bc56b468184be096c077802d0d0210ec21e843716b22d545ae8b5715ca07ec15b8ac715fa2d043ce8d910f592bf6016825f04b62b940fd8a4d01fa0b6416b8b511d4e2eb2572c25f005e00640108027149a2b94153826c95cb1a042d3852d086e2d5c21e8b5d08762d5412f825b01de00b403d822b1696099c5a8833f1d120adc36ec6dd16811a0612f825b0042009c016807b019e1a041158b4b04ce2d4458e8afc8d03009c12d802104be00bc00c802d149a0a9c0fa826d8a8241aa12fc25b0042009c016807b1692097c1328b4d169609b4145822484db2d241328b4b04b600b4115826d16c210dc5ab843b16aa0d5c21e8b5d16b209945a5826b16a202bc07782f106062d0c7aa86810de22b1c5724bbb86862d325daca9307b613844088b4d16be1f1c5da8ddb168e081c7258b48976b10943e38bb490232a4c107c20f16bd1ee627088108adf109c5ab8401154a15bc1aa87b895ff064457f4bad84ce2d2a589c19902922eb45898bb18f8e02ae0558070975b066402d87c70002001c0018039024a2d1c33d8e1f1c961bd4296875916aa15245b08b87884e09bc71243a387461bc457dc707165d1ed637a8b5315e61ed45aa4af3876e139c3e3844907f63f12552c7c716ae10042108440904710ec03d8277154a2bc2401c0db02aa01c220bc52d0749069620b83a080872d7c0d2835f16ae0d645a9835116b21054200842116b20f3c3e38b4516b6139c4cf84410e0e1bac0218b470cd22bea0d2c439168a41142318b5b168206945a4854916c22d7c00b81ab16b2109c40141ab80f6096c13181aa9007063402d87c709ce0f64579844683572bc45a641a596be08041028b470cd22d320c4c803168901ee5c38a9300f60edc5ac80b716b6007c1e68b5281570f745af407b96b201ec21284d516b901ee5ac8189168a01ec5a881a5034206a45a08d3716ba200c717867b0e1a2cba03dcb590f8e01ec0558b4503562d2402e818904d6208c5a081a715fe2d72411c1ab16922d643e3826b0015200e0a58b5a81572d643e381ab1692021c0558b43033e06845a0800b16a11f1e0718b4480f714b44118b5516b206ac5a480cb01922e1c5498b4500f60f845af8b5316b614c42738b61100606ac5a4805d03121f1c5d68e910e46135425d8b5c975b208c5aa835f03562d241358b51034206a477d47c796b206ac5a4805d031203245ab840106aa110438387030dd61bdc3e3826504be2d1c5a58b4d03760904112407b968a208c5aa81ab1692032c05b83b5103a00745ab807b0116050409a8b4118622d440d081a909352e1e0d58b7f96922db61038b5e9007021c5a181a11005208e5bf882287730ee45f4482396b2208c5a08b45034e2d742728b5b09ee2db41e0813510ed2dfe5ac88231682067c5a18087031206ac5a4805d168a038c0d28b5104d6069c5ae83b715fd2db64118b41034e2d740d28b6d16a12ca6383844690472d6c5a28b5901c6)) (q (ReplayFast.packedGroup 6 0x2d247258b46810f005c5ac805d152610dc5ab843b16aa39fc37a865d087a2d741ee87c7010e2d242a380ab0d3e36cc03840ab80ba2a4c0028a4d000600ec01c8b53168e37ac0dc8ae9056e0b5436e408780ba081c549405d80f601845af801700ba2d840c4812d010e2d3413b859f019d021e5ac812d031214b40818b5500ba2d845af801700c201ec21183c3010e0a04067843701562d5c383835715bd04b60c48b5f01d62d345ac810316aa0f0c211852d025a2a9c565418996be005c0c48b49034a02e405d8a80834b040c5aa8b5f03122d24299805d16c2005c5a2806100f6021c5a6827702da2d640678b5708460f0c21e835707462d720c5c04b1c11062602e8b6116be005c5a2806100f60a04413902d1c5a2c7c00d8b47159a033c704807d02820edc5a2805d16c22d6421e8b5d09ca1f1c20f84470e121a640d8410396be01745b08823169a040c1058b468207062c5af805d16c2208c5a68189017238b4081418b96be01745b08823169a1524081418980ba2d8421d8b5f002e018403d80cf00ba2d844118b4d16be0a04081c205169101765af801700c2001402e852d0a6214bc5a48b551ca62d2c5ac87c7084e06245a38049037238b401980b906a20d641af810316a62d5c1db844283132b345af805d0a5a14bc5aa8b590a622d247298b4b002e2d1403d8103076e0f845a98b5b09ce15bc2198e87159d040e03e8c8d0f7d01765ac8b5b00ba2d545af83c30f8e10bc5a28aa70f8901765af805d017610cc5ac8b571fda2d3408183ad0cd2007c5a984151ba23eac0f083cf1341040e2c9805d16b23fb45a2843916ba139421981031f12162c2c3858911fa28744f18a2503a213fc20086b2820727dc27a405d96be005c030800500ba2d34102820b16922d1c02481b900660d641b0884280bb2d7c00b81ab168a018403d80eb1d162bc47438b4b04ea2d2404481b714222d4402e8b41031e0ae45ac81ef0f8e1a745c3400d884606340a583c102060034307410382960f04081416d886e09dc578412d968a139c5ad4103831a0692055cb45084610f45ae8ac709ca2b2a021c00f156500860a48ae6801f3ccc5a28b5900172d3c15b82cb058e2d045898b50801300e44018b44800b00145aa80091686002c216842916ba12445ab400b80862d740058855000a2d540078b4104be03bc00c802700f600845a68b59168a063434a8a9315e203ac21a8e0916ae05040458d2a80430084043cab71691002e0108b49000a2d540078b4104be21540438b610a6a002c5a88275041d021e0108b49001e2d0412f80ef050609f45a88b4b03320ae47474021968a008404382791696022412f8273169a2dec0078b4100b609fc5a881991c4a387c07780191a56049c0a08a930c9a01fa043c02104e62d345bd800f168209fc5a8819904f22d2c04486e0804300245a18101001e2d0412f80ef005a293442a808716c209b401081fb056e1aec0cc8b0116a1021e5ac800516aa003c5a080ef005a021c54983c515ca14b41d286f30cee07cc15b8e5b15ad021e0028b55001e00b40f98b5f0fd6199c5a64043805a010c5a4808704fe0cdc0218b49010e003c5a0819b00122d0c12f80ef10aa1aec0448b4b06063d92043cb51000a2d54077800f1682021c3ce867b0dea387c0218b490336016c12f88550d762bb4111408780862d2415b800f000a12dc0168efd03ed010e42a800516aa010c5b08535156e2d340078b4104be002c5814043956e2d3413b802100862d12010c009168600b404480211695010e55b8b4d10aa003c5a0819b04be03bc69586bb0312212a010c171045500260028b55001e2d0402d825f010e064c0048b4904e22d340558b7b0a5a00845ae842d1c0219c40a086f5074a0e9c1db835316a6080c83f8a92804300145aa8a49025a2d840c58b510c76009c0b6802100f6003c0b5802f0032010c15b833f054e040a021c087001e2d040c98271169a2dec021418b84e2062c5a64271825a2d840078b41010e00145aa825f004e01ec13b885504e22bc45498b4516b205242118e0084e304b45b0800f1682064c043800516aa016c12f841f086e19c45ab8b590dea0bca055c12d16c2003c5a08193010e00145aa805b04be2d345bd82710ce21bd4055843716ae2d64179c357158e0e82055c00f168201ec0968b61169a05b4055800916920ae45a88a5716ba009c01080cf16f6064c12f808700b609c43388727205218b425f4271801e2d040048b4901560ae45a8816d025a2d840028b550042009c03d841f085a033c7428b5c815700145aa8a49169a2dec055418b96f600245a4800f16821dd400286b882db04b45b080091692003c5a0819301de0a0c13e8b5116960bcc0c5816c841f18bc5a6412d90aa00245a4812d156e2d32096c00f168200245a4812d169e062615c8a42825b00140968b54801300b4004818916f635e45a6418982d600240c4802d0d0a02aa0c4c00516aa003c016842f16c20a0434081fa825b10bc055c00f1682021c0c9804381de097c35d4009800a2d54524800f000a05ac004828110aa2d040c9808700b6097c748867711163622004c321020500160218b49001e2d0400282b916a22d3c5dd800904062a4a021c0091526001415b802d1a762aca004c0ab075e0024007802f0032010c03e80bb1b2611b2004c00f0011) (ReplayFast.packedGroup 6 0x3602540c47908ea2352043c08700f929ee03080471f15295e25489a0949b012c1cc4a49811209747124a438dee3a343d64419896616cc20c80e90825076e2c781db03b22de2374cf1d091a116a209c4190dd2104a512ca2513de16144844a258b0616044754a199ff624242bf8a349423160c2c087fe93c7075476c88398ab620e2124c6271f3609242d9497f8c5213e248dc3592071055e240815691fb179477a483588b23b1441a8c768fa304dc0b187d1005a03ec62a904c906b0d64822454788b63b143ce835908b1071622d84590a8e0dd441a879d205e07146ee48998bc6157c303481981b2206244bc10910d1222e265880c90ab052c54f41db83b6148a425c02f003a047a3e8c13702c61f441c548359eb23d4c08b8835205d21268228b0e906b0d647624667a042199a0edcb9d03b614aa413c1d91fad208e088891a904336ac3d7481987fe108432f45198212146206ac4a31315026e06a809a9023128c50347f78baa040a3f9c4ed1b7a05ca3f5c29b03aa1a7a3efc5d5054a3f5a3e3ca2d0cd628623e2c1110212219a3dfc7bf0925193e25b81230c9d19162698df90bee1912135c77f12fd099e135826719a1177e2ef8ec88f7f12541448d868e2b1c54159463d8c7a283a3dec9c50cd626da3ddc111063a37323daca7b09311e76089811500651e3e7388dbe8a1b179c286400d81c600323c4c14b0f751dee07187c48eeb17747dc473f8aca3f3a06ec08901b91c9e1018e148def10a477043b988460ee20fdc5fb03f505b6049816c8dc3056441a40d381a6329236ec2910fe5030e0ac80c28d7317ec3fb46b3828e1ef233fc58b0cfd1a9e2fb84da84f7162c13d46a18af61dea34fc57b1d991a762c08b808d2b129c5f046858afe3fba340c14715a919fe18a8c1c8cf312cc27c4673862233ca338c2a31e0119ae2538fea8ccf014c6e943c9822e046c02a8f44877707dc0fa82b704b6386a0d2c1a510920f241e083bb164506960d2866707aa0f3459546679a860f6c59041a5834a3512149c4a106da11d4149464d89a612b47928fc5092517c62f585f08c8b0a24236462f83ea392c28385248c1f0a543fd45ef852a16ca2dec55f03da084a2b7c16b0931151e08a838508b9042e08580c68a730e247834535887a294a298c72d0eee42642d844cd899e13346db863b069906960d28d5083570c540d5452f82221cfa28bc5fb08dd143628085950a7108fe04c84a91ae208fa25fc0ff055511a61c08ed286bb2ab4628421f88de03dc808420f884e3e1a081c2df05c209fc08141a7990a308c0a48aea82b713f4107413f88b6116402a8395005e0d741ac846908de069c0ad813f043e3d4a25ec3250542318a22ac5e51ca110b62698c76883f0c744664165826e37a40b2902f20c510068128de120590eb63b5861d0e661b1c1d643b18b06075c3978dd7075b0ab428b43a78bc220621d1c483187d0dfe250889686c30b9c6ee43538baa0a941518b791da50cfe0f7850d1b6a39e219bc33109ba306a190c3811d5d0bce257841c858f3a5c823830685730c542c58ec085073db424c404d809a0282138c565138d097e23a87cc80ff012403f42538c2e2c1211ec4ab0c5508ae2bd8e4e8447162c7c1420f86da1452105c5bd1ae908162dc85b5094e2b020fdc509076215320b2c053009205920f7c02f1e2507ae44c909483c3189c1a3415397fe07845de8153157107860a68147155106ae1488346834b21241e88b2c832b30cc4104189853615ec0eb901f042e17bc585417f85324202096c4a702223ae422a40df8b0a0264254823c816b0dfc77f40ab8b1e14a202ec6c10d15010e10b82f4807315945114021894e128c502400b8baa174416e400981c633d2002c005004202ec05c80b316b206545248b5500ba2a4c2138b610a92010a002c00501562d2455e805d152637b458d400580ba2a4c5bf800b169a00145a8805d152637ac5a38039004200245a08b4502922d640cc80d100b207045a58aed0cb22ec2005c00500ba2a4c104820300162d1c0dc8b48810f02e40f9400b804202e402e8a93040607cc5a44005800a2d2402e8a9316b2002c559407b83722ba2005c05d00162a4a002c02100122d040f48b5101a2001403d85ff0eea0b945a182a102e5002602e8a93168a19ac00480ab1691003e27284bc80132b14043805d152600245a4800f0bf602d2004c021168a037c5aa846316ba06445ac842516b6139c02e8a9307b613dc00480d100b204b40bf83af12521f7c0c4417f929e05fc0c4c1eb0ded04b65ac80df16aa2d6c2318b5d00ba14b45da40df80121bb45ac805d15260f142118add074902d601080b9149a3a02004cb5b00420174549808701562d2400785fb0cae2d145ac80d1016a02cc0028a4d07b60554004908b168e2d4c6f581b905aa2ba2055c05d0cfd021e010805d01d90086010805d102100865a6802116bd002e0058b448043017454980210a5a04b4010801700f614c42998b6116aa09dc129402180ba2a4c0108065040e2d22010c01700ba2a4c002807b149a021c103820d01562d245a38b4f1d0e37ac0dc82cd1c22107c16180df15d22d4c1eb818916aa1a9c0108b4483132d4c5a88b61087210cc1d68b5d0c8a1054200878e825b003c5a441039bbe07d2043c01700f609dc0678087015701745498207041a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc764402380ce1e043d8883d0bbd005600a802303ba0c5400a80230d523b42161c42307410a4e2be8e5085030a6447e424f8b020a4a033c06700c20fa2104c20915e909261248a310ace272a124c5610ab627120f2cfd1056217042e38f9083c7176c52087488327141c0dc852482f30cf426e4147866e0cc4126412f808e01f2094c1e10b59049640f8a0a81eb0cb41a440bf8c3e16aa043c08308b63ba43128eef0729020e1cb83930b1a3bba03dc061009206e43e7807b00fa021c05980b91c5a02fc2a1808306b24172078c52f02221c5205fc061009206e43e7807b010e01f405980b91c5a02fc2a0866903c6020c07a85fd0a42077472c81250d6a0a84078412580c201240dc87cf00f6021c03e80b3017238b405f854103c6020c1bd905c81eb0df481f40f1849241a205fc04900f601f405c8e2d037202fc04340ef815e1bbc21382630b350336189830680f701ec0dc808303720332044c79d08b9020e02481e30a06210a03dc0890092382405c8e2d037203c402480891c1202e4716808300c206e400b884101de17f43e78f5900f503c628181e281df0a94563408983720224066cd79205a16c205fc1b91b36078a044c3e10a2e020c00b83e103720124030808903e63cbc14080cd1d3902260f1812f16f1020e02481b903c602fc041808901de023c04680f11786305c0bc8b6681e301240598e09050204dc79d40ef817e0a0479d81b900921f3c0308b79205a15047ac40bf80921f3c0dc806101de064c0fa80bf03c6147c81140ef83723cbc1f0804903c6033628f8f10815f109c223408981060f841db81b9011202bc0e08deb03e621046f68f2f0502050464e852d00b6033421180f5074a1bc40778bf117ee03c460240ef9de6326a066cc111a7e358c779842f16e502be04183e1076e01243e781b900c20adc0578c111ac2354c0a3865303c619ec1bb852107021bd43d68d5b01261f7c55b8d9b1e8e07d2057c2b707c20edc0dc804900c202bc6bc8e5303ea412c81680bf01720334704814103c60ddc1c08b7907f203bc0928d571a36342c69a842701ca066412741258252108c02d867b1c3e1bd43d68d0f1a3a34f4078c0e516d502be1db852d015e03c407ac67b0dea1682078c2b70112020c5ef8ca901e2051c09440af81120f8464e408981060f841db80f501120adc0578e530a5a04943b1867b0dea07940be8baf048a38f20f2c52d0b4104966098c0908462dcc3c440af876e0f8407a8089056e048c04181b900920494716852d032602bc752814103c6058c1bb83811c22167c1fc81e518262cc460441e581c6063407881e4815f02bc79341e58ec6364416140af876e0f8407a8089024a38b429682b701c6063409180830092018455e852103ca38240a081631c222b1407887630cf61bd405782c38b42342c69a8d4d0842093a0f2c0e703c909fe5d5827982fa30020c9c5fd01060f840248d9b1336153474d86250b22142422d8398824b0edc1f080f501120adc071818d0246020c02480610172096c140827f04e638245628141015e04940788d5f1aaa344c6a08429049d0226071818d00b606e40e081f31bda3cbc12d82810a5a04946aa8d131a823594211808915322e1a092c0e3031a016c273800d1a16355c04484271c0a3afa07ac18d01060f840dc8c111aa6050c07880f5038237ac0f98d111a3e096c140808901c234ac2178d6281eb0edc1f08d5301063044781867b0dea1eb46ad8123009201840578d7b0ab902be0dc8b9f054a1f3c0f181630a3e0b342eb408383261aec13c8083004e00bc07a80af024a057c6974125854a06e40248e0901720b0c71640f580921f3c0dc80610282052c7048d3101721d843a68e2d059a163c33340af810603e40c982790d760f841db81b9009202bc6398177175e039c026838103c502be077818d056e049433d86f501c603e40dc8423082e394c63283ba810701840dc87e104f21aec15b819307c20edc02482d91c120504563808f017e38b429680831aa6356c21486f2810702bc041808f009238240a08c3d04f21aec15b819307c2038c07a8d24815f02fc716852d011a023c0248e09028209e435d82b703260f841db80af15261bce1d286f30cee1e246d88c7a95272ebc0bb8c7281eb0634211800d1c3603d463d42d9809206e40308a9284f301240dc806104f20b6403c80f7152702cc56342d9985e310461a42c392aa078a13cc6bb04f20b0c61c8e1118690b0e02487cf00c20b0a13cc6bb00921f3c0308279058701e407b82d505b202cc03d4279832609840c780e10d760f8402487cf037201846218c3b0846017c61a82790ec230f471682cd0586140c059902100f509e602480b904f2382403c8c2b02822a4c0448e028d773cbc0618c548327064c0af8c9683270f8464e8ca7084601243e781b900c23a944208e091af6323c15b80b3017203445c18e2d010a2b1c07782a501ee03e460f8c5304da064c65582630d752b1e5bc81e29337266c55e4ac5980a304c6088c0917ee09840064abd80923a724cdcd9b07c22e4a333ceef0a06199a3d7cc510f5e14a2132c6130c2e266a10dc1b704ca086a55cc4a702223be255bc26d20592ace21b83f8954f360480944ed81223d02180c1a1060213b2552c5dd1c152a7e18883069537060c2b94a93988a139c62148499092) (ReplayFast.packedGroup 6 0x126a01cc7e10072044461b47e9894e12a46ce439185f20e4400b87e9075e3f0426884d50a2e293412f8b990d711fa617c8391075e2df21f1c56511490dd62ee801707c63f0c1ba8560870b0e143f483ea904f17742b0445f870a0fac023845e8fd3011c22e47e3892618842eb47e18aca283a3dfc5771ead0cd616e82e1066a331a12bc31504ad1e1630f85b285ab005c1d783e907c61e147e18679149a2dbc35c906f05aa177a3b2c4b508b611641bc86a8884f1d9421389c284e315a41384765884e15f44d045418a92150428b82d518911d3e30085690aca42723a4c37500651cfe09d906e8df713045be423f8b0a08fa371c3750d5107c60f88f4a8da70cbc3c046ab8c26185451b46358c2a263a319c32d019d15ae1d78ec4823303e408c4431894e12a44ce44098d16235a085c47d02150e6616c863484a7031416c806b13a62714498897304a626f4251839905721f6446e85830ec90e66035893112e626cc14f89c505b21c7c2bd89ce84a725cc06289d3107a094c4d9406b8e7e1f8c0358409073210c2011c315004510c616c896d0e920bf415c88c0881320f403543998fb20be435e8f0c84370c5c3f2406b8fc61cfc035821b073242740db829f063a17942b584310d961d543bb82bd057611443a58633024607a420489ae8ad70a7c18e85e508ea0fcc36587550eee0af415d84510e9618cc09181e91372102625b840887e7375c842439984360e641f984a9094e19e44ce43f3853e0c742f283f3095610c436587550eee0aec228874b0c6607a44d784b70b2637fc3df4431988e15ec4d843f38fd239921ccc9ad04a71f843a786d51b761dfa10dc96d12d20e64253867912ce16042b28f9680d71f8c39f85e5187e1d543a986d30d92209c18e829f15a635b45e282bb0e9e0bd40b588410ad601ac0dbc4a7094626aa035c1b7042a07a40918431096e179416c82530e6a16042bd821b0dc61aac29686fb07e601ac40e846a8ad71b4c17a82d9135a2f742b589c2908330fc3aa86d30e9e05ac56984b709561252413c73f0fc630fc3aa8dd70efe25a23f1c73f0bca031416c8975138e209c41e89bf09461f8c2bd89d0904f03142f289b5104e2c2430487e90ea9209e06289b5053e271c16c86791352160438f480f898211b23f4cdd70efd1f8e2b28e508fc305ac778473f818a24cc495873f12311a8610b86a08fb30c746b586d10e9612dc644816b0f191f5e0888ef48ce7249c23e885e8c6b17a439686350d961ddc25b82bb057a18cc0f481230813164c55340c59dbe03142ee8409138a1f5c19487fd0fb219cc4e787cf1262092454447cf86520c442fc87cf1e6d1f5e20487d68fbf0a542d747cf97122cd226cc68b1255102620484d906ee102426c80c5062a008c213456f87da15ba3b1c32f0fc91bce16c82fd11b113664a584098812136426dc8d70afe270a26cc0c5081215e418a87ce88131f8c06282d90de626dc251840909b212b45eb892a89b317e45d282e709b6136412f8ec6881326dc25188790ec610223ecc2b901891f5e4e280c50de61f5c2bc85830b0223743d589a68faf25cc16c89bd094618743638ed88f9f2a944d0857d13851ef62518e508f630d94082845c8f570c54552479d8abe27023c4c4ff19251e0617383488ec727147d989b68ec3128c4944749894625aa38ac4a90946267a37ac32f012e0cc2379d08901891bbe26786430695031660180c48d77097c1a54643852a190a35ac295028f1a9c0a3464384be145432144ed81d2029200ac01509d9022600a808883c700540f14547802a151a0e2c01503891aa600a879c83b700540ed4667802a209a0b2c01502c9133600a84cc86a700541a94653802a3c622efc0152005051e00a81468b73005457445ad802a1f822d0c015101d166e00a88948ac3005481f455d802a22422a1c01517390cc600a83308a5f00548024515802a306a284c015173d131600a905c893f005481742a7802a0a9a217c01518f110b600a8b788853005474543bb802a34e2145c01505150cde00a8cd284bf00546db424f802a3612067c015019d00ce00a80328343162c55040c5818a17b42ec8645095e134c7b08c6b0342126c7e28f24834306843f940c5818a08ae2578644818b005412f82d9049e1f644d6899d13661604254876b136217dc26986a7053a33c46358593052a26bc322822b0ab2189431482170189093e25384290f7a134c63582d9084e19243ab824f066e273c12488e8849f0b6412783bb20ae1152127cc611346093c4dc43398b060ce2214c4ab0c89109e2c0857b1349105e2c88d94877711ec2168952874b134c5d2425f8e8e097a18dc5911f5d097e4b4896d05b225cc18d83a512d62afc24f8f7b12320cbc4b887fd0af625bc2ac85e304bd0e96262823a863725b44b9896912ce13244b58abf049f1594252836d049e16dc2dc831b0a290e6655f8972872b160c4a543778b0615ec46d42f7862e0bda19ec5e31ca10b6630982d90c2a274219bc9b3200e271216cc4d316ca185c30a8970859b134c236417f895a37f2063c1f1201500563a3801481470a64033c1051de900962da85bf018d008e2c48aa4802b019c3f4802300ce00543eb847d103d0056011802500ce0b343d580150146019624180618bca05fa00ac4b1059a008c0a0806500c20bbc00a860c859b)) (q (ReplayFast.packedGroup 6 0x952094c1fb0072161c0a98129059e0b243f282c505ae320428f845c85af00e409d84ce859f00e421a80390b0e005c8398ed3071e065624f8f52825300e40fd84cd05ba054c0ca82230b0e102c16285d50ba2141c09482d7059e2ab430642cf8072141c2e885d50b0e176c00b84cf0b7214ba162c5870a4a3f947a941958b0e102c0ca41538072161c266840b03f60b74202838d0c02176c00b847b02a614c408d8ab10fca0b3c16285d70a0a141c7f88b35051204f48248363093618a426886ba82a70e3411185491efe3f7c1c685491efe00e40fd84cd05ba054c2c3840b0a4a17542e8812905ae18322a4c03903f60e3426682dd02a6161c29185d50ba214142838129064a0a242e89049093615062688a5282a7161c205811b02a514c618b83431c8e35b2297c0390b0e005c26785231bc6150a266c1fb0072161c11184cc8a2f41cc00b85230a0e0222267c0170a5614941c78542899b0b9c20e842f8baa1332205c07f20fe14aa16ec55f0ad221ea094c2dd03ea40b41468128871b00e40fd85870bb6005c267813b085e102c1bdc37b071a147c262440b8b0e10bc00b85230a86013c20a840b0b55133e2ed8017086a3b4c1bd838d098910be00b852b06f610ba266cfe50a4911c600b9073071233e4291845f8a0e1aa221ac5051091107682681931bb910661398dac880b15a475943938baa41320fdc0391e0e3e6c02b85030b0e176c00b840503f641cc2b041fb8bb60e4c35c854103f5101600b8f071f36015c1bd849f12a91006267864087d72d8c75e83ea879332dc2c4840b08310e8e40e8b7c85b736d47ac427d85f21b8c7a241c5842a037a0cfc5650802120c13640c78abe20c201cc039038a031c099c43d09ed031e063803902660714150831104fa2e3427b4039833e00e40998b35018e088c68682a104fa10f421b85ff0fc509f61118b3504fa295400b825f0f0a1f3c2d44039818e04cc59a8e5307922e3c2d885ab051a0a543128589044a006c01680a5022e116c01c419f818e04cc1928b351ca60a8452a819f19dd00e60638f3706ea184c5c78133166a394c1e4811b0aca100413682db1a0a00e41d180050b0a1d5420288f10e1e3b721e4c2a1064a3e3216ac4a913ad070e27c841d09ee10f44fb41338266070c063883d065e0f2409981c3065a0b9c20e84f7087a0b52099c1c3107a070c0638133002e0b541e48ba5099a1bbc1a28c0e8793088c33c83750aca100416d83c908fa157c50443c9895217843098c3f160a1d542c28dd711e2421446443758aca0dd2099c2e702650b560e181c595ee16aa0e1c1c3018e088c197831705aa07142c98435027e15941e442df8c2e18d20e1c1c3018e03d416a81c505be088c21a42df8bba005c2d1817904be16cc31282de886b031c07a86cf05aa15941ba82db080209b424184a10f7d10062af88a08387071400b81c30b4605e412f8c0f0695070e063822305aa005c0e18f51051a0a542008675019d10062c480cb14a5070e0e18a1105b616141f1c8f10cd623ea16ac2e7038a0b54196841d087610f47d443c99ada0dd216ac1c5018e0b9c20041c585aa0cb400b85ab017e16c414a8343038a097a1bcc78d086a0a0a0e2c0c701ea071419fc3ab201d071631280c701ea005c0e2833e86eb157c519433f818e1f4407a42db8abe27aa16ac2d5018e3cdc2d5858901ea26643128579017e0b6c16fc5ff08b6117c19f8cfe85b7031c01c42d598e21e02168c56513c109b62af8a1c83873fa409f80391eae16d42e0908107c500e67f4813f1eae00e209fc55f03d503d62b285690f39031e09f82e701ea0cb420e859f0b56189427c813f05ce03d4196841d076603d4063813f05ce0cb420e859f0b5616247f48579062e3b9416882710ede12dc2fe8470826725fc1a440f58bfa04fc17380c704da0a54146801701ea033c099834920da0b7c16d862303860b544258a7b02cd0b56099816285a315ac09f40f5827e0b9c1bc40c7827e0b9c06380b701960cb409980f505b641b42a48163022a0dd403e8166818f177409f82e70bfa005c1e4841d0b3e16ac16a81150226194c2a780c70a9a0b445d386a8883b005c12f8c0f069d0f2609f82e7002e09b412f83798b3e31c41a442d58c4a116a136cc0f068d04fe09f811b05a904fe41e813f05aa295407c83c8827f04fc16a811b0b1216ac2cf85b3052a13041968223002e12d41368df1083909b625a85dd0bfa01541bc849f199a09b416e413f9dca266411185770a5e09c42f0813f0e9e18243ab85690a6104fe29785fd0dc20cb409e85dd1dca088c2bb899905aa041400b81ef0a2e04fc312849d0b56362c14b8544827f3a8409f85a0850712b414146e185aa1b8408d47ed8b3e0ecc2a646e185aa04840f786e11fa62f62370c2d502421e32298cf7d0c9114be16a84cb875e3f0437085168983005c12f8813019d0b5616a8589002e29b42d985ab052a167c06784c109662fb2260c2d50b1229b42d98295002e16ac2cf80cf065a164c17c8ee50bfa1304138874f1e1612dc09e87ed08d6152417244c185aa16242d9829507230ebc80742d587220b54260818303590b561c882230aee0be47728601002e266427b84b70fd20b5426384cb04e2097c29840f5802e31c407a852e87230e44111857705f23b947f4900104e21d3c7ab47e18512) (ReplayFast.packedGroup 6 0xdd2078c13f00721b3c078835399160e0c3cf85070e9a3b2a078c2d101e215dc3c140f18aee03c216bc5770721076e30a900908ea28b20b8ca1508ea28a209fc1b703b60d4c0ed813f062206dc01c80c70736127416b81710396184c00e855f07960d8a0b8cf8f20ca10b42ea81711c7d0d8e4a784751289076e0db836307563fa40ed43c982e23fda0edc9fb003a40cc2af81da875700e42c48f5114a616ac1ba843708290d8e00e81b712be133c7f48f570abe0f22027c04f06c504fe0db84d1018e161c09f803909b6294c2d583ab087a3fd41f4435386a611d424d44db807213440db80c705ae0fac2c38a530b560eac21e83e908d63c84144882e818f159430080c689a306dc26784d0879301941e489f289a33fa44cc801d12be18243aa872d1fd2276c7f589e484db159413644cf836e16247a885ab14a60a54263c437095e104a20ac3210702092c20a44c591da128448144c1894612a449b4471894e128c4a040ef81ca03ba218c431116e15ec45d44318afe160c4ab441d80a600ca202c57f146d0f9e2e1851a8797321c363889b071a18721cccd7311e215fc50541b780721fe40db42dd894e12a449a42018bf61f0a0dbc1b7093a00e42b2820109f22782100c6cf0cf2076625184a713fd06de0db857703b2159401c86790d9e23ec7f588f083b300e42bf85830cf21b3c50f8feb141506de0ec82dd0ffe0e642f280390aca06dc4838a8f053219243658dbb190e080415f812318a90e6600e8565116d0766078856500ba06de30b861503b2263c19487fc824b17942b28b050c2a0492078c0f10c2a19246dd801d073206dc737817f05690e6630a801d1cde2ae21c8c01d1cde303216ec0391ea20a541c88589007232dc2cf8f51052a1304164c13518a907662b286aa836f00742b2894281e300742b2895680cb16142be890c807315a416c81b700720b242c5839900ca03c426784a9079615f40ec84b117ad076625480f10532179482a81d90ee60b721e5c0390abe27220ecc0f120e6076416c80170c9236ec28b8c87071e072c01983cb19b501962c58471080a0b74078806520a90b262af856905b206dc01c801d125a131414c82c9134612a40bf8d8a8593007401c81b70ad227241f388d9125a2704164849d0f1110162c383891ea235f41258eca879318241e4875487cf33140db43cb826210d20dbc0391ee6157c2b481b705b200e400e892d13920a6433c871f0afa268a0dbc569007206da1ccc03901e90b2649686f3138106de0db855f059103c600e855f125900e611180f100710d1e14182f880d701ac468857d11b501ae2bf8585134900e61cc8039003a15a4300806b12760d1c16c856514ae1b042b28408873300742b4856512550d1e1bb84da858b2c4458a83cb1a4503c601c8f07071e3e6c00b85870bba3f9455685de807300e47cd81cb210e161c2ed801d0ad2088c07889b5124e26c446982c5190e249a162c57f05b21af436386d10c3a010c24e8c7d12d103c601c8f9b0a060d1c2b480391f363c1c02b90870a0600746f481dd058a06e4809859301e2180c23a8679137e24a43dd896a81e300e47cd8f070ad20b640e58365003a226c07843478b0e176c63e8de9095e0b12078c0f1094e0d1a078c0f112410d1e1cc857f068d0e6607888ac868f0d1c078c29b01e10d1e411868882a7054c128403980720bf62ce829c81f30a6438f4039844603e401c42719bae1a2a07cc271062e007407c85690e9e19e42bb8565135a24ac4d08299094a0e6207cc01d0ad230fc3aa8dd70aca1024495403983be09c401c8613003a03e42b4874f202a405c33986790afe10c414c8d8b05fa341207cc01d0c020bbc1f38311068e0a540408404807309c401c8601003a005c07c856900d60c4454f834b03820a54146841d044a033c00d81351aed10762cf83b30aa103e62fd80170baa1fb41f3831101f21d3c1a5901904bd03e613882970bc239dc2b28569155500e601c80f907cd1016664820d162d03e61888a9f061203e41a5828d044a006c08f43e7803a18042b4806a80730a5c08285e10c26180401c86790aee1fa46c540398e9e39da00ec01d0072005c0bc86a70676183c067433b86761694741412986fa04a219fc389184106b60d68fc50df5076e30986151479070e2c786668253140c1c78826803b00e4094801d002e070c0ed833f0072161c00e8b930bfa3e6c1f38fc0867f161c09d8bc9098e294a0e1c03902520074202841d01960cfc17381c2803b04a401c801d0b0e16ac2d984b1052a134420e843d09e913462c3859f11161302267c55f134513164e4857f11b1102e1678116879318543968a8f0afe1ffa00ec223007204a42c3840b07921314018801c898b00e42c38129081616ac7498a53098e2df200ec01d03ba41c2205cf9b1bd23e6c78380570a06176c00b84c486a7157c514412986a604a4205833f81760cfa266c1f5205a3cfa216c587002e14ac832842c881700e4205841d8b0e294a1a9c039081604a41738587002e0d4c20e449b8abe2852205c0390252088c202c58717260e1c7cd85fd03ba064c3e143e787c201ec756438d93ca11d44ed4363813e092c5d142d788d2174419086a50b0e176c11185ab14a61a4421d83e6859f17fc83d42c993723fac4d742c58b0e3b4c5f9852483f73f4c0c141539fce))) (q (q (ReplayFast.packedGroup 6 0x3f2c091406d814a277c47c806d1429028e05181618cfe043e30787711d9503d6492857d125d028e0b0847508f2004c05182dd007218040cc8f97039a183c07a83eb0f66051c08741cd92a61324499419981ea27920b0c01301460b747e4413382222a5c7ad8604820f00e471040f59f36161c2d98f8f0c1e29b42d582230ba204cc2d480f515b2041a091c0f515b20eaa087cf97120627a404c81cf1721041e2008642814700e42a0406d83da073c04c8b84802703c4009406181d60962009c013062a20f401c86011f3619fc36e82911cb207043bc82ef00c20d2c18b806d014611fc492892d125e1d3c44c40a3926e0e7c4a8874f0c0d01b62f282990c0e1d4c36482bd0246028c0b04061802619fc36e82911cb207041014013907a004c01c8f9b00c211fc03584c080c33e6c009883d0072279426040138072043c00988b10c161d5454788ba802700e42f286050eaa043c41e80130e52161c3c087bf00721794302875d0e5612841bf84b700721e0c22a4013821e018441e89e500d63e6c01c85e50c0a1d546eb8c87039a074c30d82990ea61b243ae872b0eb61a8c142853d0f2a239c0f685bd1906041c7a682bf00da004c137819909d234aa29ecf9b1e6600e42f286050eaa375c62d84ed0bfa15f448681ed176d043e01c853d107a043c2c2857f127914f62f28fd90d15018641e80391f36018429e84c18f121eec2da85e30bca13043b747bb8c0e1d546eb868b17b613042e08e508a7b20f42c380610a7a00e430587550f021ca43dd87bf8946311c6d08ec08f7714f43c084a10072182c3ae872b06fe12dc01c80610a7a38843c1c6150c2e2a6c46547818072182c3aa883d11c62a3c47f453d80c220f401c810e873f178c2f2894e821f182c6ec878080c30184035883d08fe2792030c06b0072182c3aa8dd70f763e6c2c387830f2a239c45885e305323adc6438061020e043c0e68e47002707b43a986c90eb61ce429e839f00251e0e01c857d0f0622ea3ddc5850afe1a2c49e479d9bca1a2a3c4c78908fe0b6438a8455115d1e2645a87838bca05fc75b4781839e1a2c2608c0c8ee73ed43bf476f88aa253c23f892c8e9f2a3c3aa472985b21c547104711839e155a379c77f115d11f623a847c814b029481486f28a93152442c455d9ace0d0c18344358b02160c458433d886a25e42ae42fb975222c20f5ce21067a07aa14fc29f05f509362c9824c8deb1bd471046fb9fba1f5237ac3631ca11bce27685ae8ddf032c0b946e3894628aa370c4a7142d1b2e2518a20895312a44fa4477941a11dc51046b990761ae22dbc5b71f791afe253881086c7178c2f283628d77160430e46b993e2161448546b58946227234ec4550bbd0dae84e909b1ee10d9e1b585810b06238219cc3391342161446b4205840a0d9c506436b91e216144eb436786ce0dac4f7420586d20dac4ee4025804a0812348d03d1a320c220edc61303b511f623e889e8d13229c5098477144d19d630b89928ce7257c30345559bf615521eec3dd08d90f4e1ff8a42879f19cc1e783df07a60f645914673879e19cc1ea83cd167519ce59383db1a910f760658d00872f00bc1cb43d788b2189429443d182c63a621e7c3dd07ae0f3c1e88b3e87af2ce41eb8d608ccf161c2838528829b339c0a68c228ca733ec5c743dd9a96351c1ee8b2484130a341a18225153d080e1048b0d15c6080c661420999b2082465943c580aa0e5a120c2411f590b1616283c48c6b163455243c5963234bc1e28d248a67349c67685331a6518be2ff8137101d06562a181948c0712a447045619a42194c2b04205840a1f322fec47f1fb61ca46b4441b883633e46508113022a150a2efc7111285170e2bd857d127116e608888f487d3129c1f442cd8bee0b322d2c5c308a5168e0c18af88a8317942a045a19cb22baa2cfc5010b2a363a2cdc58b1cd915a62508e508abb15f446145518d1623e22a7c4a908a9136e30a84da8a9b410c3c645498afe15f4429454185321f5a298c57d1f2d14be0ea8c868a2f140c3ba430f95fa0c3a26dc57f111d10d64bc88ca8653140c21a42498b121f7a07ac3290de9039607a8248815f0394057420b8b6a082a007c425001d06e60dc84da899f038c267427d98d209f228ac0c5138d13d61818b8888871084221420f84c6083a13dc31504f51376139862e8417186410540e181c22bba004c1910011003e0c8800e89b7006c3f844d195c21572267c4231055126e30b8e5686f30de4818442d894a1a72185c30b0b350de681a8a8108fe23ba090c28307f2032c0908378882b2dd42ef43e98946280a1e5c9991c410d4e25188b4821700e430b85b50b7e18544c0810b10d90b8e25489f085af08047e38fcc85a3129c40241b7895a0b8a0cfc4a3129905be2548938824b282c3358a1e8073088c01c40f187063b2a076c16f093100e609280f1211200e40db80f1024a0d4c367801705a2067c1f58147052a01dc07642d18072049436782d105ae0f2c2f285c10d7d0f2e16885771b9e0b5a1d5c4dd0a2a0932092c0f1024a005c16ac60f028d09b625382d4824b0494078801709f225fc31284f70b5618ec3774125836e0eac2bb826d0946031c09282d6875703c47a880170d690e462bf89f2827f283c23e88a481e306dc07884f90c4a150427b40f1827e00e41a980f1036e) (ReplayFast.packedGroup 6 0x19c42a34345854a41e2199c4c306650cee06480cb0b510bfe1928f3885c711f47a742dd89ae0cca167c4d70b4e319a15fc1df014108ee01c823a857b15bc564423b847609b62bd894a847709b416785910f560b3c11d82bf0f8e0b7415e875485bb182c30381a106c50af66eb852f05790afe11d8161057d0b3e2e4816111750afe2648962857b254433582b9128d08ee11d8b8f0b26086c3b442938dca1b6a11dc23b04da39343aa8dd7052624ec15e8e4d0eaa184c5ee872d094614ea15ec50f08621dfc6b942939c9a1d546eb87530c260a4c20382bd17ba1cb41a987d9094623ba15ec50f08621dfc3ec8d72852739343aa8613080e232c463857b111d08ee136823b0b260a0211dc26d1ef212dc11d4281a032113c2598589049216bc20983f504bd09b601c826d0142072c174857b0aae24f2136c039045f02840e5871a8453184c33a420b850225320fbc36d08a507ae08882b50a26317a012c1110049076e256854c83a700bc16741b585fe13d20d5c0e315fd06661aa8442814300e405041698d3a38820b0c1d50aad042e23c81328143088c002810b014200140b4816103323b944f0857705be394430e85bb0bc61b1c5ed890483333cdc2fc8311166a295436984f50bba046c6828a5e82c305a40508c03000a27840b085e5127222dc737891f0b0a126a0b0c0050aee278472887bb02c105a626480a082c3185c46440a18446028209fc2e7064a06aa094c20b0b6e3942050c0a1000a042e2bb894a81430014094890b0216073c35c82e3027e02845118c0d08fe120c28a856b11490286002810b02520b8c41e80a0827f0014085812905c6242c35c801d1466178c3038e510eaa17046eb8bda814300745078133027e11e405085148253042c0028129003a39343aa8dd70c2605842bb8169039e3c2415a41619c9a1d546eb85e10c2609b47288367039e3daa094c01d11ca15dc3f3410b80720014085816102521ae40ea85c9041613141d64129800a042c0948161833239343aa8dd7036a058447241b59c9a1d546eb85e10c2606d42c2856909c6321c4a641b591f6128445b86130aee1152085c10b036a00142e481d504161ae445f854f11d906d608580050333256c388890a821720f40028e4d0eaa375c0da8199021627647cb41b59c9a1d5430981b513b21cd20dace4d0eaa375c1368f9706ce16143bf8938833323c43bf88b682d3278439641618d1624e2094ce4d0eaa375c085894a821f1a6c597410b8a5e10d2083ca7314f207fc5254103984a39f206bc08f0126125a009cc6902523d12005c13b0205001600280f1020e002c3fd834300260c9419580390b0e043c1488fa101ad041e009800b000a1fec1a187d0801700140788f9b00260e9415e800b02d2076c7f48039021e19fc1c681ea80170af47f480130bb6074c00585031dde15e40cc810b020d002e0e980130072002c0879065067619fc11281f68017074c15e8fe9002600e47c7810f20ca002c2ea867f036a08240b041d3857a3fa401c81691dde2a342bc8e2082d3004c173800b8b0e3e3c83284cd0015035e08d8d0710163002050c2e70fa100160e9801301420014300864d1f3611ec17380d681430284148816883c311fc11441ad86fa0b3c0f04169802606b40b481208453121444f41e1871e0df40ca4121868e0be47a2835b0241074e0d6801303a612c47cd80a483a73e6c11741ad800a004c30081d3035a11ea0e9c013026e048e1948f8e8143004c0918f9b0141048e091801302d2074c1a34169854205a428b8228824707842c7831504a2004c09190650ca5048e18a812283c31804009800505260af47f48f9d08f60de455f82e7026e0a6c1948bcb062e078429242bd835a004a149c2a1064a06b47d3847a800b3e6c002427ba0421eba0b4c2a106220c9474f85d11ea500160b480050072161c14a808109ba33f20dac3cb13f617847da81b4839b0b9c25e4169802600140e682e70b0e0a4c1738295003e20d422b8168839b001414881cc83ef046c6898ccf1772304c119880a839b004c00281cd04f60af408d81f709da161c832828d0a5207d432882890d0d0af613d81cd0026161c149d065072614a213dc1f7039a004c29385d1000a0d0c2ed84190baa0b9414482e7023613b434341cd800a3dfc0e6827b051a41fc0fa8f4884f70734410800500260a5400f8c4a839b36ac41081f7000a0d1400984ed07361a1c0b9848d101906d60da81cc83ef00140098b351ace3dfc33340059f3600120ccc2a1189102860cc858f062a096413d801b20820282002c013000a07dc149834f0c520292149c013000a12b441a422f896220d2114c2e7095a02920fbc01305ce00140fb86290026029622d8ea1014907de00285871d81074e2c38f8120b5073619e90830a9106d681d833c814b07bc205400580260584002906504f500160098161000a035c76390650452161c05240d7a0ca41342ea8f8e800b161c00982e720ca08a40028b630a5502960528005823600e4117880b000a2f8c5f78bf5036a097406b82870d6e389c3cd821883330c943f241618622048e192834a8147073c648406d8afa1bd2009c01300723e6c0518f6900da0b7449a89470c2a0a4a036c1611f36004c0518f69007201b43ce860280db004c2c38f9b20ca07dc05189db00723e5c03685870c1e)) (q (ReplayFast.packedGroup 6 0xc6c03a8c5d0922290c671407582ee321201ec49119c5003e37b82f680133394674800909ca3212005c3ff1f8a338a004cce9001633840048b95190a021402f8ce5063606ac0078ce5084a0c6c0568aeb01d63354130825d19ba334403a87070e0a1bc4330803d0f5a338a01ecce5017600f465781bb19f60c0c11f40bb87f6100c559835b19bd02b60c88ce5084a01c439084ba80e300d418d86590335003e6768c8500be0c6c6728071165e1c1c38180ad0e3a165c00740ad86361bc45614071990a0214672831b035500260058ce119d200246748ce306ae32140c880e919aa017c6728425063603440388cd11e1e2922038c0e901ce02e43bc824516e100266728425063603442238c8500be3394212831b0e0e1c0c37880711e5a0022038c0e919aa039c5758ce5017629d4130826304ba33746768cd100e20fe47a18e4900620d442eb824719f61d6431c852d058d01c60748cd504ba33441318ced01ce030a005cce9001601c4671835f015a2e5407380e919aa098c12e8ced19a22acc061c09d17161de2056cce919ca109405686650e1a01d2056cce9001601c4671835f016602b457580eb19aa3214131825d19da334455983fb007a05f42578caf17ce3aac0dd841c815b02b467284250186195c38e84ba8187321401a831b033501c66728425063601c438387050cb21be433080c319aa03a40758b95190a2bac01a819b9006339a061cce514ea0984131825d19ba33b466880c3172a0ffc01e8caf03763c5c66f80570e4e2bac0cd81fd847232120cdc0bb01660d641f08033076a364c29f9020818733440738aeb19d6083465782451b5101c618d8ce501a211041ff8b9501d22b2c66a400b99ca33a4212800b172a039c03a8aeb190a339418d80d100e201de0aa8ce680e3016438387030cb20024000807080eb0c6c67280d1088d002e6728ce9084a0344042800b1846016c0cd866c801732146748191010a339421280d10cda0c6c0598a7500b22bac075832500ee0f8403a8ce709ee1e1c0a881fd20020ea42338be7037e002c061432589ee1f6a18dcce519ce0bfe1ec8cea85ef0acc67142d1878633aa15ec3df19d50ace0bb829f8922317211fc17718b908e60be8be6844f321457581a7029e34045f341e783263f1a0ecc7031e45028e52f862a804300842c98cb71fd100860f380a303b208ec01082270d7e11c47f4849d07d20c6c1a98239150e162452c42398bd20c7435040a39fd216342ed849d0146008463e8a8706360d4c11386bf03ce11c41f480438086363436a40a3893a0e6c18a83531fd216342ed8c7d150e089c35f80390145089e24e822703b20e6c188849d0c89089e7f4858903ce08ec0108aa105a212746e5861b044e0d4c18989e3150d089e0f3847105323fa42c48aa105a20fa42ad868483cf3fa411381d9093a079c6e589d90041089e24e839b03cf089c18a8311150e0a6c1a982d117b61b1c3af889903cd089e18a8311044e3b9435f4227950e0d4c6ea8021003a028a0f3cdd5004102662c785db1d5e0c54148862b08220962015c22303ce089c4fa802b198a28c2015c1e7044e27d449d8995005625744878583096a026451d4227844e185451d4227921e16143468a2709461b04487802b0d16257210bc109035e13c20f3c90f147615fc30a868d144e00ac1b3895d09463efa0c2c2b31fc61b1428d87130b4904362c286488133243c10b829909fe403445c86d50e820af414f402b821a265401589f50132243c2c284a90c2e1b0404c890f021a40ec4ca409981320b9c5b44099821a265414d802b095227d445381091c8a1af436286d10d1e1cac04c816b0572284c7788a270d1206bc27783ab0259026617b809882f708fc142834e805704344ca8a3b0056243c10b857f02f6073c81d8b330d8605ac3a1857507da2a72015c02b0fc905ee51d859302f62e3c487417b821a26542bf8217039e126c5998e4302f612e2015c32f030a28ec08689950b1200ac487821703ce16bc1a1834114fa12bc6e241e7a052131c823402b865a20fc1958317021a265414786dd171e033c0e58337086e1d440b5802a830b28ec0868995042a061418b81e717661b5436b8b8f1b761d0c2c98e451fe604141b38cf9146106162c48f5d021a1f94113410d8bfe043204cc1850132135a086cb35042a28ec15083250622394c17f82e709ba1f941a5890f050a15742bf823903921abc37e8dbb1426043415a44dd839e135e3f2890e879f15541e744c582222522261c0370ed913060d78f04897f006c6cf44bd82ee2eaa259c1df14e612c60ea81cf12111016202890a892f187439e8e50891b17a415d86cd0e9507ae3878dd717ba129c0f5447d8afe340a20fc41f117911d60de84be88c3175c0df81010b5904a600e812888bf00e47ba44539d2616aa227c1d70d61110e42d821710dd10d60e5841b8bca321c363875f0072181a20cc461037d102e21083fd1add0e5e5588815072e1a040a88ab4872f205442a8aa280c3162c030408180320e5a030cd7b00c202021dfcbfb15520efc5fc4401998a00121f5ccf900090f2e6f282b4801717fc24f800b00650d162ff83448757100c0c3439f8b0e322c3cf907308bd004e7a2801303590e4e20d8004871b0444507437f8222285a1b3c11114250d8e08888f686a7128c25388ee868f) (ReplayFast.packedGroup 6 0x6a40348ce3087201dc06783bb04b609d46688cd5015e1c2c0cc872519be16641ac83e1174101366738003076e0f0474c804d19c101de0348001166e06a41dd87ca80e3012c5ca406980d231740018be702ea3212034c07100ee2e546728069008a339c27084250126000c5f3800900021a0c1fd840f19be010422683cd010a110438386f11c3e1bac38b87b70d660dbc1b9848b19c2308c1a8823b08660a24233849f0669021667280e3190901de00181fc80eb0d7c2198d93092211b2038c49119d101a6673800317ce2bac01b80090f723392026c46302c5012e0018238807f1fec3348f8e807b000c5f381a3190a00ee0ba8c5c806b4284739840a802300ec40140038d1a000a007c3e119d600d480e400d87f6103c0cd844080073394673800f007e337c6738ce5001a0edc0048001190a000c1f0807919c2308c211818d00161c0c3bd400b8dda385c1d080111c5d000e6728c8501c6002c674803f19be339c00683b700122bac01e8b9501a6197438682b319c61084001403d81c60024000808d1c3201341fd840f19c6022c21084410e0e1c1432c86f91006376c0038caf07e2092c12287cb19aa0cdc0708cdc8017321425b803f19be015400683b7001600240258c2300d204642358c5d07c200f467b4069896e059c1f0846a8097339467384e1001a0edc000807915d62cbc0c880090e121a6455d403f99ce339400683b7009633a46428191084a138425d80e30e461c2401f8440809732141b2800d0002012c611807907c9012e6728ce709ce038c00683b7007e012c62e84910185012e672803f001a339c27380e3076e002467b867b0e1a112201fc00107f6100c0268b94807b2bac00486770cb6034c5ca85f3006b092c306400d820a002c3088ce714ee00345b4837900020d7470c8caf046e2e52006c47b0042362c7df82971bba254a005c00919ca339c005800d006a00f401f816710ed00fe672800f19cd00f60058001025d00d600083cd07b6337c575805500f900366738ce505fe339c672800d19c2112c004846319d21384243871715f63212006cce719ca00d46738ce507820e740058c2308d611bc25b85ff0bee3214273800d137e24a418f8299091900d60078ce719ca0f04005844b001221dc24381590e323aa4575400b876e339c672844b00120004675801700161b3c0268b95006a0ea4354803d0e32196c0698aeb07c23d1201ec00914ea121c24484e101421064674403599ca0004367804d172a03641db8ce7089600246708423190a139c24387171651002e3678f45070633ac67280010c22403c0008771172a00241d7800b110a22242ac8886801f139c6424009990a0504000807715d600246118143172e2f9a004c07715d60004673815100f22f9a001c3ff088100060018c5d000201d45ca400180020024001878d18ba32140ba8be701f61e5a001cce5000233a42128009016e0404180817319ba0c14150819d19a2000c5ca80e701d22bac66a8c8501ba139434c8abb0282089a001c0090602337408080b702e60c14668800119d20674672842501a2000c66a80eb190a2bac02c807115d9000e0048101016e05cc1828cd106023374133800119d2067467280d1050a08c40078aeb190a1394001817d03622f9c0a080471c65003e672800119d2109400485d50ba6034453a806900b200d440c865f0ef2338c201846119bd000e0008ce919ca0c6c087400199ca000c66f8001001e2bac85086570cba1bb470b870d077233842318ce7184633dc62e8c8509ce102c01e400f8002000c66f831b19ca03ac073800f19aa2e546428ce1010a100c2318ce71846139c02d818d02fa083c5f38ced008e00fc3318e1f0e2e33dc2438c5d08963d7a01fc0090ba6339453a80a902ee08b41188c5d19a206d478e4001800232140078ce108c6339c0a58c22801f000c66f80e7015a2e52000c1410006337c0048ce515d6003c6708423034e03fc6588ce705a600fc66e80011729003e231814c8007339400784230842338467184631846000c0ec8aeb029a012c32b8e1719ee0a7a025caeb0636034c5ca80e90be5000e672800f084633842318c2319ce03440258aeb0006321470f84e70d2e3afa007cce70356012c575800f02aa3212025c0090ba60c6c67280b301d6012c66a8c8509ce02c4237835907c20a9c24f90451bde14b4316863b01de33b2058cc8501ce2e5400485d305a603fc231901102b208e2007c1ab00120c6c6728aeb190a139c0078c2305a603fc23180b119c201547548719090e112c08f400f99ca3214001867b0e1a3c8a001cc85031a0c6c67280d1024e000c00741ab990a33740d58aeb03b303ac1a641ab831e00045ca831b19ca034401a800f19cd000618d8ce501a2039c0748aeb19aa32140c78ce7001e0004070400f89ce05547188802801300245ca80e9001e17ca070c05901c20762004c0091909066e2108ce28013003c575803519ce002418d8ce509ce200c32e870d02ee31740cd83ff0079066e18d8ce501a2110421082f6801f339c004831b19ca03440738b95190a139c0078cdf08060acc061cce308420a4c78b40bb88c6308a007c00f19c203ac0048a7506b20f8482285450b61003e0738b95190a0024672800f07fe0bda007cce5190a339c00484cf0e0a1be40738b95001e3212056cce50806)))) (q (q (q (ReplayFast.packedGroup 6 0x4e03c8013123a01ec6628087886a0012009c07b0f92004a03dc7c9130a021c03d898b0476022c4348093157e1d942ee84b5003600b415184151069024e4c2807b131625ac2b1860b0eaa027c0498984813f021c08281111dd200d204ec75501270754603408b80f6262c4b58485130a08ec2b181d50116231c3b1898d0bc22f544c4408b880e0ec44c687551dca18142f1898680f726146ea807a810f25ac4c28977010e24741b485810ace075477b852e810f021c4c5896b130a25dc1b485810ace075428e87370d8e0ad408482eb10d1021e4bb89850b02252a042c98b0abe24740428711118d02164c5891d03da17942af8c7f04363d3203dc23b00f31d1c4c5407782b62612038c9450d1623ca034c25f1ea1017e280847c80b71414294405998de12f464b4051805a0f2201dc9ed14690056257803b002a16245df81de808b176c7dd404183763fc2007c00f000100ee2c484af008200ec0c18491008a31f2026c4b114d500460ea8010809712c466540458c46173c1864041807601140204049894e04ca022c491030501062c4801500763fc40e481c7030601042c485ab0c7618dc18486230bad010600a803b0b120fdc0c18ff103920dc41fa85b314a61f040e481c7003612bc26a842901d21dd40418ffc8077162440b8015095e162473d8412802b162425783130b4600ec076829100820964128809d002a16ba020c03b0b1212bc189862b0736168c0208245102d010614885cf0626166c2c48255019a027419b85ae8077168c1898589095e12441fa80410c560c4c2e78291171a3a8c18683bb013a00ea020c5a307ee0fd42488093062616240168019055213445c6830d07760a2c04e8259095e0e6c798403b8626162412a82591ffa08842d64037896e387201ac035044623ba01ac021006a27fc2c181d1006e2814094823a806f00d44ff8583006e281c30980211baa01744a040358e8e00dc5038021140a00d400e8f970afe280a01aca05128200d421a8f9a806b28144a08a01006a226201bca03006e281401c81cf00760a6c721869f0d7a27fc368908720b2280418b803d8a02093423e403b980625f201bca031baa250414c868b0d7a1b4401b9059062e134c7b040378bda2ff44be403584e21d52008c1cf10ad003613f8c9680073e6c00880030b0e0032008cf8f0a0e161c7cd80030d4e13341e3801102f2315c12f40119f1e17543078011028d00362d5907514a5000e0068ecb1f1e0f841c38b0f0006150c0988e0901d61fea001c00d1d963e3c1f08b0f0b0e0c8400287470122009c046801704ae000c3d2815d1a0d003602485111b4e161c006807b040201240e58747076e150c0e18ed308d20f8430787fb028e382401a8037028e3af419d824f02da11ac03c803b0682000401e80391a5e34b469283d3175500f60158fd503da22f40bd893e80770d2464f8ebd105d00de2c3815d0a6a11aa01ac2e702c9004605e87a8801f1f74299400d84462ab2004c7c50569000e2958525070e062c059854280033214000804b172a003c66f800307f61dc2001c04b172a003400180590b41000e0088ce501c601a4671842b0322022c0018be7006a389472f8e2702ea317401e800f19be3394071806919c6004421581910116000c5f3800906b200dc7618c22806f00040258b95001e337c028809f045a023407e828900660c2c178830303660864668403580962e540078cdf00a200340468011096e000c0008a7504b600d46118037007a00ec676826304d233541218cd0807b339467082d100d2338c1ab86f10586339201dc3591bf610ec2fd853f019e175c4068139010e0a9c0de82aa806f004467284e501c601a467187071afd00d60018be70022339427280e300d2338c21584450fa61c1a007c00d00962e540088ce509ca01a46718009006a1682006c01119ca1394071806919c610ac0018be7076e003466f804106aa0ff422087070dd61e4c673400d801a3384025800f172900361db804b172a004467284e501c601a4671800106ae00dc66f82c30de2003201bc06919c60d5c0088ce509ca038c21583fd08821c1c37882c2801b1c1c006401180d2338c008842119c900466738011057a2bac056807080230044676807719ba063c6738ce900d2338c045800317ce000401d8aeb006e036c0268267007a005201dc01119da01dc66e8ce900062f9c00080a900b601141338015034600ea02dcce900be338402d80ba808b33a40088ced087a01dc66e818f00d2338c045800317ce0004337864b00962e54046804502ea027c62e822d0346033c13b828719a9013602c8084802301c46738ce900220af4575804d19c9004603b8cdd04de063c673806919c6022c0018be700222bac02c803701b602166f988028023004466f807719ba09bc6738ce900060214670805f19ca01a4671808b0002038c2738d4f0e1a00360068770810b0f8423183d0802301dc66e826f031e339c0348ce30116000c5f3844d00222bac0be8b95015a02140348ce306aa000c5f3804106de1b9c37283ee815b0edc72c40a981c63392008c05907aa036c6f98010810b0fec341407799ce000c5f3800919ca139c03b84c315d501de6738ce5000233a40258b95011a0cdc676804d01c6139c03b8ce100d2338c1ab8ceb1a2a1bc4383877a80ef0004046833719da) (ReplayFast.packedGroup 6 0x171c28d8fa501510166188856d060d011e2c183ac8017315c16a40079cb22eac02380d101d634bc68b800b01de01cc074815901da325c69884e71756016403a8d2d08420ffc00387051afd001e37c866107de001c04d40ef992e39645d58c2704f1002e72c8d250016309c006400b808e34bc2118c9701a239640a08d3109ce0f040068159186a0634005869281db08b411a83191cc2332a023c07d008e03a672c800c81b3075451a40c19bd22ab406c4099852a0d32004c2230d1a22740048889094222ac30a885b021a36ec04c821508862cd434588628133002444488ab0c2a073c06f40098132002466288a2801322ac2bd80991276002434686150d6a1dac30e83230d8e1b640c482b910b50266455809910b615fc28c868d0042185430e86c71ffd026606085190d1a00844558615062a164404c81cb056a1b1c30e857b1146176c6e440998a321a3401088ab0c2a0264451857b0c3a1b1c0ea82b481330264060c8ab111215f428c868d0042185406088ab111215f428c868d0042224c0f2888911260d941b68ecb114502c62ad8f84814b335c0584083966a09045b88081864e3aea02ac32b0c6500ce7228008805f015400c4027804e3d4c0db802f006604ec5b48e390fc900ce0138f53036e0ca2017c1370651006600c8116804f2da416087e48033009c09d8c550032046c2ee838305b5009e00c802f004e0f14568813b0bfe0a942ee846f096a02942a582e50a8a3704152854b0689009e2ed813b054a17fc19485d6803300bc013802d0d5200646d580810106009c07440198032009c01680ed01de0d1479885210a3e00ca077c13b005a3154152904b1f4d03b617380ec810700bc00c808303a503b6152813b005e006401680270d5217fc237904d075e020a074c5db06f5019e00b847b00cd039e30e8d8b0d8e0a6c15a81cf1199038e309805c81c3087c0f783b5208a0f7206ec1af02ad036e25281d50b020db40c240d987f21ed2069c2a104121bfa009ce450025033630e8647018b1b1c15640c39c86004a05ec299043a316a033c08d1772023c63d8177195100ce29185db1eb217fc624891b006500263a3806710e221bc43680090d1a004a033c86f00ce21ac0ea803905d215ec4364087803a181a033c86f074a021c346801310ba0a642f280670cd6219a033c06719f1021e1d2885d010e21ba030c4fd0a5e07542ad8e6a801300e4061857d019a002405080c510c9002606680c30af602f426d8dd70072034c004886b1f460ae46824009818615ec01c80bd1bae136c06680d309be00e430083150c6a01840e58c910011018618a863505220c8436e806108f63d9410140d390ae213c7218fa3039604141f5880a819b0054061857d0af602f46eb8039014222140e58e4d0cd6155c15787531106218414b8d6b12aa221c31884b7153503160e58c90818700e430a85e10f7902f62f080391f2902ee43e874710fe00e416c80bb11020314843868d10f621dc2f1866b0f7a21d42bf857d10a2008c43940bb807239342f0875501761a3443b40bb951e21cc01c82d90cd61ef443a857b198a010a05ac1cb020a0faa059cf3d19f102b672e80ac816300540fd40af828a1e2a056c583089d02a625281f681171744045409f8a1607c204ec4af05b9024e1c181ac811717343fb4085906e11da03dc10909460602033c03900cd01e603c874710be1a3449489331262088c08488af039e0e9a03cc04312661a344948bd312621d843358927198a0b6407a845e808701ec46b80791baa24ac345808b05b236ec324804312da01ec00a833880f301ec04580850a2a0b644e285e100f21b1c3af860906d619e419c861c80f301e4495807b0811022e04284a71359021641e807b11ae010c4b6893b0672268416c89b70942187436384d90a2a0b646ea845f138901ee03d82b9135901ee03c892b008625b403d89c50222162c52c849d05320b646c58015084d01ee28a804312da00e472687551bae270c03c892b151e316c4d0893b155501e66ea89c3138a010c4b685150bc200743038755151e00544d0404380f60a6c28a80791c861af436480431baa24ac2f4831d057607a404282ed00fe077c43c876705220424079408580f601e472186bd0a2a375449586c9063a1e442f889c0808701ec03c8e430d7a1b446ea851512560bd410a86dd11ae010c4e1407980f214546ea892b063a072c148867f0dba396410a81c117661de436a82ed1b76320c43c407b85e214544e28253003a32447d181cb020a02847748aaa80f3073c46b40438086145203bc021021600d2009c01300f21d1c4c5807b130a01dc82f803480ef01e43a3898b00f62614783850300261a9403b844b05ae06e43e0407b80ee24742b2816080f301dc4c38747010901de03c808b006a007403b807b130a172404f88c70eaa06844c6861303d501ee03b801d0116008400986a5210e01ea03bc01d130e178c30387550e5e022c01a80130126072c03b832103aa261203bc977000a01da049c01d0c0e1d546eb808b1ed600d2045cdd51316022c0498985013a027e00e85c9118e1144726898703422632049c0131baa262c00e905f01e2261c0e585e30795022e00987c9011626141cf8896811737544c5801d020a004c05a822f12ed004e03c8013004200d455f8fc880f726344bb85311311)) (q (ReplayFast.packedGroup 6 0x42eb40359df23efc73740179bd6064c0e081f303ba02e418a8152800f004411180070b0e00d47cd8f07002e2ab402b856d000212bc20a40358446001c021868d006a00e4012895f0c0a01dc40f87551bae01c4033894709b622ca033c75b0e721d546eb8039004a07b42a88aaf0d1614342dc40078022088c2c3842f0a2e00442c390730016010c200845300ce001c74a851f0349001e008858704461004020907308a600e419f85b3000e016406040078686001c6984067852a4102003c0110086001c16240118d1a009411d8079002201ac257806708b60414557895b0862067c01c86ab173501e6008823b008611fc17c810500721a34105401180860044346803480230044033806b007203d4012823b002a08a42f286050eaa375c7db80d7071a398c2c982810185004611d89430022206a035c2bf00cf08ec021806713aa02840e5806b08fe106c4a6406b8142072c012823b00d6226c4ad406b8142072c11d8c3f0eaa375c34a8c870572250a033c001062a019c2c8823c80cf08ec01286ab007202840e5855712ae05bc2e18496800f010c01c868d006a100403f800702be0be2031c37d071e127a02ac4810085013e2c086130c8e031435d404d844602946d740318bce2a5c01584730d4a010a016c36d07ce02a2014c58706421a941c0804f05e5005e7838f9b0446379a000c0010f09004608889428003004400b85cb005204f409b80010c4217342ec85dd0f82154c1d9846309e6019c12f4029802e004400085cb0b9e0b841a19066802f00440f482b7050a176c2ec85dd002e0d0c17382cb00522a145338a63031e00b4004812b010e387c3ad86970d46084410981d5157619ac446402d8c42188c30f81490286292c62080a28053004400b82cb05ce176c2ec801d00120a440ef84b114ca29840a48143148a3104528401780222a0c00e82910bb617640ef804c8023176c14881df0bb200445418a6b007212c2008c29510120a342e6800120ee033c2ec85dd05de427c1648043002200e401a8a8a8023176c14881df0bb212c40088a6f00860f6453840118bb6176425940018bb60a440008091011a005c71a802d14e629fc527802504660ef43d187a70f42165454840018022000407590908023000407581470196187c52940018bb200a42ed829103be1774000800909622914532814f14b500061488011005200042ed81df003a29cc14880110052000400e8a4b003a00440ff8a78800317642ed81df05de291c53581ff000100a600882910bb617640ef802901ca041a014c62109f2176c14881df0052202414a81470022172c846825f026a11b425b80bf0b2600c408385db0bba0dd40638f0a8063176c0ef85d909622914534820714e500b614885db0bb2005c71a8e3b14e500a62e783610023004413985cb1af203ac00d802900fa368c0fc81371bc21cec02a40119c9609cc14885db0b9617740fc81f5056e006c016803100c60b2c236846f208a0edc035811d072e1b7c0088a6514c202bc528406b8bba018c165879880c71774031838b0239010e3a3868d044603ec021806b0042026c03c80870eaa375c38a80b301e501e607d804300d6026c01c80790bca181c3aa8dd700421c547868cf880d7026c11180fb00860b6405a80870eaa375c396806b01fa15fc46a866b198a234a07ec0431376236c33589b10167073c05940b58136010c01c80790bca181c3aa8dd70d161bcc6438c5b016a234a07dc09b05b208ec043875701f61924111837681f7276404d40f38946235203cc02500f1026e11188dd05b21a344de84a3013624c414c80f3002a269c2c28d8b0e3e041417c89b281e7026c498868d137a128c11188dd05b203cc4d385850d820a645ed88dc81e725cc04d893105321a344de84a30446237411589d30fea273a04dc68d137a128c11188dd039e026c4b9849b0afe273a04dc22311ba0b6400a8b35038a269a039c0f3004a1d1c1bf8073013627e2079c0250e8e285a06bc26b1045034630c80d0818708ec0108168806b11e401a404b83be012a024c4790091027627180c2812f18fc1248330804b134c6018097013a2e9411d80f30992035c0b5878d004200e405081cb0aae255c2ef89430b86009206bc5f71806025c04e8ba5047603cc2648641062e00e405089e101f6072c2ab85c312ad0276257841701ae172c04e84950c820cc47b1828e81f70b7c30e86d9007211543be891e812f03cc04b82be81eb00e421887730731025e2c48ba51806025a079c5db074a300c14e82cd09a61f8404d80051c9211d47d840c1895a37a455680c10dde076a077c0870ce5034600e80d0808f075c02340ed9b16171c560401f9d2a007c29340bb8a86149204bc0970bde051a04fc04911e900d623f8034810f1a341d2801d0c16393407780f50446021c07980ed03c202ec24189be810f03d4077801d0c16021c2f18e4d076e027c514848311522734422839e81eb03bc111801d0c16021c2f18e4d01ea11fc07d809f12220e5451940fb80860e5446f40f594460e5448140f3905211fc3f7409f875e027c39f8c69070a1d2480040ef803a182c04385e31c9a180458482e30ad605c2076c2e702ca1002074c58d1979036e6f1819481a3125c2da85c11c55026e601822a80eb176c13d40198d5a3ac400c407386da07542c080db0b8a) (ReplayFast.packedGroup 6 0x1b2479a85f1000a0c5c01e80008133002c04c8223010d0266002858105fa00ac41c80050a5e026204dca890133390c00e403b887e010a002c0050075025e00284c480130014004408d800a039a045c005083d00ae002802a810f00142584085800a0d8a041c00501a901fe0028a1880f700141324075800a2892039c005206d01b60028fd480d300143804065800a279a02cc0051001015e002882480a300144ee404d800a24fa025c00511d5012600288f6807300144804037800a245a019c0050f4900c600289fc805b00145174027800a2592012c0051435008e002897a803f0014466401d800a248a009c0051305004600288bc801b088c0028913001a265c000803b1432075c008883d000a00344cb89130002286401d81d7002212ac72186c50e261b0c3998847142e0dfc01689f920320ccc0344011800a1b8c24d4001800a00443808013142e00344cb829b00023f5438f40118d1a0014009837f001a265c0008a3f0022258405785e9095e02e2008c005001a004c50b837f145600042c686e10022265c51f82e70bfe04dc0188029095e010c7b780b9025a0c5c1b2809920da3c1c00f807520fa0efa009c00d198a0482008c005001a265c002800900220a6c08482b10d8a1a3c3468a2b0dc606bc5bb81870e02025425680e88023001414d810905621b14395868f0dc21a34515880700f62ddc6e3816b006e1c02006c005001a1a34515400d800a244c0068b35042a00140008fd5039e037c00a89f8801b00140068a1712c20a640008fd5002a1c0438f400d800a258400284df0dc600044898fd500ba24ec38040018016001406c803b108e01cc0068c03132e390c36186bd0e661b44058802b1dca17d463587fd0b3a258418b8c8902d612b41678499012e00047e9400d800a286401186fa800f0a8402b4005800e00340088013166a00740268004803b378c1118e608027001c0068011004e003400380870eba19f43aa8dd70d1a004400e800506420fac1c98043020a00cc06e8012803b0034634800700222ab46f480da800f004400681b7000d0036008800d0a0600742c380071f3e079c100400d801a009400e80110446012a006c025001a266400e868d004200e4111804900a201642bf86f480b300844cc895f007201644bc86f480b300e472889fb0b0a2ea449e4051933200e4028891511762ea4465405181de1d6c39c802100a201b417d88ec80a3233c2cf88ac809300e402488e7122201943f340499332008401c86f500ca0e42006c2230622007400880250072161c0258005014e0104028805918a21fec1a1800c803b004404387551bae1a34010802500fe40ec0e780d10446021c3aa8021009200a40218015003901fe0088223010e1d546eb868d0042009401c8601009200a40218379013e185400a801d1c86072c7cd9085010e1d4c6b5875b0e7223e447985e10a0218c42ca8537096e0e745be401d803a1cb2024c223010e1d546eb80050396020c7218999067a1cb200ec039009223142bf89808023088c15f801d011601fc11180250d9e0234008401d844600e40458f9700fe15dc00e8015010a05fc7d1408b804a0074251809b01161a344f0408b807239343aa8dd704461a34045409b8d1a288a046c0870eae007435584050c91022e00a809c80ff0094045822300fe00e4010801d1f2e18f2045c223011600741f1857f0249022e33c8576810b263c2bf88c880ff19e415f404b8052001a00ec2230476021c3aa801d076209b411d80870eaa375c28782bf03aa390c60388cb127616e201dc04b141a0444253807f007602d2025c83d009501fe025857901460c5450c404b8076264414d8a210096002403f86cb035e04245bb82b1017e1b1415c89ef0d1e1c4c3958a0d010a061c7678403098101fe025800900762644365810916ee02fc512404b80962564046803b132228e418e85e900fe022c25682f9020a02e2045c043011a00ec4c88a39141a0dac088812d017212bc102404b80fe0b9c04580e50446012a045c07f0086023401d8991053628e43098833011628341b5871f025a08142578a19062a0302045c4ad015101fe04d813718aa026c09b82e7011600ac2ff803b1322023451c846d00fe12dc151827d141a421435e8d6b0c6228d204dc08d0076264451c89590bd20c7404d802b03da02cc05e409b807626440468a3912b20c7414d8ff90c9e315201dc08d002a00ea046c833028e02dc35385f709a6300c1d28c6b013631340008e2280771a343658a211472184c01d80090df604247df8f1b12b210340c0403b8d1a1b2c51c861300762834088808d039a0282046c68d011a289201dc4ad13de1a343658a390c260be47508105022628d437d8a8f0ed61ddc3a1803a81433efc4ac403b8622184c4198fbf1b16256414b80a1007600aa060c58900cd02fe14d810905621b14395868f0c3628840d7807b02d6387425b8a1909d60ae4042408d9472184c4f78a2109421bec30e86c7011a04fc4ac877f095a283205cc84d1c8a05ac35e8655092902d65bb89908167041408882f9141902be4b08997063a28fa056c1d7015900060008102815300041a340a3800208f2050c0010ac1026e00087f2811b0004614407f8002312203ec001204101e60008ccc80ef000463e4071800238da035c001037d019e000862a80af))) (q (q (ReplayFast.packedGroup 5 0x40028019005a002c0118030801700b400288e90019001e17c87fb0e8e0064662801b08b200cc29080770a3e00fc0298007002e0df400580790056114c00e800e806700cc00c81228067001c0198035022a03dc00d803b0a0e150c04780388077006c0038033006a11641be81150076023c0f1846500ca15ca01dc01b000e00cc01a811501ee00e452084650f1900e622c8509093100d607b903d1a32340406484bf022e0e3c18785d50a5202ac313878e806700cc3138007152a03dc05d80330c4e0e3c29540338b0e019c00dc019000e18943148457003600cc1eb805b0baa17442838503006a2a5435480e0806b001c3488bc1011100ce00d80f708ae18a4312800700a6148c2ea908f0a85006e00c83290035002e00385fb0a2e01f4005401b88ae18942914019836e0be42658747000200ac00386cf044601d40028087005a018430980cd0f6200d2004c1cf0021001e3a38f450012001c63b81cd0dd20b9c09b8cc506fa058c7e984570931002600382230012006c1c1838920fe006401c8001011e02442b8805700b20ef452a802b0076010c0194039800e018c4aa80928033006400dc0070b0e088c2ff8007003600e4294850308ba006c003811701e2074a01cc06b03b9006e0038039000e0e3c111801b0e9a117201cc38f1d9500ce0068b3d160e1654039402f966a034c0408224800f12b422d800708b20bac017400788b6001c000807b005a088c0028f1f005a041400f807f16ed001e22d8007105a18bc0174007844600b4002845b020a000400386cf08b20d94017856b005602b401b804b03aa013a003c001044600b400384fb000a116c0238033007200dc02f8613001200bc02a809b013a35745e3809500761ffa04ec57900ed026e1118005004624ec0254095842e02547fe4047800200b4002858303ae1cc402340138222004a030c061004d026607685bf1ecd01be0438ef8808f01b43244031809600c43098046800f17fc003404380de010a041c567008500a6000802880d317ac6e140658446029202fc0a9106900f61118068805b1a3401e80650042003467c8105005a186c00a853901060a0c01583ed14ba31d43a0403d80ca005400280650042020c36780430ace1fac006402d8002128c016402386d2010a000c4d318062e94000401d879e010a005c06b055500063a3822305fa00ac006850100020074367800b01ca0014043807f1cd6026a00ec5f705fa00ac00e801103da17ac04284d31c8202f200ec2fd005600042c481cf0afe008c00e805f032e164c3a2402385fa00ac030800b0009000617e802b0132008c026822300961a2c36186bd0e66) (ReplayFast.packedGroup 3 0x54003801706220024000802d0036000c1cd800d00da00140438ef9085a003a001c007002e0c44004802d003a0064005801d0c4a00b40378007002e0c44004842f000601140e5804100560ad418386bd062e1b24034401d800201b2005c007005a000400b83110012006c07c8613006e002c58481cf0131006e02480e30049006602e8084802315fc0064009805a025c004804d095e0302004c001004e184c008810d1b76002200bc5ff166a01c4017400980120ad2007c11100a1002e0888024800f1d1c00c80070016020c002400b8446001c0ef8747000e088c0438ccb001612d42c480790b65002e3a380070446)) (q (ReplayFast.packedGroup 2 0x2c00082230012000c3468021000a0232005c223010a1a340e78021000a126c0094009800601ea002c03d001200142bd800c8013088c346861b0052000c00484af001a15fc024801f010a0de41f987770016123c015400b8b2a14b400186311c0e12dc04583a3092500260008011006d000e3468015007a) (ReplayFast.packedGroup 0 0x1d1c00382230006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27267 : (runProg 6 (evenMask 217) (s27267,get4 s27267 0) p27267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h80 h84 h90 h96 h104 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27267 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4548,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z974 20),Z5769,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1931,(R (R Z7135 u28 28) u116 116),Z1931,Z1931⟩,Z3071⟩,⟨⟨(R Z192 u84 84),Z4848,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z6554 u28 28) u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2260,(R Z7405 u80 80),Z2260,Z2260⟩,Z3445⟩,⟨⟨(R u65 Z430 65),Z5296,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z6821,Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z7637,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5547 u117 117),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1750,(R (R Z6942 u80 80) u108 108),Z1750,Z1750⟩,(R u62 Z2789 62),Z4002⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4660 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,Z5841,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z7209,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z295 u78 78),Z4889,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1274 121),Z6732,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2362 62),(R (R Z7475 u80 80) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3505⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5427 u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1574 u32 32),Z6856,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2605,(R Z7735 u28 28),Z2605,Z2605⟩,Z3753⟩,⟨⟨(R u71 Z745 71),Z5657,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),Z6986,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u120 Z2858 120),Z4236⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z5883,Z1103,Z1103⟩,⟨Z2052,(R Z7281 u116 116),Z2052,Z2052⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z326 71),Z5223,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,(R Z6764 u80 80),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2428 107) 109),Z7516,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3566⟩,⟨⟨Z546,Z5466,Z546,Z546⟩,⟨(R u96 Z1634 96),Z6884,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2652,(R (R Z7792 u108 108) u116 116),Z2652,Z2652⟩,Z3805⟩,⟨⟨(R u65 Z849 65),Z5693,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R Z7049 u108 108),Z1823,Z1823⟩,(R u57 Z2944 57),Z4376⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4802,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z6178,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2232 107),(R Z7333 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3373⟩,⟨⟨(R u7 Z342 7),Z5258,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z6799,Z1391,Z1391⟩,⟨Z2459,(R Z7590 u28 28),Z2459,Z2459⟩,Z3611⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5504 u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1701 65),Z6900,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2676 20),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3866⟩,⟨⟨(R Z913 u84 84),Z5732,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1848,(R Z7081 u80 80),Z1848,Z1848⟩,(R u57 Z3019 57),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z982 20),Z5774,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1946,(R Z7156 u116 116),Z1946,Z1946⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4857,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1210 96),(R (R Z6682 u104 104) u116 116),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2266 u43 43),(R (R Z7424 u28 28) u80 80),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3452⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z5301,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1496 u125 125),(R Z6829 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2547 121),Z7654,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩,⟨⟨Z705,(R Z5568 u117 117),Z705,Z705⟩,⟨Z1755,(R Z6949 u28 28),Z1755,Z1755⟩,(R u126 (R u120 Z2812 120) 126),Z4022⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),Z5846,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),Z7232,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z305 7),Z4897,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R Z6738 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R (R Z7484 u80 80) u108 108) u116 116),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3522⟩,⟨⟨(R Z517 u43 43),Z5447,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u96 Z1583 96),Z6863,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2611,(R (R Z7754 u28 28) u104 104),Z2611,Z2611⟩,Z3760⟩,⟨⟨(R u71 Z751 71),Z5662,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1793 107),(R (R Z6997 u28 28) u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R Z2877 u117 117),Z4316⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4720 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,(R Z6014 u108 108),Z1113,Z1113⟩,⟨(R Z2056 u56 56),(R Z7295 u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3323⟩,⟨⟨(R u71 Z330 71),Z5229,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,Z6773,Z1373,Z1373⟩,⟨(R u107 Z2433 107),(R (R Z7527 u28 28) u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3572⟩,⟨⟨Z551,Z5471,Z551,Z551⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6888,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2658,(R (R Z7810 u104 104) u116 116),Z2658,Z2658⟩,Z3824⟩,⟨⟨(R u65 Z856 65),(R Z5698 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z7058 u28 28),Z1827,Z1827⟩,(R (R u57 Z2948 57) u58 58),Z4396⟩⟩,⟨⟨⟨Z141,Z4819,Z141,Z141⟩,⟨(R u7 Z1145 7),Z6350,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z7353 u28 28),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3384⟩,⟨⟨(R u71 Z363 71),(R Z5264 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1427 96),Z6807,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2475 u64 64),(R Z7594 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3633⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5522,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1724,Z6919,Z1724,Z1724⟩,(R u20 Z2686 20),Z3875⟩,⟨⟨Z917,Z5737,Z917,Z917⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z7101,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u57 Z3031 57),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4576 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5779 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1968,(R (R Z7165 u104 104) u116 116),Z1968,Z1968⟩,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4864 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z6710 u116 116),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u109 Z2336 109),(R (R Z7444 u28 28) u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3458⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z5306,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6841 u28 28),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2576,(R (R Z7680 u104 104) u116 116),Z2576,Z2576⟩,Z3710⟩,⟨⟨(R u7 Z714 7),Z5575,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1759,(R Z6957 u116 116),Z1759,Z1759⟩,(R u126 Z2818 126),Z4200⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4686,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5855,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z7251 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z317 7),Z5211,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6744 u108 108),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z7495,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3531⟩,⟨⟨(R u107 Z523 107),Z5452,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u96 Z1588 96),Z6868,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2620,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2620,Z2620⟩,Z3778⟩,⟨⟨(R Z783 u32 32),(R Z5668 u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u107 Z1805 107),(R Z7022 u104 104),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z4342⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4772,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,Z6114,Z1124,Z1124⟩,⟨(R Z2159 u58 58),(R (R Z7303 u80 80) u108 108),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3337⟩,⟨⟨Z334,Z5247,Z334,Z334⟩,⟨Z1378,(R Z6786 u80 80),Z1378,Z1378⟩,⟨(R u109 (R u107 Z2438 107) 109),(R Z7568 u28 28),(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3589⟩,⟨⟨Z559,(R Z5490 u117 117),Z559,Z559⟩,⟨Z1659,Z6892,Z1659,Z1659⟩,⟨(R Z2662 u116 116),(R (R Z7823 u104 104) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3854⟩,⟨⟨(R u20 Z877 20),(R Z5704 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1831,Z7067,Z1831,Z1831⟩,(R u121 Z2955 121),(R Z4408 u117 117)⟩⟩,⟨⟨⟨Z163,Z4825,Z163,Z163⟩,⟨(R u71 Z1158 71),(R Z6386 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7364,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3390⟩,⟨⟨(R u1 Z389 1),Z5271,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z6811,Z1447,Z1447⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z7612,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3645⟩,⟨⟨(R u109 Z644 109),(R Z5528 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1735,Z6926,Z1735,Z1735⟩,Z2740,Z3879⟩,⟨⟨Z958,Z5742,Z958,Z958⟩,⟨Z1894,(R Z7116 u116 116),Z1894,Z1894⟩,(R u121 (R u107 Z3047 107) 121),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4650,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z5785 u117 117),Z1044,Z1044⟩,⟨(R Z1974 u104 104),(R (R Z7192 u28 28) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u14 Z267 14),Z4884,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6719,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7455 u80 80),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3472⟩,⟨⟨(R Z488 u78 78),Z5419,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1564,(R (R Z6846 u28 28) u116 116),Z1564,Z1564⟩,⟨(R Z2584 u58 58),Z7699,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3729⟩,⟨⟨(R u7 Z722 7),(R Z5583 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z6969 u116 116),Z1763,Z1763⟩,(R Z2848 u56 56),Z4226⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4695 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1098 u30 30),Z5862,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),(R Z7263 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3255⟩,⟨⟨(R u71 Z321 71),Z5217,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z6754 u28 28),Z1358,Z1358⟩,⟨Z2409,(R Z7502 u28 28),Z2409,Z2409⟩,Z3547⟩,⟨⟨(R u107 Z532 107),Z5458,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1592,(R (R Z6874 u104 104) u108 108),Z1592,Z1592⟩,⟨Z2635,(R Z7783 u108 108),Z2635,Z2635⟩,Z3789⟩,⟨⟨(R u65 Z840 65),Z5688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R (R Z7032 u108 108) u116 116),Z1819,Z1819⟩,(R u57 Z2940 57),Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,Z6134,Z1128,Z1128⟩,⟨(R (R Z2183 u105 105) u108 108),Z7314,(R (R Z2183 u105 105) u108 108),(R (R Z2183 u105 105) u108 108)⟩,Z3353⟩,⟨⟨(R u7 Z338 7),Z5253,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,Z6794,Z1387,Z1387⟩,⟨(R u109 Z2443 109),(R Z7584 u108 108),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3596⟩,⟨⟨Z574,Z5497,Z574,Z574⟩,⟨(R u65 Z1689 65),(R Z6896 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R (R Z7833 u104 104) u108 108),Z2668,Z2668⟩,Z3861⟩,⟨⟨Z897,Z5712,Z897,Z897⟩,⟨Z1835,(R Z7073 u80 80),Z1835,Z1835⟩,(R u126 (R u121 Z2992 121) 126),Z4476⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4843,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1167 71),(R Z6442 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,(R Z7386 u116 116),Z2256,Z2256⟩,Z3428⟩,⟨⟨(R u65 Z418 65),Z5276,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R Z6816 u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R Z7621 u116 116),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩,Z3663⟩,⟨⟨(R u14 Z657 14),(R Z5538 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1743,(R Z6934 u80 80),Z1743,Z1743⟩,Z2772,Z3883⟩,⟨⟨(R Z968 u84 84),(R Z5748 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u117 117),(R Z7129 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z3057 121),Z4534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4552,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),(R Z5770 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1937,Z7139,Z1937,Z1937⟩,Z3079⟩,⟨⟨Z194,Z4849,Z194,Z194⟩,⟨(R u71 Z1175 71),(R (R Z6562 u28 28) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2261,(R Z7411 u80 80),Z2261,Z2261⟩,Z3446⟩,⟨⟨(R Z436 u105 105),Z5297,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1487,Z6822,Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R Z7639 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z5549,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1752,(R (R Z6944 u80 80) u116 116),Z1752,Z1752⟩,(R u62 Z2790 62),Z4010⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,Z5842,Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z7217 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z296,Z4892,Z296,Z296⟩,⟨(R u121 Z1276 121),(R Z6733 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7476 u80 80),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3512⟩,⟨⟨Z493,Z5429,Z493,Z493⟩,⟨(R Z1577 u32 32),(R Z6858 u104 104),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2607 u116 116),(R (R Z7749 u28 28) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3754⟩,⟨⟨(R u71 Z746 71),Z5658,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z6988 u108 108),Z1788,Z1788⟩,(R u120 Z2859 120),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5958,Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R (R Z7285 u104 104) u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z327 71),Z5224,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,Z6765,Z1369,Z1369⟩,⟨(R u109 Z2429 109),(R Z7518 u108 108),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3568⟩,⟨⟨Z547,Z5467,Z547,Z547⟩,⟨(R u96 Z1637 96),Z6885,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2655,(R Z7798 u104 104),Z2655,Z2655⟩,Z3806⟩,⟨⟨(R u65 Z851 65),(R Z5694 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,(R Z7051 u116 116),Z1824,Z1824⟩,(R u57 Z2945 57),Z4380⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4811,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6226 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2233 107),Z7337,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩,⟨⟨(R u7 Z343 7),Z5261,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,(R Z6802 u108 108),Z1392,Z1392⟩,⟨Z2461,(R Z7591 u28 28),Z2461,Z2461⟩,Z3613⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5505 u117 117),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1704 65),(R Z6907 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,(R (R Z7848 u104 104) u116 116),Z2680,Z2680⟩,Z3868⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5733,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z7091 u108 108),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u57 Z3020 57),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4568,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z983 20),(R Z5775 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1948,(R Z7158 u104 104),Z1948,Z1948⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z6694 u108 108) u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2268,(R Z7428 u80 80),Z2268,Z2268⟩,Z3454⟩,⟨⟨(R u14 Z453 14),Z5302,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1497 u125 125),Z6833,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2548 121),(R Z7671 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩,⟨⟨(R u7 Z707 7),Z5570,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z6953,Z1756,Z1756⟩,(R u126 (R u120 Z2813 120) 126),Z4042⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1075 u117 117),(R Z5848 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R Z7236 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z309 7),(R Z4899 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1282 u90 90),Z6741,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z7488 u80 80) u116 116),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3525⟩,⟨⟨(R Z518 u43 43),Z5448,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u96 Z1584 96),(R Z6864 u104 104),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2612 u116 116),(R (R Z7755 u28 28) u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3762⟩,⟨⟨(R Z754 u80 80),Z5665,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u107 Z1796 107),(R (R Z6999 u28 28) u116 116),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z4322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4730,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z6022 u116 116),Z1114,Z1114⟩,⟨Z2136,(R (R Z7297 u28 28) u80 80),Z2136,Z2136⟩,Z3326⟩,⟨⟨(R u71 Z331 71),(R Z5231 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R Z6781 u80 80),Z1375,Z1375⟩,⟨(R u107 Z2434 107),(R (R Z7529 u28 28) u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3574⟩,⟨⟨Z553,Z5472,Z553,Z553⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z6889,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2659,(R (R Z7813 u108 108) u116 116),Z2659,Z2659⟩,Z3825⟩,⟨⟨Z864,Z5700,Z864,Z864⟩,⟨Z1828,Z7059,Z1828,Z1828⟩,(R u121 Z2949 121),Z4400⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4820,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1146 7),(R Z6362 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z7356 u28 28),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3385⟩,⟨⟨(R u71 Z366 71),Z5266,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1430,(R Z6808 u28 28),Z1430,Z1430⟩,⟨(R Z2477 u64 64),(R (R Z7595 u28 28) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3635⟩,⟨⟨Z599,Z5525,Z599,Z599⟩,⟨Z1726,Z6920,Z1726,Z1726⟩,Z2723,Z3876⟩,⟨⟨(R u20 Z922 20),Z5738,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7105 u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u57 Z3033 57),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u20 Z995 20) u28 28),Z5781,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1971 u104 104),(R (R Z7168 u108 108) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),Z6713,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R Z7447 u28 28) u80 80),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3469⟩,⟨⟨Z470,(R Z5308 u117 117),Z470,Z470⟩,⟨(R u126 Z1535 126),(R Z6842 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2579,(R (R Z7683 u108 108) u116 116),Z2579,Z2579⟩,Z3713⟩,⟨⟨(R u7 Z716 7),Z5576,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,Z6959,Z1760,Z1760⟩,Z2825,Z4206⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z5856,Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R (R Z7253 u28 28) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z318 71),Z5212,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6746 u116 116),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2388 126),(R Z7497 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3534⟩,⟨⟨Z525,Z5453,Z525,Z525⟩,⟨(R u96 Z1589 96),(R Z6869 u104 104),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2623,(R (R Z7768 u28 28) u116 116),Z2623,Z2623⟩,Z3780⟩,⟨⟨Z811,Z5670,Z811,Z811⟩,⟨(R u107 Z1808 107),(R Z7025 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z4344⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,Z6115,Z1125,Z1125⟩,⟨(R Z2161 u58 58),(R (R Z7305 u80 80) u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3339⟩,⟨⟨(R u7 Z335 7),Z5248,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z6787 u80 80),Z1379,Z1379⟩,⟨(R u109 (R u107 Z2439 107) 109),Z7572,(R u109 (R u107 Z2439 107) 109),(R u109 (R u107 Z2439 107) 109)⟩,Z3591⟩,⟨⟨Z561,Z5492,Z561,Z561⟩,⟨(R u1 Z1663 1),Z6893,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),(R (R Z7825 u104 104) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3858⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z5707,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1832,(R Z7069 u80 80),Z1832,Z1832⟩,(R u121 Z2957 121),Z4416⟩⟩,⟨⟨⟨Z178,Z4838,Z178,Z178⟩,⟨(R u71 Z1161 71),(R Z6394 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2253,(R Z7381 u116 116),Z2253,Z2253⟩,Z3422⟩,⟨⟨(R u1 Z392 1),Z5272,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z6812,Z1461,Z1461⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z7618 u104 104),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3647⟩,⟨⟨(R Z646 u78 78),Z5530,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1738,(R Z6928 u108 108),Z1738,Z1738⟩,Z2741,Z3880⟩,⟨⟨(R Z964 u84 84),(R Z5743 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1895 u45 45),Z7122,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u121 Z3048 121),Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,Z5788,Z1046,Z1046⟩,⟨Z1975,(R Z7196 u80 80),Z1975,Z1975⟩,(R u62 Z3191 62)⟩,⟨⟨Z270,(R Z4885 u117 117),Z270,Z270⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6720,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R Z7459 u80 80) u116 116),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3475⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5421,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1565,(R Z6847 u28 28),Z1565,Z1565⟩,⟨(R Z2585 u58 58),(R Z7716 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3732⟩,⟨⟨(R u7 Z723 7),Z5586,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R Z6972 u28 28),Z1764,Z1764⟩,(R Z2850 u56 56),Z4228⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4696 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1100 u30 30),(R Z5864 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2022 71),(R Z7276 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3257⟩,⟨⟨(R u71 Z322 71),(R Z5218 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z6757,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2423 u43 43) u45 45),Z7506,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3550⟩,⟨⟨(R u107 Z535 107),Z5459,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1597,(R (R Z6876 u104 104) u116 116),Z1597,Z1597⟩,⟨Z2637,Z7784,Z2637,Z2637⟩,Z3792⟩,⟨⟨(R u65 Z843 65),(R Z5689 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z7038 u80 80),Z1820,Z1820⟩,(R u57 Z2941 57),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z6142,Z1129,Z1129⟩,⟨(R (R Z2185 u105 105) u108 108),Z7320,(R (R Z2185 u105 105) u108 108),(R (R Z2185 u105 105) u108 108)⟩,Z3355⟩,⟨⟨(R u7 Z339 7),(R Z5254 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,Z6795,Z1388,Z1388⟩,⟨(R u107 Z2444 107),(R Z7586 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3608⟩,⟨⟨Z575,Z5498,Z575,Z575⟩,⟨(R u65 Z1692 65),(R Z6897 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2670 20),(R (R Z7835 u104 104) u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3862⟩,⟨⟨Z909,(R Z5713 u117 117),Z909,Z909⟩,⟨Z1836,(R Z7076 u80 80),Z1836,Z1836⟩,(R u126 (R u121 Z2996 121) 126),Z4485⟩⟩,⟨⟨⟨Z189,Z4844,Z189,Z189⟩,⟨(R u71 Z1169 71),Z6446,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2257,(R (R Z7393 u108 108) u116 116),Z2257,Z2257⟩,Z3430⟩,⟨⟨(R u65 Z421 65),Z5292,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),Z6817,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,Z7622,Z2507,Z2507⟩,Z3670⟩,⟨⟨(R u14 Z661 14),Z5540,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1744,(R (R Z6936 u28 28) u80 80),Z1744,Z1744⟩,(R u62 Z2777 62),Z3884⟩,⟨⟨Z969,(R Z5749 u117 117),Z969,Z969⟩,⟨Z1924,(R Z7130 u28 28),Z1924,Z1924⟩,(R u121 (R u107 Z3058 107) 121),Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4562,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z977 20),Z5772,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1943,(R Z7143 u116 116),Z1943,Z1943⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4853,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z6594 u116 116),Z1182,Z1182⟩,⟨Z2262,(R (R Z7413 u28 28) u80 80),Z2262,Z2262⟩,Z3447⟩,⟨⟨Z440,Z5298,Z440,Z440⟩,⟨Z1490,Z6823,Z1490,Z1490⟩,⟨(R u121 Z2541 121),(R Z7646 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5566,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1753,Z6946,Z1753,Z1753⟩,(R u62 Z2792 62),Z4012⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),(R Z5843 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),Z7221,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z297 u78 78),Z4893,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1277 121),Z6735,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2365 62),(R (R Z7477 u80 80) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3519⟩,⟨⟨Z514,Z5443,Z514,Z514⟩,⟨(R u96 Z1580 96),(R Z6859 u108 108),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2608 u116 116),(R (R Z7752 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3756⟩,⟨⟨(R u71 Z748 71),(R Z5659 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u43 43),(R Z6992 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u120 Z2860 120),Z4248⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5974,Z1108,Z1108⟩,⟨(R Z2054 u56 56),(R (R Z7288 u108 108) u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z328 71),Z5225,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,Z6766,Z1370,Z1370⟩,⟨(R u109 Z2430 109),(R Z7520 u116 116),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3569⟩,⟨⟨Z548,Z5468,Z548,Z548⟩,⟨(R u96 Z1643 96),(R Z6886 u80 80),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2656,(R Z7799 u108 108),Z2656,Z2656⟩,Z3809⟩,⟨⟨(R u65 Z853 65),Z5696,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z7055,Z1825,Z1825⟩,(R u57 Z2946 57),Z4384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4815,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6294 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2234 107),(R Z7341 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3380⟩,⟨⟨(R u7 Z344 7),Z5262,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z6804 u116 116),Z1393,Z1393⟩,⟨Z2463,(R (R Z7592 u28 28) u104 104),Z2463,Z2463⟩,Z3620⟩,⟨⟨(R Z596 u108 108),Z5508,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1712,Z6911,Z1712,Z1712⟩,⟨(R u20 Z2681 20),(R (R Z7851 u108 108) u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3873⟩,⟨⟨(R Z915 u90 90),(R Z5734 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7096,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u57 Z3022 57),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4571,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z986 20),Z5777,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1949,Z7160,Z1949,Z1949⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4862,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z6695 u108 108) u116 116),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u109 Z2325 109),(R Z7438 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3455⟩,⟨⟨(R u26 Z456 26),(R Z5303 u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1498 u125 125),(R Z6835 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2556 u117 117),(R Z7674 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3696⟩,⟨⟨(R u7 Z710 7),Z5571,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,(R Z6955 u108 108),Z1757,Z1757⟩,(R u126 Z2815 126),Z4046⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5849 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z7242,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3211⟩,⟨⟨(R u7 Z314 7),Z5208,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u26 Z1296 26),Z6742,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7490,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3528⟩,⟨⟨(R Z519 u43 43),Z5449,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1585 96),(R Z6865 u108 108),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2613,(R (R Z7757 u28 28) u116 116),Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u14 Z769 14),Z5666,(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1797,Z7003,Z1797,Z1797⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z4326⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4732,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,Z6030,Z1116,Z1116⟩,⟨Z2151,(R Z7298 u80 80),Z2151,Z2151⟩,Z3328⟩,⟨⟨(R u71 Z332 71),Z5233,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R Z6782 u80 80),Z1376,Z1376⟩,⟨Z2435,(R Z7555 u116 116),Z2435,Z2435⟩,Z3575⟩,⟨⟨Z555,Z5488,Z555,Z555⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6890,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R Z2660 u116 116),(R Z7821 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5701,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1829,Z7062,Z1829,Z1829⟩,(R u121 Z2951 121),Z4403⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4822 u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1148 7),(R Z6363 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R Z7358 u28 28) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3386⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5267,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u96 Z1439 96),Z6809,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2478 u64 64),(R Z7596 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3642⟩,⟨⟨(R Z625 u45 45),Z5526,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1729,(R Z6922 u28 28),Z1729,Z1729⟩,Z2729,Z3877⟩,⟨⟨(R u20 Z926 20),(R Z5739 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,Z7112,Z1871,Z1871⟩,(R u121 Z3045 121),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4584,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5782,Z1023,Z1023⟩,⟨(R Z1972 u104 104),Z7182,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z247,Z4867,Z247,Z247⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6715,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3470⟩,⟨⟨Z481,(R Z5309 u117 117),Z481,Z481⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2581 u58 58),(R Z7691 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3715⟩,⟨⟨(R u7 Z719 7),Z5579,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R Z6961 u28 28),Z1761,Z1761⟩,Z2836,Z4211⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R Z5858 u117 117),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R (R Z7255 u28 28) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z319 71),Z5215,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6749 u80 80),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2391 126),(R Z7499 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩,⟨⟨(R u107 Z526 107),Z5454,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1590,Z6871,Z1590,Z1590⟩,⟨Z2632,(R Z7780 u116 116),Z2632,Z2632⟩,Z3782⟩,⟨⟨(R u1 Z817 1),Z5671,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z7026,Z1814,Z1814⟩,(R u57 Z2938 57),Z4346⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,Z6118,Z1126,Z1126⟩,⟨(R Z2162 u58 58),Z7308,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3341⟩,⟨⟨(R u7 Z336 7),Z5251,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,(R (R Z6789 u80 80) u108 108),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z7578 u28 28),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3593⟩,⟨⟨Z564,Z5494,Z564,Z564⟩,⟨(R u1 Z1666 1),Z6894,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),(R (R Z7828 u108 108) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3859⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5710,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1833,(R Z7070 u80 80),Z1833,Z1833⟩,(R u121 Z2962 121),Z4470⟩⟩,⟨⟨⟨Z180,Z4839,Z180,Z180⟩,⟨(R u71 Z1163 71),(R Z6410 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,(R Z7383 u104 104),Z2254,Z2254⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R Z5273 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R Z6814 u108 108),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z7619 u108 108),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3651⟩,⟨⟨(R u14 Z653 14),Z5531,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1740,(R Z6930 u116 116),Z1740,Z1740⟩,Z2743,Z3881⟩,⟨⟨(R Z966 u84 84),Z5745,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1899 109),(R Z7124 u108 108),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u121 Z3055 121),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4655,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,Z5838,Z1047,Z1047⟩,⟨(R Z1976 u104 104),(R (R Z7198 u80 80) u108 108),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z289,Z4887,Z289,Z289⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6725,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2348,(R (R Z7472 u80 80) u116 116),Z2348,Z2348⟩,Z3501⟩,⟨⟨(R Z490 u90 90),Z5424,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1566,Z6850,Z1566,Z1566⟩,⟨(R Z2586 u58 58),(R Z7721 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3750⟩,⟨⟨(R u7 Z725 7),Z5653,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z6976,Z1765,Z1765⟩,(R u120 Z2856 120),Z4230⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4703,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5865 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),(R Z7278 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z324 71),Z5220,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z6758,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2426 u43 43),(R Z7508 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3563⟩,⟨⟨(R u107 Z538 107),(R Z5460 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1598,(R Z6877 u104 104),Z1598,Z1598⟩,⟨Z2638,(R Z7785 u116 116),Z2638,Z2638⟩,Z3801⟩,⟨⟨(R u65 Z845 65),Z5691,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R Z7043 u28 28),Z1821,Z1821⟩,(R u57 Z2942 57),Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4799,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z6158,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2186 u105 105) u108 108),(R Z7322 u28 28),(R (R Z2186 u105 105) u108 108),(R (R Z2186 u105 105) u108 108)⟩,Z3359⟩,⟨⟨(R u7 Z340 7),Z5256,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z6796 u28 28),Z1389,Z1389⟩,⟨(R u107 Z2446 107),(R Z7588 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3609⟩,⟨⟨Z580,Z5501,Z580,Z580⟩,⟨(R u65 Z1695 65),Z6898,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R Z7837 u108 108),Z2674,Z2674⟩,Z3863⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5715,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1837,(R (R Z7078 u80 80) u108 108),Z1837,Z1837⟩,(R u126 (R u121 Z2997 121) 126),Z4486⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4845 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1171 71),(R Z6454 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,(R Z7399 u80 80),Z2258,Z2258⟩,Z3437⟩,⟨⟨(R u65 Z424 65),Z5293,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1479,(R Z6819 u28 28),Z1479,Z1479⟩,⟨(R u57 Z2509 57),(R (R Z7628 u108 108) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨(R u14 Z663 14),Z5544,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1746,(R Z6937 u80 80),Z1746,Z1746⟩,(R u62 Z2780 62),Z3990⟩,⟨⟨(R u20 Z971 20),Z5752,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1925,(R Z7131 u28 28),Z1925,Z1925⟩,(R u121 Z3059 121),(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z980 20),Z5773,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1945,(R Z7154 u108 108),Z1945,Z1945⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6646 u116 116),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2264 u43 43),(R Z7417 u80 80),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3449⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z5299 u117 117),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1495 u125 125),(R Z6824 u104 104),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2542 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5567,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1754,Z6947,Z1754,Z1754⟩,(R u126 (R u120 Z2809 120) 126),Z4021⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1073 u117 117),Z5845,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),(R Z7228 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z298 u78 78),Z4896,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1279 121),Z6737,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3521⟩,⟨⟨(R Z515 u43 43),Z5444,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u96 Z1581 96),(R Z6861 u116 116),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2610 u116 116),(R Z7753 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3757⟩,⟨⟨(R u71 Z749 71),Z5661,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),(R Z6995 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2868,Z4252⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4716 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1110,(R Z5990 u28 28),Z1110,Z1110⟩,⟨(R Z2055 u56 56),(R Z7294 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3322⟩,⟨⟨(R u71 Z329 71),Z5228,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z6768,Z1372,Z1372⟩,⟨(R u107 Z2432 107),(R Z7525 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3570⟩,⟨⟨Z550,(R Z5469 u117 117),Z550,Z550⟩,⟨(R (R u96 Z1654 96) u128 128),Z6887,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2657,(R (R Z7808 u104 104) u108 108),Z2657,Z2657⟩,Z3823⟩,⟨⟨(R u65 Z854 65),Z5697,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,Z7056,Z1826,Z1826⟩,(R u57 Z2947 57),Z4394⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4816,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z6342 u80 80) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2235 107),Z7347,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3382⟩,⟨⟨(R u71 Z361 71),Z5263,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1426 96),Z6806,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2472,(R (R Z7593 u28 28) u108 108),Z2472,Z2472⟩,Z3632⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5521,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1723,(R Z6915 u116 116),Z1723,Z1723⟩,(R u20 Z2682 20),Z3874⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5736,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7097 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z3029 57),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z989 20),Z5778,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1957,(R Z7161 u116 116),Z1957,Z1957⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1222 96),(R Z6702 u116 116),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u109 Z2330 109),(R (R Z7442 u80 80) u116 116),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3456⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z5305,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R Z1499 u125 125),(R Z6837 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2560,(R Z7676 u116 116),Z2560,Z2560⟩,Z3708⟩,⟨⟨(R u7 Z713 7),(R Z5573 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,Z6956,Z1758,Z1758⟩,(R u126 Z2816 126),Z4196⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4680 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z5852,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z7246 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3231⟩,⟨⟨(R u7 Z316 7),Z5210,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6743 u104 104),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7491 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3530⟩,⟨⟨Z522,(R Z5450 u117 117),Z522,Z522⟩,⟨(R u96 Z1586 96),(R Z6867 u116 116),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2619,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2619,Z2619⟩,Z3776⟩,⟨⟨(R u14 Z771 14),Z5667,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u107 Z1799 107),(R Z7020 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),Z4332⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4770,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,(R Z6094 u116 116),Z1123,Z1123⟩,⟨(R Z2157 u58 58),(R Z7301 u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3333⟩,⟨⟨(R u71 Z333 71),Z5234,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,(R (R Z6783 u28 28) u80 80),Z1377,Z1377⟩,⟨Z2437,(R (R Z7562 u108 108) u116 116),Z2437,Z2437⟩,Z3579⟩,⟨⟨Z557,Z5489,Z557,Z557⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6891 u28 28),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2661 u116 116),Z7822,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3835⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5703 u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1830,(R Z7064 u108 108),Z1830,Z1830⟩,(R u121 Z2953 121),Z4404⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4824,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1149 7),(R Z6382 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R Z7360 u28 28) u116 116),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3388⟩,⟨⟨Z387,Z5270,Z387,Z387⟩,⟨(R (R Z1444 u84 84) u90 90),Z6810,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2480 u64 64),Z7599,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3644⟩,⟨⟨(R u109 Z641 109),Z5527,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1734,Z6923,Z1734,Z1734⟩,Z2735,Z3878⟩,⟨⟨Z943,Z5741,Z943,Z943⟩,⟨(R Z1893 u45 45),(R Z7114 u108 108),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z3046 121),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4588,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R Z5784 u117 117),Z1032,Z1032⟩,⟨(R Z1973 u104 104),(R Z7186 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u14 Z261 14),Z4883,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1235,(R Z6716 u80 80),Z1235,Z1235⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3471⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5312,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,(R (R Z6844 u28 28) u108 108),Z1553,Z1553⟩,⟨(R Z2582 u58 58),(R (R Z7695 u28 28) u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3727⟩,⟨⟨(R u7 Z720 7),(R Z5582 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,Z6965,Z1762,Z1762⟩,Z2843,Z4216⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R Z5859 u117 117),Z1095,Z1095⟩,⟨(R u71 Z2019 71),Z7259,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3254⟩,⟨⟨(R u71 Z320 71),Z5216,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z6751,Z1341,Z1341⟩,⟨Z2401,Z7500,Z2401,Z2401⟩,Z3546⟩,⟨⟨(R u107 Z529 107),Z5457,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1591,(R Z6872 u116 116),Z1591,Z1591⟩,⟨Z2634,(R Z7782 u104 104),Z2634,Z2634⟩,Z3783⟩,⟨⟨(R u1 Z823 1),Z5687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R Z7029 u104 104) u116 116),Z1818,Z1818⟩,(R u57 Z2939 57),Z4350⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4778,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R Z6130 u28 28),Z1127,Z1127⟩,⟨Z2180,(R Z7310 u28 28),Z2180,Z2180⟩,Z3351⟩,⟨⟨(R u7 Z337 7),Z5252,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z6793,Z1384,Z1384⟩,⟨(R u109 Z2441 109),Z7582,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3594⟩,⟨⟨(R Z572 u28 28),(R Z5495 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1672 1),Z6895,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z7832 u116 116),Z2665,Z2665⟩,Z3860⟩,⟨⟨(R u26 Z882 26),Z5711,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1834,(R (R Z7072 u28 28) u80 80),Z1834,Z1834⟩,(R (R u121 (R Z2964 u105 105) 121) u125 125),Z4474⟩⟩,⟨⟨⟨Z185,Z4842,Z185,Z185⟩,⟨(R u71 Z1165 71),(R Z6411 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,(R Z7384 u108 108),Z2255,Z2255⟩,Z3427⟩,⟨⟨(R u65 Z415 65),Z5275,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),Z6815,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),Z7620,(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,Z3661⟩,⟨⟨(R u14 Z654 14),Z5535,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1741,(R Z6933 u80 80),Z1741,Z1741⟩,Z2744,Z3882⟩,⟨⟨(R Z967 u84 84),Z5746,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u109 Z1902 109),(R Z7126 u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u121 (R u107 Z3056 107) 121),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4658 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R Z5839 u117 117),Z1049,Z1049⟩,⟨Z1977,(R (R Z7200 u80 80) u116 116),Z1977,Z1977⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z294 u78 78),Z4888,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1248 57),Z6731,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2360 62),(R (R Z7474 u80 80) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3503⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5425,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1571,Z6855,Z1571,Z1571⟩,⟨Z2596,(R (R Z7725 u104 104) u116 116),Z2596,Z2596⟩,Z3752⟩,⟨⟨(R u71 Z742 71),Z5656,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1768,(R Z6978 u108 108),Z1768,Z1768⟩,(R u120 Z2857 120),Z4235⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4704,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),(R Z5871 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,(R Z7279 u108 108),Z2041,Z2041⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z325 71),Z5221,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),(R Z6760 u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2427 u43 43) u45 45),(R Z7512 u28 28),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3564⟩,⟨⟨Z540,Z5462,Z540,Z540⟩,⟨Z1605,(R (R Z6879 u108 108) u116 116),Z1605,Z1605⟩,⟨Z2651,(R (R Z7789 u104 104) u116 116),Z2651,Z2651⟩,Z3803⟩,⟨⟨(R u65 Z847 65),Z5692,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z7047,Z1822,Z1822⟩,(R u57 Z2943 57),Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z6162 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2187 u105 105),Z7326,(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3372⟩,⟨⟨(R u7 Z341 7),Z5257,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,Z6797,Z1390,Z1390⟩,⟨Z2454,(R Z7589 u28 28),Z2454,Z2454⟩,Z3610⟩,⟨⟨Z586,Z5502,Z586,Z586⟩,⟨(R u65 Z1698 65),(R Z6899 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2675 20),(R (R Z7838 u108 108) u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3864⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5716,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1838,(R (R Z7080 u80 80) u116 116),Z1838,Z1838⟩,Z3018,Z4487⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4847,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1172 71),(R Z6486 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,(R (R Z7401 u28 28) u80 80),Z2259,Z2259⟩,Z3443⟩,⟨⟨(R u65 Z427 65),(R Z5294 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,Z6820,Z1481,Z1481⟩,⟨(R u57 Z2512 57),(R Z7632 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩,⟨⟨(R u14 Z674 14),Z5545,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1749,(R Z6940 u80 80),Z1749,Z1749⟩,(R u62 Z2781 62),Z3994⟩,⟨⟨(R u20 Z973 20),Z5768,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1928,(R (R Z7133 u28 28) u108 108),Z1928,Z1928⟩,(R u121 (R u107 Z3060 107) 121),Z4546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27267 ok27267)
