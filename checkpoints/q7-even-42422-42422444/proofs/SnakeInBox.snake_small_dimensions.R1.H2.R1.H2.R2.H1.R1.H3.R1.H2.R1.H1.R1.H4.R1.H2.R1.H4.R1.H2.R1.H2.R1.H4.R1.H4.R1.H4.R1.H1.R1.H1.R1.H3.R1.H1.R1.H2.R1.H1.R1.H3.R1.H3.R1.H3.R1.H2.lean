import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s41425 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293453) (lf 90117) (lf 90117)) (node (lf 8043618171440365453450) (lf 8633977045384704884788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16577388711) (lf 7969714092754625363980) (lf 16577388711) (lf 16577388711)) (node (lf 117112149942421) (lf 999906881764573252) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 10268844169) (lf 3342667) (lf 10268844169) (lf 10268844169)) (node (lf 2885984291) (lf 112163071557696) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 7453277320681902964756) (lf 15235326147) (lf 15235326147)) (lf 778271)) (node (node (lf 5435957257) (lf 14227767307) (lf 5435957257) (lf 5435957257)) (node (lf 1515657) (lf 131956831289446) (lf 1515657) (lf 1515657)) (node (lf 119310502125765) (lf 828750302701420570) (lf 119310502125765) (lf 119310502125765)) (lf 131407143297191)) (node (node (lf 2080579607) (lf 8633913981795782049820) (lf 2080579607) (lf 2080579607)) (node (lf 11216124826914795126800) (lf 7305703361494888349704) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465227) (lf 7969759141945038684196) (lf 5436465227) (lf 5436465227)) (lf 1974385))) (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 10537361549) (lf 8634103146174271488052) (lf 10537361549) (lf 10537361549)) (node (lf 3959832602) (lf 7231916387398939181068) (lf 3959832602) (lf 3959832602)) (node (lf 531473140044840982) (lf 1071978769453793374) (lf 531473140044840982) (lf 531473140044840982))) (node (node (lf 80999653353768227677749252) (lf 83571943604235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185315) (lf 8634031099575349706824) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 7969930269934786052116) (lf 55531042054213) (lf 55531042054213)) (lf 51682952740896)) (node (node (lf 1543675923) (lf 17046683655) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 8190984947447971807240) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311039013001) (lf 7305793443383040573466) (lf 119311039013001) (lf 119311039013001)) (lf 61030076604459)) (node (node (lf 48930482233367) (lf 8412670146501176623132) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686353) (lf 7969885227341442498568) (lf 16174686353) (lf 16174686353)) (node (lf 16040714443) (lf 882806693175001126) (lf 16040714443) (lf 16040714443)) (lf 679987))) (node (node (node (lf 2483200005) (lf 3211559) (lf 2483200005) (lf 2483200005)) (node (lf 14966595743) (lf 112162400469046) (lf 14966595743) (lf 14966595743)) (node (lf 12550856879) (lf 7969930265536739541004) (lf 12550856879) (lf 12550856879)) (lf 119311240331416)) (node (node (lf 253969) (lf 11543863340) (lf 253969) (lf 253969)) (node (lf 56628540203047) (lf 126457528238156) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 7305649325995941199894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15504007363)) (node (node (lf 46732801122323) (lf 8412580072309605793816) (lf 46732801122323) (lf 46732801122323)) (node (lf 95119232770189) (lf 7453160220494521352200) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206375243971) (lf 7305658338692754096160) (lf 129206375243971) (lf 129206375243971)) (lf 62129856929895)) (node (node (lf 88520954912905) (lf 139648446742556) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388643) (lf 828743704692031500) (lf 12282388643) (lf 12282388643)) (node (lf 1080978823360118984) (lf 828759099868315690) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114783975))) (node (node (node (lf 188423) (lf 3178821) (lf 188423) (lf 188423)) (node (lf 87045020344130017658339344) (lf 112162668904506) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 532512) (lf 828750302298767380) (lf 532512) (lf 532512)) (lf 122610245066907)) (node (node (lf 1433739) (lf 12482723847) (lf 1433739) (lf 1433739)) (node (lf 1368229) (lf 131955623329876) (lf 1368229) (lf 1368229)) (node (lf 1035941177416278150) (lf 936849887629803542) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 61029808136231)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450159) (lf 7969714090555602108424) (lf 1450159) (lf 1450159)) (node (lf 43985633099844) (lf 7305793446681575456800) (lf 43985633099844) (lf 43985633099844)) (lf 132507192090799)) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 828761849185206420) (lf 7674521151578461880332) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916691) (lf 936849889374634032) (lf 14295916691) (lf 14295916691)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 3244303) (lf 286731) (lf 286731)) (node (lf 18143888236557) (lf 112162266251316) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 7674584201973245181964) (lf 12416639157) (lf 12416639157)) (node (lf 14295802005) (lf 972886383511928902) (lf 14295802005) (lf 14295802005))) (node (node (lf 7379382255801213173892) (lf 3293521) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235063971) (lf 8412697187890150195264) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 972878684514615316) (lf 14161633475) (lf 14161633475)) (lf 140202699612319)) (node (node (lf 9731940489) (lf 14630469643) (lf 9731940489) (lf 9731940489)) (node (lf 90067113590792198824411146) (lf 139654083887216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399367) (lf 6272631660065350516762) (lf 14027399367) (lf 14027399367)) (lf 15504023753)) (node (node (lf 100615582834835) (lf 8486367050803601473564) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 891813890416492552) (lf 132503030849709) (lf 132503030849709)) (node (lf 5302214727) (lf 7969786163542802956324) (lf 5302214727) (lf 5302214727)) (lf 62129789599792))) (node (node (node (lf 1597579) (lf 3244315) (lf 1597579) (lf 1597579)) (node (lf 10537312397) (lf 126455917625396) (lf 10537312397) (lf 10537312397)) (node (lf 12550758555) (lf 891813890684928012) (lf 12550758555) (lf 12550758555)) (node (lf 5973385241) (lf 7969930296323065118788) (lf 5973385241) (lf 5973385241))) (node (node (lf 95118293082253) (lf 112159246352395) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148121765) (lf 9371927884122838220872) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 7231817313704694988822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859683)) (node (node (lf 10134659219) (lf 7379400274593406222360) (lf 10134659219) (lf 10134659219)) (node (lf 8633913990596238000266) (lf 7231790284410349322248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 7969885237237047148570) (lf 1663051) (lf 1663051)) (lf 58830449360938)) (node (node (lf 48929945329673) (lf 8855419025868775440412) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691421747) (lf 7969930263337716285448) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 972878685722574886) (lf 1712209) (lf 1712209)) (lf 2023603))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (node (lf 1302679) (lf 8486529194683838267446) (lf 1302679) (lf 1302679)) (node (lf 17114292383) (lf 5903633724897170210836) (lf 17114292383) (lf 17114292383)) (lf 52232909840411)) (node (node (lf 385035) (lf 981883683873701940) (lf 385035) (lf 385035)) (node (lf 88859811120685952352403462) (lf 8486484175180238897236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 7231871356900223533078) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8634112179769926238370)) (node (node (lf 46732801187861) (lf 7822320290746845429784) (lf 46732801187861) (lf 46732801187861)) (node (lf 96768634470540) (lf 5903651732698609958920) (lf 96768634470540) (lf 96768634470540)) (node (lf 129207314800843) (lf 7674611234566125731872) (lf 129207314800843) (lf 129207314800843)) (lf 62129856897071)) (node (node (lf 119309428007061) (lf 8412553061706957799468) (lf 119309428007061) (lf 119309428007061)) (node (lf 6863008549520194945170) (lf 7674512144379207122956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080978823360086160) (lf 891813892698193962) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2089087))) (node (node (node (lf 1237127) (lf 3342661) (lf 1237127) (lf 1237127)) (node (lf 88521223381137) (lf 8634058113476532584506) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953526433) (lf 8191075026037589147668) (lf 12953526433) (lf 12953526433)) (lf 1794261)) (node (node (lf 1695879) (lf 12886007872) (lf 1695879) (lf 1695879)) (node (lf 12416508041) (lf 8855464095949909688410) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964805) (lf 7305793441184017317910) (lf 48933166964805) (lf 48933166964805)) (lf 16040911075)) (node (node (lf 99516339626117) (lf 8633850931400998748188) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452267) (lf 7969732104954111623176) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 7674737335355692335136) (lf 114912724082885) (lf 114912724082885)) (lf 140203773485287)) (node (node (lf 85232590957988797898440714) (lf 131952938975276) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 30239992635415) (lf 6272586616372495335436) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 7305793455477668479024) (lf 1744981) (lf 1744981)) (lf 3293443)))) (node (node (node (node (lf 548899) (lf 3178773) (lf 548899) (lf 548899)) (node (lf 17594132414476) (lf 116560312827956) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953526453) (lf 7305658327697637818380) (lf 12953526453) (lf 12953526453)) (node (lf 6376071191) (lf 972888582535184458) (lf 6376071191) (lf 6376071191))) (node (node (lf 614411) (lf 3211631) (lf 614411) (lf 614411)) (node (lf 8338730055520019054755) (lf 126456722931776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336097181763) (lf 7969876226739257507860) (lf 42336097181763) (lf 42336097181763)) (lf 1144036915530023070)) (node (node (lf 10805715081) (lf 15301959780) (lf 10805715081) (lf 10805715081)) (node (lf 102816082665643) (lf 5903588682303826657288) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512009) (lf 7305658335394219212826) (lf 13490512009) (lf 13490512009)) (lf 1892553)) (node (node (lf 819738705199775878) (lf 9371810766343270563868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953460909) (lf 999900281473581064) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 7969876235535350530084) (lf 7449731143) (lf 7449731143)) (lf 132507191877809))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214846487) (lf 131953475846196) (lf 2214846487) (lf 2214846487)) (node (lf 12953542831) (lf 1071957875780075532) (lf 12953542831) (lf 12953542831)) (node (lf 5973385289) (lf 8191327257303536304202) (lf 5973385289) (lf 5973385289))) (node (node (lf 112711552835717) (lf 900805696709787676) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369412773) (lf 131954818023496) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 7231844335302459260950) (lf 125907840311491) (lf 125907840311491)) (lf 7181492323)) (node (node (lf 10403111059) (lf 85772107743256) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131661) (lf 8191020976244990836744) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829174300739) (lf 6493992592248802672672) (lf 58829174300739) (lf 58829174300739)) (lf 131407411765419)) (node (node (lf 101715094462613) (lf 8855464061865049227292) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 8781623031379431981064) (lf 3959873587) (lf 3959873587)) (node (lf 7583965257) (lf 7969876236634862157862) (lf 7583965257) (lf 7583965257)) (lf 135255098540210))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 35736342749213) (lf 128655075131446) (lf 35736342749213) (lf 35736342749213)) (node (lf 1144019870952112302) (lf 7674521155976508391444) (lf 1144019870952112302) (lf 1144019870952112302)) (lf 51683154018330)) (node (node (lf 647215) (lf 12080734260) (lf 647215) (lf 647215)) (node (lf 12282355879) (lf 8486529211176512684116) (lf 12282355879) (lf 12282355879)) (node (lf 5302198343) (lf 6494019608349008805910) (lf 5302198343) (lf 5302198343)) (lf 6778798116)) (node (node (lf 83418980840614172431630340) (lf 112160387203096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288719403) (lf 6125039683181291503624) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 7674638256163890004000) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 110621361578709332567834670)) (node (node (lf 6789122479188201341064) (lf 8633995055385167888428) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140413874196) (lf 6051207673089068548108) (lf 29140413874196) (lf 29140413874196)) (node (lf 6107603027) (lf 1071957877793341482) (lf 6107603027) (lf 6107603027)) (lf 8523792478))) (node (node (node (lf 40133852209157) (lf 3260743) (lf 40133852209157) (lf 40133852209157)) (node (lf 7084274890716363292816) (lf 8855464078357723643962) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1597507) (lf 828753600833699860) (lf 1597507) (lf 1597507)) (lf 1745053)) (node (node (lf 7600842271574581133446) (lf 13422878792) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879620745) (lf 131956025983066) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964745) (lf 7453376400973216923670) (lf 48933166964745) (lf 48933166964745)) (lf 16040911015)) (node (node (lf 6641530511650192507012) (lf 8486313007608072929308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 7674593206973476683784) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 7969930276531855818784) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485231)) (node (node (lf 120407060603027) (lf 8412553066105004310580) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639143) (lf 6051252709085342334988) (lf 12416639143) (lf 12416639143)) (node (lf 48933972254741) (lf 7969885249331675054128) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1204357) (lf 1204357)) (node (lf 88521223397517) (lf 8855419039062914973748) (lf 88521223397517) (lf 88521223397517)) (node (lf 864792845495992472) (lf 7453250294686092181516) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6375923735) (lf 999913478834339920) (lf 6375923735) (lf 6375923735))) (node (node (lf 1663115) (lf 3342703) (lf 1663115) (lf 1663115)) (node (lf 55528894341157) (lf 112163608428616) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 7969885233938512265236) (lf 55531042021443) (lf 55531042021443)) (lf 6376071201)) (node (node (lf 14027071633) (lf 15704342535) (lf 14027071633) (lf 14027071633)) (node (lf 129205167038635) (lf 7231754255613330292744) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270277) (lf 909828290133966874) (lf 14564270277) (lf 14564270277)) (lf 1974473)) (node (node (lf 18143619768341) (lf 109961632350236) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 7674728314962298044424) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966989007) (lf 8191327236412815376420) (lf 14966989007) (lf 14966989007)) (lf 974931))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (node (lf 6375596055) (lf 105565330604086) (lf 6375596055) (lf 6375596055)) (node (lf 12953510047) (lf 8191237151226128269324) (lf 12953510047) (lf 12953510047)) (lf 119311307448473)) (node (node (lf 7527046280383705464964) (lf 10470088732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412526040113556504708) (lf 119860458373196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 8191075027137100775446) (lf 117111478853765) (lf 117111478853765)) (lf 15772459235)) (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (node (lf 24741830492172) (lf 6493929528659879837704) (lf 24741830492172) (lf 24741830492172)) (node (lf 99740291233317385788735498) (lf 7674584212968361459744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130857655943338)) (node (node (lf 119307817394327) (lf 126454307012636) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550840499) (lf 6051198665889813790732) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595529) (lf 7674755353052736733222) (lf 132505178595529) (lf 132505178595529)) (lf 8523800631))) (node (node (node (lf 13221798021) (lf 3244337) (lf 13221798021) (lf 13221798021)) (node (lf 35736342732817) (lf 7822320309438543102010) (lf 35736342732817) (lf 35736342732817)) (node (lf 1144016572148727966) (lf 6272586620770541846548) (lf 1144016572148727966) (lf 1144016572148727966)) (lf 14967070875)) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (node (lf 8486322024707295297670) (lf 8634112170965712289876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 7969786155846221561878) (lf 127007083520195) (lf 127007083520195)) (lf 125909249589412)) (node (node (lf 99516339626131) (lf 125354526933016) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 7231844327605877866504) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921925) (lf 936849888300892192) (lf 44535388921925) (lf 44535388921925)) (lf 110621361574202983892762670)) (node (node (lf 7969822190145161576584) (lf 116559775957036) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 99517816152213) (lf 828744804203675660) (lf 99517816152213) (lf 99517816152213)) (node (lf 680003) (lf 7969930282029413957674) (lf 680003) (lf 680003)) (lf 17114783967))) (node (node (node (lf 9740205143286557491204) (lf 3195211) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 864779649745617040) (lf 128655343566906) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 3615931174303144902723) (lf 7231889370199221420052) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 778331)) (node (node (lf 3288473613) (lf 13691314252) (lf 3288473613) (lf 3288473613)) (node (lf 1351817) (lf 9371999957110039068772) (lf 1351817) (lf 1351817)) (node (lf 48933703852041) (lf 7969930271034297679894) (lf 48933703852041) (lf 48933703852041)) (lf 131407143526567)) (node (node (lf 7822230220957683957892) (lf 8633895967397272535068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672337) (lf 7674611221371986198536) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027432077) (lf 828753601907441700) (lf 14027432077) (lf 14027432077)) (lf 8855513644349823500462)) (node (node (lf 120409073868947) (lf 8412580087702768582708) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802102669463) (lf 7231844329804901122060) (lf 135802102669463) (lf 135802102669463)) (node (lf 48384216432660) (lf 891820490707484740) (lf 48384216432660) (lf 48384216432660)) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 155653) (lf 155653)) (node (lf 8043618172539877081226) (lf 109963242962996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16577388695) (lf 6272631652368769122316) (lf 16577388695) (lf 16577388695)) (node (lf 14564368581) (lf 1071964475802632260) (lf 14564368581) (lf 14564368581))) (node (node (lf 110511187435657) (lf 3178833) (lf 110511187435657) (lf 110511187435657)) (node (lf 2886000675) (lf 8412670166292385923136) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 882806691967041556) (lf 13624729795) (lf 13624729795)) (lf 8523603999)) (node (node (lf 3288604689) (lf 14228217940) (lf 3288604689) (lf 3288604689)) (node (lf 828759099600830600) (lf 139653412798566) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512069) (lf 7231844337501482516506) (lf 13490512069) (lf 13490512069)) (lf 135805189808295)) (node (node (lf 3691192343) (lf 102265050841116) (lf 3691192343) (lf 3691192343)) (node (lf 11216124835161333678096) (lf 7674638242969750470664) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465223) (lf 828759099465662500) (lf 5436465223) (lf 5436465223)) (lf 62129856716849))) (node (node (node (lf 1597575) (lf 3293463) (lf 1597575) (lf 1597575)) (node (lf 88521223348365) (lf 125356405981236) (lf 88521223348365) (lf 88521223348365)) (node (lf 32438948806682) (lf 7305703363693911605260) (lf 32438948806682) (lf 32438948806682)) (node (lf 1777753) (lf 7674737355146901635140) (lf 1777753) (lf 1777753))) (node (node (lf 81000833945388945089052676) (lf 85771235328007) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148056227) (lf 8855392028460266979400) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 8191327227616722354196) (lf 55531042086981) (lf 55531042086981)) (lf 6308954144)) (node (node (lf 1812111379) (lf 17046757502) (lf 1812111379) (lf 1812111379)) (node (lf 6862972516324592599178) (lf 5534689829625983565832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399305) (lf 7969876230037792391194) (lf 14027399305) (lf 14027399305)) (lf 60480320979018)) (node (node (lf 48929945346057) (lf 8634031075386093895708) (lf 48929945346057) (lf 48929945346057)) (node (lf 132504104607889) (lf 8191246156226359771144) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 891813892429758502) (lf 14966972615) (lf 14966972615)) (lf 64877763379250))) (node (node (node (lf 4630683653) (lf 3227943) (lf 4630683653) (lf 4630683653)) (node (lf 10671579287) (lf 8855392018564662329398) (lf 10671579287) (lf 10671579287)) (node (lf 12550856863) (lf 8191291194421656813580) (lf 12550856863) (lf 12550856863)) (lf 14564262040)) (node (node (lf 385041) (lf 819754097288069172) (lf 385041) (lf 385041)) (node (lf 10846928735012479320070) (lf 128656551526476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 7674584207470803320854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15504007331)) (node (node (lf 29139004497941) (lf 8633941001194523066392) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390243469) (lf 7674521149379438624776) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 7674593220167616217120) (lf 129207314784459) (lf 129207314784459)) (lf 69826572574827)) (node (node (lf 101715631349909) (lf 8633886968994110799916) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388627) (lf 7231790286609372577804) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 7305703380186586021930) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783927))) (node (node (node (lf 319495) (lf 3195205) (lf 319495) (lf 319495)) (node (lf 88521357631641) (lf 8855392020763685584954) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362469408) (lf 7231844334202947633172) (lf 4362469408) (lf 4362469408)) (lf 122610245001371)) (node (node (lf 1695883) (lf 12483354682) (lf 1695883) (lf 1695883)) (node (lf 12416589991) (lf 139652204838996) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177349128326) (lf 972878684648833046) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 65427854647335)) (node (node (lf 99516071190661) (lf 7527046286976412385308) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040468655) (lf 8191075019440519381000) (lf 16040468655) (lf 16040468655)) (node (lf 43985633099788) (lf 7674728328156437577760) (lf 43985633099788) (lf 43985633099788)) (lf 140203907735783)) (node (node (lf 50031738707987) (lf 126455380754476) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517749035156) (lf 7969669056758351577100) (lf 99517749035156) (lf 99517749035156)) (node (lf 14698569923) (lf 972878686393663536) (lf 14698569923) (lf 14698569923)) (lf 3195139)))) (node (node (node (node (lf 548875) (lf 3260687) (lf 548875) (lf 548875)) (node (lf 15944730714125) (lf 8043735278220454035508) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107974297) (lf 7969732107153134878732) (lf 101717107974297) (lf 101717107974297)) (node (lf 972894631594852500) (lf 999907981276201030) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 106507) (lf 3342673) (lf 106507) (lf 106507)) (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 7305793440084505690132) (lf 15235375299) (lf 15235375299)) (lf 139652943790286)) (node (node (lf 10805715085) (lf 14630871130) (lf 10805715085) (lf 10805715085)) (node (lf 90068884478223274941366282) (lf 5460866824533992112136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 6493992588950267789338) (lf 114912455614601) (lf 114912455614601)) (lf 1892581)) (node (node (lf 100615985504407) (lf 8633941003393546321948) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460911) (lf 909828288926007304) (lf 12953460911) (lf 12953460911)) (node (lf 6375989323) (lf 936849888569327652) (lf 6375989323) (lf 6375989323)) (lf 7583957040))) (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 720662262378037388) (lf 9371981916323250487348) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816351084699) (lf 909828289194442764) (lf 102816351084699) (lf 102816351084699)) (node (lf 729161) (lf 8781623064364780814404) (lf 729161) (lf 729161))) (node (node (lf 112710479126669) (lf 900803497418096664) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185285) (lf 125357748158536) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 7305604289999667413014) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 6913040483)) (node (node (lf 10403094675) (lf 8412417942723020161048) (lf 10403094675) (lf 10403094675)) (node (lf 8633913991695749628042) (lf 7305577260705321746440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033081294923) (lf 8191327230915257237530) (lf 50033081294923) (lf 50033081294923)) (lf 495454789460115498)) (node (node (lf 48930482233353) (lf 119857237147676) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959857203) (lf 8191291192222633558024) (lf 3959857203) (lf 3959857203)) (node (lf 5436448841) (lf 999900283486847014) (lf 5436448841) (lf 5436448841)) (lf 1859795))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 14966579351) (lf 8634103147273783115830) (lf 14966579351) (lf 14966579351)) (node (lf 17114259631) (lf 828744804740546580) (lf 17114259631) (lf 17114259631)) (lf 50033349713947)) (node (node (lf 385031) (lf 12080021511) (lf 385031) (lf 385031)) (node (lf 11745419427) (lf 8634058127770183745620) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167501956) (lf 7305658333195195957270) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1876069)) (node (node (lf 46732801122309) (lf 109961363914776) (lf 46732801122309) (lf 46732801122309)) (node (lf 95119165653132) (lf 828747002958528520) (lf 95119165653132) (lf 95119165653132)) (node (lf 129207314768067) (lf 7969759139746015428640) (lf 129207314768067) (lf 129207314768067)) (lf 69826438324327)) (node (node (lf 101715631349897) (lf 102266124582956) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 7969660049559096819724) (lf 1482805) (lf 1482805)) (node (lf 1080978823225868432) (lf 936849888971980842) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 69826975227999))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 106113677893785) (lf 8855419042361449857082) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953460897) (lf 6272631656766815633428) (lf 12953460897) (lf 12953460897)) (lf 1794253)) (node (node (lf 1433759) (lf 12886040640) (lf 1433759) (lf 1433759)) (node (lf 1515687) (lf 125358956118106) (lf 1515687) (lf 1515687)) (node (lf 40136939708425) (lf 7453367393773962166294) (lf 40136939708425) (lf 40136939708425)) (lf 15504007367)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (node (lf 1433767) (lf 828753600028393480) (lf 1433767) (lf 1433767)) (node (lf 14027432139) (lf 7969885240535582031904) (lf 14027432139) (lf 14027432139)) (lf 131407411994831)) (node (node (lf 85232590957989897410068490) (lf 139649520484396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 64874877435942) (lf 828747003226963980) (lf 64874877435942) (lf 64874877435942)) (node (lf 48933972369477) (lf 7674728336952530599984) (lf 48933972369477) (lf 48933972369477)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15944663597068) (lf 8412697181293080428596) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115288703129) (lf 7674593209172499939340) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973270551) (lf 999910180299456586) (lf 5973270551) (lf 5973270551))) (node (node (lf 1155211) (lf 3244399) (lf 1155211) (lf 1155211)) (node (lf 1351717) (lf 128655746220096) (lf 1351717) (lf 1351717)) (node (lf 46734143692867) (lf 8781532965983954173972) (lf 46734143692867) (lf 46734143692867)) (lf 139652943691934)) (node (node (lf 11879456905) (lf 15436144742) (lf 11879456905) (lf 11879456905)) (node (lf 129204361732267) (lf 6124949611188743929864) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311039013061) (lf 6494019610548032061466) (lf 119311039013061) (lf 119311039013061)) (lf 16175112393)) (node (node (lf 819742003801809030) (lf 7527172387765978988572) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879686289) (lf 1071957875511640072) (lf 11879686289) (lf 11879686289)) (node (lf 7449862223) (lf 7674737337554715590692) (lf 7449862223) (lf 7449862223)) (lf 16174948529))) (node (node (node (lf 872488965) (lf 3211553) (lf 872488965) (lf 872488965)) (node (lf 6375612447) (lf 9372026952319524274228) (lf 6375612447) (lf 6375612447)) (node (lf 12953542815) (lf 7305793435686459179020) (lf 12953542815) (lf 12953542815)) (node (lf 5973385241) (lf 8191327260602071187536) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552966797) (lf 954848891969896476) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499013) (lf 139651399532616) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 7305631311597431685142) (lf 125908377182403) (lf 125908377182403)) (lf 6913024035)) (node (node (lf 12013723795) (lf 9371648634557661675544) (lf 12013723795) (lf 12013723795)) (node (lf 24741897609229) (lf 5682272789415183171592) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 828752502127362080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 129207851638955)) (node (node (lf 119307280507029) (lf 125354795368476) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691405347) (lf 5534689831825006821388) (lf 3691405347) (lf 3691405347)) (node (lf 101553901283135817486237712) (lf 8781532975879558823974) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023543))) (node (node (node (lf 13221601413) (lf 3326251) (lf 13221601413) (lf 13221601413)) (node (lf 4362346527) (lf 131953610063926) (lf 4362346527) (lf 4362346527)) (node (lf 1144019870952112286) (lf 7969669061156398088212) (lf 1144019870952112286) (lf 1144019870952112286)) (lf 50033282596890)) (node (node (lf 81605370723245044590002182) (lf 837769595309211702) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503581351) (lf 8634103163766457532500) (lf 15503581351) (lf 15503581351)) (node (lf 6912811079) (lf 7231916392896497319958) (lf 6912811079) (lf 6912811079)) (lf 55531914428452)) (node (node (lf 86321931657363) (lf 116558433779736) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 6272613635771236352008) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 7969786161343779700768) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 110620845065368920025317422)) (node (node (lf 7969714099905612644488) (lf 112161729380396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557064724) (lf 6124994649384040972300) (lf 3557064724) (lf 3557064724)) (node (lf 5704933443) (lf 7969876238833885413418) (lf 5704933443) (lf 5704933443)) (lf 8523726942))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 725166411895472272) (lf 125356808634426) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4765294659) (lf 7231871355800711905300) (lf 4765294659) (lf 4765294659)) (lf 1679517)) (node (node (lf 1187857) (lf 13422362635) (lf 1187857) (lf 1187857)) (node (lf 1450149) (lf 139652607492186) (lf 1450149) (lf 1450149)) (node (lf 48933703852101) (lf 7674737329858134196246) (lf 48933703852101) (lf 48933703852101)) (lf 16577781959)) (node (node (lf 7822122132367603810436) (lf 8633886960198017777692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622125) (lf 7969741112153366380552) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980237) (lf 8781587015776552484896) (lf 13758980237) (lf 13758980237)) (lf 140203773452495)) (node (node (lf 120409073885339) (lf 8633913994989921583156) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639127) (lf 6125039685380314759180) (lf 12416639127) (lf 12416639127)) (node (lf 48384216547396) (lf 7674755358550294872112) (lf 48384216547396) (lf 48384216547396)) (lf 3260681)))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 1335429) (lf 1335429)) (node (lf 10805813403) (lf 119858847760436) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 7674611223571009454092) (lf 1531963) (lf 1531963)) (node (lf 7986536471) (lf 1071971072872398928) (lf 7986536471) (lf 7986536471))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 55528894275589) (lf 8043735289215570313288) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412161093) (lf 8781541973183208931348) (lf 46734412161093) (lf 46734412161093)) (lf 6376005665)) (node (node (lf 14027202705) (lf 15704612970) (lf 14027202705) (lf 14027202705)) (node (lf 102816082649251) (lf 7453115184498247565320) (lf 102816082649251) (lf 102816082649251)) (node (lf 119310502109321) (lf 936849887898239002) (lf 119310502109321) (lf 119310502109321)) (lf 131956832239816)) (node (node (lf 13745439023113) (lf 8412634117704157593628) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833297) (lf 7969876220142187741192) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730831) (lf 828755801064947750) (lf 16040730831) (lf 16040730831)) (lf 974899))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (node (lf 10805829787) (lf 109963377180726) (lf 10805829787) (lf 10805829787)) (node (lf 17114341559) (lf 7674737324360576057356) (lf 17114341559) (lf 17114341559)) (lf 14564360392)) (node (node (lf 7527046286980976582794) (lf 10469212171) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1368103) (lf 8634103159368411021388) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 6272631657866327261206) (lf 125908377247941) (lf 125908377247941)) (lf 15369789635)) (node (node (lf 7748434236364146507923) (lf 100065759117336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26391299260428) (lf 828744803935240200) (lf 26391299260428) (lf 26391299260428)) (node (lf 113813212455107) (lf 7969732118148251156512) (lf 113813212455107) (lf 113813212455107)) (lf 129207784521898)) (node (node (lf 101715094462601) (lf 128653330300956) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170915) (lf 6124985642184786214924) (lf 12148170915) (lf 12148170915)) (node (lf 114912724066449) (lf 7969930279830390702118) (lf 114912724066449) (lf 114912724066449)) (lf 974951))) (node (node (node (lf 7231862348606289805445) (lf 3309873) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362346525) (lf 8412616119798322495546) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 6493947549655459119124) (lf 1581121) (lf 1581121)) (lf 14698569931)) (node (node (lf 1433745) (lf 12214951990) (lf 1433745) (lf 1433745)) (node (lf 11879637157) (lf 126458065109076) (lf 11879637157) (lf 11879637157)) (node (lf 927851487757353094) (lf 882806692101259286) (lf 927851487757353094) (lf 927851487757353094)) (lf 1892455)) (node (node (lf 117110136283283) (lf 126454038577176) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 7305631303900850290696) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 972878685319921696) (lf 44535388921869) (lf 44535388921869)) (lf 132507192090855)) (node (node (lf 7969822190145161560200) (lf 8634058105779951190060) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973625493) (lf 7231799293808627335180) (lf 101716973625493) (lf 101716973625493)) (node (lf 679955) (lf 8191327239711350259754) (lf 679955) (lf 679955)) (lf 17114718431))) (node (node (node (lf 9740205143287027277830) (lf 3244363) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 864779649611399312) (lf 131953878499386) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13356277955) (lf 7453250299084138692628) (lf 13356277955) (lf 13356277955)) (lf 8523604059)) (node (node (lf 5435957261) (lf 13691347020) (lf 5435957261) (lf 5435957261)) (node (lf 12416589961) (lf 131956697071716) (lf 12416589961) (lf 12416589961)) (node (lf 396360752573235268) (lf 8191327228716233981974) (lf 396360752573235268) (lf 396360752573235268)) (lf 127008828350631)) (node (node (lf 7822230220957885309060) (lf 8855256896282189807644) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446929) (lf 7969759126551875895304) (lf 62126769446929) (lf 62126769446929)) (node (lf 13758931085) (lf 828755800930730020) (lf 13758931085) (lf 13758931085)) (lf 9372026984762365821102)) (node (node (lf 6862900449933387776138) (lf 8633941016587685855284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12282388647) (lf 7305631306099873546252) (lf 12282388647) (lf 12282388647)) (node (lf 119311307530437) (lf 909834889216999492) (lf 119311307530437) (lf 119311307530437)) (lf 3195149))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 286725) (lf 286725)) (node (lf 1286173) (lf 8412634130898297126964) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 828752500785184780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368533) (lf 909835988728627270) (lf 14564368533) (lf 14564368533))) (node (node (lf 13490069641) (lf 3211601) (lf 13490069641) (lf 13490069641)) (node (lf 11476967587) (lf 8634031095177303195712) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 891813891221798932) (lf 14161600707) (lf 14161600707)) (lf 8523604059)) (node (node (lf 5436088337) (lf 14630469639) (lf 5436088337) (lf 5436088337)) (node (lf 1400875) (lf 131957099724906) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 7305631313796454940698) (lf 110514274869385) (lf 110514274869385)) (lf 9076870067985174806694)) (node (node (lf 3691241495) (lf 7379562406379015110684) (lf 3691241495) (lf 3691241495)) (node (lf 11216124835161333661712) (lf 7969786148149640167432) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376005711) (lf 7305703376888051138596) (lf 6376005711) (lf 6376005711)) (lf 7584202832))) (node (node (node (lf 1204363) (lf 3162395) (lf 1204363) (lf 1204363)) (node (lf 10805813397) (lf 9371972909123995729972) (lf 10805813397) (lf 10805813397)) (node (lf 12550824107) (lf 7969786150348663422988) (lf 12550824107) (lf 12550824107)) (node (lf 729173) (lf 7969885260326791331908) (lf 729173) (lf 729173))) (node (node (lf 81000834017446539126980612) (lf 105562176487435) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369281699) (lf 116561655005256) (lf 15369281699) (lf 15369281699)) (node (lf 55531042021381) (lf 6272586621870053474326) (lf 55531042021381) (lf 55531042021381)) (lf 6308888608)) (node (node (lf 1812127763) (lf 17046790270) (lf 1812127763) (lf 1812127763)) (node (lf 8633859947400709554314) (lf 5903624711100845686792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270217) (lf 7453376403172240179226) (lf 14564270217) (lf 14564270217)) (lf 60480320978986)) (node (node (lf 18143619751945) (lf 116558702215196) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 7674755336560062316552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714439) (lf 909828290939273254) (lf 16040714439) (lf 16040714439)) (lf 2023651))) (node (node (node (lf 4630814725) (lf 3309863) (lf 4630814725) (lf 4630814725)) (node (lf 1302683) (lf 116560447045686) (lf 1302683) (lf 1302683)) (node (lf 17114292407) (lf 8781587004781436207116) (lf 17114292407) (lf 17114292407)) (lf 119311240331416)) (node (node (lf 647185) (lf 864790093561856052) (lf 647185) (lf 647185)) (node (lf 10847144907794593103878) (lf 131955086458956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 7969732112650693017622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15772442819)) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (node (lf 792728653582860428) (lf 7969669054559328321544) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410416439491) (lf 7969741125347505913888) (lf 120410416439491) (lf 120410416439491)) (lf 69826572574823)) (node (node (lf 119307817394325) (lf 98967589650476) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824099) (lf 7305577262904345001996) (lf 12550824099) (lf 12550824099)) (node (lf 8855378520966094717072) (lf 7969786166841337839658) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16577781943))) (node (node (node (lf 581639) (lf 3227973) (lf 581639) (lf 581639)) (node (lf 106113677910173) (lf 116560715481146) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362469408) (lf 7305631310497920057364) (lf 4362469408) (lf 4362469408)) (lf 120410684874907)) (node (node (lf 1302663) (lf 12483387450) (lf 1302663) (lf 1302663)) (node (lf 11879637129) (lf 8486529214475047567450) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 999900282413105174) (lf 1646665) (lf 1646665)) (lf 531485236082262086)) (node (node (lf 117108257235077) (lf 7822194192156302082076) (lf 117108257235077) (lf 117108257235077)) (node (lf 11745452199) (lf 8781370829800298774536) (lf 11745452199) (lf 11745452199)) (node (lf 42336164282380) (lf 7969876233336327274528) (lf 42336164282380) (lf 42336164282380)) (lf 140203907735759)) (node (node (lf 85231410240267290920763402) (lf 128654404042796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101167217803412) (lf 8781325796003048243212) (lf 101167217803412) (lf 101167217803412)) (node (lf 14698569875) (lf 999900284157935664) (lf 14698569875) (lf 14698569875)) (lf 3227907)))) (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (node (lf 18143888187405) (lf 8412670159695316156468) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526455) (lf 828753600296828940) (lf 12953526455) (lf 12953526455)) (node (lf 6376071251) (lf 1071965575314260038) (lf 6376071251) (lf 6376071251))) (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 12013887651) (lf 8634103152771341254720) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 7453367392674450538516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 122610177917086)) (node (node (lf 11879456909) (lf 1144034161448697946) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267570048622602) (lf 5534653800828964536328) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564270279) (lf 7305649328194964455450) (lf 14564270279) (lf 14564270279)) (lf 16175128777)) (node (node (lf 6715326495144419672198) (lf 8855301932278463594524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686383) (lf 936849886690279432) (lf 16174686383) (lf 16174686383)) (node (lf 7449731147) (lf 972878685588357156) (lf 7449731147) (lf 7449731147)) (lf 16175194321))) (node (node (node (lf 1597587) (lf 3293467) (lf 1597587) (lf 1597587)) (node (lf 1302559) (lf 128654940913716) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 936849886958714892) (lf 102816283967642) (lf 102816283967642)) (node (lf 729113) (lf 7969930297422576746566) (lf 729113) (lf 729113))) (node (node (lf 112711552868493) (lf 10201653272) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369347237) (lf 126457259802696) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342723) (lf 7674539171474529533974) (lf 112713432342723) (lf 112713432342723)) (lf 7181475939)) (node (node (lf 12013707411) (lf 8486204919017992585240) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 7674512142180183867400) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 6125057710773940551712) (lf 50032947060803) (lf 50032947060803)) (lf 131407411962059)) (node (node (lf 88520954929301) (lf 8486529180390187106332) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 8781587002582412951560) (lf 3557187619) (lf 3557187619)) (node (lf 62127843418185) (lf 1071957877524906022) (lf 62127843418185) (lf 62127843418185)) (lf 1859763))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 1826975) (lf 125356540198966) (lf 1826975) (lf 1826975)) (node (lf 17114259615) (lf 7231799298206673846292) (lf 17114259615) (lf 17114259615)) (lf 51683154083914)) (node (node (lf 385055) (lf 12080701492) (lf 385055) (lf 385055)) (node (lf 12282290339) (lf 8855419056655101018196) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 7674593214670058078230) (lf 1630279) (lf 1630279)) (lf 55531981545509)) (node (node (lf 83417800140907063963435012) (lf 7822338305145354944536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 96768634421388) (lf 7674539163777948139528) (lf 96768634421388) (lf 96768634421388)) (node (lf 8043708269824413548682) (lf 828759099197227040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 61030076833839)) (node (node (lf 119307817394313) (lf 105564659515436) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557179428) (lf 8191020978444014092300) (lf 3557179428) (lf 3557179428)) (node (lf 1728595) (lf 972878685991010346) (lf 1728595) (lf 1728595)) (lf 69826908110942))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (node (lf 106113677893777) (lf 119859250413626) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 6493992585651732906004) (lf 106115288670369) (lf 106115288670369)) (lf 1794205)) (node (node (lf 1695903) (lf 1035937874518523976) (lf 1695903) (lf 1695903)) (node (lf 1368201) (lf 126458467762266) (lf 1368201) (lf 1368201)) (node (lf 48933703852103) (lf 7674728322658879438870) (lf 48933703852103) (lf 48933703852103)) (lf 16577847527)) (node (node (lf 117110136348821) (lf 7822230220953321111580) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 7231871349203642138632) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 7674755349754201849888) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994799)) (node (node (lf 102815008792731) (lf 100067638165556) (lf 102815008792731) (lf 102815008792731)) (node (lf 64874877435926) (lf 7231817308207136849932) (lf 64874877435926) (lf 64874877435926)) (node (lf 48933972369429) (lf 7969876242132420296752) (lf 48933972369429) (lf 48933972369429)) (lf 3178761)))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 1106053) (lf 1106053)) (node (lf 17594132365324) (lf 8486484157588052852788) (lf 17594132365324) (lf 17594132365324)) (node (lf 12416622745) (lf 828755799320117260) (lf 12416622745) (lf 12416622745)) (node (lf 6376022087) (lf 1071967774337515594) (lf 6376022087) (lf 6376022087))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 29140078338083) (lf 131954281152576) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412128323) (lf 7453376399873705295892) (lf 46734412128323) (lf 46734412128323)) (lf 1144036915530023070)) (node (node (lf 14026940553) (lf 15435874315) (lf 14026940553) (lf 14026940553)) (node (lf 102815948431523) (lf 6493884492663606050824) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399365) (lf 7305703371390492999706) (lf 14027399365) (lf 14027399365)) (lf 1974501)) (node (node (lf 819742003734659206) (lf 7822320292945868685340) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16174686381) (lf 7305793433487435923464) (lf 16174686381) (lf 16174686381)) (node (lf 14027448523) (lf 7969885242734605287460) (lf 14027448523) (lf 14027448523)) (lf 132507124760752))) (node (node (node (lf 1409359877) (lf 3244321) (lf 1409359877) (lf 1409359877)) (node (lf 2080595991) (lf 139650057355316) (lf 2080595991) (lf 2080595991)) (node (lf 17114341563) (lf 7674728317161321299980) (lf 17114341563) (lf 17114341563)) (node (lf 48933972287513) (lf 8781650096957661364312) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 6346382602072256233604) (lf 1026906486007955484) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125906229502117) (lf 8634031101774372962380) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 7674566193072293806102) (lf 117111747322053) (lf 117111747322053)) (lf 7181459523)) (node (node (lf 14161207443) (lf 7379472332187444281368) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 5903633718300100444168) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 7231862355198526914592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130857656139978)) (node (node (lf 88520954929289) (lf 9371972895929856196636) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405331) (lf 5682263784414951669772) (lf 3691405331) (lf 3691405331)) (node (lf 114912858317001) (lf 7674737338654227218470) (lf 114912858317001) (lf 114912858317001)) (lf 8523800679))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 35736342732825) (lf 139650191573046) (lf 35736342732825) (lf 35736342732825)) (node (lf 1144019870952046750) (lf 8191029990041315360788) (lf 1144019870952046750) (lf 1144019870952046750)) (lf 14967070931)) (node (node (lf 1187979) (lf 864791193073483830) (lf 1187979) (lf 1187979)) (node (lf 15503646887) (lf 8855464092651374805076) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 7305703369191469744150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 6778552356)) (node (node (lf 99516071190675) (lf 119856968712216) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 6493974564656153624584) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 891813892027105312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 110621361578709332567638062)) (node (node (lf 7969822190145161576596) (lf 8634031084182186917932) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740197) (lf 6272568601973985820684) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 7674737340853250474026) (lf 5704933395) (lf 5704933395)) (lf 140204310388959))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 864779649745649816) (lf 9371972912422530613306) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 5033730115) (lf 7305658332095684329492) (lf 5033730115) (lf 5033730115)) (lf 119860996178076)) (node (node (lf 1140957193) (lf 13422911560) (lf 1140957193) (lf 1140957193)) (node (lf 12416491657) (lf 126459138850916) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 7969885235038023893014) (lf 44535120437257) (lf 44535120437257)) (lf 15503777959)) (node (node (lf 7822230220957885309074) (lf 8855247889082935050268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446959) (lf 6494019600652427411464) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432133) (lf 8191327234213792120864) (lf 14027432133) (lf 14027432133)) (lf 9372026984762366017742)) (node (node (lf 102815008776339) (lf 102266661453876) (lf 102815008776339) (lf 102815008776339)) (node (lf 16577405111) (lf 6493974566855176880140) (lf 16577405111) (lf 16577405111)) (node (lf 48384216547348) (lf 7969930285327948841008) (lf 48384216547348) (lf 48384216547348)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 1597573) (lf 1597573)) (node (lf 86322065875085) (lf 9371927873127721943092) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 7969759128750899150860) (lf 32439015923739) (lf 32439015923739)) (node (lf 531476438982475846) (lf 999917876880851032) (lf 531476438982475846) (lf 531476438982475846))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 10773132750418740527108) (lf 8412670170690432434248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505183301) (lf 7674755343157132083220) (lf 55530505183301) (lf 55530505183301)) (lf 5973352481)) (node (node (lf 7674638256168252833928) (lf 16107233392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204361715875) (lf 7674476113383164837896) (lf 129204361715875) (lf 129204361715875)) (node (lf 13490495625) (lf 972878684917268506) (lf 13490495625) (lf 13490495625)) (lf 1925227)) (node (node (lf 48929945346069) (lf 8633995046589074866204) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953460881) (lf 8191237149027105013768) (lf 12953460881) (lf 12953460881)) (node (lf 13893198023) (lf 828759099599880230) (lf 13893198023) (lf 13893198023)) (lf 811091))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 10805829783) (lf 8412634131997808754742) (lf 10805829783) (lf 10805829783)) (node (lf 17114341551) (lf 7969885229540465754124) (lf 17114341551) (lf 17114341551)) (lf 119311240331416)) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 30239724199971) (lf 125358016593996) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840311429) (lf 6493992586751244533782) (lf 125907840311429) (lf 125907840311429)) (lf 15369789603)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 97318390292645) (lf 7231799291609604079624) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509478091) (lf 6494001599448057430048) (lf 129206509478091) (lf 129206509478091)) (lf 1071985919098699946)) (node (node (lf 119307280507017) (lf 131951865233436) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170899) (lf 6272559594774731063308) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 8191291208715307974694) (lf 132505178579089) (lf 132505178579089)) (lf 7986798647))) (node (node (node (lf 1105927) (lf 3326257) (lf 1105927) (lf 1105927)) (node (lf 4362346521) (lf 109963645616186) (lf 4362346521) (lf 4362346521)) (node (lf 4362469408) (lf 828747003763834900) (lf 4362469408) (lf 4362469408)) (lf 14698504347)) (node (node (lf 1695889) (lf 900822189115768890) (lf 1695889) (lf 1695889)) (node (lf 12416508069) (lf 8855491114249139077204) (lf 12416508069) (lf 12416508069)) (node (lf 8486430125394151096454) (lf 891813891356016662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 61029808365607)) (node (node (lf 86321931657349) (lf 128653061865496) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702699) (lf 7453205256490795139080) (lf 11879702699) (lf 11879702699)) (node (lf 42336231399437) (lf 999900283084193824) (lf 42336231399437) (lf 42336231399437)) (lf 140203907735787)) (node (node (lf 1269787) (lf 119858310889516) (lf 1269787) (lf 1269787)) (node (lf 101167217918116) (lf 7305586270103599759372) (lf 101167217918116) (lf 101167217918116)) (node (lf 14698586323) (lf 882806693846089776) (lf 14698586323) (lf 14698586323)) (lf 140204243271902))) (node (node (node (lf 10268778629) (lf 3260747) (lf 10268778629) (lf 10268778629)) (node (lf 1335331) (lf 139650460008506) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 7231916391796985692180) (lf 13624713411) (lf 13624713411)) (lf 6376087583)) (node (node (lf 2214731785) (lf 14227767303) (lf 2214731785) (lf 2214731785)) (node (lf 1515697) (lf 139653278580836) (lf 1515697) (lf 1515697)) (node (lf 396360752573218824) (lf 8781623039076013375510) (lf 396360752573218824) (lf 396360752573218824)) (lf 135805726941383)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 828759097586614280) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 936861435992506508) (lf 7305676355290286866468) (lf 936861435992506508) (lf 936861435992506508)) (lf 9372026984762097385646)) (node (node (lf 8043492070650799079562) (lf 105565196386356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12282388631) (lf 7453205258689818394636) (lf 12282388631) (lf 12282388631)) (node (lf 119311307530389) (lf 936856486981271620) (lf 119311307530389) (lf 119311307530389)) (lf 3244301))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 548869) (lf 548869)) (node (lf 18143888236565) (lf 8633995059783214399540) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288719541) (lf 7453223273088327909388) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307415701) (lf 936857586492899398) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 13490135177) (lf 3244369) (lf 13490135177) (lf 13490135177)) (node (lf 12013838499) (lf 116561118134336) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 936849887495585812) (lf 15235342531) (lf 15235342531)) (lf 140202699612367)) (node (node (lf 5436219409) (lf 14630838362) (lf 5436219409) (lf 5436219409)) (node (lf 58827831877675) (lf 139653681234026) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013063) (lf 7674566195271317061658) (lf 119311039013063) (lf 119311039013063)) (lf 16175128805)) (node (node (lf 84022336846697872777953286) (lf 8412580074508629049372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 882806691161735176) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 7674638258362913259556) (lf 7449747535) (lf 7449747535)) (lf 7584202800))) (node (node (node (lf 1335435) (lf 3195163) (lf 1335435) (lf 1335435)) (node (lf 10805813389) (lf 8855473082258443518004) (lf 10805813389) (lf 10805813389)) (node (lf 12550824091) (lf 882806691430170636) (lf 12550824091) (lf 12550824091)) (node (lf 5973385289) (lf 8191246189211708604484) (lf 5973385289) (lf 5973385289))) (node (node (lf 95117487743109) (lf 109960223064075) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 828747003898052630) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 5906235424)) (node (node (lf 5570224147) (lf 7084252369413516525592) (lf 5570224147) (lf 5570224147)) (node (lf 8633913991695816810634) (lf 828743704423596040) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7969930299079227113608) (lf 7674737332057157451802) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 60480320782378)) (node (node (lf 48930482233365) (lf 8634058096983858167836) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466419) (lf 7969903241739952013320) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 936849888703545382) (lf 16040845519) (lf 16040845519)) (lf 2023635))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (node (lf 14966579355) (lf 119858981978166) (lf 14966579355) (lf 14966579355)) (node (lf 17114292399) (lf 8191327223218675843084) (lf 17114292399) (lf 17114292399)) (lf 1794139)) (node (node (lf 253963) (lf 918833289358835764) (lf 253963) (lf 253963)) (node (lf 10847144912193109417990) (lf 139651667968076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670170696942895236) (lf 828753600967917590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15772442787)) (node (node (lf 46732801155093) (lf 9371810764144247308312) (lf 46732801155093) (lf 46732801155093)) (node (lf 96768634470564) (lf 8191029983444245594120) (lf 96768634470564) (lf 96768634470564)) (node (lf 129206509461699) (lf 7305676353091263610912) (lf 129206509461699) (lf 129206509461699)) (lf 62129856897103)) (node (node (lf 119307280490633) (lf 100067101294636) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824083) (lf 7453151215494289850380) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823360118928) (lf 882806693443436586) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 139654554501302))) (node (node (node (lf 1122439) (lf 3293509) (lf 1122439) (lf 1122439)) (node (lf 106113677910169) (lf 9371900854828492554298) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953526449) (lf 7969714097152671875092) (lf 12953526449) (lf 12953526449)) (lf 999919527894007962)) (node (node (lf 1433735) (lf 981890280943468608) (lf 1433735) (lf 1433735)) (node (lf 1450151) (lf 8634103167064992415834) (lf 1450151) (lf 1450151)) (node (lf 44535120453701) (lf 1071957876451164182) (lf 44535120453701) (lf 44535120453701)) (lf 531485236082262054)) (node (node (lf 117110136316053) (lf 8412490002516081475612) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433771) (lf 828752500516749320) (lf 1433771) (lf 1433771)) (node (lf 43985633050636) (lf 7453376406470775062560) (lf 43985633050636) (lf 43985633050636)) (lf 140203907735727)) (node (node (lf 85232590831888008332066826) (lf 9371999926323713490988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499191) (lf 6051225687487578062860) (lf 1499191) (lf 1499191)) (node (lf 981901281160872082) (lf 1071957878195994672) (lf 981901281160872082) (lf 981901281160872082)) (lf 3260675)))) (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (node (lf 17594132414484) (lf 8634031088580233429044) (lf 17594132414484) (lf 17594132414484)) (node (lf 12416639129) (lf 7231871351402665394188) (lf 12416639129) (lf 12416639129)) (node (lf 6376071239) (lf 936859785516154954) (lf 6376071239) (lf 6376071239))) (node (node (lf 352267) (lf 3162479) (lf 352267) (lf 352267)) (node (lf 15235113123) (lf 125357211287616) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 7674728321559367811092) (lf 1613893) (lf 1613893)) (lf 139652943790238)) (node (node (lf 14026940557) (lf 15301927012) (lf 14026940557) (lf 14026940557)) (node (lf 90068884532267569981440010) (lf 5682227753418909384712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502125705) (lf 828753601236353050) (lf 119310502125705) (lf 119310502125705)) (lf 1974503)) (node (node (lf 711652314142883974) (lf 105563585773596) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607919) (lf 972878683709308936) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989319) (lf 999900283352629284) (lf 6375989319) (lf 6375989319)) (lf 16175194289))) (node (node (node (lf 1597603) (lf 3326235) (lf 1597603) (lf 1597603)) (node (lf 2214846491) (lf 9371999930721760002100) (lf 2214846491) (lf 2214846491)) (node (lf 12953542839) (lf 972878683977744396) (lf 12953542839) (lf 12953542839)) (node (lf 5973286937) (lf 8191327255104513048646) (lf 5973286937) (lf 5973286937))) (node (node (lf 95118293049477) (lf 10201686040) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148056197) (lf 128656283091016) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853827) (lf 828750302432985110) (lf 117111478853827) (lf 117111478853827)) (lf 6778806339)) (node (node (lf 14161191059) (lf 8633778871607937433624) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 7969660047360073564168) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 6272631663363885400096) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962027)) (node (node (lf 84122774184073) (lf 8634103132980131954716) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 8191327221019652587528) (lf 3557187603) (lf 3557187603)) (node (lf 7583965261) (lf 7674728331454972461094) (lf 7583965261) (lf 7583965261)) (lf 1728691))) (node (node (node (lf 10000375941) (lf 3260715) (lf 10000375941) (lf 10000375941)) (node (lf 1318945) (lf 126456051843126) (lf 1318945) (lf 1318945)) (node (lf 864793395251757214) (lf 7305586274501646270484) (lf 864793395251757214) (lf 864793395251757214)) (lf 51683154083866)) (node (node (lf 647199) (lf 12080021515) (lf 647199) (lf 647199)) (node (lf 15503515811) (lf 119860995244116) (lf 15503515811) (lf 15503515811)) (node (lf 4899528771) (lf 7969741119849947774998) (lf 4899528771) (lf 4899528771)) (lf 6778798148)) (node (node (lf 83418980732527781374738436) (lf 8855355973274968883224) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 7969687068957837836296) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 7305703374689027883040) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826438324271)) (node (node (lf 119309428072601) (lf 109962706092076) (lf 119309428072601) (lf 119309428072601)) (node (lf 3557179412) (lf 8781316788803793485836) (lf 3557179412) (lf 3557179412)) (node (lf 696403) (lf 999900283755282474) (lf 696403) (lf 696403)) (lf 8523792494))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 106113677861009) (lf 8486529196882861523002) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115221553312) (lf 7453223277486374420500) (lf 106115221553312) (lf 106115221553312)) (lf 1745101)) (node (node (lf 1695919) (lf 13422362631) (lf 1695919) (lf 1695919)) (node (lf 12416589989) (lf 128657491050586) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 7969876227838769135638) (lf 44535120453641) (lf 44535120453641)) (lf 16040911047)) (node (node (lf 117110136283269) (lf 8412526031313100505116) (lf 117110136283269) (lf 117110136283269)) (node (lf 1958063) (lf 7305658325498614562824) (lf 1958063) (lf 1958063)) (node (lf 13758980293) (lf 7969903254934091546656) (lf 13758980293) (lf 13758980293)) (lf 140203773485263)) (node (node (lf 102814874558611) (lf 7822257255745224917044) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957911) (lf 7305604284502109274124) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 7674737344151785357360) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1138821) (lf 1138821)) (node (lf 88521223397525) (lf 8634058110177997701172) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526425) (lf 7305676342096147333132) (lf 12953526425) (lf 12953526425)) (node (lf 5570617367) (lf 972891881070067792) (lf 5570617367) (lf 5570617367))) (node (node (lf 1400971) (lf 3309935) (lf 1400971) (lf 1400971)) (node (lf 55528894275619) (lf 139650862661696) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150531) (lf 7674737328758622568468) (lf 55530505150531) (lf 55530505150531)) (lf 6376071249)) (node (node (lf 11879587985) (lf 15436177510) (lf 11879587985) (lf 11879587985)) (node (lf 129204227498147) (lf 828739306377019400) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455598217) (lf 891813891624452122) (lf 114912455598217) (lf 114912455598217)) (lf 1876169)) (node (node (lf 1253401) (lf 8412616103305648078876) (lf 1253401) (lf 1253401)) (node (lf 106114751766673) (lf 7453367386077380771848) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448519) (lf 7969930278730879074340) (lf 14027448519) (lf 14027448519)) (lf 974947))) (node (node (node (lf 2483101701) (lf 3277089) (lf 2483101701) (lf 2483101701)) (node (lf 6375596059) (lf 102266795671606) (lf 6375596059) (lf 6375596059)) (node (lf 12953510063) (lf 7969876222341210996748) (lf 12953510063) (lf 12953510063)) (lf 5973286937)) (node (node (lf 7526974222789667537028) (lf 10469212167) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 125905692565637) (lf 116561923440716) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 7969714098252183502870) (lf 125908377215173) (lf 125908377215173)) (lf 15504023779)) (node (node (lf 12013756563) (lf 94568200896536) (lf 12013756563) (lf 12013756563)) (node (lf 26391299309604) (lf 6124994647185017716744) (lf 26391299309604) (lf 26391299309604)) (node (lf 99740291233317385855918090) (lf 7305649331493499338784) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 130857656139946)) (node (node (lf 101715631349911) (lf 8855473069064303984668) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282405043) (lf 5903624713299868942348) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595533) (lf 7969885243834116915238) (lf 132505178595533) (lf 132505178595533)) (lf 1040503))) (node (node (node (lf 13221666949) (lf 3211569) (lf 13221666949) (lf 13221666949)) (node (lf 2214830105) (lf 105565599039546) (lf 2214830105) (lf 2214830105)) (node (lf 1144019870683611294) (lf 6051225691885624573972) (lf 1144019870683611294) (lf 1144019870683611294)) (lf 14967070923)) (node (node (lf 1187975) (lf 981884783385329718) (lf 1187975) (lf 1187975)) (node (lf 127005875298467) (lf 125358553464916) (lf 127005875298467) (lf 127005875298467)) (node (lf 113812943986883) (lf 7674638250666331865110) (lf 113812943986883) (lf 113812943986883)) (lf 15369543845)) (node (node (lf 117108257235091) (lf 9371927857734559154200) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 828750301493461000) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 909828290536620064) (lf 1679437) (lf 1679437)) (lf 110621361578709332299202606)) (node (node (lf 7969822186296669536392) (lf 8855392013067104190508) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973740181) (lf 6493929530858903093260) (lf 101716973740181) (lf 101716973740181)) (node (lf 745555) (lf 7674755355251759988778) (lf 745555) (lf 745555)) (lf 17114783983))) (node (node (node (lf 9740205138888510980100) (lf 3162443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 864779649745649808) (lf 126456320278586) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033746499) (lf 6494019607249497178132) (lf 5033746499) (lf 5033746499)) (lf 1826911)) (node (node (lf 2214731789) (lf 1080976069815566412) (lf 2214731789) (lf 2214731789)) (node (lf 1515685) (lf 128658162139236) (lf 1515685) (lf 1515685)) (node (lf 48933166948361) (lf 7674755344256643710998) (lf 48933166948361) (lf 48933166948361)) (lf 131407143526599)) (node (node (lf 7822230218758660702340) (lf 98966515908636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 828755799051681800) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724033677) (lf 8781623044573571514400) (lf 114912724033677) (lf 114912724033677)) (lf 9372026984762366017710)) (node (node (lf 120409073901723) (lf 7822284277342989189172) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107859607) (lf 828750301761896460) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734747664404) (lf 8191327243009885143088) (lf 46734747664404) (lf 46734747664404)) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 1204359) (lf 1204359)) (node (lf 10537361557) (lf 8486529193584326639668) (lf 10537361557) (lf 10537361557)) (node (lf 3959832618) (lf 828759097855049740) (lf 3959832618) (lf 3959832618)) (node (lf 531476438982475798) (lf 1071975470918910040) (lf 531476438982475798) (lf 531476438982475798))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773348923200854310916) (lf 8486457146985404858440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336097181701) (lf 7969903248337021779988) (lf 42336097181701) (lf 42336097181701)) (lf 6308954192)) (node (node (lf 1204243) (lf 16107266160) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 7969624018563054534664) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564335817) (lf 999900282681540634) (lf 14564335817) (lf 14564335817)) (lf 61030076801099)) (node (node (lf 18143619768329) (lf 112160655638556) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174817457) (lf 7674737322161552801800) (lf 16174817457) (lf 16174817457)) (node (lf 14966972619) (lf 7231916401692590342182) (lf 14966972619) (lf 14966972619)) (lf 811059))) (node (node (node (lf 4630618117) (lf 3162407) (lf 4630618117) (lf 4630618117)) (node (lf 1319071) (lf 8633995060882726027318) (lf 1319071) (lf 1319071)) (node (lf 17114341535) (lf 7674755338759085572108) (lf 17114341535) (lf 17114341535)) (lf 14564360344)) (node (node (lf 139275) (lf 11543830572) (lf 139275) (lf 139275)) (node (lf 56628540137507) (lf 8634112166567665778764) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377182341) (lf 828752501456273430) (lf 125908377182341) (lf 125908377182341)) (lf 15772475619)) (node (node (lf 29139004465171) (lf 7822284261949826400280) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292621) (lf 7305586267904576503816) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 828753601639006240) (lf 120410282221763) (lf 120410282221763)) (lf 1957999)) (node (node (lf 119309428007063) (lf 9372026939125384740892) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550856883) (lf 6493920523659648335884) (lf 12550856883) (lf 12550856883)) (node (lf 132505178546321) (lf 8191327237512327004198) (lf 132505178546321) (lf 132505178546321)) (lf 974903))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 4362346513) (lf 8412634134196832010298) (lf 4362346513) (lf 4362346513)) (node (lf 532528) (lf 7231817312605183361044) (lf 532528) (lf 532528)) (lf 122610245066955)) (node (node (lf 1302667) (lf 1053944576715079738) (lf 1302667) (lf 1302667)) (node (lf 11208532105) (lf 128657088397396) (lf 11208532105) (lf 11208532105)) (node (lf 1035937878814244998) (lf 909828289865531414) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 56631493189671)) (node (node (lf 99516339658901) (lf 131951596797976) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 7674566185375712411656) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 1071957877122252832) (lf 44535388872717) (lf 44535388872717)) (lf 132507192090831)) (node (node (lf 50031738724379) (lf 8634103141776224976940) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217918100) (lf 7453160222693544607756) (lf 101167217918100) (lf 101167217918100)) (node (lf 14295916739) (lf 891813893100847152) (lf 14295916739) (lf 14295916739)) (lf 3162371))) (node (node (node (lf 13490004101) (lf 3293515) (lf 13490004101) (lf 13490004101)) (node (lf 2617548835) (lf 109964048269376) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 7305703368091958116372) (lf 14161584323) (lf 14161584323)) (lf 1040479)) (node (node (lf 3288473609) (lf 14228185172) (lf 3288473609) (lf 3288473609)) (node (lf 1450121) (lf 128658296356966) (lf 1450121) (lf 1450121)) (node (lf 114912455614661) (lf 6051252716781923729434) (lf 114912455614661) (lf 114912455614661)) (lf 135805726941351)) (node (node (lf 30238650343447) (lf 8412553052910864777244) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124835161333678124) (lf 7231916385199915925512) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1695823) (lf 7453250307880231714852) (lf 1695823) (lf 1695823)) (lf 9372022478413690945710)) (node (node (lf 8043618172539944263818) (lf 8412616116499787612212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12282290327) (lf 7674566187574735667212) (lf 12282290327) (lf 12282290327)) (node (lf 14295916693) (lf 972885284000301124) (lf 14295916693) (lf 14295916693)) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p41425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2540fd4201812a080226fc06d09bd138603684e09ce7120c7394e5f809a397a71fc06b1c7d3ed61b78f34909321241854fb38f7a1e8a0d8c1b11f593d567aa80729f630234091820703c93ebe36280309f5b04a40c8c06903213eae2bb85c49e4b03fc7924fa9840a09ca7d3c23d032701a40c94fa580d208f40da818c905702344154fa38f1a1722271c06d09c520ae0f5882b061d3e8627286429f3f0904349484f9d021a4a415c84f1055220642f8880904b22744124f9d811603e419a803d01413e6e0908199030d3e6601684c89f2f08f40784f95805e132272ac04d1ca93e4e1b4877e9e271edc3e7464b8c961e8a162c0630589202e0338f1281a7202c0694f918236165c0784f8f8bae39327c6c11b1f1716640784f89871603c27c3c38d01e1205e44a88169f0b13bc7c1c7830b653e0643587ec9edf017c7b74f6780d614247b34f079e0e034a76fc3571dbd3dfe08d8f7c90f3227c43c4f7d812e0d74078455181321542402c05f01a6201444e87ed00ee00147714f7b873603c27bcc11704e53dde1ff84588aab02642aa4f758f7e1e8a7b9c03301493dc63f8884c9edf0e0c7458ede9ed7160402f84771ed53db602f8f6b89de13527b4c8830b653d9e37a84e0901f203c0694f6581a6201444e87ed00ed3d8e39085389e97067c7a54f23900a034a30ac6150f453b8e77182c4908b3c8c4224f5d80be3d727b0c7f110b13d7e07e807b80be01ea7aec03700e53d6e0cf80fd06a63bc2787c05f1dfd3bc602f8f0f111a2114161800d000a3bc2787c05f0fea208c7874f079e0e0b1a77ac01301a63bd43f14851911a214277bc0971ded3d660948f5780d2092c0c748659136219243ac85f10e93c0e78180d2900f201c0694f559e5a09827a9c05f01ea028403a8f518fe21ff27a7c5d70cf2193a7a6c36108a90c2604783089e97017c07e823104c2061c40f8834909f22544274f499116217c4014f4790a23c8e44688008687024c08683431e45203640680d29e8b0eac1e74f438e1e1dfa744c2f7069921264248e8906f93d063db867f0fa13cfe12284589e7b3b5c2374f3b8762108276bc10b1dad204e409889f0fdd3ce61d584209e6f1a144ee4f358b3603c2799c5a70d211fae08487ea8397072c234811104e13cc61d583cc9e5f227442448439136210a796c8350fe3226c3f84f2580c63c92795c19f04c13ca608c82789e4f03b422c4f0b85ee0d1a425c84b1e160e0273fc0491cfd3c9601a80728ff7227c3fd4edb9db60e02791c05101693c56047806305063c5418588411e43227c4254f079e0e210a78fc0631e293c76117820901a6028c781c805113a1fe241fc0f9066a0e023f5c093008e02d23f0c83f108a1f843f587ed10e63c0a404c80901a53c0e781807690df226c4374f1b84923c6603483f303253c5e422888d10e53c5614182c49e27148c0444f1181e200940c74f0f80e6000c0c34f0d81420df43fd8f0b913e215a784c0990b2a03c2782cf0501a5207e44d881e9e0f226c4044f05901620840c3485b8fd6216a781c00709a93b5e04982231dad207644e881c9e03018401b80fd033e3bfe0398ed981a63b643f64efd912a20aa776ceed107d3bee11a81869df3227441f4827913e209a77bc285065521ae44e886a9deb227c4034ef388d611520ffc09503fd3bc60c380731ddf2074776c89d0fd920ce130814d10663bae44f88129dc3025c7704e71813239c2774c7eb10893b9e35687229dcb04141304ee3908a034c3f5880c9dc30d9c1934203812a080a76fc2830585080e09882029dbb0df476dc0d310aa3b6644e88049daf013c05a4ed581b23b4e06d84589da31ed43e74ecf85623a3a229c0950405114622980eb08a13b3607684549d9709bc764c39d08dd3b1e12b86a29d8b077c1074ec386e2117a760c11904ed3afe2e785f49d7b1eec269861c9d770edc1ef4eb9851200c275bc7b90fa13ad612e84609d67096c2304eb1882a3abe1dc816707bd3ab60c183ec87470464237438f87460e3c0784eab805600b43644ea98f7e18b40c1861e9d4f0d9c191486186ca0c922e5c4a70026218444e87de8b83170406e85ca9d4b1ee41f54ea38c4e3a862e785f29d3f006401684c29d3b30dc19a8dec9d3710b474cc097050a0d9c1924e978b46399274ac23f04e53a4e1ec812d02e1395e2418e569d2302642ce84830aa93a3e20883dc9d1b04a40b84e8b907e3a2644e88549d0f036406e868c9d0b168c741c24b0d193a0606e80ed04e5136e03684da9cff019c08881c10111208644a88209cfb01b42ce8e7b89ba39e637586f30f6139de1dc83dc9ceb038c074803085130a1c14487b09ce701b42ce84da9ce3167c2aa4e6f839e1912736c0670232073429080889cd7169c0784e69825e179a733c5991ccb09043464e638cf61a92730c111047a06d41394e5f8222019c0e6851b01113976094817284f7035c072827684eb09ec06c82749cb716642e44e5981d609da72bc0990b3a1532729c24104e51a3e04c847d1ca51a2e34780ed0d15393e2cb8e4e9cab019c08a85170111394e2b485950a9939462cb850b09b5393e28585c89c9b14bc3264e4b85160c8a724c52f0ca5391e09c81fc9c8b177c2f080309c870ddc3c54e418762107a71fc28b06ca0b6271ec6791c77175c3264e398c5629fa71bc377066d) (ReplayFast.packedGroup 6 0xf7a0bdc12b03f505d60bd801902e9440e3a187cea2030d9c22b50ff8906137287ec5cf0bed132e31885f88983130400e84caa1f716c43c550f9821e02e287bc0530ae211f426150f58f5a1b62879c67b0d4543c62478564a1df0ee421650ed87720f8a875c41307c943a615883e0a1cf0ac41f250e5876e0f82871c4bb0db1438618c842ca1bf1d0c39350dd8d721cd286dc3a7079d436633d8650a1af0e7c23750d586ce1152869c25d0d4d1aee35e86bb00613dee1c48f7aa1a31d9c07850cf82da0f8a866c1490425432e18c8736a1930e643ca50c78756108a862c2850649430e2d785628423096c10850c18d5a1ca285fc5d10ca53cfe1b384291e7d42f6031887310de3ba485dc80900120b1285cc0910b1a223a85bc093021603c285ac47b0a02136a859c053016d3e0626a8f8100ed42c62d1823b0cc21a327c5c24102323e2a857c20d014142b635f8734a15703e42ae803f014942a601c84eb09aa3e0403a50a7a14e37c427b8de8a14f13ac2788deca14b011c05b50a386c61e442cd87789f4b04c47d250a1848604c40fd509f826e0ee40fd509d881e06521f4c35705063c943f68ef91e5e3b7c18783e90841426e36b866909914266095823b042e07ea84bc0fb007e157c052484b865e0a0442550958492063a7d7c6c71f5d424e323868ca123166434946f78dee1bf43d8508f8f921a4a846c5d70c41422e3e187dca113121c24287b0a10f08f413c50859dda0b12841c579044e02da80dc04f2035420624084c2a0ff00640c7507d8b2e137283dc2ff171541e63b287dca0ef1744326507584fe3d7477682c2a0e70edc1ee50718b0a223a837c069049203c2836c03309ea157c835c07520d33d44051506784960632832c7930b8d418e3b787dca0c31d7439c500586ae0a0c047806310122034421885120093e5e0348f96a0bf155c051505d8d561b4a82dc0f5006601ca82cc3591011415e07785c2a0ab0934227505388ae41461df842ca09f10cc078504d86c209347c6504b849a39aa824c17302f604b41ee50478efa1dec822c6bf0e75410e3af80f0a083217c423503f825206527dac24900d23ed281ec18f005a136a81dc481098d40ae2d3902aa073168c2714e6b86de39aa81bc5a309c140d635c873aa06702840a69031902a1ff2817c47b205b168c26d502b8fb64052814c82503cd3f661998fd89fa71fc440a8fd300e93f5e081820d00763f5a813c597203140962af80a29faf0cc47eb5023836e064a810c59709b5407e2cb85c2a03b0eac20f501b821e08a42bc80b6a03311ec26d5017805e13127b4c88f1ed140561b7877ca02705641518030a02317c40a7500f849a1a323aac8630ea93fd67fa844ea01b205c3f3500b88f6138a7a3cf470141402619680b8a00f0a0c77c8f2f200b0b0c18783e70836113a801c1830585400620d81e49fff0a2415c4ffd8fe201da7fdc5a508f613727e6c0ff09f23f327fcc46904f13fde798814c9feb0dbc3ee4ff388b609e27f8c47309a93fbe0e0827290970d44425830a9fdb11ec28184c69fd71f6c3494fe98fb60dbc22b4fe7805604cc1ef82b89fcb1b5c2634fe3824a08bc3fe87f90ffe207c4128837030e079413083e71fc3106c7efc45b089d3f763f880729fb7043c2bb80b890930cc41a8808f1e1a00144244fd9807a0a047ebc0a11e8e0c2a7eac08f065e0a044244fd38c4e053a7e8c11904e51206240847f0f613f3e0398eef1df53f363c185870b653f2e1d483cc9f9305c47e3c67102ed3f161a98fc381f200f419a8f0c9f8304642e14fbf8b5a15827dec129031d3e6e2e8849b0be53e460cf8efa9f0b02e433980b49ee70b1c78bcf1709a921261a888489e1b022c7864ee380c63b8a783c0631e0d3c7607b8f1c9cf701b473d4f6f820e3e127b6c3531edd1f8603287e09e0308c47804e7d890639f27b1c0911ec53d4e0458f529eb719cc74a4f238ce23a5278ac2311f35227e0368f90913b08c47ad489b8b063db244cc08b1ee5225e1ab8f1480ef017c03b407380be01ca03cc05f00f101d602f807483cb02340f242c380c60b0a052c08b01490c2e047830a83cf02340f341eb811a07aa26ac06509a9028604580a08a6b024429a42c980c60b22163c063058d061e03081868a6702442994537812214da051c08b014522562d78560861f023c1874539812214e2186c08f061907a604681e88fcb226c3f2483b913620ea40ac89b1029223e44e8f228fbf22743ef488d913a223a43bc89d10ed217e42f88989117217c445486990be21a2431c88d112d20f6446883c906f225441b47e3913e1f8a41cc89f10c51fa644f883880271fa400947e78fce004a3f2c7e500251f8e3f180128fbf1f7c0094f5581fa017c7aa4fbb80be08bc07f81a5006a081c7aa4fb986ce1d7421a832a9dbf018c76f4efb824a018477d4fb1845e3ec27b3c5971ecd072e11f81ca90c3025c4304ea7812e3a9a749c0551d2539460368e509c9f04547274fb78232396a2a6c0990a9902f604980bc8173024c05c454f8132153a2a9c0990aa50b6603582d88657025c1954323812e0c8a192c09706490c9e04b83269c97025c7254329812e0ca226ec06d09b90636034818c832b01a40ca408980ce022205bc093016d02d604980b48177024c05d418f80d2063a723c0951c8d07f604a81fc83f7)) (q (ReplayFast.packedGroup 6 0x497e0368067175e13bc717525d830632da160cf5d0fda0b0444750a988e642a25b7c06d00d6019c27684f916dd496e036806717621b845d052599ec20e0292bccc516d2067c69d48ab8c5a18ac45552559072129a5a3c06d00d2019c5d78b470c262e8a929c7b524a31d143e6524f971e068459d4c6198963184593806900ce49360cc8b3a98c301a4625806716ad312e630819f034a312a630cc61033632ba925c0e901ae19ac2e15249833e3572923c0d701d23d6c2e14b3180d2019c5a38b6303322cc2922c14f1027204c03952438ce219cc261524180da01a40338cdd1712067c6aa523f856a48f687a83dca47701ac03483b708091a8612786a0a473173c75e4fa381d2035c7d15237828e444291ac3531dc51f863f082c4a4671eac3d78290a463090c917c1bd031d48b613f922b86b60b127fecffd110d48a602381090111489e00e8023005200bc722860aa44b16042ac8533094e488e432887aa44339d426e521f8b4a137290ec6bf0e793dde1b58f76a437037406d87db0efd48662b8921788fa153290ac35501f22022909c66108a5484629a875310c621fa0f5c64903d5483e047808d16f210a45a6520d80c208e4406520b89161ec2904c1ad031d481e3318e5685930d5c1644897826a06521bcc6e101221c841418ee3058a225c423837910be1d4a902c3050a521cf2788c0691e21480e0ef864ea403027c10a47638ec647fe3e087dca3fb12848fdc6ad0d9d47e62058ebaa3ef127436751f5847e44ea8f9d1e90f3a1c8a8f8c79d0bde1b4a8f7c6ab0d9d47b604f8566a3d70ef40ad83e2a3d319ec32651e78e8247963588722a3c702cc1a44f9980323e628f0c0530179477e04c8097208947761b887869c07380c5c984eb1c19476e5b58da109d6368a8eccd9b1b4a1c846d651a7a34e11b28e9d1d308d9475e0498097056a0d2a8e9c093012e0e448e8c2a90689471615483e488db11b44725085a10a01da46dc14518ad11b623688db0cde19a448588c1238a19c445e51c591f6024c04a809f03be2faa46dc8c111b60ec448191c523a2474c8c7891aa3ab1ef435887a2a3a7026404b873b0d521afc3d187bd122d47462e8866b1215473e1d8918ea38b11b407180d5238a473c38c85c6982b0cd460a51cf88da23048e291cf0e32247a8e7c8fb120602640148017012e16bc8e7891b206a244426484a31bf9473e1838dcaa38b23ec48180e301aa00a400b91c511e947362d68784a397472c5f0855917b5472e2ad855d19d9243633c867f1219472623b8ef4a38f16bc34f51c58b86130c2d5849b1bf9470e25186cea383128c2f951bf8a5e38f28dec73f0f9d31766308c5d04122f028ddc1df1e9d46e60a383cea36f024c04b8399069146ce1d491b2a36b0ea41e751b382860f3a8d8c58d235f1d5c431880c9f8f0a647984ead8a5614b477a4d138c664652685c7bf1d59315e2e786290be911b647288db08da315c45e81df121619a448191af076234260a483ce98af105c20888af18ae234262cc6ad060e14bc3944c578ce219b4481890b17cf174431981470be911b60498025002e025462b88bd082e104446891b118b223045f3846d1f8e08aa5f3c0990126025c04a8be70532244481a891b060e2fa419a8d1297cf024c04b809517ce34241988d0aa363104446891ad85263cc262dc093012e0d2262cc093012e0d2a62bd1ad18b608140498025002e025c04a8417082222bc0b888d102862ed462b833318b1316e1028093004a005c04b8095082e0bbc20888af02e223440a18bb518b60cc462c51ad9182024c04b91ad1182024c04b82ef069146be20888d0a35b0e441a246e98dd21ec28d5c5a90f09469e04b8093234d46a604c809720c1469e1c88348a34b1ab436851a385520d2a8d0c5d10cf639328cfc2830fbd467633d864ea33700cc03a8f51113146661d883cea32f009406f8194a32b17442fa51938eba1e52777ceef030d46463a58ed0a31f0c1c20f518d851a0a3c3d8518b8f620a3c21651898236171a8c3c06304fe1f7a8c2c0910b16223a8c1c0f902062c428c0c27f053945fe209917d82c60f928bdc10d067e02e28bcc245085207ea8bbc71d064945d608b9173847e03c28b8c11722df0904078516d9bfe13d470b516b8b4a13828b4c35d067a459e1428322a2cb08fc1b0846b089d458e01691251c8a05ca8b0c04b0111457e25086d4a2bb1744327515b8d5a1b4a8acd13b01e2025421651578ab615645e1515586ee117a8a9cbcb03462eca8a8c19b035233628a7c11902162f22425c72110954536019914b8ab6028a8a4c6490a65451e27c84f519dd451639085348fff3bf43ff80a2a28708d409281e4a2830d84227513f8ba239327eecfdd0ff944f67a880a0a0bf03d40198ec10b86081482f50118086404289dc09706ce03c289cc7371d2144de07f8072a26b13dc2f880751026053a899c22704ed44c63f187ee9ee33dc4184512f866244b61418308a2570164018512985020ccc18451278222073404451258d82448e3e287b0a243037406d87db0ef5447e1cb80ad069144761a88281065e0c2a88dc783070544661218131032943fe2ce90fea22f09142148367089d44562148ea6a227152c33351118b9e18942fa510f8d561e8a886c6ab0da1442e1c8846ea213057c1ef510785520f72882c1670826) (q (ReplayFast.packedGroup 6 0x30ce8bc8dc2916b081c10281a501fa01b406b806b00d2017400a8bef1a22345c6558d21016e08c42b88d2505fa02442c08d151e4a0d4c76c48b38392070c0d280fd006a139407480e501ae01b400f85c30b92155c962866f0ce619ac2ba81fd17de22cc61984a10e2a22d2619c0e701ca01b40348c3319d234847f19284a58b03a406b84e5258715e42e1529d8d3623da942c20d25094a3e04782830fc54a1607b80a2a06319cc2e14c798076082c0a74ba3902a20a25adc03b165703dc81841c980ce01b40348b3f09ca03a406b88ab1742072494a85c28393019c0368b9f171207240348b3f11562e840e78b5b0d3601b40338069167e2e8c455c61119250726033806d09ca22ac3218ba08387139403680671926070c0e48c79251e4a14595528f89ca01a40339285253931e60e48c791925326e0368067192f2d645af84e716b532562738b70990b2dfc2738b8298f3019c0368b8900d2186459d4b7586a62dd263ac06900ce2cf4628c4e716852dd61ab8b748393325c0e481c309ca314463a806d18f24a146324c79839e190a63ac1c9038613940368c851aaa07149234c5181d2325c06b84e50b921e042e18c51007207240e18c9300da093c63a92411f461e4c9478e0c98eb08cc07e80e901ae170c036806900ba4a14627819f18ea3e8c64d859300e61fb48c2888f192a022c63c4c9798a213d40e481c309ca01b47039285192d4ae63f6807299170cd40524c51839231440e184e500da37e49428c8aa56f0d4c78e4c5f85fa37aa0e4c4e50386314427584ef18be07243028640839313940e18c5109d613bc62f81c909d6314464980691cdf186466d4c5f98be323a694c6030985314669481c309ca314430381c90c81314695b80671cde13942478c9300d218645918c5f18a14ade6498e6f00d2019c277929d8c322c8a737cd2909ca070c649806d253e4a7464b869b18ca31fe3018e6e98eb01ac0368c7506a60bf463f529d9a52070c2728023002a4a72957c7450dc94a963a28ed0a53f139494bc0e901ae4a4e2ba85c29a5313940e18c9300da008c00a8603098615d49498d29190a381c94f81c50d363552949c0670046005430184c30aea2e34593929f038a1a6c5ab4d2989ca008c00a81c30c06130c2ba8c9300d213bc30c8ce08387139407480d70046005494b81c31a524a4c2ba928ca52701b4033924ba4962e2427b8df8a49713c42748b869a53070c94b84e500da019c6448b8f1c124a942758dfe83874a5c27280e901ae170c2ba866f03864abc0368067165e32642758c908387139494b80e901ae170c925927b0af219bc2ba8557192601a403381c32526065c9578d290c322d142758ceea533096c3534d2980da019c5d08d6b187a34a407e9298a52f324c03692ab252e070c95c92b7258638b434d8d6aa58701b403484f90c2233ca95cc60f00d24ae4277861919f1070e07280d703854a5e03692972586326427c8c96a58713c4960c4ef19414a5e0368067252e2caa955c06d25564af695e84f1257f13bc70b52bd9c124aee27c8e06a57301a4033861916894ade036806900ce2e843088b3ea56b0a0c77152b385320f4a958c3571e3d4a3694685c4a55f189c47f52ad866a3f7444c4fcf80663f3a94fc023002a4a7a955c06d00ce2e245c784ed17194aa62e28023002a4a32953c84305894a9601180150aea182426152a3974a157458e52a19e8a238a6b1cd6109de358a94fd29309854a7630384c303924a4a5b7c06d00d636dc5b78db4a537365427c8d92a53308246825297965e13b459652958cde18ea949c01f002a19cc0b952919172096c474525b85fa2e0a908c08d1e39324e47b8c7d8c561a7a63cc56d178931ce07280d724b5317e07480d70b8617243c98fa30aea324c63e80ff18be15ac6464c5f80d631cc370835b0b2201a462680e901ae170c2ab85c90f02039c072805d003e0084048847724221c743908c79064a0cb476d924b046a19cc0fe8c5ea51f155c036806b00d2017427580391b4633746aa8ddf06b603f411880730fda1fbc3fa90b90ff6216c70283830ada096c0518c28a4cb381c92fc4eb1bf93f9601180151fc9389e0a785e90c7534160198fdd014523de27285b10b562e7494388f70c7613d40368d050c06389a818c20d2061341694384e50b6216ac5ce88f70c7603a4072926497df2fbc682820b17f52fbe106820717dd23de27a84f909ca03a4072806d24be389447b868c8387070c112827291ef19ac011801511ee4a3638a84c4a51701b40348cb303363192944c66b24f54a1e3158b9d00ce01b45d1cba309ca03a40728ba124ca18ea5cec5b1173a2472941c27f2469496e0e78278973b139c27780e901ca019c92d8b9d24ca4a0a942c1c90c854a0e03384e709de13b45cd928189ca18ea93fc4770a6549f63708756a4f7039400f867303f949e62e885f2a4b7008c00a84e524b61c54263525b89da03a4072860324ca497a8d7c06b00ce2dcc02e8bb124b60d6c8d7527785fa1e52587cb0f1622082c5a44b0f841a081c587527585321b52818c0a32062053a939c35b06a62e4c3c78b7ca4e3498c5c44f81802200147c0526f807201d4936c4a910721fba935c39908dd49a627a8ce896532cac2738b2898c301a40338c60a4cf1edc3e852658cd21a32931c4ef09ea37e2930c1470bf1) (ReplayFast.packedGroup 6 0x8c403380e901ca035c17e8b85020618645a385c91f461a4c3c087c9235d2d3e17e83e888f30fa40e484791716019c5d4858308d203a407380e501ae017413b820516fa2e7460b83e7089e106c61480d31dfa18645a391431cca07cc5a74c29830a305e1f481c908f2019c5d481c302422d2c2c18469173a039406b827716fa2e2c02e8f0504724a1a5c5c06b00ce2dcc1a98b8a973b019c0838b8b85fa2e125bec08b011a2c7c10c8b4e88f311e41f44b778c322eba5a5c0670392070c272819703322d845a58b9b09ce491c5d44b4b80ce070c0cc8b61032e139407280d700460054921827287d3070c03383e916962ddc0cd819d171d2dde5a581c900d2019c59d84f119c52d2e1f481971f412c5e272860287d30724034806707d22cec30c83e900ce072458b8b9d17192c5e27280e901ae170c03383e90af22c5c2b581c900ce0fa45c585890122155c0e1929f170e010c2398069167604840358b6b09ca03a406b805d16ee1724939879325122df45a580f9046a201a5bbc08b00d6019c5b580e700ba008443c87fb0fc64a3c29a827f16ee1c745b38325065a0cf405280f916f9304601d808b024208c494280f70ffa1fe440f87e5111e0af40c34b6f81d2035c2e148ab81d2035c2bb92a887d30fa407e80ff01ea072427788ab1bc2307c6088d4c9157139407480d711561e4c2e448ab87d203d40e484ef09ca01b495592650c0630b241ec0d70046005426280b9116a1b2c1968819107a0a7a301c023002a15ec69443e9838600d403983e91156180c95584e5004600542b78d288c07070c0e484ef00d23384090806b1b4e4aac3f6803509ca383c0488477230e362c3018fe491574a7c1f444939c42384c3908dce87d30724275806b1b4213bc6fe87f510b61fb44468ef909ca03a407380d700da019c01085c91f461e043c98e031bba1644370835507023c7c3a9832d22ee371a0e4c1c9092601b427281c3006a0fa40348cdd03362dbc703810100d6368c033805d0042305c70582390b0a22ac6ef83531e4a1fb4447808f011602346e48c291a2e0c0c1a091149157124c0e481c300d201b466e819b0242139401a83e911562dbc703810101ca035c2358277040a308e31d85e92489305e249806d09ca07240e1803507d201a466e819b16de381c33b88f696df01b407480e501ae30442e48fa318521e043c98e0d01ea01cc6ef83550fde1fd43fd885b0706116c82f48ab8392070c034806d09260fa4033813d09ca4af40eb924689270fa40e481c309ca03a406b806d00d2008c00a82fd092622ac5b791511be213e46f7928d00da304461180f5006a155c60b87ef00e5305e07a806d006a007c3fd80a3014a0bdc102820b1b0a34541998c3296df22ac272849307d2070c0e48035182e066c0908c3b18222dbc79287ef1dd615ec45ac0d70046005405b84c3040a22d2639c5690d1e19a42614c3b982e066c07f803509ca01b494b8b6f1e4a1fbc3fd87e905ee4a6c6398c3b09f230f2639c27f0046005463983350aae0a7c36584c498e701b401080a3014a082c645832d0662343488a8d7c982f03fc01a806d09ca01a467a84f9035233cc03987ef0fea1fec42d8c1117ba305c2ab80a5066a0bdc6604c1780d201b40358ccb06a603a406b8023002a171426287810dae0e0419a8cc09823035c00a9082915722ac1f4483b866a09fc1a98fc317f6116c3fe883b1086460416183cb07ce10625fdc33501412fbe11c8186915711a46394493839201b40e183e908f2124c0e788ab033622b2459c37708c922ae036806924d233ca23cc46908f122a607480e501ae073c818827288f3139407480d708f2170a249c49309f213dc71144939c4a13d4716447981ca035c339827687d301b41f48d5508f20bf46a74479838601b41f4806b1a82355409e81c92516039400f8f2506a61fb47978479040a124c5fd8bef22f207ec6a3841b225d124e0e181c907d201b46aa8479040a04f4945806b1a823c943fa885b06a603fc06b8015016a0cb4230837c88f301b40348cb3024204f4945806b1a823c943f687ef1dd61fec07f803509ca053c2f484791ad222ac6b0849b0926028c5fd82f71a6e461c04888a90ada359a455c06d0046005426185570aee028c5fd447980da03fc2728023002a16a427a8d630986155c051857b17f50fa645983e908f207240e181a5006a1394036806b00d24a746da8cf31bde048479287ef1dd6053c45585e90c7638b245ac5e9029d11e694e84788d6b08c47aa4479916601b417e8e0687d322cc0e481c3034a03f407280d700da01ac00f8015040a083410383e91b6a30ec69380b503f60cb420d847906860cfc6c98dd51eba09fc1ab8f7088f3007c07281fb083601b40358db51bde32ac79287ed1e5e45e48968dd487d3070c10682050392069407e806d01ae01ac034805d002a13d445a83e919ba332c5ee8ce9016e02d42b8832d05fa33c466a8cab0122160479287ed0fea223c42d825106f90fa600f820501ca070c0e484f5116a07ec106806d01ae01ac00a83e91b46304405a842905fa3c2a1f4c23103860484102801f039213d445a8207041a069407e803500da01746888c2905fa308c6558f250fda1fbc8bc8c17011e0fa4947888f0bb214c435a84789a23039400f81fd01ae005433580b6995701b400f835306ae)))) (q (q (ReplayFast.packedGroup 6 0x202e08a880a90c30a2c430484581ea44f4039477788aa422c22747758b3e198c34846038d8a150439a44cf843609ca23cc035226d0fa61248456857b1dd4077877683930c641a341c3809a147404440e787521e8a02ec6e12455008607480d700d601a427281c303920fa415e802100ba13c401a84eb09de333c6778cf911560bf45f18cd901ea170c7d1855719fa1b8417b8cc519162114916405d80d2019c5a2860f192500860348067057a0fa40e484e50042017459a88a918fe11e202ec4e501d2035c011801501ce139427584ef01ca035c034867300ba32d40e7827280bb01a445485751961008615e83e90392070c010803509d613bc44886030aae01a4035805d0cd649ec26785750ad633245ed8ca919d60bf40458589256e334a267c66f0aae1394035806908f233345f08cad0ade3f940459285024633dc2678cc28c07224427286030af211e2448c4e5034a03f4277803500d203a406b806b004600542e18479199a131436586d705fa330c66b827f1eba1fbc3fd87e9107a0a7c8048be080430af40e484e501d2035c01180150042039e2e18d2908f100860e182bd00d2019c4488b0d041a00ec045806b166e0fa40e480e700ba00842ab92850ff2209443b929d168615d4335856b167a49ec5a084731666162429a8123045e3c740f2871d05fa2dd420d832a9123019c15e8069258a4a745a1483d841a2fea23cc06918ea13ac2778cec857b0af47d084789063086405b44d190820b0a267c7f908ee461a15ec1c903860fa423c883d1062229415e861911ed0af627281cf032e019c0118015057a13142ab84cf112222d45d28b5f09a2040c92d44d180ce496c11884770b12024407480e500ce01741a984d10c3221e458b8baa916b13940cb81cf057a008c00a84cf112213142ab80e901ca019c02e88ab16362c54588489180d6019c5b888ab1625133e00a84e5004613142ab84c70bd2048403580670076133c5958b50899f00ec04d801509ca008c2628557024203a407280d700ce01742678b5f16ba17242c484770f0222d417e8b5523062c3c11c823516c62d243498b210f921f6c448927d16c922d61a9835b16aa1e445b242bd839e065c09084e500d6019c02e8023002a22d4045803b16962e945b88b5f0b1211dc118820d01ee133c2ab84c30bd2053c5a38811103a1f7c15e8f14969713945b784bb25012c86033805d003e1fec94780a316a608148bc4b0f80ba133c01d809b01160484033801f09a21fec94780a316a608148bc8b0e899f00ec045823101ee133c94248b5839e139407480e500d6019c02e88b511562dbc58d8b111626155c58ac0910b1211dc11882fd162a040c1a984d10c3221e45908b17a12614ca45ac067162e2c72452c83108f213940118015114a34a2267c7fb09a203442678c10914b15bc41848a18cc607f2418c83109ca03a406b85c30cde4a0423c44d189a2201a418c1c9107a019c5a78c8508f20fa40e78c9b03862d2c94e88a106a6073c64d810300ce2e640218473039e326c4508197082e08c4090806700ba22944188261169a22d45bc928f100d2d2e41e81c91696160c45a4b4b80ce20f45a781c9190a11e41f481cf1936070c94e8b4a96db0f9c88b4b4b839e326c4508353020608c40cb812109ca019c02e8b9908e6010c5a58807251e2de45a38b4d80ce007c102820722f22d325a5c45b01ce0394033920f081e113a5a3c121111e204471348b580ce03a407285910b1e2eb47f58baa906320c4268888e914301ac0338c9516d920f6272883d114203a406b92c2914322d441e81c3006a11e41f481cf032e139403588a117e60bdc5b780f51a5a155c17e92ad1a7922861f482fd116a20f423c83e9039e07240e18b47114203d407f8bf4914313945b785690aae073c0cb80e901ae22845a587810b91228601a812100ba2fd445082f71a612d2e01a81211e4a0d4c3f687f510b60e045a58bfd05ee024423b918717e12d2e0908f250fde1fec01a805d003e22840518331040a082c17b8d2f22f233fa5a3c8b5039213ac0e1803508f20fa40e78197024201745fc80f511420bdc69a48b5907a072427581c3006a065c27280e901ae017407e82310b8617242ab85750af222d45a587931842083468248b581d2035c2e185570b9201ac02e8c0f1f461e4c04592851b66367c3fc859106aa223a41ec1c9038600d423c83e9039e065c41e80fd168e2df403984ef09d601ac6d780350242139407480e50fda1fbc43b8eeb0c3222d46de84cf09a2155c2b8868d1b72191c2994b7d81fa13ac277803500ba2d2c17b807318be01745a584e509de00d409087ed0fde3bac45a84cf0ae20bf46f98d870122461a5a5c23101fa3c941a987ed0fe23be426984d121752d1e17b8b4701fa13bc07480e500d6304c6048f5d0fda3be430c8c4309a61a4c91687db18892d1e07e84e5006a04841068c229143022c450483d89ca13ac2778035024201b4035805d1ac6350c41e8bff011603d417b8d39114309fc7ae84cf226120f641e82f71a7120f60358d43006a017413f883d0ae20bf46b68d51012211dc8988f248d43179c3d84479839218640e4847909e2070c0cd84ef027a01a403388ad0d42074a23cc1c90c2607242688b4b00ce070c09e806908f2074c4508b6107d207242728b4700ce2d8494e8ba8968f) (q (ReplayFast.packedGroup 6 0x3a42aa43418cd60d0449f8cf11d220c1429484230eee25d44c089b11352269c39590df13811cae4df872b136e1adc38287c5198625ea4d3c9a721be25c439481df0f3e342453349a9a18226a46ea90df12e2077c53a49b1930224fc6788e91060a14a44d889f313de26f43938741137127ce4d389710e4e1ca40ef87410d5227c453b49a7934e29ea4d8d0c1135225c439387290e821aa44f88a6f03be26b24d4cad513622b245384981860a14a44c08a0b13e626a2505d0df15e527ce535896d1599260649f8cf11d220c14294898114da2b3c4d583ab02921ca4354879d1c1926068608ae90e4e1ca43a086a913e22b924bac341084625d44f98305130127ce18289a714f127be3e086b70e0925d6335834112ea108a4d3c1df218d25d653489a7159625b60a48f448eef24fc1b3832b005e155407685b721921dda49fc5a106d224fa211c3410cd60c14294842313de282c4b68a0f03be25c65b88728884719ac1a084230e2a0c1429489711b661c2c513497188461c546788e91060a14a44f98a15143225d439387291ac21d0435489f112e1286656489f4942b0c142948a190e4e1ca46b087410d5228544f8c7c10e09108e1828529141a27cc860842313e2284c0ef896e93e727cc50b89731593077c85f493f865600bc2aa4341868219ac49f8ac9060a14a46598ae115be437c5714cb399660d04335893f15920c142948ddf1b0e437c39489c10d521e743cf81491c19377e2948b0516122bc44de85d102921cac58085f50e12189c5584cb38a520c141a0866b127e2b246594d31848604c40fe4ac99a620c142948ddf1c721c9c3a0870b1c7a2b2271cc5291c7a2b32713c7a10be9377e69883050a52377c4de87270e821c2c4dc4ddf8a520c146988ddf02921ca4354879d0f3e38361e885f70526380e24786d89be704642e44ddf9a620c1429487290d621c2c5144d318a5234c44dd843515de2a4c12d86251bbb19e43514d3d888a46d4528493f868219ac1828529127e34f46c38ade9bab430486f89b49a7334e43944d87960e367c5774d398f3a17d2698ce3d159524fe1828529086a34c469c893f21823acc4d04d399b0e34c422283050a5234e26c3cd31060a14a46c34d31886a34c26e3c6ab01cd370e0a48daf84b6085267ec04b069928ce6d78a2e94570e4467e4a279456289c3934a2b945628ca6dec5d11b731aac6dac3a91f6536ce5178a0f1b5f367c50b4a278e861d2c5134341868216dc2d083950f29367e2e891e89b2717cc30e84e70d3d361673487b099871a1475b4341872a19ac2aa801d005a05e46c28cc3068209d42b58d9f0f2a0be417b870f0e323e4c31d81d7088a06521a0c3410aaa008c18880991b2603c46cfc56b0f2a1c3c2248f929b2716f417c811c998715cc1a64a899c7a2a22542c1071ed124fe49f8a84950745b45c7493fa1822a0a493c1d10c8638e4595893f1986249a6c3d0c11c7a284a6c2c315073236142aa8489091615ac3ca84251f721ec43768f929b0b16dc6bec5a10f2929be860872714e21d045374d67968e07626b1c3970699358618285290e7e1c9a6a8c2850db1353e2508ea29a9b0e441a64d478a12136a6a0c1492221260680e89809a7b430457e90df15f534e68608a4d136634de0a491b49a6b05242fa4d31952634be75989ba9a5b12f4694c2b70db1349e0a487290f3e0f3a692c9bd02922b82690c23b01e1345635487289a2305241e94d0d855a1b62515d1e714551cae3a586b10e5534163188aaa99ff0bfc1a64cfd855a0d324a0c257128133d612d85b10d4d083e12d820e998705246614cf185160d941954cd78292096c6334cd5825605e2669c25b1529333638c8b42999708ec13b4cc987260d32506ca0d2182283a661cc6719421a6c6514cc18f420f3a211c7290f3e1ab421189f0996728d451890df145932c61d885cf23a90de61a88378995b016484d4cab855e404a654c1291fcd326e07c8f0c907b040c41e4c958f6a4aba649c4752449322e0459214990b12748f74c7f820e446a63cc3511fad212607c884898eb161c7b74c5f81fe3db2586c0931619133e11d84ce988b048c63c4c43807a322a61dc74323e507ae11b81ea986703ec8124c29848244ca611c36122e9308601d90ae982f03ec8364c138b1a3d8a608c0331ea522ae2c088aa8eeb091c3ba4c0f848e2282604c03b25092ff611e920897f709247bb4bf5826248c25f9c0ff23052fc61268fe897c310448734bdb8216420a5d6c0611e29226607a8898961f091c5874bab82be47e25d2c3651c952dbe5b78b7d01712e7602882b897171c3c38c84dc96fb006c00e8b79864a03bc2a74b758dc21f825b8c79d0ca52dbe06d80dd064a2d96017854e96c70da40784b558d621ca25a9c5a321692d4614c8338969f128c2b24b4d8f6e1f325a5c0ff0fc12d263d78404968f064c81f81da968716841b487310ef11f867c087e09683169c12687db0d210b2614182c8966f01540bc4b338946456a595cc4b171d2c863dd87b716052afe88686d10d5a2afa58bcafd15ee2bac55e8b158d0a3e3a589c42d067a3a6a4cbc9ff153a05244cb4b1195b6128c560484580662112587c13924252c3603381091cd5259608490a492c7258c4b384a312c923de3d88481116b1b0c01848ab88ea156429948a5885a1162448c6ef243d) (ReplayFast.packedGroup 6 0x2674393852913b628cc57385d119661ab477390c1060a193485f87cb14492b9e29489dd12ce32ca519cd9f1435276e2948a3515e62bf44f5893f05320c147e590bf14aa0774828499d93b61c9c4ce8a330682106c294832d15ce367c5a78ab895cf2bac8d08abc94671c9c1a08a231412286c509c5d10c4a47024cec3410a522bf456390c1060a2672500c5d113cf19e472649db8e2a28043938ae71466052429489e714264acc6cf89da93cf2be495989e6946714a45194ae78e4e0d042a885950b424324500896f06e2117c5494a139b3e2b9a500c71516f20d04509872716fa052468a92b30a52280268ac5291967367c5754b7d96f20d045098afd234a0a644f54b798e4e15442a980ef0b2a1684017802d16f20c9450380ed01de081453a4b798e4e154c23e848b005a15442d0859501da03bc1028529219229d4182896f06e20cf436c90c108be2a3a509c7270a522de45098a3512f247f4514870d14052de62948707146a25e45144a258f4607741d3842c9427284c6cf8a2496df0a646884b4f89463b9c860874f166615942b0829b225203ec7a349ada3ca26b2569ca2323fa2b2e38c8a0295771edc2e7867f1b252ad63e28404947f19943d84a2181d609c2506c09b0429281e1cf8794940325cc38691fd139d1c9e335872687430e847c349df888a2b5c4eaca45134627624e8c29920b925a68da8a4092c705248da8a4c8e4f258c56f871512c61c9c4b449c380a202f24b4ca1113b22b5c4b3c2992349258e336896913761c54393866d12d2258c294899f134226ca4b1c96712c647ea4d1c2991f95268625190c10aca0ccc59949698e2a1c9c4b489a1029214a44d18ac3013e2d3c57b49af8912482a4d1c9d116e2277a4d0c529140e270c04f8a210aca126c3898a0092e727ac4bc89e292d325cc4b481490cba436c21649738e2a25ca4bcc6b10e961c8a4b9ca230d5a470c50449698e2a25a44b989790cda268a4bcc3050a52430433689a092e725a43938715060a26bc4bc83050a5225ca4d7c529060a1c544b48a0c92f3275455a8d1515a525ce8608ad692d31c9c38a83050a522b2c51f866d1a7a25cc4b489af053210bc7e58978947f2b2c3938b790e2a2df45b78305040a05e46b08d27029214a455d842f1966274451f829907520f42693c3050a52349a6b0c529144214a48608a229577277c55d809f179a085434d856295971c541828529159634f433689ba9a7b430469cc66d13652b2e38a83050a522b2c54990c1151d2b2e3938715060a14a45658d3913ca2b0c68a8af69a7314a418290c10292096c4f092011579345614c8cc1813e0ce25bcc02b005a2de2510c9c31442281c251809f0ac927de36c87130985269e02880b68e4f269c336872713ee10d45088cc1134928561d4899693ef19b44d389a50cd619b44d38727142a27dc660ca87143e0e9c1e68293068e0dc45aac25b08c927de75989f694970e541a349a78cda269c5258a2d1a7a05244dd4ad186e20d1a525c66b0e4e19b45258ad11366267c56ac6ad2385292e4d387270cd610d42948ad11495269e335866d0e4e285456889a6942b0e644b783470692014405b80db021e2852568c3951591287e12d842d03ba287c10849a78cd619b44d38af71ac228b24d3c7270cd619b42948a4b1366269c4cf4a4b94962a3c4d38a809497096c5258149042a287e04d8a1f0691292e5118a09134f128c2b289a722b528f608780b6943f0dc423149a78526026c1a5499d96660e5414983469337345436c47278e2a1c9a4cbc293079925be2ca8d7c8e4f25bc3938adf060a14a4860496f8e4e25bc4d38399060a19ac33685292182287c4ce8149085e46d451f472792de269c336872715a626bc0a4842f236a292a393cad712de269c182866b0cda266c1cc85290e521c9c3cf873f219216a42b085630936026c1a6829307a21c644cb499b9336052421791b51479269e4b783050cd614a44d34a4981360d324d3c399141a269c8608a07143f128c2b2809b069a281614986d4934f28145108a1f0e4e1cfc86485a90e1a158424d89a692df0c14336852912de11145658a4921822b7c86089bb1a6e2942524c76315962bdc5248b5515a129265aa89ad1a6e292250fca2116aa287a4daccc10bed25be182852912de2b5c8608ade92df25bc335866d0a5218944da4a8d829243f24dac305136a43046a08ae9133926d64da8a8d15f22b544d749b5860a34e47a089b49a73052469c4d6193762b0c659c14916e3128c87e4a2f894617e24b7c3050cda14a44b78a0c93f7096c4fcc5ab0d4d25be4b7897313f628bc12d8625159925be86089f90c4a25ba574c5cf23812b961df912492df43044b78a2515ab096c566c67f0d452b2e51190c114592b26156834694cf11f46864341868215cc5334a7583fa414a538c3a914df175c3d14a6b885a29a612281fc94cf0e541a44a278e3218ea50cc36f0f2928567a190c8935303644d44a0f92ba18bc5574a0b8e0a1c6a4ffc25b1bb927ce3db89ef8d0a1f424dfc2570d4d26de38c8642928325044c349b181da115a497c25b125d26a60fe80dd005a15524d3ca01218227fa4c0c02111e10d06339834092f700b400e81768b7716ec0784423816628aa011c023084525d63878af4927f430457e4777a1822baa395c7b90f9d098e13180f08847))) (q (ReplayFast.packedGroup 6 0x2747e48aeb077244447a7813d03ba3a6c1f14fc9877207cc74d83e31f0304f48884cb3934629025bcc8770ff126868d28787065e3d8a493c2af07c5122e21a8cb3142619b431289a1088a249c5bc92790d5a1b342454b79924e17447ba867316f126864e28a1b145a26843398a089967284c4ec8a11053211147e58a44942719b41dc86731f02284c0af83e305263a6c0ee8f4f15de2ccc55c4a139f9232cc509863304ba3772509ca1312a132ce6598ae915713e0633683b9169a2a1c4a98f81159d3f265458a1315013ee631a92789f67175c7bac3a91ee93e8e3128ae8934314bc4d04f778cf23dda7c0c6791f013e860c782e108093e6e3cc864e9f2716bc3534f878c5a1a7a713ce27079d3e0612e8f778c5a1a8a7b8d18b13513dbe14c8f6d879a1e7c3684f638d5a1c927a9c4d7091916ee2cf868c8b6b16d42dd45e7805e179a7a3c29907993d0e0ee8f4e9e3f14bc2b04f1d8c62128493c4f15a112138a6d9c6230be90c6e315862d1291027633686730636027269ec0ed0b850c6e6d9867107720c6c10f8d3c86371c4c18d4db39b660272754c5a70d1936ce1dc8ecf1b662ae44ee8af1127e2a2a6dec63321a536ce1dc8ecf0ce236f46d989d89cd703b42e34db39b7a36cc3388ddfa2aa2a1a6dec3b91b7a377c5a689369bbf36f46d98ddf22aa2a026efc3b9127e2d344a24dbd9b661c5c3198ddf153236f45404ddf8c6626742d790d314fd36f62d890d29b6719c45708ac5133a1c5c5584b4d882a44224b8c413221124162ca855091e7087c74d48ef86ee1e223a7c5d70cf23aa233ec5ab1699192e3a1872a8c6f0e9c4cb45d5a20210b224fc74112c5125606e8692813b19b404e44918b3e153a18dc31b0859118e39f87dc813b1c5c04e41e5882e076a04ec673013a19c46d98a09140628447cd8a1a813b118c339809d0922079478a42959e1a2ae20f2c671040a127c6be85d1083617d493c81410296126c24a8a3b11e623bc4e78aaf1c9a392433e81e510521f9414a8fca893f17444e98ac3153229041d491d515821c1c56285b1086a390c54044918ce229145678aa515be23f44ec8901156e0ea42d5852f0ac2158c24f84910baa18dc1e783cd052a0ccc4b88123201a31122eacacf156e2b7c2978563013629141d486a7049e3f2c1e78333027a25c42e9c1dd045502763388dbd0c962a9c5238aef120a24244ee8ab915e618c424d85ab075217cc2fc85670d3e15843ce85d30baa052c04e858b0d060f3414a83330fca1c943a788088c97377c325899d15664684557464b95862b1c5208ad30f7219ec1d4864b0e3e1f326decacf15be2adc58a8ae288c719cc22286711cd60efc6de8f1d063726a400d802f0636130c2314f1d83ba377c78acab9154e3c3624d8ea29b7b0efc21681dd1bbe2ae45538dbd093618c470685cd0be5377e6ef90bf158e14bc5834e6b959e2b7c55b852f15a611145714e4b8ba2392271cc01b005e130a706c6b72245377e2e8919c9bab12c436c4dbd95e62bbc8c88aec9b67280c3188a109b271b8491a4d7d8c4a35f26c3c6250c5a254a6bec62b1549358635e82a50db1354617c81d69a7b0ac41f14d278d6234563a08724943b19fc33c8a1c996718b44aa4c3b878a0f1c0184b7d803602e25bcca471482279c5284b5581de1a325a7c52f18752d3631b90d2968f16bc3c24b2b8e821e1258bc68516992be63a2878495cf1a143e64ad38bae47a2544c7431e2529d63a187230f2e1f3a4d6c37716a925ce2d7809f0ac5258e1bb8786927f0ddc3e5c5af0f151dde19a83d289173f2c528438d871a0c0a011c7cb12c615443bb90790f521d8c01186710915249e4ee89a3148d122e2a9855108fa122c01685a10b2a03b429481fd127e10b43ca8305067a1b64493493f805e26a23bbc7cb12c61ddc50d8a09162a28d23bbc0230ce21dda493d0c10e5223de3588af48eef1f2c4b185510b4216544b990c90aa600b407680ef0a5229d418289ad21821ddc49f8abd124e19ec47b49ad8f96258c2a885a10b2a25cc86480ed0aa600b40778a7508fa122c4d649738f96258c38a85290e1e2c5c4b3897294e31f144efc6c30f6126b636c833d0f2926a621683670649258e3378022924f29d4182872891ef1e7472647cb8cd2008a393c14304250d063e288f68047008c1a08ade88c72be419243418e2a118c3e580230e4e249c1a089de924f11142a890790f662b3c56b8a450d5a29c23e5c7150f96008c57185291dce1d2c3878ada8f97008c56b44639422008e38a87270f961d8c2228023145a2bdc57f8a511b7a2bba011c71515a61c9c3e58463068210d449384450ec614a4011873f0ce63b9c4b189ac80471554017802301321f7422384490f520c940788673135210b2493c44501ba03b42db896f06e219cc38c82fd05fe09dc31d8b4703b205d422f892688c71c9c3e58551086a2b4c2a9802d005e0074294896f08c61114076819501ba03bc4b38395064a1c6417e82ff0c762a240eb82790c4a075c595893688c70dc422280ed032a10d438c82fd05fe18ec2314a89888a03b483c81950f5205e40bb81d9043610b2231c463049e07647e48d0503b22cac4ac446388c62a223e5c7cb0e4e2b9a57cc6bd1aa12b9e2948d86946712842f94a2580b2131a4edc7b50f991f2e38a87ca933b126c31892788f97) (q (ReplayFast.packedGroup 6 0x3d9242ec107070216cc445885c9f0b00d4091820701fa079c947807486cb025c1b280f0999f13fc8174cc5824608bc0f34cb989ee15748354b31864e0c8c1478734924704c460748e7806a44d2471c521022a454246bc10f0b2a15b405b801d0a99235635c8736919316bc35248c58eba1cda461c8c3119223140c188ac919318b445648c5918a230c1f3802101ae01ac0348067002a2d146678ce30832116c17b82fd198a336401b835301fe01dc3fa885b06fa0cb419a8f8517c52316456863f118a03a407280d70cd219c4302868d119209cc33c8b3091a703fc03b48c5918618fc0c1867125d5230e45680e5118619dc49188c501ae09e446988e904ba188c35148d3915a01a4033862d246a234c22292a11199234e20c88d504ba356a462c92308762362461c92311c619e445688c3118a10ec46988d6918b248c47188ad1186231433c88e711a719a431f48c59d6a22b2461c62d01ca035c4698cb9118610ec462827904ba4bea469d2ff086a10ec46952ff8c5a19e407280d700d2019c00f801504f2314c0bb92fb04ba19a447352fb80da01a49804cb98c5a4bec07280d700d2019c97f827919714c0665b86191ad54bfe034806708d232e691a8f4491c722b449188cd11b210ec22292ff11c631a609e8f4498ab1afc8654b3180d22cc465c8c69033e315265cc19b034a32e297fc19701ca035c034827911d22cc412e8c69033632e295bc62d256d4bf60b0827b03b13f3e07a8fce92473d0449152fb80da01a497cce090c32338a97bc63f18a54bd609085db0c3d4926672924917213c5e2c8827f1e2d4bce2948734a5e31cc42a752ef85324432976c71d0ef13cb607e82611e5a01d2975c8ad01ca035c034801f002a22e40b8827304ae050c62452e98e221f1a973c41703b14b960a485f8a5c7368c970c6191b554b7e3d687a508094b761d587a2a5b73d8c1498305068d4b6605b834c907b00ec41e4c7f86aa31fa586c24d1619310e07c8c429853042c6144c2181ee30825fec12917f9458e0179162907703d441d42c180c60b02756c0911d593f4e0ce8fd2a36302448d84f0580c23c12803c357200d3c5e3708f1700b94b5e27a803900e94b560258eb88eef1ddc23252d380ae3a7c0b952d180920222967c05709854b360ca92cb877a0f7a964c5591ae13cd608c8f34a1a31d9486852c78ba24b160a285f4a5870d8c8b852bd887e10f407852b799122e3c0cd8ce29ac702a46b152af81b603743bd52ad8e6e2e943824fc59bc636346178fc51b514aae70e92a98c32382294fc18908094a7608480b8a5371af41529297859a0a42947c8270fdd4a36115911903a11bfe37f87b0a51716542e1528980ae05da943c3c308a527de35e89f6a49b19fc34f5245847e17526e2c3b72249312e3b092810f292c9e6258b57249a2c9a4bcc52f12f13706197845e8ba7093c2e94d898eb61cda6c0c23f23ca09e26bdc095012e10b260acdc1182a35ea612cdcd1bc60cc46174c1d81324912605cc0b1b8a30941998d889817302c19783351839302e60583311b014a161ae8326a5030d741b18736a4fb0d741914d3d81b234f293dc243031d49ce93c8af2986700fc6195269850a0ca2932c3b907bd496e12181310319491e122845292e30ee44b8524588fa00c24cec99d15c527de00d802f13ed314e91a8c67165e067c629524387320d3291acfbb168a069465b4fbb8332066c5b04d239aca2e6c6f68c911f76348a4cecab3158e2674579523186ce0caa915d1af13894896390830aa42b12242a6519da12a1012897c7d11d6e44ba804c0d920111dfe1b7877e89bb168c26e4defa33a27aa6f5cbaf1bb637dc62f8dbe97072e0c6f584eb1bdd484e2eb85cf159d483e6718b8f1bc636a444e8d5aa4171f148b687b0a41300d403a51f9880a47ce09a87b0a3cb036c06c8454a35f27d41838a2ca33b2c1c1838a7ca3171cec3b08322a30f0564018518387760ef4018516d878245b27edc0531fb546064e7863113b145de12581d8a2eb036c06e877ea2db0f0c01851518b32170a89ed1eb07c60eec01851378b56159a899c16d07c944c60af83e4a25f1ed4527431b8c4a0c6a4abc67912ad44b63e387b0825f04b409787b0a2530374076827884c709a413151238b5a1e2a88dc5ab093618c4714510181520d2287ec7d70f61299e336867306321ae439d87370b42299c2a6504f8862413a86fc0a9072e0d2286dd0af150d42ee570862912bd42be314894499db258431a8ab299d327643148936967b33b459e84ef19d1429619a8844a137036c06c8456a117278c14c8a28a10711ec26f506d8822435a82fc18319c541761b08456a0a7122c1ee4fe989463fa2812c9e9053228c274ece9d1b21404e4f5900d952e4554584500981ba1a527f4c4a115313f9e3a089a09fcb1ac43924fd784d63f5a45ac6c1116929c6538803092eb0a4c36844638cee118a04ec6710139122e15182af006102764ba809d09163f8e7a08afc9faf105c86b4975891625d47e4cf4113d525d6245897514273d045834975891625d4509866d1f923f5c339896714113f5e58a8b330532286a7e4c96714693e063398950942725d450983b91f0210441ef497589163d04571448b8916027456b8435013a3f2451189e115ee19b457585d1151e1114526915507522bec8ea89749f93) (ReplayFast.packedGroup 6 0xbb45dd53d5a7aa4f6c5d9823d27ad4f6e08886130c322f2c5e681cd0a4a394c9ecc6710c794f5e08881b506de3c429eac0ed0b4e2f34307861917962ecc0e68525031e006489353d3820201da9e8c2fb17814f3e27784ed09ce2c2c5e58e5f17854f3619783808acb0fdc5e043e989de226c7b58565178e1a041f48bcca79706f472a44898b3e12221f8c3f117811d4621287c901ba0d9c19e8b13074a1c743b787810ea22f3a95ac08f25694ef65de8661a22e2ed2144c059045a08cc118822f179a2ecc5da859900d2025409886930d1a44643ec866107fa0a249de52b9858e3c1c77c800125714f267b48892a10b1b842c8886f10861354820c01100b93a2e74582c69ed3041c1ad84ef16e93b6e3318e909ce30d4c0318ee3101a3b6c13e828310c60cb45de8753222a3a9c38e84251351224e585888d85ea2f02441c001001242121f4c58307d2224c446886f110613547c18471002211cc2ab8f6917850fa62cf809900d608b41aa87830b061d4c3ab871d0f9239c426a886f110e3e0c2ab84910eea00b45da822f046a2edc5d9836b07fe03c41f4826f031939c623884910cd639c27b4c3550f06160c99884910cc61c745da823517663da45dd86e10ea641041624f6987fe408c5e0456580160d543c181070b0601947b4847708e615929e3cbbf06aa041c2778b75278b2eec9e1c2eb17814f0612481bb83262f040dd81bf161613c45e55023845a4f048118bb6a78308bc9dfd11917694ef62408030a7770c045e046ed83762f02374c6ed0dd14ee62818890a76f03c486890790b321e52795cf2b173613bc7144f2b89ce13ac5d44c5d872a4dfa357c6af18b932f66ad8b57034632ba624c1a3035206ac6244bd781fa3caa5e8cbd106660cbc5eb4bd197a20cc465e53b5950e263c0a489fc991f455c6474c9da76a32742ae8bc8a76b157c2ac8bc69ffb04047fe9308a76708f40c753b196222bd29d7c1211e09466e07a919aa75b013c0bc53098ab24c229ced39d06954eae11a8efd0cf2079a7a4cf490b654ea6122842ca74f1eb439788a4a74b1ec4212873aa74712748f653a1852607220fdc13703f54b4608a92d0a73f15bc32b9330a13b076c84e81d2a34714bc86048df860e237a5f4c093012e468a46fc0990126025c04a809f18322fa429781df11bd35ee8db8d7b013a1eb49c6539d802e009c9ce4d13915e037c06a8093012a09e41158671027a344c481539d872a0ae29cdc6790d3d4e6604c8097012a199c3d5873a98db0ccc1988c6ca72f00a426d51d3a1de474a90ec099012e48729cac41701c6038404c809704d6435c2378391272a11b404e9047a08e1ce222ec25508b947262c491c8a0a3025c04a9050a72b10d41c8846ca727038406f846d089d4e460e38172a71f0c1c60a538d8132025c39d538b8c0e131a877c097012a43ba1e4c02f005a0f229c4c2a92261277e3e089de867f0cfc1b0842d048a03c29c3c6b9005a0c641e390cb206a10b42d081f90a994e1604b8099206934a625f8d28a7070c640e493818696043405b537f85520d1a09fc3af027e0f3a9bec7111ce54dee2d09014a6f316bc4a85371a6e228429bbc11122c14dd629e8734a6e746dc2365371894628229b7c6631cc94db67b08382a6d71e7c1e653698ada043c2ca85c4a6cf0d4c16253658aee42ca9b1c14914114d8608092d6a6bf1c646be4d059a0a2a729aec939053225629adc9a5028e25da9acc18d00560b620f2c26b03c9255e33f8956a6af1afc39b53558d7e1da439b53539d860d1a9a8ce4108be4d3e1828ad0a69b14a4856534b889a063a244c4890cbe15529a4c12f006147e6202824923f2063a80bc01b202d4d1e02780bca687044413952c38b4e4b0a1a0d16d06814cee1d683cea6534ca47ae522388ea14d491184a8a53b011c94e4a3f947e10b26c4c5a7249d340635f8d888d5f4d0c680933a892f1e3c5a1429f866a004400388410ff61fa4621829f0d5e125c3675073881241ca9a2c75b21593cd604b83691e694d0e106933aa683256c3148ada96eb16445ba526d807211d42ae926d267f03d403b533d86d20caa98ec59709c1340e33d8f9b0f992fe621b931c97db2fb4105820717f12fb65f6820d1a054cee5fb820717d534061058d00a49f0dbc3bd4cd9a49e06ac0cf8ce296732ce40d5819f19b12ce659c81a117094ce60158170a66f00cc0505335824a079a999d18d06454cc62cf9216a65f191c0fe532d86620d441be532ba31a3a9a994cf6106f94c9e27f9026a64b11dc2c484d4a64700cc03a532181b203b42e2531f813e24da98cc01926314c761258192a637060c5205319805a131298bc72110914c560cc8bc0a6270d441c1498990d2200a496c92d04ba2622843c111210d49ee098927a9d1b01247465311809205da85ec11104f126462ce848309c5251e85e84d50016004477149339266251c12b89909267097412d89328eb3164c3ac530fa4520c0a986c5d90fc94c2e0b383e4a4b303fc92c80769f2b01647ca82b8a61316042d95307a30600c40aa83dea60b059c31c860aa607167c2a65301860a407297fc96f0ebe1cd297dc39103914bae15892da880f101c75d52db880e41ca950c6ad25b61b4291ac059183944d63248d0e96970d4c5a5506b847607ea7c1c1071f053bce11f8ef2a05f08740fe4f6580be))))) (q (q (q (ReplayFast.packedGroup 6 0x2eec0988bb5019200942cb8fb50b322f145e78bcd0dc208dc95a4f19a7762c2c07f93f4905f20bc5e083f3204520be2bf80cb1776018c0988bb5011a032400c80d3101a20244078efd1dd221bc440882f179e3c642ce8595178a2f243709041224315fc06e84d5113613942768b0b26b2022278cc131176a0234064857f01962eec03180d31dfa203c440882f179e202443780dd023e00640158bc71dda0cac20d81eb179a168c2cc8bc517921b8423b8f6b09aa2c2c27293c103120222776cbc7179e15fc04680c900c6203c44088090fe221bc40688630e3a43745898649179a168c2cc8bc517921b8423b875309aa16b429a4b138afe00b400c85390a6e11dc23a8557178a2f0c26284e50a0a14045858f1900f520be2bf811f005616942d385a1178a2f345e3864903d611dc41746fb8a7211dc37d47038aaa19ac2a745658aca2f342c786fba7fe2f122b2d02727fe2f142c18bc90aca16245e345658aca16f4248875d0d2515963bc877d0e5a1f543d843f1803e009481380f3284a03c42cd8bc881971594065439785da2c4c58540cb826a04cc01582d901962f14174c6fb0e061ec2065c135026600ac16c80cb179e04c45da80c907e20ba458593f7072e08dc5e6859917922c4e17393c6905f14e420d93e2872f032c1748b0b179e1644032808d072e20ba1f8d407004a007c81380f101e604d4099802b05b2032c5e7859100ca04c45da808d01920e5c1f8882fa7ca3bfa1f8c025003e409c0788237045e2f345db914f22e24f1a1cbd027032e064a064c34f072e2f3c01580c907e21bc416c46ffa04e18643498bcc87e30fc406446f9805a50021cbd40501910346277940e81971be437f40c981860d3c08f802d0032007c012802b204e2eec1ad835306ae2f3c5df8bbd0192308c07893df176e2c2c065841b187610a45da80d1064a2c4c7bd8bb922421de45e686e9026a17945d98555033e2f1c7ae928f03d503465dd80c906b62f3c068833d9fd62f32068cbbb06ae2ef41ad8bcf0e622f1c38e80cb08522ed420d8353177e409c012834f01924f7c585801f18462edc7768bc901a2047c016864903d620a441787f1110214e429b800708ee455c5e290b511222f2c272942681972eec1a98bbf204e00941a780c9003e03c41ab8bbd06b62f3c016802b06563a9c1cb844f21aa0f0c3ed94310ed22f3409a93ff283e2eca064c01f17763bb45e48353177e0d6c5e7834f0b4e2f3419e80c91de64efa064c35b179e16845e385a5178a11dc2d38bcd003e0d5c5de8353177e034406580c9023e00b400c8025083630ec2148bb50c9207ac414882f110214e438e8b13177209fc3f2803727a10cf61ad8bcf0b422f1c2d28bc508ee169c5e68357177a0d4c5df80cb01920d3c08f802b0ede0c94195833d083610a45dc8bb504fe07ac41487e5006e503a776c35b179e409c2cd8eeca8631f5c39787b0a85f1f743d287349e33065c81391531e322f02a16c239046e08cc5d98bb5176e04c481381b7031d50ae2c385910b1a2f245e28bc70132227aa14c5910dc21352a13c0fd035601d2a10c1b91e5148961ac9224a04f08fc5db902717920934a1054258202503aa10c69b1799507630c8bcca7a34f4458554198b1e50745e25027a81e4f0c5dd8063045a08fc1248245049a50645db8bb3176a2f3407e808d284250945e2941d17820bf48138bbf17860d4c01c8efea83b164c2c58bcf283a2f1aa12c24d179a0924a11c61917655086284941f8c322f12a0ec4831121506e3c885c8a83308fc1248bb7033e2ecaa0bd18d0655505607f940ea8272f2ca08d0b51789503e9dd8b0aa81b0bac5dd540b8a0e39caa04c51f0b91501e1748b0aa7ef03fc9fb540586aa4fda171c2e31781500e0808f64a8031c049ffc5a509c54ff61248194a7cb00dc9f253fb832e184c0c38bcb0462073c5db53f98b0211d429a53f785ce2efa174c2e917814fd65df93f385fa2f029f8c36f1122169401480f0950b1e0c54251f3826647ca9f7c46717e14fb60c68bb29fc30d4419793291fc20c229f5c61927ad4fa60d5807a9fd709347f553e78f060e029f2cbc105ba2ee29f1c71d065522364468bb8a7c31b6c3c7877ca7bf019c08980f0892f2d0c24b878d0239020e0418f7f07ee06de0db8bc09eff06fc5e04083837a020a776c35306ae2efc7bf8bbc87df166c7f54083836a020c1f78bc8810701a42c08083178d1bb68a783f98b0616042c38bc5178e2f3c377899087ef0fcc0ed43ef8312062c1f7811521390fbe0c58069032e0f9c5e586ed1616076c1fb83f907de2eec7768bc521124f7628490209ddb0314068857f09e216242c88bc7179e02640788369177a0a0c1618eed00f54f6e2418e50810715fc04c85830b0a161c5e28bcd179e120c26d808320953d5e0dc8f56a257120489553d58262063a7d2c27f06a6041c2d385a1179a2f1c7d293bf8d362eda9acc1bd17953e96048858300ca4f3c9ea887310de3ba440482c3047208dc1f38bb31f4a2ed21f4d3cf00ca2efc083803700ee1fb477c83e917760d4c13f8f6905862f3c1f385a70b422f345e39185047208dc9df8bb287d34f3c5df8107006e01dc3f6886b07d21b6c9e38bcf0b4e2f3430c860f17662f2c0dc83ff26b10fa67b58bc70b420fa45e753d7832a2eca9eac4770b1213549ea8bcf0dc2) (q (ReplayFast.packedGroup 6 0x45e280c90dc20b1a1cbc36b0cc200045e286ff072e2f3a37fc0cb176615945e68001178a169c3ed86fe8df3169c3ed8f9e8dc7167c9b746618aca2f343308363176a00045e280cb17660184064802d003e00948138bc91f1616645db80f104620454585819f0d1a191c3318bc7012211dc4038f0f10f200e401b853317862ee42ab8cac8cc3007c012902701e650940788599179110768ff8f3e871f0d8c5da802d0056023c0488bbd071e2f1a1f8c73126790e3e2d08731065607e42aa4363883a0e3c5e780cb176608d40468001178a032408f801f004a409c1b183f10cc203c49ef811702362c2c5db8bc9033e160c5e086191e0a2f341f393ee8cc30e3c5e780cb176600045e285a7283915960008bc50196508a20ec38f179e032c5d98001178a007c01290270c322f342d3904b0fb60fbc7cf93bb02390e3e9e18bbb01962ecc11a8001178a032437085910dc60e3c0008bc50b224f0c5dd80cb176608d404680610192203477485650cc22efc20e805d16161bde00281831dfd19860658bb327862eec5e08001178a164411a80c9011a01844068ee90dc20bbc9168bb88acb00045e2859101962ecc11a80c9011a4f0c5dd86e11e0d0e3e0008bc501962ecc00f8025204e03cca1280f117921664a0e433d8b321a320ddc7db201100060dd80010dea2eea000d3bb161606ec36d800107ce032c5d9802d067a2f040608239046208d40bf8bcd176e2ed42d18469222e2ef49588ef90fda0e3a19ec02d004a032c5d98001019206ec36d856527762c2c37183e7204e2f0419e8bbf08ce113c44f8bc9284a115c03092b5177a445c5da808d1dc62014406827f09ca218c5dc875109b50cf69dd8b0b0aca06ec36d80c9005a505419e85a509b613944418804867b0324a0a856503761b6c95a8bbd00020f9c5e7833d1ce21bdc046845b0cc10cf65e7802d0f060cf237bd4151ce20e0c00492a710b11b8e1b08367177e2ef4a0a92b48acb15941fc8bc88acb00b42bf8d4686bf44ec5de42e9803e009482641bb805a138c2cb8bc9284a032c5d980610afe168c5e68239019216745e38091111e1fb4000802d0306184426f8bcb0a02143c5e192d7161500060658bb3005a00042d18bcd0c222f2c0dd850d09bd06ee00085a3179a032c5d9857f0472165c5e49425019216745e3809100c2203477486db0dea0b1c5dd4001805a136c06584e5037620843f993bb16161b8c5dd8001177e1594a0a807a8003409c000835f28560ba2371d3bb161606ec41087f310463ba427280c90dbe1b8c5df80c500011b8e27280c90c2b185403b46df91a6185600282c28377032c5d98615019e08e411a8bcd176a04dc09c81bb17761b7c2848bc88dbf00045df80c9005a409c27186db0dee0b1c5e788470f06217c84787568c2b032c5d9811f030e4eec58585658a1a454a000c36101962ecc064811f005a007c012902701e24f7c079811716162edc0cf8231030e3c14410808d00021fcc5da8075026e04e42728e7a8377032c5d9802d047208c411a8bcd176e2ed4858813703750ba637c8bce83770ba427140cb819606ec1b78bce8377032c0dd8361177d06ee0dd8bbb06d6032a20ed4150dc24a0c446438f80f6139426d41bb805a06ec2c3859117924f745e241bba82a503c1c7806302622ed404680c91012032c077802d204e10745e286e1210a3c1c1f381ba883b138c26d86db09ca20121c7c0cb01de036c0988bb5026a04cc064802d003e009481380c1046e08bc5e68bb720964eec611836b179e2c2c5df8bbb071e2f145ba8f6909e22f245e581b917f25082065c135026600b420e80cb178a0e3e73c84e2867b4f745e441eb978e1b6c4c840cb83d62f3c012801f204e107407880f301962eec0988bb501921b842c8833d176e08bc407433d81e64eec8a793cf16ea2c2a0f5c025003e409c20e80f101e6032c5dd806302622ed404681350266032401686df105e1c7430a8bc7105607ac2b287b10e5e4e9c5de83e705063b7c42088431e4221e4404830f03c21b8a0f5c6df083a20ac3be8781204e04c40998135105e18545e38025003e03c40798bb50192047c201845908ae106c22d838f177e0e0c42b882703d60cf2415d027026204cc09a882f0c2a2f1c36d86f710562f1230ac72d0e6218543d8482f8dbe107409a81330dd21dfa415c025003e409c20e80f101e6032c5dd8131176a03242c4880f045e2edc9dd914f279e1f84585480f811a3c1c4a383e727811bee20d81ea8dbf009400f9027083a03c407980cb1776018c0988bb5011a04d409980c9023e00b401587d70fb61ec45e682370dbe2f1c2c591850c92034c406880f10aa3bf4774888103d6106c371832b177a4ad476f86db07ce1de4227878108b60e3c1c18bbe8dc71c7435f86fa8dbf1cb438146158fae100c452441d81962eec78c882f177a0a0c2bf806302622ed404681350192047c813841d178a168c2ce85a5179a199c5e38bcf046e192485c8721101a203c77687ed1056401477488811dbe2c4c5f09199142d10768118bc901962eec78c882f177a0a0c2bf806302622ed404680c9023e41045e785a70b422f345e3823701a63b8c77e86df0dc607ac20e8614a0830a0c2bf8131176a032400c805d0dc2211c95a8875046e44845e684770b3e2f1a811cf19105e2ef42bf80dd0196) (ReplayFast.packedGroup 6 0x32c5e441cf839e2f340418bc500da161c2c08bcf178e026482540cb81062f140658bcf0b1a2f1c10dc5091ce5032e0e78bcd01062f1403680cb2095073e0418bc500da409c2c285930b162f245e78bc706de3c220c0c50701a31bbc8b540838002409c06880cf0436063c041819481a30004813818107ce4f5c36f93bb16164fd49e18bbb06a603445e48615282a1f842788bcb204e08c45db8bc1039e3fe20bfc3e70002409c0cb817f27d9060636f8289032e000481381810dfd0a269e18bbb01a22f2430a93bb16164fd41a982c7108e217c36f9415030a2f3c3f084eb178613c45e584e50002409c83a8bb905122edc37b8bb304722f342cc8fb71f3e1e043e487568def06e40c746dfa7862eec0688bc90c2a4fd41a993bb161650540009027043606540c783e7032e4ae230ac6e10c29086e0688bc9043618560c28bce8437086c36d93bb16164fd49e18bbb176603445e48353282a409c5ba859100424ad430c8bbd179a166489d421b97664fd49e18bbb06a64eec585941500be086c5e786e10b22245477186f71e0d086e06881851791034626693f527862eec1a993bb161650548138f6901a213bc2c18bcf0fc21b6c30a8bbd012e0da407880691766086c36f8091114e33345e346df80be223c4048f650fda210c002900300f518569e18bbb27762c2c9fa83530b06505427787e10db63da45e784cd01a20004141836f0c2a086c5d9906f012a02645da8bc7046e08bc23b8bcd176e1f6c7ab877f06ca1c74426887b061e078429c421b8002409c11a823904622ed45e68bb704361a5632c81fc8c2b4f0c5dd8283011e160c9dd8b0b09de4fd41a9941500be0004813888f10121fb4421807b0586065c0c186fe87030cb41c0449786a24f32243c8630ead0fa627793d2872f16a427a8c9d1ffa11d49e987410fda21dc29a42e986aa2022171c58309ce3fc2068cbc5177603445dc82e3179e3da4a0740d186a60194a12857f0002409c9e48bcf0b42169c5e38bcd01220344174880d111e3ba43f693eb07ce185444942e9846608e45db839717650b8e1a983710b422f1c2d38bcd01a20244a12857f01de409c7d28b0b006e0fa47b28233176d01de17185a3177e138c23d8bc30072120c5e38487179613e42d1942500ee3ff43c18bcf06da0ba2243c50d206d0d961a994150002409c3f8884300f61b7c0cb915307ce0632174c7f711161fb443b858120162f0c8ab80391ffa11d47c185350f024bb45e741bf8d721b620c2c59b0f1a4fcc5df941517820ba45db869501b60454585805f05d62eec1a982f7177206145e581ab0df20d9403d87790fda1c74797911d177a125c8158bc706c62f320c2c11516162ee401b835301b60ba45db94150f1a166c00090270a3e06142438bc50e661d4436d80770ef21fb438e8f2f037e44745d98bbd1e02125c0488bc6890f1bbc80588910e36121c36c475189a61cce13f8353282a000481382c51df21fb47ae8197033e1bfe0c78bb2830b0614064c0c917990d963778bc50db61a5408a8b0b27e62efc2cd8bc105d20bac5dd8353176e505439f85a903561be403d8b4b0fda1fd40c28ef910b60d945e682c708b60f9c5f84695978250349f98bbf17820ba45db94150f1a409c031835306020bdc5858bb904fe1bfc5e581ab20ea3d741f387ed1e5e3be4162836f0db640ac7f08bcd177a0d8c5a18bc68cc345e45da41bf837e063a1b2c78507050ba63968bcb023250543c6859b0cc20ba45de87ed1e5e1a545dd836d06c91cb608c86ff8f1a166ca0442e9a7762c2c2cd8001204e188c37c82e900f51be627b84f117862f14377900a8d2b409c77c92b10db60dbc23487790e3a401a330c1190b36409c04b83691e6a3e5c0368bb3178a19843098bca8cc3147c4544365a04e01ac378836505c21de45de8bb90e3a44722b2c47b27710e5e00090270c1e063c0dc8bca871f114c5da436384664612174c197031e454a0c2c58f178a1424a0c40cb8002009c00b802901322f1c2c48bc50dde142491040c9a04e1f6c2bf8692800300b40008bc506c62ed409b8139019215fc2c8858f0b122f3c5e68bc70cc6155439687b10faa1dd2064c565179a0324a12941517920ba45df40c980022f140658bb3072e2eec2b28bcd06c62ed408f801f004a03241188185176e4eec37c8b0b0dc62f3c5e386e108ee0e3c7c58bc91ed2226c5df887122e211ac410912927f62f021c7c0db01de3e7c732843d03e2332a064c397177600045e280c906c20d9c1b78bbf177a2f3c04782831b250326064838f0d2a2f3a064c0cb176619840c183e700022f1403080c910121fc437f839717760d8c5da80cb17660184064802b256a3b8c5de827f0852445488b8bb922d20cb422d8edd177d1bfe269807b281d19860658bb30aca2f34064811f003e009481386610dfe2f3c1c785a707de1be43ed904b1e0a1ccc5db93e1262a0c0408e473381920e5c7838bba8dff19841cb8bbb00022f1406486e11e0e1a560008bc5072e2eec370873f0aca2f341b18bb5005a007c0129027011e024448a8bbd178e167c331855501e2402439989f08cc30e5c5dd8565179a0d8c5da8001178a00b481380ef0cc2023c0488bbd178e0da43318555179e1a5439986e113e22452330c3971776032c5d98061019220244218661179e0da476f8bbc8cc3))) (q (ReplayFast.packedGroup 6 0xec46854f198b9e4b12783c59b02fd1b9635586e49bcf05149004397872e38b26e8c391159130c66e88c310662379a77fceff16021d2c5824eff8e861d1457f47e996062c243a08b06853f166ca0d429d84fe018c19a803d0116210414f87fb0fd21f8c7ce813f05393bc62c886e11ee53bb607886870ede50ba76ec09f067539c63b490ac9b8b1f0c9a584049b271afc361832a97ab1cec39a83690ef925ee303897a97a3015c9c54bb997722f445ea4d47822e09e2675c3c9211133461908290999b0eac1e84ccb9a7e331c0cf8b6a997b0c0c1b5c36b05b132ee1228456995b09547624bf98d56470a5f8c2070d452f3e31289d8979b160c2d94989807e129c4c480a297973ebc39d4bc98a3e17025e3c19f03422c7a5e2c66d16811ad60cf86b49787069c8084bc1834a3e125dfc6150d923aac00d8170977b18ac9cd40838b1a020a5cbcb990ab62e5a5ddd1cb19d525ee02b897b098d2ee604d8bd119760cd46684bb781360cc460a4bb5a112136a5d9c01b005605ca510c0db14412db602b903a9627042c05d4b0b88260f72538c41324c929ae124836b089d28f62ca854c942f156434f48e78246239a4bac58b2291251e07680d920c922a604891c8914f08fc13b80db089d227e1838d26913b0c649c38a6714d5224e1db8dc514e1223609581fc9107013c51e423b825608ec0fe485f821620be02780b6901f19bc4078ac69057422426f48238cf2175c75e480f960e19a48df8af285870b0c406d0f507c5201639d834b0b4248623ffcac1254a2b1a3f0c02f06460ca41b486028eeb00fc07b82090ffe079a3abc41522611d4618c834a8e6705a487647018ec2410a37fd18307c51be696d8055080d102e1db840b02c60f82376c25508c11b7e4ba90e48cc30aa48394615805a00740b845c593d216bc4e945bb8b2a15b42a8458f8132167c8b7446799c2321c0cd8b8c87f3091c2dd43f7877e4a1a1cbcf2b09ea2e821b2c6bf0d721c6a1afc35725690ba608d8e5a858b336465e42c3896612fc304913c858320540a742b38e7e47720f5c24d0d25073e18c873a836f150c39d4185856605bc1f1417f86de45ca065c12b205d032608182e8818f0414838408388ea451203bc0531839002615e877d0b421cea002cd87191100069e28bc100020d4c17e8bbe8003001400086ed00024eec03b8005023a00245e380c7039d00262c6858b001101de03b8001000a036c813811b28562f245e78585179a4fbc5e0407780020f9c03b8bbb07f2020c5d9800527762c2c5e4914f02362edc44e8bbe80ef031c5e280771ece2f2203bc0c7178a4eec58585850b0e2f345e7870100ed031e2c8858f001303245e74001a78a020c5d9800501e6036c9dd8b0b0002409c0c28bb904fe06dc3f687f31e5e3be441b82c307ce2f0400480cb177e3f845de80c708b611a45db823117ae3c04102808d0cc1031e9dd8b0b204e06145dc827f000a03cc06d81b70fda3be416183e700123cbc0658bbf1fc22ef416280831766031c88b82c1046a2ed2004c083176606145dc827f036e1fb477c82c31782001407993bb1616017c0cf817f176e223c2348008836f06145dc93bb161600dc0418bb3000a03cc06e807322a6067c5db914f05120fa4a088bc2830b0bdc5e04009811e02340048bbd176a2db416140c781062ecc00280f327762c2c047808d018e2ef45da8b6d1de1032e0418bb3000a03cc9dd8b0b022e2edc1188ef117820f9c23380cb011e02349de40cb81062ecc0028117176e08c408d8bc901e603749dd8b0b00be223c77f87ed007201ec0658bc309de504a065c4f927d1020e0009027031e3dfc0009027032a063c00293bb0106453c1fb40838002409c0ca818f000a4eec0418bbf022e0fda041d3bb0b520004813818f000a0dc40db811c800b020c5e281eb000a168ca168bcc800b07ac0c28bc901062f1403693c317764fd49dd8b0b204e00145d98235047208c45da8bcd176e44ec04a904b177a2f3c3c180cb032e05fc7f98c5e8197020c5e293f527862eec0f580051766409c11a8bb5012a01b411c8bcd20962f3c0c28bc90f0644ec5de8353282a0d7c3fa885b279a2f0417b8bb8800b06145e480cb01062f1403693f527862eec1a993bb161600048138195031e0f9c0cb835f0fda3be476f82c3058e2ef400286db012e264480580f1178e2f0c1b48397179d0d7e0c28bc901062f149dd8b0b27ea5054144807b1786139480c41eb830a2f240658083178a4fd49e18bbb06a64eec585941506be2f0c01c84f51eca220c04881ea86bf032c0418bc527ea4f0c5dd835327762c2ca0a805f08f60d7c4048091178e0d9436d8883071f1394739436581062f140488bc70b3a402a1afc083178a0d7c26d835f030a2f240658083178a4fd49e18bbb282a16942ce8bcf178e1e0c04884df0db639c21afd3bb16164fd49e18bbb030a2f243f882891786020c5e284e50a020d92144c03909ea4f4a0c2c1850c2a020c5e286df05122f1c5e78083178a165c813806d0c2a0d7c89d8bbd0e424f0c5dd828301964fd41a98001256221044238f2110f2217c187875308361e042e285570a6e191c0f0838e86bf020c5e28597019601b49fa93c317760d4ca0a90270df24ad41af46f981062f1430a86df8db64c7230ac0830a122f12144c083039f086c5e240cb839e) (q (ReplayFast.packedGroup 6 0x1cf2145c1dd0cda2a140e58a6b06ce0dbc07081b500ce1cdc39c865b0f5a1b1c41941cb836a29ac0e58111047e019c13b846b051e0a2c0788c5b272610ec34993988517019c07185491dda116427486670b4e1ce439a87ad0f4a1b1409d828b080913a62a487ab0bca178c274873b05170a2c5d28e75008e33f2147c067085e10d432a828f0f5e17942f188a5064231b2147c5490cce169c39a87390f5a0a3c362813b18db01f473a465581e2456404c93990caa1ea43d693a4950b19b40888e9494d708fc0888fee906704ec03e8030902f161c54247e798da0002233c63315c502fe11e819480c7321c05f926508ce428468d806907963aec1f283df232e0ef44198de1068645a416d8c2d1b96369c01d820b0506018c3f3847109151f9e091808d0fce205c0a68197032120ce1f282a91d760f7c1de8467049206340cb87a90f5e0f9464380bf24ca428468d8123079629ac9958c2d1b9600ec10580f9066240ca233c46707ca0aa4535446787ca0aa4419926508ce378416d823f08d60d84711844f076e1f0c2024467a4ca119c1428ea688cf30b46438833017e49941e58dcb08ce082c68d906b026e0f7a233c33101f2321c01d8ce1024202843fe8815029a065c233819d26ee149470b4a6b817e014453580b49067321c6708d59017e49941e583e507be1ebc3d48833185a014453582a9016920ce1188199024200ec10680f7029a20cc40a87fd01420cb48cc845e9fbf46e41154f25845619b49234a6b817e042c6ac8c8702122e340d28035021a3784079926507963f7c67090a11a36048c103822f029a20cc40b845b0fe63c945358da69fbf042c6ac8c8702122e340d2803501e6036406d8231190e048493283cb1d760f7c84f8d1b040e3f7c4194813806a03f40d28072817f0f9417c83df077a0f941029265190e0f2c5c6805f006a204c67084670242053440888170fe601cc03c8479017e03d40108de1185a45a416d80931b96369c8cf848a90273aec88c83df077a3aec6438813032e4612409cebb24ca465c0348c871a36048c046803500be0f7c1de83e5050e08141e5814d1022204c07a80ff185a378402882db22d200c46d38dcb233f11c48cf4813990e0f2c01a82051a36048c409814ca37319b41015199824203e401d814d102a1ff405083312656372a8c2c1a5031a08f46ac5173811e0d44404516f823617228b1c62d1295001e70f8d8d1c2e38240038da88fd33bfc3f45157863223528a9c4091d75453e18b86c7252d45260408302a28b2ed438248238c56208a89ecf45130544863da89eea22f16c459550b18c664b1a847c24703fd421e2e881df22ba17d434c8ec4a10b166c2e450798a5239c2701c6a91c051ade35b86d8a0eb077c79d5071847e3fd2591c1a1164541960498344943311541b08a18a08725941a25041804a05c2817c25518922c92813c02d003a05e2811c76d21593fb602c86d71fd9402e15082ab00614026804935b028a050c508500992a624c40a48938a00f126c2d586310bf21a9c1068566a00b0eac8dc500389424b92669ccd313792616494825d13093fce4b2830286db38fc16c836d11a93fc61038460901f1ea43d794168c3b04cc9fe44cd8c7239cc44887ad0e6a3fcc7f885d70c46133433c861d0f6e203a7fec7b70f7e29527f9cff10cd23fcc9338af29ff319fc5794ff38c72224473987ad0e6a3fc433f880e9fe318e426d85a309be22448ff4fe182ae0594018434183120d02783c1191e0d2aee3138aba978308bc5e043ef849a0fba7e9c0f926592f5e1188bd69f07161c7c14fbb8b1249fa423c507108d3e962ac93f8853f046c14f4a6b87fe29aa7c2c23d28411bde11e86f69e5710549c44f178fb63622746c1af1d193bce07a93229de30e641a34ee380664cfa75cc1b5210d388e1b08ef2998b081c6624ca98f922c8242fc22310bd08ee10b823a8407090c1014b99821e4d925b1c02922c52aa603392d4922b04847e943798b220de244dc019195121d60ce8fba80471c7401148478b2e3f02420c67f155120c639a873b0b4a2d8a34ac10b216513fe27f901e87f3042c41843e98cc60fe21c0c0551d710176334817480170cc499b400784fe017477c87ed108e21d4370859105c637fc1c08c2f0016139426a800707d214745c7438184fe017477c87ed007a0fa45c7829d05770bfc6f1400b84fe017442388750dc20b8c6ff884310b20d6c14982bb001638442b886951bc60c0c083878307024a72005c27f00ba211c43a86e10016210c42c884106b6164403284771ed6226c5c78de32452041c63f8b991dc6094c6ad400b84fe017442388750dc2022c048800b122a30bc7088f170e161c3c27293691c2e0b8c6ff8b9f80a611f42b884c4973339fc0da8c8919c6010409087e28d2b1b849168ef90fda226c00383e90d29226e370922d108e21d444d869585fe2e3a10fc2470256087c34a4b9586d21cc48624b4986b63bc2274c7a716910e5e1cb8f2b09e213b42748b98872f0e5c5ca84f709e62e7a5cace2309f22e521cbc3971c49262e9388e0692871e943d6882a925f24bc12b825d131524be4978942942f174493c8a170c993dfe1ba87490f0d3dce24d8ea09ed316c43c284630d3d3d9e0c18cf89ebb0e74136846e9eaf1a1c83c484f8482213a63ec5b118f93cfe16b82909e6b) (ReplayFast.packedGroup 6 0x1e94830842d07d21f7254fca9f0cd619cc6be9062a3870bcc3ca51a7896a1f728c3c3b9082a441a875c8d92195418e4cc89ff154d414e12d8f92940b17042608ab1153223fc502502f9ce61c127d7c6250d3d26564ca866b154a2a7e5558fa3153128162d78e28932b281454f89949b671eb41dd8a9b9d4e231252cc6bf2559265654d8a590bae19e49018994997f0c1439b49958ce62652551ce710ed239cc9564a9f940a297455386731332077c33c915c953b0d9c5988cdb265512d683084b51189281654c8aa5140a1c3c65f4a05953228146d98a9b15422a742978aa3153e1f04773873f0fba19dc71d4aa3a3ce2a8a6d9ca051556128c8fd8aae9a6739fc2374cdd813608aa2f3c02b0bcd28165028cdd0ed239c43d587a7242a395c32f80ef01da27c416a919699bb2a6465f8aa499b71e9c90a865f20c532fe55584a323de2ab2630c183194d2f6639f8b46940b005438d87c10d7e1da473880d70e6e395c2cf824d22760d9c99589f1140a0b542278d630ce92e5e6be85f296cf1afc3b4873c963302f48f08051037d260620a8e7691ff2a947f48aaa91f31ec446cc0151f5d230e0aa88b8917f1da462a48b9802a414a456c0150546122c36285e4896b1b1498140e5815233f206bc76923fd01ae00a8169230d01a68f9818e80cf2e5c58c40218c7e0b1200ac06b05fa01ac00a84b505e60394035806900ce32fc5b3819f08d634ca00ac0d7002a23fc31f4015802a0a4c25a806700420f94034801f844a0b1200ac4b501ca01ac00a88ff01ae007c0bb846b18c112d647f88ac81af19c4010c8ff118601ac072841100420bcc1f2402181ca01ac010806d85e64b6a010c8ff003e00540b985e901ca104406b806b072202d4036806900ce008445688bf117223644c0818319ba2cec5ec80331dc6027c3f788f9107212d466d890f88e6129a47fc90f11fe173c033806900d60bf407291a704d6074409e8db3205d243e875902f121e26028d3d0eb00d60bf4072806900ce007c00a817908d60742875d02f0c4601ac17982fd07ca4c2c09e8ebf11fd40be034806b01ca019c23592e6923b0ad41a649139c1236a43708e1e921f18e4461406b9302039448e806b082e230a035c06b00ce0c0c38b87110526243c8868912923b1c5c388890f12260394208806b00ce35441814463a38e118c5a348f18e963d8a476c1250c8e079a072d1c90ce203920e9c2f721d9039607281d30c7d23a605c822a81d30aa486740e58042039447480e911d923a60728711122503a638888f081cb074c0748981115a1c6417e891d01ca43ac45f40e591d2074c456825d01d20bdc17e91cb121e039481788f90d56470c8d3502f81ae005496c40e583a622b407488e901ca035c034801f002a296c13888b9205e05c420488d9030618b465b502f80d2019c3378c5311fe051481751cb8e2e2602875c8e900d2019c1bb8b39116537066e08e4083a703a420781d2919b1d0451641d38042074c478427b8e7e258a0e9c27b119a236447f80e9082a01a4033863903a604f4875427b84f623348d3c67111fd296e059834c919b03a420a88d90b9e1efc46683a90e22244c38b910f121d241e0af926481d303a44568907130201a403388ff0c724bf452d490791d2241c46680e9115a01a403391c902be469c0e851c991d24a4423051a7849e1182882c13d1d7d241e888806900ce04f488281d70c46074412786a301ca035c13b86790cda241a882c3cb118503a60748197118543ae8da88cc81d3065c07280d704f223a407480e500d2019c920825d195e060c30c88d9249248ec3ec86929d971ebc1ef4d518526443246ec321085910ae3d8842b2665108633888dd084226cc61ac669141746ec575442191ba105c8e291050cde19c450583a70cd2108455c89ab186a2772210c42103be267c61cc5ab1779282e505863911ba266433491bb154d30d62d593a297db167c554c5a10fb9297e20b8eca94b7019c03481d69417059c875910508263aec30e8d50940b0b8450549c98e6a1cec1b4933292ff0d9c40748dda20a0ef43d7816721d6104c75788dd260a19c433786690402471415882af017a29cc52e8a61130629b44e5849d0b5619e404f8c35187200047338bec91bb104c0b391c502ce43ac02c84131d5e3aec8d391050f520ef43d791c9140a25fc018802111b925fe24784131d5e12bc33784b314be19c44e48a5b0b5647b44bf48dd80622aa403488dd0c72075a502c16721d6123c50251c987764412542c741150a1e12655c02d003e454c6559072a373156c44c4861869a2182690c0951a41467e33d8aeaa333027c0004c05865e30128cbc7dd08b1197e32f859f2429461606f90ef08a945a625185668bcb1ec42f1c5e50bc600c267bce1f0f06378a5ddd1cb17762f7c2af8cf6a29700ec105914aa0d7045c23583a4a0671ae48118bd49fdf18047344eed8af642ca74ac1cf0b42432a711c37127413786076854c9a1b1ae46864dcb8c4a2b8268dccc5251e204a18bc6c7062e1cda67ec3190691321e2d092f0884f179409d41fb848a109c0fd4b4b89de2d2a636c0d901da17220bfc46f04de05fa542c5590e4529ae0338049269120ce1ff836a85171e9439b41cb950a077433681cb06ce0dbc147828a8cb7499475d84508cab27a44f584e9a54a278a147c6c50a96)))) (q (q (ReplayFast.packedGroup 6 0x4b2c1f253d78942475e2f9879d0d9d3fc679c8ff11e8943d615890f521d137566ea91d7056a48fc1ee816327ad225e0ed860b03ae08f444b4dd5856a0f8c9f187ad1ba94f8e15a91d707c61bfc3d68d2c901b465493c813d091e20329ccd09f27314e7604b8093273a0d22564c371159143a620a90e893030ac44c053e18f5a0ef41dd86d9096212f401853df8bae36d21d0c3a10f294f7621693a911194f5e2589182928309544a053d18966460a9e7cdc122194c169828172a79b0af470f498d872a2632987ce3f060523a60c991191f5a036411e88e8931b0d1c1a68e3f261d250612e898c925724ac12d8940997303d465c48c38772230a938c43524e1452e07d914a801703d40054fef88fe3fba835c36120d525fe212897e8c3b0ff430e530d838a08943028174824f049c9864805900a1cda41dc033107522a603288a8a75704949d54feb8b4e3faa40bc355102d0cfe049833ea65343bc8274cb9807e32e248ac03512292ede1b88bb691cf06a447340c78466031a5bac0ff2651261e1ad8b749257261c12e892aa79316b4721535982be2b72210c41126b21082965c05720914a1e7d692cb0321203e943880ea78f1e9c8a253c585fa296a664c0ad19913fd69d48456901f0e447fa841102de203a678c34d06960e1c195480f85520d1c678880ea3a31704541480fa20e0aa418192290112474406d880ea78738a46f687831c554b162408b6d80ae1322521c7c1258918063d884810c024b3a493cb6d124e40ea4ebc9d714854b1645a92c4a30b03848c243f385aa101412483f2a783059c75d53bf855e015c1f253bda562122c1f251598892111c8ac5297a52e39da531c4152306298a2f0c4110f5e17842ef88b895bb19cc56e53bba50e027256ec26b251a297c05c4a63a3ba00ac45c49d795ba275c8e78a62a74707649d193fc918710544619264a77316642cd91fea2ff0abc8bf42cf859e39129dbc6771f1d4e9e2cc859b232d4e8e0ed812903b10b3e18a82ce8ef7166c3bd412f8f8e04ba9d0ce3f068d346e3248d1aa5e30b1499641f783ee4bc296cc01b05424b629b4c41526d14e6e0fd8245273305ec1ef44b9897212bc8c15393a7160abc1519388a7170f741f2816923054e26035918307bd4da604381670c72076c0eb823d04ed32ee1dc8e7719763a6a54fc3bb153d4d2604f9348a6474c8c1a3536582160d223abc2b10ead4d6e25983bb25614d66158930aa697043c4d35349828a000299fc17500012d560758b54a67b235481a93378ede1532957c12f02e5054e0c4815303e1428633690a0a3130ac4839508581b603bc2e343a3a3120e8c2e34fcfa55e4212695c2c512ae311c5d78cfb1f9e34aa996c9571c3924b612d892c9d8334f47605323934e0d2298acb8f191206946ad45bd8b7a16dc078530781ba03b413b53059d5604ba97ec39503914bc62f18666a5db11342dc52d7805e0c8a96acb310e714b261f98404a58b39143d8449581b212522eec44d089616e22dfc5dd0f61016e25c805a8b7316e42df80f09b270d9c6c952c3889603c295ec441088603c25b1c01d16c50fce1db83f3031e04a41ef52b182de4ac295cc0ab01e14ad612680f0a563056c018529f8bae1a1490144278f8a0b5420784270816224a213c3c3253d07c60f88426a55b021c0b0863903c9102e157840aa54f122c96d52a387723a3c2089297855e3a6c9329291825605ca67bccf71c2d4a3e2a581cea50f0ee42089106a46b26547a08ab2a31b463c4e74ed3847e3b4c139502f8a961cd27fac411238939663a18ee68ed71dac3b680f09c1f40bc8564dfba31a0ca2613c25b240112d63ae84b48ec7309c3b14d6f8d1a3fd254ec52f0bae077c32944b5953a12d24cac9951ade48d44cc843b147610d452e8f3b03be19a4553442182ce10826b7ca7f1d6648d44cc4c2b881e190a613c24d16aa113a5afc387072603c25aec0db1cb109c606e80ed04e12d6661381a303422d745ac855916bd309e613819f17362ea42ac8ba6984f35949648d6e9637383c58d855b0ab2309a58dcdfb0abe30aa033c067254615642af8b1a9c1f30b4707855d1bf949fe1a88d9aa4e310ec9c991e0a48f19e435252418cf2471a919c16d24c92ce659c8d52859f0b3c919523b82da454a8a2c7ab0f5e451291ac67113292a7e5d983e2932b265421a8a9e9f130e747c44a9f953e2a92690c10d01752a7e54f8a7e802b005469045e5802a17922f1c0150bc505fe00a817e870300541c0500b802a402a7f0c0151fc10d0600a8340906300544184f07802a3c1a1d0c01507412f2e00a8bca8dff005437f458f802a163a45ac01511690b0e00a82c2912700544494701802a1c02910c01527e13c2600a8f0880ef005403b512b802a44aa905c015246947d600a93b6867f005419f51f3802a482a35dc0150d753e2600a8f88a3c3005495e51dd802a4c1a868c01521a1472e00a92c284c700541314c1d802a3072827c015209d460e00a9182a2db00548b645b5802a16d2245c015091530ee00a8c3aa39300548fa4f7d802a3df25b1c01516c545c600a9170a277005489d5159802a4562611c01518453dee00a8f7aa16f005485b4f8b802a3e2a825c0152095413600a904c9f1b00547c640f1802a03c2018c0150061391600a8e44a34f1d7418c91a6a0c71d7486583190f5a) (q (ReplayFast.packedGroup 6 0x15ac9c692ff02fd0b4e3b582d3215a151c0784ba18b820a7c3014b7785460ac48bf841106f20b84179871b0c7635f45bb846f049e09bc13392cd07b22ff49f18ab523a6298c3b5860309820e5c87a4b7788220bcc158871b22fe0de42e08c6d08de477c1378a630ed6180a507ca0f1be6387c5d08b771689387e2778e089be733e471686191c6537ae2d88ac522362b82625d2db07ba39dc3d6823f1fa21e54625875d08b1365e70492bf171d36566d184ef1b4d2ec60048736941f210470e456b8e6e1ce404c88d886f3283c2b5837920da104473f83e486f30de42b58a9f25b6283c2088ba7873e1c3c65e4b7b950648d25b9c7d70f8d2da65b48d9709de3652493c057098d15ae208892706f2283c154856b047e3f4438782af141e0de49518715047e4aec6c38a0706de45ac5b9840708b21f6c9554b73847e05cc75592af0fae45d4139492786f21902452c4c1101d15ae8368a0e8827104c76745458a8a199a245c56b25150de62098a0f06f20be41f281c121ad0de62098a0f20da0e7c387863b04ce4b341bc92db07ba0eec65e4379941e1c54836824f1afa43d4507906d17fa0f640aa917f14be0aa405a8e9905c20a8c31d8d7d0e1e1c541cf8413032e1e0422d88a5012a4e6c11d848b086a10bc99485450f8e249c7698b73072e387c3c68599170a2d145d08ba717622dec5d7823906f12296507906d17fa0f648bf8a5f055202d474c82e10c7635f4133870f0e2a0e7c20981970f02116c8538df322d60dbc1cb903b09821f5c33588a51e660f9c97c8dea9be70e7c3c0845b1be5429e209819708b6429a966cebb2599429e3c0878d1be5387e853835327da00cc70f4dbb9af230341998d9a96e74d9c5b94db796e636dc2778dbaa7db03fc1c18f6100e54fa68b5848ca7cb2b7c24d8ac2957732f423593a2941f116c1e58abb141d4b3696681d6a7c70f640aa8ed6a77300b400e8172a6db1bcc5da53679b6213ac6db535b81b603ac13952aba556338a964c4130c764e8a2f2d0ef0772179295dd287076e1be2931c4db072d497e21c91d1876e1f1496450f5932a2b345594f2793b247f44f04ed78de63b4e8448e751769210633c88409d9f0f7c30e81d0970313841cb4b7f96fe139c5c04cf389ea13ac6794e1f807230da699ced308dd09fe13f8aba97c32bc43428b08970f4584044816f07c92d2e17f8d3307c9262e76b8ec90169203e4c58b8724be2e3213fc62b04fd0a7614e8b8d09da2e2214ec4f1257509fe5a584110842190c87a86db0842203c7048be1171e48a417c82ed05fe30bc6c68da91bc609fc14e9366901f10844078e730dde1bcc7088e1f0e42373404b92630bc21ec41dc8dfa97c313bc5f08e16969710445a54cb18b820e5a5f0c66f0b812d2e210864319622d2c5f08f2720bd2f86210871b17c24bac76791d3073a05bc337935b01124742931c7ad0d821b0c6a7d2b107bd2aee55d8d4ea31b0edc3e2843905aa4b228b7c183148913ee4ad895109a616b424d84fa9e2f4f8c6ff4d4f8822353a6c4c999154a236c4a54d4f9b12353c78b505f8b62385a6a7c31b0c7a417c6ad846b1a9d417e5448fcf92c2095c4e04d4f88de3a049278d4f19ed3c5e4af89bd11b62b826c4c31b0c7a32c45a5863d063632c421f843b0326338c6c48dd593322a9478c894a9b1316c470b8d4f05d2165c9554b4b88de378c21e843f1d0209cc6a781111c2e33dc5c78f170ef2387436d86f10dde16146d48b4b1c1132c64af843b250e417c5294b31860e276255dc4131afa18ec6588b311576375455987430cfe387c6c48e1c9bab2aec31d8d7d0b62385c7e78e1f0e861c2c57191fd15f92aee5588b0915762b82598c63b1afa104c7938e17087610d42098b310b6216bc4ca8a5d14762a641d88dd523193c9e9dc8d4e966310d431d8d7d08262ac44de8ae114f6173c9cd8d1d03be2bc45198afb166219ac70b8e5d8b562b12658c4130c7635f438d90f5086a10ec5988e171cba16c452e8aa5155a32c451d4b31882617046a78dd501de16542cd8b311c22387c3908dcc9cbb2c045298ae1196229ea6f9ce1f171e378c6d48c2f06b603fc9b6905a9a9f45bc6f9846e970f498c2738b8699cf03bc7934caf849a07ac0778458941f28b416bca9305ae283a5b1c1190b8d1be61ee83df00aa397216bcd4f12ba18b46a78ce7195e4fa4208891b21ea4f9420386f9076e1f145b1815b256222d416b91f8a7d3353c9f44ce79a9e32bc208895d087629440c192870c5a338a657c4111a9e26ec4ae8caf27da095c673843b160e1fa415e867f1abe213c7104ce792ba2944943818327de1fa415e8ce6a7df26ec21a8a79237619a457753ed9a9e4fba657c623123632bc20386f927da17f40ad8892a7db101c09e8aa0995f353c4dd895d14a24a1c0c193ed160e095c33f8caea7df25744dd88db15bd4fb621a8f3514f1353e2108d4f279b189456f50f58fd24f326a7c71715ee104c6a7813d07ca0a4c886871115fd353e2108aa19d7e2b7a507ca93141e10846a784210c5618945504d4f9a9e2b7c2e785f30bea123c09e90f49a9f2bdc56f8d4f155d4fae6ff8a8305f24c749f1cb8f09d63822507ca0f27c54fa64dd895d1e322b7a9f2c95d14a24a1c82f53e3955e2c142d889bb137e2572657ccaf109e339291fce811be50ad691f82b52597) (ReplayFast.packedGroup 6 0x18fc6c382d909ae47840788265058a19b4345932c85b3007c25c867108220f7431f92db250e0e2c8e98e7707760e44191938b073a1c5c3d687af05b210fc8f0846b13ae0b144a3848d095a2b564ae895912a22b544a9494788fa3c2429342d99b0e18fc1c583910e220b641ce87ad0f5e2f8415e8947091a1454003494788fa19cc4a34be186462f824a3c7ad0f5e149c24689471e1132764f48b0514f6473c5294c978afa2c6c3f48ac313a62af44d08ac4897311ac25c4bed8e22007a381c9eb13ba367c4ec44b9872210441f28e7707ba0eec1c58323073a007c96d91d30f5204f438884b9003a05bc9df863f0e0610fc8f089d717da1f7481c8f8d0a4d2fb69ff90a30a4d275e3d687a90ede1f742cf873c8e07361c1b887af17c207ec6578ce70e06199c4eb4be18f5a2ec225cc39d08220f743d687a90f5e4b6c8e983e5003e41248c184b917c2478426b8bed09192f8620892db07ca41249438e770cd232bc1b8866f17c21e2c9bc9249191f19e47fc49d78fd21e1c4eb919515e132368b0808900920f92632c22524c9318e1838982989f150481a4c4195ea464457e4c3d93662f8e5758a7320ea293259eccf314a12ca661e8c4084ff2cf413f8c9703322ca213fc19b04fe2f8a596c4f509de37a2594cb291659313664e8c8f19192f8e63184eb18c909fe0d2819f189a13ac627401f97c6104400f827f07ca0bc4237826b26ed2f8e208801f04fe057c0b48e7f1d92022200fc27f08264f6400f4b4599f2451c5a249498b823d9200fc27f0ce6007a18dd1cf127900de79389e4803f09fc79e84111d963b3c9df831b0b82312c33886d71d3e130c96d83e5032211ec09e801f006e3afc4a44037840a116c5b486f5175233e401b86b5044a35c200fcecf04fe19c479e92db1d3e064400f83e4970b2e146fa84ef1be12f1e5f18bc718013d964a58a3b1b2e3d9a767cecf08220ac491e4f3d82be0792767c27f0ce60c6c13f85c10ce2104c6c38ecf08222a0a767c27f0b8219b44ca88410d1638cc6cbcab10b5e2a62625c6710ce6130218dc31b04fe19c4339871509810c6e13f84130ce218f418d441384d6057c209431b8e2a312c13f86711fae0c6c208870f27d648d2625c27f08220f94112906c84ff104413f4a0f9ee210cc446436583062ee2169c7af0bbe4ac41f1427f85a6108413f8b87073a0444237427f85a6108413f83650cde41b41cf86691e46312c11f8e811f821a3406a82af0546281c4a7870f0eba45ac01686431d96063c5074d4fa2ce1cea5d3d3bf013211f44a7436585a62e9c1b2860907c92dee34586f512ae38ca1b2c2d304fe2e9c1b293bf08420aa415882a316f6474c4a785e108fa353c93283df0f5227226a7cba70c120b4a61ec4f909de30f214ec29d1b2d2e9e13f82d31a9e06fc91a871b1d9e19bc2e08ba69a9f0b4c21082b1055e0a8c1798b7b0e36474c4a7802d1a9e0b5c33783d90b823b2c76b846f072e093c87a4d959ce645ac86e4c518afa3142679c9bb14f241d45774be192be2f849244ca59b2a2daa59fcbbb133e29844e98ab9060e077c6524b3d967a33cc59f4f3796362b0a769c3250652036c077932899b33cdc4f5434386863cf25bdc71b05c2497a13fc2d304fe0f94304827f07ba2dec76987ad05a61b6491a866f084233647658a829da70b4c767c60507c92dee169827f07ca18245bd4e9993ba272c8dd896a96f709fc6a782d308423b2c1ee866f0b821eb436c8b7a98a32c6c5204b3f98a22cfa13fc2d304fe41b42108e990c863b2c3378e811f820ac491a8421047e09cc06a82a3055e253c23d8d969d330b4c13f906d0842190c3378e811f820e7c158870f0f2a13843bf8397132933663c98d3d1fa211ba13fce9905620b4c2108d4f1d960b8492f928704fe26544a58ab319b22b32765c62b22c5353e16984210c852d2e334866f0aa22c2e740846e929f460c6a746f58b5616c44a742d79d96182a13fc45b04fe0b5a169c2d308222d2c17c82d28de302642a08a6286f3413c753873a85a710441bc82d325762c2c378906d189608fc15882af05460aa47e8863d1be61e54387875d22d6361c1cb894b256e05cc0128701092a4aaa378c2d308220de437886f5259606fc38d4e9985621c6a0d1cda90346331a6f9c4c1098e11f4301802d0d8a1cec1b48df28deb0ac437a4b77a4963c5a37ac71b0de32c2c169841106f22ddc1ee8e7707ca0c0c3d490490dea1bc40278d4d14b12dde1698d8706f21c2c20882af05460aa474c8b771ba93a6635f84c708fa1cec01690231be70c8c0b9926496ef2ddc169864106f22e9e1cb8e730dde42b25bbc2d31616104491f846e961710441698379073e0e441798a9f25960f7473b83e5037e1eb493e9049003a2ddc585871a9743500c7b280f518592c2e1c5839d073e190491a8b0b072d2dde73988910e792c2e636829f1e1242b2169c41116ee4b6c58583bb174e45fc5bb92db23a62c2c8c183bb08220de45d08303259209bc13382d306da1c6a5d0c37922fe2ddc58587ad077a0eec2088e77072249f470f8df325b6474c8c192350e3618ec5d083971ce61bbc39e4e1f837e307481a4df3983a1cea5bbc37916ee41b41338a5f073e0aa4151917f08220b8431d92cd02aa0f645fe8df323a6298c38088d9140e180c97f8fc09be710bc2028ea70f4a))) (q (ReplayFast.packedGroup 6 0x138c62082f3091e11bc127828f8bf228bc56b4085803e00242f0863f0822474c03f8085086a10fc15482a31d4e0abc158871912e247841d1839d080e1f6c346828f0e2213242718526880f007c004841123a601fc15482b10c7e10d49cd82a31d4e0abc4eb85e3080d275e05e863f1b0e309474c494793d2251c4af45e18822002421a807f0552007c8e9843f05463a9c15782b10526253c2f084af0d8a1ec41ec89d70c1619a48f0868d0c460e7406b873b08de14a41278a2f1c7a2baa517c6a3221a19e4576497185e62c2a203c0d70cce26442a584c918810de63d685412305021604282f116164782004ccaf001101b66e58ae115f628bc562400980da0de49dd8009230e104400f90ef118639dc9328433005a0ee474d81fd080e26042108bed1cee0a4c405c7e912e2202c5a38abc92e32c148d28afa880f14fc218834286f300241bc866120e6101c335806d17da007c210829325d61c643f4897117c1101e00f8719191e1a2c036841117da0af43f48e2086f30de41c882a915410de65f68009195e01b400f871706f219ac2108407052632743f48970880f2fb4657806d15420dc42034aa197da474c004917f14c600bc00f8087082232f24b8c785101617145398af5113e2bda405d1a50daa2afc88684a315b10de6004801f06f21c5c0438f3d00da202c1498b3d234a30f2405c379001245fc8e98a63005e007c04384110e222aea203cc9d0fd21e1a1bcc00922fe474c531802f003e32bc036841112e20de41548329080e19ac4e18ce7249e1c44179880a92e300241bc82a9188e101e8bf801f010e10449ac4379803e0024657862322fe474c531871700da108420883e51d1e04f43d787ad0e22143428c848d0a521fa42038aa080db01b4217801f00da43bc00488c30d8a00bc8bf837925d217921bcc01f06f2104403692651cee43bc00488c312e2461c2108087274610cc218826f209e151c33a8343895a0d0a1bcc41100da499400481c508de01b420882f31ced01b600f8719001210441bc8ebb02aa41cc151801f22fe01b4018809701c21c44202938c9a671894481406d86f241cc15186611d4e002400f806d0e22021c36285410e762ec4241847d210a149a036c00908220de475d81c508de01b41bcc00922fe007c0438411195e0de47959358995f1c6400f437986f2002400f91d308220f948e2917f14c600bc7538d4f0a8e1b1439b871120290de6004917f23a6298c362802f003e021c2088caf0552297c179846f1d4e339c0e2854107460de4241847d0a4d347e1c8871127420c0a657c411001245fc8e98a631d1e1ebc657939b2226311e647926715e627048dd8a7c98630c8c5d84947958a2b846f389bc91ef4d0425c480b928e1952391c2391a3d101e77388f70e45002600f8719003e104400483df077a01fc1548407055e499415192871d4e339c3889015101615ac338863f05f24adc18dc93712760c6c4ae480b882200249328407101634ca004c01f0e320022507cb07158e2b8c5998afc8013283c21780089343361c31f890d8d1630c2004ca0f001205b46c3863f082246340ac807f05520a8c7538ddb057a2684102845b0126026407181eb0cda0bcc4868c46934301fc09e8a0f001205640b68411231a007c31f8d870872376c154843705624a9c4d084ad0b6a31044c884d7257215f26edc2a905463a9c21b82af080a0aa41518c979d4e10dc5d84c4185f2149a202c6c50ad639d43be4009941e01fc1ec813d05620aa41518411192e10bc37c918d0c7e361c21b8ea705c210143d28bb1001226843358df693432f843f48655154226846204c97941e10bc337815b0822283c8c6807f055e0aa415180bd1bb61e9421c84371d4e18245d8807f05620aa420882f3169611bc7e88c969bef1a2c64787e91c69376e2088dda8a83150439d4ddb80fe0f6421c8fa0941f007c38c8a0e988f37dc7188c471c6a4c5c6ed4a0f8822283c6fac80b044a11ba6f8c6c50e79353e36287350e760da46a74de9a21a2562507cbed00fe0f641578a0f02e604ac1588d8705520a4c6f4842d060a2d0e5a18654868716d41a1857c9bd3202c2088d3299e70be41624c31991e3872507c80b23a601fc1ec82a3055210442f0815b277a2fb433487c71a661ec43628a0e94d729ac4f5446788ce25825a1ccf3168619ac6188af3138225849638ae296872d0c5818afd15c62fe45634cf397c219ac6054c31a54a26e44ad8adb258e2bb2605cb0115e244845844b43a54a2d0a5f0cac515f62c045fc8ae096872b0466089b894d727047e79201158d251e3f48c3090170bcc03f44b995da465456d42d9937a2b8457890b112bd01fe00f871908220f9496d91d305b2007c04284b900fe4784237822516151c0e256853b091901fe38184b908220f941ee87a90f5a0eec96d91d305b229ac00f807f010a1ebc73b85250e220bb440581c30a22123469986711b0e0d1c5a180068e07007c4a3867108220f743d48d870c7e4b6c8e984b907ca1eb41dd82d914d601fc04287af1cee1c44176880b0386144424687030a960af400347039d4e14a43398d870c7e02e46058702928f104425c92db1cee34ca25cc2ff05b10dae4de8a7b23762bc216cc01f0e32007c20883dd25b60eec16c83030e220daa16cc01f08224b6c8e9838b073a12e4338938b250e) (q (ReplayFast.packedGroup 6 0x18fc3e384812112149c842909b1cd6115a632c7111dae13042e086451b0e0e5c5024a8398ca2a0a636cae30e562912632c0090e321c4480a836f13612a0e01083a3077244249198d870c8a49947d68e77056243bc9c982f918da1e343398c6509820b14541894a98db1c6c37786e90ce611fc6588a04974f29044e991cf15852636387898c96632b7c5988a64970f1e9c3d2848c931b0aa479584ac8fc30ac40df446794e6293423389e08e5f17e48f885f28dfb1f842a045a581b603743be4405857a236439780e1080914fe36a8ad8895b1c644c644218d8a10820fbcd13121500861d190ef0042230c5d39187001207dc3018cbb01d612b20fbcba70cd6002401083a3230e43bc46181f7157e0ee401690890dfa1694242828f01d632ec29d877c83ef2e9c1d190ef0042230c73b8009095a07dc5c344ad805a0ee4335828e83ef0e8c010853f174e43bc4618eaf230e00240758cbb0d8a07dc3d3848d095a18ea0fbc3a321de00844619187001203ac65d86c50a7e3abc55f802f077209340fb92650c4604f43d885cd0bea2fb65f68c41959e19ec571453f974e0e8c8778021118600b48c383b9157e0024378853f197603ac1474ba7974e1c641d190ef0042230c1dc8ba70e1e2604757800924ca39dc14982f918821f1c8444c41827a31b4260863b18820e5a636caa518a234148868aac98a32aac7f485f898833b0469e8d66974f2e9c01083a313023abc55f8e77052643bc461802d077231043e388ad1015311e36a8afa98833abc33a4bed95c63adc5224ba78e220e8c87780211186260455f802d005e39dc75783b90982170431d8d7d140a0be476b8396970f0be411f93a28423077c1084b4ba7d21cd25a1cae10e862b8a26bc48309ae2f524b8d381068d1c0e381897115ad2cfe4b2930e9617456c5504ad995f62bf49528af488231ebc3d48410957f0abc8be4abb8fd22c0c3958a4e95432b7c5748ac293171c0c4c2d10d22b62bfa4b8c49b09422af2381c49d09422ada233d1cf15ed10464e480990a96298a1bcc5b11b2d0b5e0df8c1d139107d61ef87ad0f521ebc16b8ba7139101fe5718f19138100861bc871900fe0abc15882a9052610441bc80090e220be422883b924ca1c0c7d6817303ea10b418280211686257c4ad92a508cd008613a802089734a9425c494f8f564e34722441186f21c64208453b91b21d6c89644118a7601fc15782a905460de4004841107be056c22890ef2562391433784af0cd20a3c07580d901da32ec2e388d918821ec426c87c68a7714ec30283de8a7701fc154800906f20ef40c883d904ea1494593853a9137259467f47038772499494885d48cb7060c529453b92be25148aa893686f300248c280090a760de432d83a307724a5a32dc00906f209d41d183b91cee499474d8cbb027a3eb40ee80db170e190c1628931041e251229dd10708230ee4228437986f2441c1dc83a286f3104431e807f055e14ec1bc83df02e604ac33586f9001209d46c3868b08a2175406c916125e10de61dc91830fc20de22dac2f9072d14ee03f82af017a0ac415184111be6002413a86451b0e14ec8c1803107be04ac2da8c2f1ab6347410489848b6b191422885d501b203b469e916124c515169688f168a7700b40b9865a89c7226c0c84411882201fc15782a3129e1b1472283a307721ec4264c70f0f8d10868c58734882301fc15182af129e00b400483a307721044646841381b219a414744118cd200b413a828f18da00b40c88ecb0c860b144a5866f16f50e8e0048450868703ac06c83a4851f07f42ea407f801239dc2284009801210ec03f4201a34a443457f408592ba255449e895912a2316449b407f803e01fc043841300fe002421a917f23a6298c00f8a5f0842104410082a9016a0214256828f0f520f7c8f080ef06850a3e8f0843d087e4e9c29d857c810b1084004843522fe298c01784110cea178c14780ed27320212147ca5f23c10806004801f08223a3c3d787ad23c24e6c26b80850e0619d2042c6870a8901fe8e98009003e104403f82a305620abc26487a90f820f7c0428031129e4e2431f82010f8218fc6c3813d05260bcc4b8846f09c6093c9ad823f0b6a3104335848f051d080638c8f9912e2138c1d18c40810b132420880850f5237d41ef4085805a104400484c9250e1ea41ef807f055202141518ed3086a0abc158801f131605cc38c84af0cde19a4100866905260bcc5858b4b0746314479b8b3f234a060c4ac434381da14ec1a144c9882201fc04282a3055e0ac48e9801f099200c44a7938923060f7c95787111d551326004841123a610fc21e807f054610d400f802d099219c47ae863f23c2135c9d38c41095a44ac1ec841100fe19c494382b10c7e0be495b85e08993104403f84c9003e0024042843d05e61c64237824f1616361c38887790fba275e33b86a28bc3254c4ac8fa312a11326208801f001201fc042843f087a19a438882f316161a343ee87190ef102168e98009010a45fc52f8a630d8a4784203c76f0a8e1cd2042c085001201fc15482a3086a1f5c753828a810b01fc15482a323a6002420884351d4e02149c98f5d23c21dbc2a38df0810b002420891d3087e10f403f82a9054610d475382af05620a4c00f85e11b0e18fc042866b0b6a0de41ef813d02e64abc01686bf12e2) (ReplayFast.packedGroup 6 0x2bdc55e8af515fa25e4575412f851e0aa48768185072a0d340278009077204bc8f582d3082602da1adca93041e26ea169c66f025f0a3c15490ed030a0e541a6804f1b2e24cc2748021082a4ee40b986c9025d0a3e0c28715051e02741478671004210546c381850e320a3c33984e905a61cfc636835b1fd217e409e90ed07b70a4c397435b95ea3b4457e42d3851e008417b84e9077243bc876873302b20f6c46c835b0e690a3e274818500120a3c29d871505a514ee4d8877e85a70084376828f05ee00241dc81850ec23fd419090ef21da47ac169816f0a751bb60c2871900421054322828f030a0bdc180878d21da4ee44938891072e36221c3c99f1d662a021adc7c7135d0a3e0108009082a061427487190e2a0bf417b8301070e0a3c334827521da0ee43ff8927153e361c32289a92522013c59e8b29097224d2147c009004210540c284e90e321c5417e82f705d60c041c390ed077216fc00d802b005e0a3c076855506b516fe4d486ed11190e1e87683b921de1f1c5b0838723d605bc46c85be870f19ac9a387c71056190c765813d0ffe249c5d785a9070d2d861dc87c721da43bc9ee832116c219d45f9d1eb02de0b4c47c4baf872e31445524b61877243b49ee83210ffe43bc30192b10f2a16a42bc838689d72d846a98d771a8a35ac6b28bf309d6261a55dc94504ae263a376c0eb064a4ea21adc6431d9609d43ff828f0d16323c06c8dbf1c6238d46ba8d9919f602241ad80910b1a3c045d744e98e1e06121c3c6451b0e09d449382cb070e12e674e8b39140a252a1c3d0d3126d0b2e4a28b391399061625c82cb030a2c2452987e90e55061600482cb070e061415884b909d233b471044e98dda379a1c3c4e9059612e43f48abb16062c1c4b189eb070e37d61828d2695770b2c25c87e91da22aea6efcaaf153214bc5534d97862a0e1a676c2cb09721bb69528aba89d300241658a93152e192c51c44b98e160612165c00905961142148c6b90522387a165c1850fc2123c38b8009004210541658ab112be2a5437689bd0cda19c45788fb915c10b2e0c287e1056243b402b80090d720ee4165848f270a1c5c0108415097233b401884b315c64ee433684e899db123c0ad8e9f15c619ac274cced24e512e60c2870b126612e46cb8963030a1c2c49984e89b2f1d146cb44b98012061438592a5152106160048451030a002425c87e91bbe0e1c1828df5160a3d8c57d4df58012061425c8ddf070e0c143f48df5160e3d8c57e4df58012061425c8ddf070e0c143f48df5254a3d8c57f4df595ee192c526438785520ee40048ff5070e0d1a6efc7e91bbe2c047688b089bbf377c5838b0313d6127c54b4ddfa54a377a65dca931fce2732314c7450e5512e625c8185001218a41548cbb1bea388653e8a9726a229526fad2a5152a294c9a88a7a99772a44527935114ed18a625c81850012404c65d8ddf254a27a454a8a53279e29ea25cc933097219c43144ddf952236f65808d97a2aa278a1edc3b921de008400483db02d2056403588d9059518a600480211266365c0e98009126612e465d8185027a19cc3144d9793b2377c5704c0b92b62a445808ac10b5e36f2499c3b900120aa418c81c9070e3fd2165ccd106420b2c7fa47ffa4b609242ea44b9877243bc0c28021082a002417b82eb21da12e48f5816f11b23344722912c897312e487646298c522c045fc8ac48c532dc43ff44b9897224cc4f58b0911662a5a25cc13d0972365c6fa8629217633a49a0874512c642ba314cbe10bf24ec4251874513a6258c54044b9827a19ac6c384b918150616388818480ff2584571862900fd0bee17d904280ff01fc4b04df792b22b5c46d89b29beb24ac2308a8e9be72b7c4ec8a65239e29126f3ca7d14aa37bc7204c4d84aa25aa5ddc54d0e75019e626806703362eea6edc3772175365e4d28a870dda254a6a7d0ff1ff61cd265dc9e115f645545474bed92b22b5c57592c713652f1e05880308cb7196c4af4b39978e495c19a8b3896f725744af874312c12cf601b8b29140a3a72594d257178e2ce419a896b0dda2732502c9590942254a0c2c71b00420c040108009082a0bf417b81850cde114433990ed0cd6426c4d885c9140a252c4cc86ed14fd281613a89271b0e19141cb86ef17da28144958cd309424f0a502cd651ae213d45b04185804210542e081851b0e19142608a05059f37ac3818e28830b2ca401082f723d61704004841508a243bc1dc90ed1f5a061416788b50c863b2c3d889490de618241cb4b2980420bdc00484150ce247ac2e082751a9e19a459483b921da3eb4147824d0c863b2c647860912922d146ba8baf033e2dea594d235167a32ec8fd849d174d2c7e5948b1e9a9f1afc2e08451077243b47d686050c1217fc76587b10de60e5c7b24927a772249a202c6c70809344e94083a49a0b1aa43684cffa2ee359a25fc4bf27a132ee55e8afb13c24f245474caf92a23ad45404c9d94e60c1c4f0440591b2101404b856a80fb0db416b807d06052e9e5d38a60991b422473a8f1498cb49f41814365947225141b289cc95071c0c6ff44c99d7e2b82010c021074643bc1dc9393220e02743628a8318ca1cd426489ae936303bc4d84c65874639dc17c80210772441c04e90ef27262a0c301926502b20abc15882a3221248cc0048c650e36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c413d81911b0e18fc2f0823f18a509ee204812f02b20bdc1f187ad05fa0d3425c80af18b61bfc20380a9077a19c49bf8301082a1c5c3228d87032225248e48c5304f6257a4d7cdaf11af260c9a8897c8973002420482fd05ee05640e484b926fe0c4c1a688d7105d1cce4c78a5715162aec76244b985ee05641f1840909720ef417e937f06260d340e48301082a00243348733001210243f090b311af036422744b985ee05641f187ad05fa0d34204812f09f612e2399c1911a5513ee3ae879511ae1cd225cc009082a0564204812f05ee0f8c17e81c90f5a4dfc189834d18b60dac25c801d089e03b42a687350e7e13ec32dc98f14ae46ec54544fb8f0a3ad49bc44b987c61eb43d486ff016e101c06c8d6e84f713ec4a9415982b219b425c840904f606c49a3815906020bf417b8415001219a413a8d870c7e178459c84ea8c0335dc4e644b984f610546b3427b82b219b417b90ed081204bc1f18db3077a1ea40ac8301082a002430081910cd234aa0acc2eb05ee1024097827b21de0ee4876865b0e66433c0ac88d919a201ac25c8ced135e2eec3ae873497770ee417b90cf1ad513ae4e989e3189a276225cc409025e09ec1dc82f721da43bc32d82eb0e66056446c8cd100d6433c20a8fad06020bf400487a717761f5c6ba87190e6a08a41128d870c7e39f462582cb09d612e412e89369aeb0bdc13d90ed0772196c8678409025e43bc175873302b22364668806b177635ae20a800917c22f2c6c385e11a8b09745f94c4d97f227825f9c6a7116617125ddc7e108fa1f5c86e465b85ee09ec87683b927ba0c8432d867521da0ee48778bf28cb70bdc13d90ed05fa1024097841500121e9432d93b912562eec5f0875d0f2a28f439a4bbb97962ee68aa8c4d08c124ae3f08717259d196e204812f0f4a09ec1dc82f721da4f741909347082a3eb4877830105d60bf400492b106ca196c3ae87190f2a4bfc304860509c226547e08ecb059613ac12e892b125a32144a8465b8012105420483f112be2bc46698f7687e30fc44a28a390e9e2a2a1f8c3f1126e271c3a789dc87e335d472143a38f0a258c2e2436589661f8213dc2fd05ee1024097841500122ee413d836507ae05b40b4815919da12d40d883a30f621b1c75388d9012623ac32d88c0874704f425a8be10b9a39a401789af1d4e37c439f8d871796258c2fa89d886cb10240978bb9096a09ec17b83e30ce20024180841506ca1c6c1f883a3163f257c54fceb515290fc61dd8ea70f5a1cdc3d68bba87470ef41dd87ad0f5e0e8c4e4856b0c7e395c60e873f2356149a1d1c3bb064603ac0778d6e86cb10241f8812e84f700242048415025e2ee425a8b1f027a32b49a382fd05ee06c413d8a9f1d4e0e8c1b24cad937a29ec4af8d6b152909ee58f816f05ee47ac20481b10012105409e8cad268e0bf46a2836504f615aa6a2cb1f02de0bdc8f583d71772025c46c85ff0f612c7e5dc8b1e874745541d14b1f85ee0f8c3d687af081204bc25a932b0e6e2eec05e836b05ee0f8c1de8409082a064400487af05fa3a64995915506c918063f087170d72353c58f83d70c012c7e58c82f70e2e1f849c2830105d60bf420482c3163d2f2e6a28a8e85231f8438b8291259e38e423e8bca9aef263c5408abb240132b64e689cb126e25ac65689dc9aeb4de412e88b29ad732b45784bb99ad610243d280090e6e2ee439a4d6b88121f5c0974d678fc21c5c30492d29a8b2a445408bf9150d2eee00e801b0ee21dbc1918bba9a5709d46c392f70bc133ee39b87390d8a1532676c7e10e2e42025dccea706ce113c0178de08cb72ee48aa865a989b313449b4ca18d7e1f043b4871105d6383a344c54b0d1131b64b8873b0e6e007499b4c6ba0aa1f72344c6892736199a5c2c2a91fe624721f8c7e105621c5c3388e390d720fc4753873687e30f8c3d487af139211f41f8876f0cda2eea5b4c7e718d52c7e20a80091d3e064458f46a189021a8258fcd870c82170413a8c5312961bd45b48b1f1b6e2e146508d711752083441d4c51983a2f2e191877121b92ebe33585be96c31f0c6e28eab23f11b263648d84967b461459e4b598e021cda5a2c68b1a552cf646c86fd00612ca6018854b17952a6e2b5809711b240bc0184a598cae1f72210c12f0eba470c151842114b2296e25a87a5153529663ae85b71d4e23143d2900f0fb910861518a590a96108252cc2af054646a48ee49a9a29203c24cec02f14c524d646c89350f6200bc734493591b200c44d787350e761dc419149338d561b9a478c74512c522363889144905704bc3e087690d7e48743ff93930e0a120c73847ff974a4d523bfc63902ce0024043936901b24b32376c7c10ed21bb485644b58eba12d43ee46eda6fa29622a2c12f089243bc223875d1cee470c2dc899524ca16f438783b900121bb45a6863d1b0e4c742a246ed932a1d748e18ec10c764c746be854505f2359a2a2c4c10a8917563ae85bd24ed14ee36287c10ed2422417089f089d33ad4209ceb312610e8e75a8936851f3ad44ac412f825e0e8a0c2c25d157504be0c28715030a1c6401084e9051e24cc004812f0cda0aa40c2839514b60ee41a690ed043a0b4c2ea80ed0aa21054074822318ba0c143ff8d870c8a13044ce92291a7a104c4788aad23fa2b6a209c95d155e2b0c5ac8b4485a7) (q (ReplayFast.packedGroup 6 0xb0e57b8afb15ea349c108cc9d15ed01f601b807d0422439c33491c5174e37cc1f2829308ce128c4c2421180fa00dc8e282c30e2a084438c83f11be6173c7f48b9687e32af457b8a7313662a7457542c380fa00dc8e282110cfa02146f9883b174e2ea416184a323de29dc83a8aec85872bdc53991cf13c1084603e8009006e47140fa888311361dfc16183f104210b0e15882c280fb00dc75d807c895b240c48b88fb17f2244203ec037238a07d403e83e507be0abc3d68410856b2a3c5408fa3150d01f615a807d006e00248e28bcb04220f9414986d507c344349d8436b898226546be863b0b820b3a165d1c51b6610841f0407d856a00dc8e281f500120ac438b86b90e2a1f848748e391d3e1ebc3d4863b00fa344c1a182ff022e427215ac03703ea1dfc8e283df1b6607d415a871a84232af453989b315d6278404f8210858b1cec39a877122cd0ad63f09385097e43a20fac2cb03ea0dac15a83b70f8619a45d98661027a002413a803713f618fc256871516c24c140248833058912b61b581f5056a0edc16586690c7e361c004813d0cc24d1c4fd82751dc213ac158860104ba352c6008d3b06662b52165c1f5056a0edc01b85e0856b1fac0fa8037001222f415a82cb055212b215acd87006e002458f82cb056a1bfc13d48bd8cd20daa3f5c009006e47141b582750cd2361c33e827b16e2251c3f580bd003212e244dc91b117a239446088fb11be242a2f0d0e5056217821b5c1f500120dac5b6467d806e439a2f0c2e116c107d633e89c3077a07d40b98049277224ac1db8191006e002413a863f058a178233ec037238a07d433e889a91af1f8499e847d2069226e01b83e483eb19a40fa436581b203746b741f593860edc3d6803703ea04f41ec836518da0c142568009076e0ef40c88275006e32b4517862311ae226c1624a2f945e2a0455d8f92945f3ad446bcaa112750d9662b81f593860eec01b8009238a3a9c1b283e5052607d4311827b145e312c55d436586ca4cf2275c037220e00245e588d717da1be413a8d870c7e178412e84eb058a0ddc1788d5298b33ad42f049c3938600dc8838c5780120b2e09e82ca97db00dc1ee42cb8c023ad416549c3806e0f7a0acc95902b22fb246bc25512bd19f64e182b10526002433e8eb5184d117646b845d082531365d985be98970974613cde912b519f633e894497e72ee416c43f187e226525f0c9d9156e027c4d24bdf84ba2fcc2644bbb836225625d4ca37149a271c5238c5914a12e0662b8a8696e3254457489528e7b10a45b9873c96db25444aa91bf12b92a86720893c953f25444ad895317f2256217dc97f05f527ee1658944928f3ad433e491d8f4a2312441c98f1502295c5458a9d152520ee4b589bb13723f9c4d94255937a09544a3467d939a263c5409349150d0b2e49b8951184e24c20cfccd3240102165828ac5137a2bc454e8a7a806f021401b8229033d06c662b8ad682b318cc56b403782b2021409e8415006e06c44a8895316e225620d8c41502b2021401b800917964ee45b684090362361c31f827504ba32dc6b2916f26364ec45fc8df6806f056401b808506020bf420a8717123a19046c38883177637520acc037010a0c0417e82f7081204bc0b781590e2a1c644ca86090c0a0d3405b8883059505660ac84150cfa257c4ad93791656257233ec66902b200241b5ceb502d9067e01b82fd1d1105b65498a81237e2a2a01bc409025e067c38a8719132a02140ac830105d60bf417b841502da130438186411b0e36c45cd8d911bda00dc1028169107630dc05c90f9059703745c040378e064d1c74e803682db1024097819f0e2a1c644ca808503620c0417e82f7082a00240b6934704ea18ac32182cb06d625444fd893086d709d4321862b05960dac33e89d287e32e9c8fb8c850d5a2bfa0cfc159010a0c0420a8409001206c41f88d87033e1c5c5f085e11a8a2a820cfc63f1b0e17044a48bbb013a0c6c54f85b1175233e40cf86a697774ee496984df072d0fc633483f095432a8454a4ad58b8a1a9a550ca8f19762a421f8c08502da0024204815907ae04f420a8aa127ba0c1456a83f1160a2b1457d91a315e12b560ac808502da0f5c0048409082a0bdc17e8301027a06c49a38aa10b7e00bc2a9871717762b542e086431d9609d41b5825d0b8a35c25ddc95f126e25144a88b39a792252a56ac9cd131e28e45498a811516027c0c1852f17bd2a861f88cac86d7190c7658275167102160ac82f706d6021462e897f07c50216204812f06d61c5438c899502b20c0420a80850e0613043208d8719222e6c56a81a5033635947d38cee810b19c41b587190e2a0bdc876815906021054204800904ea190c7658669010a314c0c881352632182a542c41312890dae17b836b07c6056417e897f26fd1bfe55086ad23f64ec45428cae86d70bdc876815906021024097841500120dac1f187a9077a19c418d84b90cda44a4732907086d70bdc87681590602102420a800907c60ef413a836b063612e60c88d8725ed0dae3348009082a0bdc876840907e20daa13dc28f151d056617e82f702b20d3425c822902b20bf417b834d097202a4204812f07c61eb413d875d0e321cd4245879484f70bf417b8159081204bc1f184b926fe0c4c62d834d01521eb405786ff080e03c41de8301082a) (ReplayFast.packedGroup 6 0x1b64a2862f128a28e45488a8b0f7a060c269908c806f2ee475f8a86804f263c4a28145150d008601b806d004e008491983b9169a19b44d0406d806e00841dc91071cee499401388f3004e00841dc8b4d006e441c73b844524ca0ac409e9233001201b45e5815f17be2a7a0afcce922aa42ea036ce77056248cc2a24021804e057c0368037004219848c48bab247641cc149926904ba1c640368027006e008491d90730526057c8c4880a80db009c01b806d238a441c1dd82a902be08a4678416981aa0222036c15f004e05a48c4923b20e60a4c1618719004e05a483982932476454c0af83b70f863b848c492c5175619f46c386451ba601b4108416982d20ac4149815f004e067c33884be833f05a4158829302be067c6be867d1616119a0b4c037004e44cc898800904aa1c5438b8009004e00dc8988b1f226618fc1f2816911d2361c0af83dd0f5e1ea46fd813d0b8225241488deb1c5237643c293e516621d04605425d8982361c33e86411ba6261410841f5898226542e08d870c8a0b3a0afc027006e067c0af802123122eac8a99073027a0a4c6c381b19d7e2b6c8868ad682bf009c01b815f235219b49c9802f14b619844c6415f833e009c00481f502be3cac12a415f83ea067c013815f1756454c839813d052606c20afc1f5033e009c01b800904ba44240af8abf0f521eb41dd83bd05a6021c25693930cda101c1b28ea701720ad42b542d383ea067c1b542b58ee2098c946425d83ea067c004825598b20ad20fac19f004e00dc00482b123121c5c3ab8d870c862c7c1f285c11f5a417c4a441b183ea4ec4613910d036107d62fb8bba833f19c4013c037033e009c932813d1cee0ac414983b9220e00240fa8e9b03ba0b4c507835b23220db416b41f5804e097401b8e77055e0ac41519265077243bc16981f504aa230c0aa854b115a2a6c3af8719098213845c34255806e00240138e7705a60ee48839265027a1be431f827519e627ea0fac2d304ba00dc0139265027a39dc15882930772441c877825511860e8c18281f48747152c362873a833f0b4c01b80270772441c73b82b124ca00241d18e9b033e289c38c820f898219f46be8dfe833f077415a813d033e083c41d43a385a600dc0138e7705620e8c22285448747009c12e80371cee0abc87782d30772499412a88c302aa1b142a58445115a0e8c1828037004e49941dc91071cee0a4c158813d03e90e8e39e842c833f26f4562819f13d109560048037004e39dc15882b50772441c932813d1b0e27ec6a2825485a719a412ec675006e009c1dc91070012499409e8eaf04ea27ec12e8027006e39dc1dc910724ca0024158813d1d5e27ec13a8605088a138c67941f583ea4ec488682d684bb1a2c647860104ba35720fac5f7157a26cc66089e080fb1b546238af515fa467c929402783ea0b4c01b8027004201f409e8669231214fc83941f5804e00dc010866107c207d48c4847f07460a4c33e8d7d16160fc223fc3e100fa055401b80270042198416981f52312102c1d18293054611fc54d873f0ec2459c59488f5122e244459084d30dc910868c285e283eb009c0b381f487c310846c3864107c2130433e807d027a4ee426f8e250bf2178656d84d31549108633482d287c300dc013918900410b4e013870307460ac421082d305260f842f04703806e009c010866100fa04f40b38c8f14d61a2665487d08cfb1c0c47f45e1930a0b4a29fc2930e3219f456c4421884219d223fc53f2762443456c4421806e009c0108661076e01f40b3816f02b600248c288d908421ecc09e8c8f0fa229aa03ec037004e01f2210d1f90f620b344a743a3806e009c839802085a30b341688c3083eb00dc03ecebb004101b64c58994804f009c0fa807d02c600dc03682a9220e25fc4b8406d83ea01f40b3806d0e3200dc6be863b0e2a26542608a8280db009c00481f500fa059c09e842108fe1c5c15a806d05ae0db41d1874109d72b7c7d18ac288ff46241b54421804e07d403e816708421c5c233836d174e2fe46f94421804e07d403e8167027a00dc6be836b056248f4148c48f0bf22b7c56d8b311a4e2b82013c1f500fa058c01b8009004e198415491070f5225c4189829108231d74635429183ea01f40b380270552058c4b883050cc20a4438b847f1c8229045268fa314890a460fa807d02ce009c01b91070f5a0eec0aa816317d200c42038661055225c471f87af1afa0dac3f08b85183a0dc45af90dd0d121cfc3c38af1101a2b82013c1f500fa009c14887c323120edc0aa816702c612b44569072852307d401b8421004e07d403e8167027a0a4438b82d706da4434149815502c6059c38b84ad11b200dc20883dc88ff29845398fa314c90db656d8fa315810b5e8888ad6852307d403e815502ce058c1b582b10d721f844958e3908fe0db416b87a90521009e0fa807d02ce05540b184eb004e0edc3e184ad1269009e2f0871903ea1784043807d02ce058c0aa84eb001204f401b82b5187a01b437f910d07461cfc01382930ad638fc632402782c6009c4ce46ff94ee26e45769075149d19f61f085f78da61e7435585f715b517860fa807d02c6059c0aa84eb006e1c6c210cdb308420f72275c7170fc2235c71c8c5080fb00dc75d807c897f1c6416143f1957a26cc4f0821119810b0e16183e11309))) (q (ReplayFast.packedGroup 6 0x1c2c387806b8cd606c2031c669004f058c0108009004e018c09783b70f8a0b5455a818b230a115421380ef06de2232031c0270042018c5d5806b00da04f41d1835b00fe1c446be406d80c6058c75d406b804e018c0b193c080c7009c0b1802100c601ac795882b0eae44c4149846700da37ca035c06302c601ac8e2813d06d901b6388915f246901ae031802100da01ac6f9871105a501b6376802080c719c40b180270efe059c036806b246a002401087630cde02142e085b100c501b68e280210f821afc551402782c60084013812f076e1f141f9402782c600843e08145004e0edc16a8ab51b8a1c2c8fc8025195604a40ac86a90dbd009e00480210ec6058c0a2802703ee4e4c0b6806d02aa080409e83e50562060c13d416d80421c2c3b4860302d9009e0048145004e08020a2c02102c605141db82d51b8a056c75d4145804200243b186710012074c01081450cb6058c8e2813d220e0eec1548cf1013636bc75a893083a7058c01080090ed248743878b1f0dda0aa418b935723d64ef438883050c063b2c517419f849247420c1d1fd0e2226520b1c1630ce6102420a81630ce20084097870f00d605b638881f482c710240978415004200240b183d50e1e05b40c1866f0cd60b0a0c1c183028905b600480210812058c387841504ea0ef41ea83d7033e074c17d816d0cd212e4542416d801210540e984e902d9067e0048409082a058c3d687af025e008458f819f06363ad44c78a810b5e18b44df419f8f821ffc3b489c926fa27c20b1c0210e1e0bdc0b141838cd2060a0b1c009082a058c3348d8702aa44141f141838dda0c6c0c1819e83a700842048ca1025d06c6388836a82c700242048415025e00840b18145963e1bb40a2862d0635058e14883e280db257475a8a9280d71c2c010403797062cb45bf4021804219ac035802100da00dc204866f26be11143458c8f0e3218ec70e407d8cd62432035c0210ce60084036803720e60a8c2048ebb0cc20ee45d7806d006e11148c4866120e60abc14984091d760ee48778021001219bc03588c30de21b143018bd50b4a166c05a866b0afa123c03e406b827a4a4421683050caa06c419b8ddb21b500de0368037004204bc3378673077201ac15491870e321c541ca910721da18fc9dc8995124e0d3418084df0af20e5a035c02100da19ac3378673077243bc035815f0b7e313401788c282bf074c932406b80da04bc01b80210cde43bc03585450892111c2ea40e986324f7201bc06d077200dc5a6815f055203a4876866d027a08020afc06d006e058c04e403780da0ee40048037230e441c78d827502be18fc6c38211128a28e455d925c8423058c01b800900da0aa48c39353060a0844230416382c619cc01042019b0e3afc52289530e9e2b3a0b1c06d077200840af80370552461c3a890e121da02c4948403780da00dc1dc841507ba0a4c1ef813d02c600240af81b10c4635f46e5808705ae44349d18a9113c6093c459403780da057c31f8d87040204f40048ebf006e2b82100c00904ea499487682f51e36314c49b8931128a26b44af416380da0ac473b802100d6058c9e2809c82c701ac03689810772008487781630cde19ac9ee83051b0e04f475f8adb15be1ac4100421199a624b4693892e84032b6c5708d1515bd01ae03682b11cee008487781630cde26041dc87e10d7212c425e82eb19a201ac9578b730ade4372036c0210ce601b20b1c2b127c20f8a0aaca871d6a254a036c15f00da0084108813d26be19ac1ad83a300ff3afc1b2406d80da01fc0b18293056205520b1c06d20e604ba0aac20115b101fe010800900da04bc330821104aa01fc0aa8163080a4e3437e8a6280ff04f433582d900fe23dc929874512ae33644b18b8084ab008409786610012056c0b78b3d054641ca108c06d22a604ba036c0210422095403682a9220e31741ca866b0f5a0eec91884fb06990b2e3ae91a90b7a0e82036c0210cd6095403687c3059e0084165815f076e112c1f083f102aa058c83982a3191a4d7c22687192076265431d85b5056a16f49eb890287e34ee45d986c887c31c5412a42cb889611341659072859f084475d806c85971d748d485bd238501b616783e102be01b412a82110e2a0b2c6f9871905a7173c61e8d7d1466265215ac40714e501b6010866b04aa1c54004871900d9095610882550042471409e82a9056a4c2c335836c856b47140048661004204f415482b484ab008433582d30f860954256815502ce102c25f829308fe0fc225fd07305a5102e20583b700120ac425f86b90d76246c460891711d6127c48f44bf8d421b62256c2111d760b4a23fc407221a26e422ed1bb15d9101e50589b287e329dc8868a7285a7008433582d307c304f40af836d86b60db41d1d11113490db68888365a3762b3a1add11114c90b4e169836505261bfc1ad910d13650d9610883e486b71bfc8868be285a70844873813d00121c5c010866f1afa3afc2648a87134a33d455242cf8cd6008212ac0210cde19ac0048254852304f41484211801210540af8d8709d20842161c291004f13a401342b58cd60a46399845d135e09761b88a4884ab2fcc4c78a5715762a2c0138ec480db2654274806c84232a1c0138ebe833f009c5c04183882611845dc894082bf19bc01041459d32455455d8ddd1515) (q (ReplayFast.packedGroup 6 0x49f47c48dcd0afe0d7a158c231045e338c93d8d1c831710346d4842f086e116c1f3846b1bc60d4c163884310b205ec91493771f8905ee6d48de306a62e3c18180ff06fa0cb48b38b9d184903de21c8437040a103422d839f21ae3d746f180f101ee2e3c9149377185e36349218fc302f60d446e640f78afe378c3c0842f08b603fc07b8dcd02f60cb43388673070a1304113896f10ae37fc6178e110ff642aa0bdc42f0caa3b8207bc0ff00be08141f3808f18be0d449898da910ae21545fd87fb111e338c0058235185e086468e405d9d96190c206845b07ce01749148c2f086e10e421793431ab603dc0bd86db0f8a0b5429d8da903160cb41c88de306a615120c5c40d08b60f9c1918dcd0592210c42c8fd3057505ee9a190d70e3501767658643081a017438d843921ae190c7658e8104e6138408c82b10cd205d48048c8880bb10341f387c505aa10bc29d8437087201746e68ea71b260cac1c891f900d2062c3d781fb241e1cc47f586ef1e0e199c158405d8872103416a8da9085e2e3c22d83e71dbe210c77c88590fda1f9c6ad8813191216fc7de817b02e201740278b448fcf3de4139810b1bc63f4c61747e1827623e2249cb911bca03fc24941079bca041c3f0449389261f866f28dcf1faa363a18ad0d51e9a0d2216cc31505b11ad69bc895e80073d2c00186b48f5742dc1a646bd8d7a0a9c36c479d8f5634a4722477f8c2a489a3bad36526451db633c92388de31ae437881be8ed70be436c47338e6624da3b1caad15b63c345604757891e1cf614981be8e6725440ba90090176466449842c58d7206fc2a182c48e471fa47898705960e37bc7f28b028e071ae45d846ff8b8238b237ec62b0b56493237cc67b0d3d1bc671c8c3081d31b1494780e88ddb26ec0a48ade8dcb2b6c0a489b88dbf27640a4896a800300043f3833518ed195621c846f04da10dc32a46c99f7a3f7a361c3bf072a33f487083190152110c3608b5881cb0efc22290e108821b041b2839301c91b0636281ef11b2402c05787508d770d4c64d46a192d6050c49b468983be286a343c1df1e7119866668293141a0d3232dc95304ae269232ac0f10e0225bc96a46338c6610ec320cc8f0d1227044b0862d1d8d18ce387843b0e2218ca150c3c1054118ce3458c8f0b82059476586431c65151e2a384af1ea518be3d587af23f1180e33784c50c1516fe1e181290b7d054e1e181528bff18945084379958e128c571416586f23974558415782ae05947f0900b22da453a150c2a1229d17962698ac08bab17942ea85e5221a17fc4e9849d139d18062fb8aac8bcb17948f789e28bff0a643668a0923ee280a2fbcaed18722b020f8c18903e1179693a91ef1451178e2d88af88bab2ab424e8ac08b7f0b5455a45b580aa0ae229ec53d25a915be197841e8ad711342de45459d160df22a0c75d23261f7412685bc8a7f025c832453b80560f04166919c89f70e5467e44ef83de10b2274cf511dc5136667e82f30ea1135e26c84d689c7391447c44c98b1e2aa225fc39105d512f625e8723194d12f611a823719c9041e08380ff171912e63488f3326e912c686f904e85d7105c17544ad887e10f48f091f50f4a4bfa23fc3190ea202c405683dd012630ec9d4915902c614f439c44078526101a233c3191fe9109e20b80871a3d108639f90ac882b0c6474a911f209d102e18c8c550eda3fd218bc7ab062d095612a8cf08813134c71244079d8607221f9c6bf23e503ae075836716b10fc63438549285d0f9638c899487c70a6476e43e1a4a6183c64a43df8f06217216cc6c305b10f76362854087af105c56e412780c2049a1eac6711af90ef60048ffe874703bc81943a1845e1dd219fc10d067d08b6116868c86db1d446b18093015e413c74a87ad11b207bc870436ba706006400e866906d61eb453490e086d7073c74a854c86cb0c6486593a90ed62ec21add1cd1f7e0cde39f92f284ab013c12a431b8b9e4b7218bccdb0e690bee0778ecc85d709ac23742d987823cfa169c6932122169c3ca42cf885e48c2161c40d06060ffc0e842b18d1638747048e17171e13bc42042af84ce09bc0fb42a986322012151d38300a61d4205fc1db017e075a148c5190c7509ee294873f21b909564b8882f01b60caa108cab7013e2762100caeb15ee3e3c55e41f7a70a058a0fac44d2585074e3ae8a5920c106c64aa852f12a1067e33e8dfe83171afc7074183957a2bac2978af682df0c6448e91a682db189453241638ee21dbc078415f8b82385a0adcab70c6625420acc3050a5240d20aac0db07120d9c99183490af21e520a2c7c10ed22964738412f9ce2035c2cf843f0d1902162cf8e7080ff1894522406d8c4a2b5a035c7bf0f76293a031c9b304b62a3a013c6251349008621e916680130024010802721de0ee403184090f8a0b5455a8ebb20e61114094813d05460abc8ce88b9112622d4758871121121084382873f1afa323c75f87d315c5018e097806300421f0401383b921de10548c388c3169a2afc73b9265005e1b0429d85e50b7d018e010870f025e018c01086690e1601aa031c063027a0804010802721de0ee4097806302de056c52185ff13bd018e0af8027804200240b18027025e0edc3e282d5156a09248c2845501de0dbc031888d084d018e1db819f1569009e0318021004e) (ReplayFast.packedGroup 6 0xe741cf807b0b32055a03dc0c500f609ac20b82ff16ad031603d8417018a0bfc5c485a3019e037c9ca843b0cda1a42062c07b082e2f1406280cd85fe2e4c37082e716d503161268417018a2f1423b807b032e08141c8845b264a21c443988371dd203340ae8ee504620bfc0ec8b3a82bb2e3470d82e505e2369c9168d8a819b065c1f380cd1dca2e3470d82e51692369a066c3e7019a08c416382ff16760ffc5b540cf8b460a82062c07b054a105c83d407b854a09ac20b8197040a0e441ce838b08b601bc12680c5058601ec3f9883702ba098411780cf1a320254837904b0b463854702898703b20ffc6d240cf832e105c135824d058601ec3f9883708b608140ae8261019e08bc3f688771df221ac062806f07220e7c0f88477264a1b6c0ec843b085e1a2c32385390e3a1c8a0f8c06f082e07641f3843b085e1a4c2d18d1707fe100c587932b1b463b7c6e4415d882e09ac1528d57032e105c135824d058601ec3f787fb040a05748a681f105a2169c7c4809317ed0b4613584171abd07c61028197082e09ac12682c300f61fbc3fd815d229a07c46aa8bf70b46024c7c441f184d6105c4c382e71a7d07660ca903f00320f5a0aec41704d63562062c24d00de0a941358417040a0e441ce81d102ba076406280fd01ea04040f88d6d17fe024c10e80b91f12341c2ab85a30b4e35a46b9847705a221b44138879228614d420d871d0e424a146a442d1a8520b9c6a141d985a209ac20b806f03b20e8e31189d685a3065c03d87f3106e105c102845b04c22f5c1178ca7032e01ec3f98837040a116c5eb87ef0ff609ac20b806f03a20934152839d012a08747c4904b0b46337c1688be517ba261c1738bd285a300cc051855b19c10b0e07e81011ab10a9604c859f054309347c441f181fa040465a41878c8e1a2a0abc6730b8d0176004938500060a9468687171456014c150843b270a10340ab8031096618ec6be805c82af0a9421c81971a1a1ae438b870b1a9e37441898a2b055a10ec9c2840d085e0f9c08f818902ae155c211866b0cde332425c857103fe35f431d80f11c2212f47048d1d19c638742bf864908ee14cc0c3882110f9055e0c483c3005a0a946868a2b00a61c5438b8391055a0a8421d9385081a3a7c2e0879d02ae195409d81f107f2259416142a58e2e4e1400480030d724e14206842f0e2a1c2c21d82d10de210e415283c12536358418e875b0a7a15243358669074514f629e807d0caa19bc6be863b1219195634586548a7b1a2c86e853d0d1e19523adcf8913511bc638a870b0d7210bc64b46c98c8a00121d1c3a30de1195664781651c3119065608ac524a62b1a319c6df138918be3858dd114560e441568671167d1056156809c85531ae4696866b0632432c0e78c4f18764dec87084152752102c72383f285471ae45338319037e0aa40db82a2870b11141c24603a58232620b4c01702d117f60908bee8b7f189455b454580ca02442c48808864f0274193453b8e321c5414291150ce615141498493003a016402586710b7e14ec80f82f70c762ddc2fe45bfa3861d6c448800905ee203c2df45fd9afa2a9433e872f155516fe33e8aab139e2ab44e88a028a8b0274934453b821e046411580550e2a124e1428009057111e6339897c88cf43843d681ce886f1d0c53a87d30c923ce21d1d0350746459a200c71714750fee20b910a870b19ac35c9157063234b41ee8c3b06de43849d484671c8e43f21c1c299001227b21afc937060e24f21a9c66d269503e607c917285ab139c5e642cd90ee22aa164c03900ea4d8407e8d428577314c62482bb10ea069c59a42bb98922c8c59242b19d0e45420f5c0db20ad062e7438e5a82f74adc11e818f003200b409a8603098d05ae81b916b0fb9057e260819e820f19bc31e407d8b361df2001c0030e2e000c21d840d0c863b2c02ec71500fa05940af400380ba103400181071b0e18fc0b5931102ea04a421d8ce30cda1a2c70e8511255105ae21d840d020e18fc6c38c891b0e103431f816b0cda40220b5c68b1c3a255c50e81471881041e338866f0cd218ca02dcf2308dd000e21d805d0e220174272840d08b60f9c02d81071b0e18fc5c7816b02ea081421c846b1f7a356c0018ce282d7361c31f8b8f08b6322401a846b1ab64c541588f2d040a402207bd35d126d016e02e84e5081a0f9c21c805b020e361c31f80f71f7a05d4112920e81ef10345c78de3085e10dc22d80f71912100c01a853b11a63d840bd41078cd219c432040ff8f4e18ba02dc42f00ba1394206845b07ce2fec02d8d870c7e2e3c67180f702ea081411280031ab503de5c78de301fe338c07b92b7019a08e403d8e1d0fea07ac2cc85a710b633dc1c1405b881a11bc20083fb059a10bc21c805d081a016c083866f10be05aa083c66908b62e942da86711d0209cc78a81190316041c5df87b0831717f47f78526820f1a2c38e8c8f020d016e20083fb059a10bc21c843700ba1034338845b1d02213c85b805b02d70b846a6405b974a2fec38c82e10cd2405402d81ff1c8a1f843378551191e124a07bcce3171e0f9c95b8c8908f20484777405d8876103422d86431d9601741028439085e03dc38d86db0f8a0b5429d818b057648a43648ab507863c94988816b01120e7417c8fc4857710346ad82b11b522e3c23780fd0722)))) (q (q (ReplayFast.packedGroup 6 0x342169c4f709e236842b28da283031fbc3fd87ed104a04545b581191a7e043c606811b1b3a036c0c08c71041a20f4610800b1af20cb46cd9167050a106c88a8fb11a1d06060c08da90fde1fec1288dad022a2dac0878c0d0066046469f811b1b3a03cc06c82d30b4a368c3078dab0c0602847ce800b065a17da301c2050412343c09588a08bef35e45ca8d9a8b4b09446d684830a122242169cda505a6368c2848da505a616946d142d3830236a43f6886b04a236b408d80d9264a183c36d8dab20561f6c16945a59b4a09446d6811516d6043c60685650f1a1bbc6d085a524da1056365899483030df41288dad022a2dac08c8d3f021e303408d8d9d0b5203cc31183ef097231c40c0841489731fcc41b87ef0ff61fb402f820d107a3084130800b1af20cb41b98d9b172a1a7c1b18da487df08cc1f78daa882b368c1288dad01b20fbc6d58619198e06cc7de437d822a2dac08c8d3f01b212e2128c11516d6043c6068033023234fc07984150bee36ac12891db06fa01d4300c197199606947ac8c7086fb09446d185910bee36ac08d8d9d06aa04545b5805f021e303404581191a7e03cc3f6837d111e08bc687425184a236a42fb8dab082a368408d8d9d06aa04545b5805f021e303401981191a7e141c3008e731b4a16342ae92111a1e0df482d45f784a236a420a811b1b3a0d5408a8b6b00be043c60680330116046469f80f301b2164c1198c8b0fe2147c2fb91db1e1e180608a811901ba03640cb903d199517de5b58d3f0bab3bcc25cc197199606942114251882a368408d8d9d06aa04545b5805f021e3034019808b023234fc07984f7284e1fb41288dab0b2608cc447425181e6046c08a810f181a046469f84151b422dac01984f7284e09443f787fb0fe206ac02f8d9d01ba036c1be8d0f041208bc65c800b014602846458da51b36155c19685910cbe459c6d184250906142473d437d8fde1fec3f684151b42046c6ce8355022a2dac02f810f181a00cc04581191a7e03cc1be888f0462331c09884b90aba3694331892304060814005853d8852366a25cc0a501460cc410291791b350df62c68da50cc63a1a128c7f510b61fbc3fd87f11b3a0d545b5805f1af220f46218f9d066a31c42ae820504120df46d28d0f04a204ac6458c0f0b2636aa20ad3271b46164408d8d9d06aa04545b5805f021e3034019808b023234fc07980d9082a322c3f88f0f1026065c66584239f7a31c220ac1191a7e0364119822f1b56343c32c833c87b713145e88557181231c2138c7171af904ee1388a21002a3e5c09d43c18c062cba168cd25146107de3be81f70ef10aa653382a884bb096c232825d1b5d05be1688a9102de3acc4dc439d936a1d5c68842c78eee08520b7c2c705a22a440b78dbc858f05bc580867315820b1c1ce8aff112a14bc25c439d8ce60b1c560816f1602108c53b8917073a073c3608466873b14a444a42c7858e2bd43388b10858f05bc5808673158216bc1e082c7073a0c1457f84b90a5e3c7c70187288783108c53b82c708290e76168839d084629dc1638ac901390b1e2ea816f1602108c53b8a6713c60b4449f8a9082df0b1c1e0816f13c61c4c7b78af487830f6c1e0416f82de108c53b891725fa1b0c1498fcb149d0f6e38a8af5155a05bc2118a770c621284004853d07b64bf229ed08b0e5d05be57f816f160619c456d86730cda2b048d08aec82df05bc57a86730cda1c4c300416f801228a42118a770a7a111452786730cda05bc4d189e28a7b2bfc3388adb0ce619b45608b1115da3c7c93c85d10d2e393225ec7ad084a231222ecf310526117c9a7901c88470b1c798901d0526108c1b88305065e0d1c4f1442385a20e7622f8a9085a311742118a770862245c21982d10bee43242de8ac10b722ab425e89b9073a293c21a8b030f7227bc803853d15d917de2118a77073a293c21a8b030f7246f225ec45d0ce22b6c0048a291fae1c6438a895b155a2bd431a84a124c10c461888348897319b4576445d884629dc1688431086a2c0c25c8af5097a11722eac673158112f618c87028973108c53b843508620b4425c8319071634145d844b9884629dc21a8b0308bb0e7452787b90971108e25e895b001228a422e842315da19c45f38ada897b12f422ec9b908ba108e211853d8cd22b6a211c2c70cda108a25ec4bf05a1108e2f484bc85a314f4168866f15810b462ea82d1084616ac2fb4423884612742fbcaad0e321752211c9e3084647b44dc45d58a7a108c4dc89e3073a293c58086551582027c2d7800914520ea4348895b0bee105c57a908b07a204f42ea8567010e18e424788968bef1c5c2fb46918286095c10a45f78caa2ab429e86690bed1956337853d858e2b6c21184bd8dca444225cceff0f9d108e338867308462bd438b8762866f19ec6cf83370f99108e4f1800914520e744d18a4e87871cfc65f8e40878319c456d439d88763d04581438b85260ba61c8834685a31c5457a42c7801228a2161c7b70e862b9a152c7bd0f6a2952150c97d029229120f8c66326050766105803b02460234032859106aa034c4038efd0ff6079c05186470aae15320aec5992569055e0e38607251100060008b68819f006c99c408f811e416203dc2ff00f613940ab85a3272e033a0abc417073e01ec27282e9053a0316338863a80f7) (q (ReplayFast.packedGroup 6 0x30340888b6b007a1ea43d7811b022a369c079855f0baa343c2748c172336082c196833518e235e4096805507020ef423886cb24dd13a606c80db01ba42dc606811116d603548b88d9d007a1eb43d4819700d2331c0cd8c711d0e13a419a8d790cda3a4a274c1151b4e157c27445d581b2036c06e90b7181a04546d3855f01aa45c46ce811116d6105444c87f910ee175474344958c8e125220ac03d0f5a1ea43d780db065a0cc420a4601847617563238663092b22ac6d244158856366a1dbc11b1ebd05ce01e81730222105469f4173832e00f406c80db16d618040cd8c71025a015c303817302ee09b41dc83b7089d124e1028423801205e220ac19918e2055e004812d02ad03e623d850309b500f601e8da901f230340858251882a34fa07cc25116d600f46d480d90846124c6d0860301aa037407c80db092a34fc8b88d9d04a22dac01e8da9023604546d38ef323361fb43fb832d066a0cc443b888b1af2366c7e690c51b5a1c743988fa51b49124e30180d501ba03e406d84951a7e45c46ce825116d6046c2ea84932335108e0cb81a30352108a2eac25116d600f46d48197034606a42ea8c708c0703e408a8da70ab636942af939f1b41175606c8fbc892b00f46d48415822a0fbe34e8da68747180c6384251807a36a408a8da70222076634e8d3e807b03e431a8da30caa30341d1803d1b42149408a8da70abe044c6ce811b03b236b47c188850ff609420ecc1bb007e04546d3855f08e6046c32381d91a1e198c6d288ab10f6219424a84150951076608a8da70abe044469f811b01e608241d08989023e048c2f48c71178a01249c8403d8746044469f81131b3a1954606808b022a369c31a8da30b06019407c80f301ba013428d803d0aae156c6d2847d266207c426186471a1e181c1178c71198a076477e8dad01a617dc93f403d8746146c0898d9d0caa303408a8da70c6a368c08d83ef1af2310c401888b1f0600f46d643ef8746146c07c811b092a1b5c4ca43a38caa18d46d180f9023a0e8a130c519156104766068b6b0066045412785d5023a18043fe883510f60dc408a8da701e63a1c32383ef0ab636943318d0f041208bc22f826087df03cc06c8c0901463eec1f7465581f2046c084810b16d634fc3008f5f01f218d46d18109021618040638da10fda1fd442d8655021634fc0868d9d022a369c08d80f30a322ac432c8dad0d06369438a8b9e8d070d5403290b904a631fa32cc7db0929195643580f90c6a04240858601018e36840868d9d16d604546d38da30f021e0c6d6851920561b6c3748f6b0bf643dc6d240c7821a36740848b6b022a369c6d18583023603cc01c90a900ea1b6c3fb87f11116031c3c08783205636b2063c1151b4e042c69f810d1b3a160c032811b01e64c246d283e91a1e023411780c922e636b40638d9a8c0334fc3008b6a8c6b03e406e850d26da40da07cc1151b4e03746d586971b5203e46d1850d01a213849e38e7881f3036406d80dd022a369c6d5869b1a7e42dc606811116d600cc08b8d9d023618d46d286550b5e03e46d6835524b2369c2af8da11b3a124e1968335066235e46cd80590925195631a8da501b2036c06e81151b4e1a6c69f90b7181a022c0888b6b00be045c6ce8585023619541968335066235e46cd8b95218a36b438e83550f06205c63a86830eaa222232ac0d901b6037408a8da70d3634fc85b8c0d02222dac274c11b09d2226231ac1151b4e1a6c69f81171b3a036406d80dd216e30340888b6b0b0a11dc2ad863523721fe443b86790a6518d608a8da70ab6046c06d832d066a0cc46bc8d9b218a1c7429a855510f503e608b8d9d02222dac0458065022a369c2c2811b01e6037406c85570abe17dc6d08d9b08fa0d442a7871d01f2213479088510fe2201c9068ef3046e331c0cb93d51a1d03e6198835100ca0c2c88e827d1af2482c2aa80f9046e08e46878131198d17de2ab855f190e11f46d045d580de093c08d80d90fe21752249c6d7092515563f88ee2823704546d380dd09ca046c6d484f309da368480c8da287df31c43018da48237046c27280d1023603746d683ef216a36821f7c5551b5604546d384f507de2daa2aac1151b4e161c08d84e501e6037406c8b531ce636846d284db09ea02442ac802d003a2dac8938113021248bc69f8d9d181a331c128835500c208c4781411b89ca04546d380f3194a368c0898109022201942c184e71b3a303469f8da10116046c3fd803d1b5a0d54244c80705a708bc11881819a1e2fd4663403d8226367403281151b4e160c0888d3f0212303408d87f910ee3cbc02682d3091236ac01e8da51f76191c5a0403d822636740888d3f0212303423e80c71b3600f40c044b9837a331a244c1151b4e0fbe088837d8d3634fa063c73112fe1224374921a807b00f4797808b022a369c06e8351223a4844063871d1a1e36ac331855485a704546d380dd0aae156c6d2847d190e153c2628d9b0e3a1b5c88e8d788237013412885570ab6369423e811b0986181c63842519886060617c8d7882370f6c41e86d71af104560878115181a2dac1be905b06fa09446d6811516d6046469f810f181a046c6ce85a901e61fbc3fd818107de0b4c25c8c7116d60b4c6d480330aca476c02b878d1792155c62180a51af20cb419886d70b4b124c6cd456589ca) (ReplayFast.packedGroup 6 0x331c11e80330aae156c1db84c4806700cc9e987ef0ff603ec7d480a280d316a40638d3f032e00f427281c316d6329418184f908f63fb46d485fb0c0e31c40cd8cc7021a046a025cc0d01f6065c01e855f0096139427384f51b462dac17c808905fe35e400e8d9d066a310c44888011b5a216c1aa93e6809730342af803f091e16a4025813700d2036404c8da50afa11d425380090bd2009400b8197118e05dc0a38c7081b32dac2af80fb018e34fc06c82890fde1fdc3fd888b113216cc196878120d501a60258b6b181a21a4034413780962dac6ce8c0d0aaa157c3fe887b110e22646218f83065a0cc46bc8dad1b360a145ca8369064a369438e93f8823739e426f404b981a04dc00e804b023635e20abc6f7198d046e2af803f032e046c17f8d9d18861ff4401886511163e0c6d688911b4618b44878da90bd218f209bc197007a022408dc5250c5a36a206cc5870b0a36b48e58daa818f065c01e80c716d6036466381a1033236a4638804901e5044e2af898881b3031c5b58197007a036463881a7022636a208ac03d0227425400c80f38a4a022206cc129032e031c5b58049001205c43389310818f06ac6d481a518e2065c06340d5801205d2063c6050c7d02ae004817680d31fdc771403d80d236ac01e8d3f022a01de34d8da6807b01a46d5803d01ba036406d90b7022e30346ce80ab18e2031c4148077065a0cc420a8d9b1a1e08dc14683230416048c8004077818e1ff406c80db01ba42dc606811116d600cc03b81151b4e03cc84b91b9014a36846d28557242d031e0558c7101b2036c06e90b7181a04445b5803d02361fc4779819b0352331c0868da8815701dc0348dab0476343c11b803d01560a1c06c80db01ba42dc606808b02222dac01981171b3a04546d380691b56161408d8ee317421fbc1aa83510ff636b46cd897f084a0c8c398832d23723692055c0d901b6037485b8c0d011604445b58033022e367408a8da700d236ac2c2811b01e635e47718ba1066a1fbc1aa83510ff636b46cd91b9014a17dc6d240778c8e01dc0558d0f018e3034104820b1a7e31c4088811701aa015418140d5807a191c03b80ab1a1e031c606820b18e204b43348492818f01a401e87af0c8e02ac33586690cce343c03b820501aa042c69f820718e204b40279347275a0f641dc91830776152c12a40ab807a01dc10281fa80ef04546d380691b5600f408d8077181a02ac69f811116d61a5c6d480c7021a331c09b93350226343a09bc5551051044e08b8d9d02222dac01e811b03f6105410b8c11033631c2086c1330ded031e0348dab007a08dc11c8d0f198e0ff488c40ab822a369c03480818d3636aa03bc1151b4e01a46d5810b06f901a601e811b022a0e0469f80f900ee36840558b6b00d20b243f68825026e343c0868e87022630341c08d3f026e343c1038c71009e00f409680771b4202ac03480c7023604545b582c90fda21dc0408da701aa191c4558da50906460c33493ac826f01dc6d0811b022a0e04055806916d60b243f68877010200f46d380d9026e07f46078494822701dc6d0811b022a0e04055806916d60b243f68877010234fc01e8da701b208241d18d0f1b4a04dc0fe81098c8e22aa055c081070234fc01e80d9021230340558209041a343c6388137213e07f4024866902f102ae03b8da1022a369c0848c0d0abe044c6ce8081007a0e0469f80f9023630cc3fc8803104a222c7c18dad0c3a07ec0dd8cc711da343a040c0771b42046c08a8da7040a02040558d0f040a01dc6d0803d070234fc07c811b022a2dac03482c90fda2094086ce870c8e18740f38125198d02ae10280771b4200f41c08d3f01f21eb43d487af023604546d380f301b6055c5b5806900be0b2460b87f1181a043406380a90156367421592071b3636942c0917282af081403b8da1023604546d38081822604246ce8c0d0abe30cc401888b1f0605ca03bc03d070234fc07c81151b4e03cc03b8b6b022604240268d9d181a022c1288da916a6368c0328583077a02040ab8c71045600ec20a80a10ff2223c1aa8173978a36b2040c3811a7e01dc5b5804d021230341288da9077a146c01e811b0c3a331c0b9808112510ef601e80d9040a08241068d0f18e2427c3038cd484a30e0412843b788fa369207cc2310c3a331a03bc0dd077a331c03b8da90c2603e46d143a3841a0e8a08ecbc11a1d01de1c08d3f077a331c118806f00d2017c01e81151b4e03cc5a98da30b0604740868d9d076e1fc48b98d9b051a11c4048808d1b4a343c09b807688e301bc1c08d3f16a6368c08e810d1b3a017c1de8cc7046204546d3858300d20edc3f880c91fd636b21dec61d007901a61c0803d0f5a1ea406c819700d2332a1c0c03d0f5a1ea406c811116d611c46d08381032e01a466381a3033631c430385190c790e062388da101aa037406d91711b3a036485b8c0d02222dac01e87a90f5e046c08a8da71de61fb479783bd0aae156c6d2847d03e21244687871d09d230441058c71025a015c0188381051a35e488e8d9a89d300f406d80d5065a0cd41988d791b360a1c02c8c3b06450ef608d8ef30fde1fec019803d0f521ebc07980db01aa466c62180a3065a0cc420a8d79040a366c687828700b20ef4191820b187612cc1dc902718e111c606a80dd01b645c46ce80d9216e))) (q (ReplayFast.packedGroup 6 0xfc638820b007a08dc6d5859f2392308c02b41e98ab6369404c855f1b4211f42ab80fb007e31c4687820b024600ec019803d0b5608ec5b580750fda1fbc4128eeb188a053414381b91b5217b434b8dab0c9a163c24881e9069e1c741d58f311fb2107a143c23d007a3e9c139825584f204de21d866d026d08ee11e81b5033a3ae2111c03f18e2083401d8033198e04841118815029e08ec2ab8c090ff2189443b8da90a423d3c7dd8da31c9e1c3c98e423b998e088c40a803f18e20484106824f006608ec6d090111b52148410f423b998e00fc72a932703aa368c47192e0843f00f480f821e844700fc638803d0ffa30242ab855d1b42145c27f821fa2a24b8a10ec5570a5215a42b68da1181a087c68793db0439087e01f8c71024638f41d0421d843a091c331833c843b368c06a8daa838b165401e851f0b8506be01f8c71040e048c0198da9035e40445b581c51b41071e6048c0c819300f478480c906c23672064c03f18e2048c117882903ce191c01e8f0906de36b41b381c71b5203246d184830a0e3a4489c86bf20f90326117808d00ca164406441c78b2a1a643468daa838b11f4026851718e506be01f8c710d3a369c07e869911ce36ac6d08ccf0d1e368c32384f11781069e117803f18e2048c66381a716d603f448a88e7105236840f381ad8c8e1a3a0d3ccc70c264f6c6d140d58c32031c93d8cc6818f183c30c84b91b5102ae2868e72807300e4a1340698c2636a202bcd9b00163672024cdad06aa367201fc0330476139402b80ab1b420124063820501aa155c2b68c0d007e01a4094cef301ea41a206ac0c7040a015c024859504761394019803d0b8e035460685230f262dac6ce8c11065a0cd41988d790a76366a06ad01b00ad031e0248057007a031c2b6882e818f08ec063812916d6021c06a41298476015c2848da309ca30340198ef30a3e36a43078dab0fea216c3f787fb00de01242ca80c7007a04a46bc81790b8e155c8cd8c43065a36ec6ce8f7d06860904125800925ce05d20bcc7810f261e346ce8dad06aa20fa094c23b00ae00cc0248595018e00f402a84e500121c5c38c81790b8e00ac2ab82b9065a466a024c0570476066406381a700922dac0558da11b4a11d402b823b09ca00cc2848da30b1204a46068ef30aba1fb430788771b5614cc2cc824b212504a66d2823b00ae14246d185890156368401e80c7034e01245b5803900be024427280930252088c10e8d3f1a1e03f4a138699045e1fb46d5888f0b32092c1a780f08253013c06381a70252108a0d3c0570476331c28f8509038a36a2092cb6b006601e2055c0570a2a08ea02bc0c71b4e04946d481a71b42015c34e8d3f035e04a40d680aa838b184c6d141c18a0636820d7ccc7034e36840928da90476184c2818da2834f04946d48da7035604946d480c7035e34fc0d381c11b0d069e01e80c70476049424781af1a7e2ff466382411b52369c0198b6b0a4e09549b085a304e61fb440e88770c02343c77d83e71a66069a0d7c12503470fbc6d44049825201240d780aa824b08ec09281a28213168c1f482471b4a042434641258476146409241b3807a03248258dac824b0a1c0d98cc7038a34fc6d381c716d618646d580331b4200e49b084730fda1fbc40e8125043e343a092c61b00be02340928f910fc60ecc1f542879b4e08ec144828d00660da46d08205050d0da628c823a851b031c06a42898a4a2daa12ac033040a088c12a42878452095660b8c0c847708ec063863a84a30f6459b423b818e35f46d442178aae407a0fdc60f1b5506ee2a293251f761d243238b411b5906a6308902d1b55031e0638da70c0a36a40d48da30cd206920d5c6971b5506a63028da9018e369c3098cc717fa07620d3ccff04823e7c078843d04ed069634e86971a7e3a5c6d541a38a1a368a0d0d3610ab211d492a87ee818f00f433780c7203e45446d18dab02ce186466381b30c85059e6d581619b46183c6d440c78c1236840638da508ea19bc2f48033007a139428f8da90342059c0b0882f181a00fc2ae84a710d21fdc7798b6b0a163a340cd8da2834318240638da51b4219bc019901b181a15744a8419b8c26331a063c66f007a16542e180c70333147c6d4413780661a2c4ab8daa818f19bc2ca86691cae368c3098cc70c1e3a0c6d540698a462daa019c0c71a7e04dc5b580690066369c0638d3f032e00f40cc82731ca608f46d58cc70336141c0b9419b826e2dac0638d3f007a065c0cc8273047a331c0cd8c7104ea007c986419d8012000c0c941998066369c0cb851f27b104de0198da7032e04dc0bbc5210c8504de0198da70a4636a40198da7018e34fc0cb803d25a202246388019033a4ecc663411ba0fe0222019c033018e34fc0cb803d04e6031c11f8d3e806700cc063804b844e34fa019c04b1b42046c01980ed026e2dac0d190b50236331c0638d3f0066090497141738c32368a09bc04b026e3682019c033018e34fc0cb846b1a8d046e0258da1018e34fc0cb8bfd18e204dc5b581a90236190c6d44137832e00f40e1411b818e34fc5fe8c71009636840d485191b5100ce0258da1032e00f40e1803281b303ec7a480a28067031c69f8b6b006601a66d481a303522ff463840338096368418186d700b22dac0348009181a031c69f8197007a14644bd8c710336) (q (ReplayFast.packedGroup 6 0x36a4019803d273e368402580bb01724a74102801d16d64044473854d102203043239028809700fc638939f1b42010c2cf80111a1e048c0468057181a36a4019803d065a012c00e804700a215342488b6b1af2191c38e805f09ee2f0469f858f069e0c4c6cd8281061621343f887e526c211cc06c8da680974e7c6d08057181a00f405b8205009600fc6388da90022343c09180332022205434e8da70192092c0d3401180ae30346d48099007a028c6d3814d1b56167c331824701e248641a78da109e600441028c0f003202dc05a8557065a412c1b08dad1b3a161c1ef40118146369c6d48057181a05346d5859f0cc648646d084f3007e31c42f88043048e00f404c80f10066044c66381212022204440d8f2f10d2184c6d18e571db6155c25380110236423c10c81d882371c741a7841b063e0c3c6cd411380ae30340a68dab1246086469f80a3034503d634b8da88147197401e8057181a03d46d5856d1b52395c05140f58ada0264331824703e216ec016801d0d8a114c05c90cb02c63cca02bc14d1b5606ac02b8d3f029a36ac01f8c71041a003c6d481a70496032440a81ae80af36a404c803f18e200cc08d8b6b01ea06046d184f11de6044c687820b11ce015c00781ad1b41044e29481131b56198c7338529022636ac6d481811b46003c102892303350606294811b022636ac5b5818103570fa46874181890600fc638820b071e0a4208dc11b0906394408d859d1b5200fc638800f040a082c6878e61198e18449b78daa8237368c6d48181033600f411e81b5023506062918da31b52003c1028e610335053629481139b52369408986971b4d047601f8c71047a090c08e8d3e822736a430780d98436368a051c60f1b4500ee9938da2801f044c6ce80d916d6003c01d8059007e31c405181231a1e048466380330dae0534608832d066216920a6cb6b00b202546d384e5194a13e423d8fed1b52137c93d91190bf60d02089c2f3007700ec06cc03f18e2028c0908cc7001e369c01e81c3037a06d40ec8da8807700ec5b58033108900ee1468b6b007e31c40518121198e048c6878243023e369c07d803b013600cc01e8dbb1efa01cc3f787fb229a36942ce859f1b4636ac34d860f1a7e1bdc6d440a3801e03646d3803f18e200ec04d8033007a044c6d481810356028c5b581291de630442ab87ef065a3bac0a7814d0bd20f2c0e58d79051a36ec14c835d074a07a44ac81e5136507a638b816483971b5c7ca40a3801e06041b4800f022636a40c0803f18e200ec0198da30146155c0f4814f102220940fd847d007e31c40f893310922343c3238cc5039634fa0f4c0a30aae003c026818108fa17a428e84c28147369c0898da901f600fc638803b0066028c3fe88150c4a053a0d5c4ed071e368a0c0c1131b4e03ec01f8c71007600cc6d2855b01461ff440a814f0c4a36a2089cda701f600fc638803b0066044c5b581811b4a3f748a6418182262dac00780d91b4e00fc638803b00660cf465281290b5e0982089c623001e123c6d3803f18e200cc01e851b1cbe070c69f81bd198e04246d185830226369404c80d91b4e1a6c6d5859f07d2343c0b385ab0b5e2ac20b3c061007e31c401d803d24220d3c95a41138ab62d6c30b85f28213003c72f8d3f1b4e2d4c040400f81b2369c01f8c710076026c0198da1182e30cc5b587fd0ff2205440f8877001e139427384f31b4636a408980d11ce6053c0a68dad1b4a15f42f78fa50e3e1bd40e681bd1a7e331c7ba8bac801f369c6d08c330ff221dc3fe88150066305c5b5855f007e31c401d809b02ce36a400785e9022605340c08da30a1e39cc31e8da50afa073445589930cf208ac0848daa830330cc3fe886510de1fe42af808b00ca11cc17184a90fbe0a5c8864113807e31c409081230301003e61987fd102a03ec01d8113001e053a0b3cc330ffa205407d85f12022003c08940d99b4e03ec01f8c71007600cc0f48da901b2368427985f11866044c3fe800f058103660f48da90f02369c01f8c710076059c23d81ab1b4a156c2c080d909ca1c3c34b84dd1b5506ae0f48da91b4e06ac0f48da91b4e0ae40ec43698a0a39ca15cc167071e11ec1488b6b0a0a1c3c87f4291813200fc638803b00663bcc09485571cae07c432380571a1d059e0f48da90f02369c01f8c710076368c276858301b2156c6d2939f02cd07a60f48da701f600fc638803b0522368c2878e731b4a156c05187f910ee0ae472f8b53010234fa15cc50f1ce636946d38da11156191c15c83438cf236aa15cc5a3201d0a463c08da7007e31c401d8583052236842af84e701b10a466d381e9007e31c4019803d1cbe070c69f81bd198e048415c8da50ab62d6c2f48290857300fc63881e9007a070c0de8cc70242397c69f851b009a00ec019847d0e2a0f6c26387fd0bd20b020f4cda7007e31c401d803316d6305c6d082b91de604a43f685570ab620946d28099067a368c0f48dab07d24cc46878647198a015c69f41e98d36186469f8cc70dee04c40f4433d8a0239ca15ccda700662dac60b8da109ca329484186f30dd611ec31d86430bf613343d8428d96d635e401990a51b390a262b481c480af00fc638820b02461fb43f788250ff6015c0f34287807e31c4687820b16d603d40198da1182e239c6d38da90b2a08ee28f8fc080af) (ReplayFast.packedGroup 6 0x16246d185811b4e16346d6850b01a1020e01f8c711b5217c412780111b4a00cc66381d5024248a4040cc0d007315745ad400d80be13dc07e8ed90071002e02b8da91b56093c0088da5007e31c401e824d0102166489d8d9b0016368402185f108ea00345b581db00be13dc07e80390fda1fbc3f888771072129c2ae8c0d0126412c6d6808f182608bc11886471a1e331c1018131257a419a006c03f18e2015c6d4800b1b4217c46d580111b4a00cc01e800d1b5a2c348258c0d012a15745ad81231a1d003601f8c71001636840218dab049a00f404085992276366c12780111b4a0d64006904d012a024c687822b0d5e3034451855d242100360088da51b361c846d0803d1b3a148c17c8d79223a214c44080830aae170a005cdab0102002c5b58517049a00f42cc913b1b36004417c82ff1af236740068dad0f1a0dbc3ed877b208a40aa006c103050200446d2803f18e200f4390884b18f21e047d58c0c8017020402b8da9001613c401d400b81fa00fc63880351b56093401e80810b3244ec6cd80571b52509c3f787fb001a303410680a1001636ec1798d9c801b1fbc77587ed1e5e00fc6388035049a00f42cc913b1b3600446d2803301263f6c5cc904b02ba413419682051b5a47641a78d9d244a0c3488e800d1fed02060d180579b5600446d28091007e31c401980571b4601942c48081014603146d380d9194a041460682d324520bfc0de8d9d198e04845868dad06aa1e0c78287bf09a61f448d840c5814636ac04080111b4a015c6d1858900ca024401f8c71007a16642e185c90aae03148ed82d30f261e346ce8dad02060d5440387fb181203362bc8c0c818b36ac2cc8081007a4a4a051cdab010200fc6388033007a028c0628b6b006a03f403a87ef0ff603342cc85c30aae15dc0e340cd806600fc6388dab018a2dac01a80fd00ea1fdc44587ed0fe2028c02b8da31b4e0364606805301e6331c118824d019903ce6d580a301b2303402980931b4e015c6d180111b4a162423b8033007e31c40628b6b006a03f403a87ed10d613543dd87f711161fc403286230122092c066822f01f2343c098911908061204018827d25ea1f7a066c093002236942c4847710d613540328091007a223c1a781b301e236742d38dad011e1d246cd80f30b65031606680d9181a0204051803d0af6031485940d9807e31c4106800e819b00f405181c3037a331c04080111b4a015c6d18589049e00fc63885990b86155c2bb8c0d041a088c0b381dd045622c2051c0810022369402b8da308ee16246d080d909aa03ec05180fd0206367414f80cc814703ec0088da500ae368c2c484770102368405187ef007e31c40218065012200cc01e807516d60b4c403834f0212024c0ae4109807a03ec2cc8033007e31c46d080430022369402b8da30b1211dc04080a30fde01d45b5806501220b4c403834f0212331c2e18557181a083411186731162059a084c24b037a3c4207dc0111b4a015c6d1858908ee02046d080a3110a1fbc06c84d500ca093c04880331b4e0b24082855926122dac24487810db600fc6388043002236941a787491b5a169c3bc877d0e3a2654365922281b302040088da500ae368c23b858910da028e41c8879007e31c402180111b4a00f40608da70b32170c2ab80a30a65030641c88790ab222ac051c4a90c8e1b2c4ca868a8103146428f8da109ca00446d280571b4611dc2c480331b4e04142ac852516d64d8485487ed0fee1fc44358877111622ac29a82d50c8e1d046d685a7045a06ea02bc24f0a1a4a542d184db003a00f401f804b0c76190c33486711d0a1a3405b81d1048e303435781088097168c28385c90e1e40da008c03f18e2004402b8d3f01023034106800f2816020460680571a7e00fc638820d001e012c6d08043002200cc0e28557043a2dac8ed8128810315cc02b8d3f0146369c060859f0101030606c8b6b12ca0304336900e81b3028c6d3804b1b42030433b80571a7e00fc638852900664d843f6882507d2343c091822f040e38ec0f340c180ae34fc05180811b4d02ae08a8cc68147071400840578022015c60680a30b2a15b411d40a38022369c05180ab1b45028e019804b1b4203045b593610fee222c3f6886b0fe2040402f8057181a004401e82e301b2331c37b81b9014608f40c980191a1e023407d82371b56167c2c7844b1f3d03ee2c1804b1b42026401e8809069e03c42d08dad011e1d241aa8d9b05aa3674079c55722f503662c18033009636840608b6b26c21fc4080805f007a18646d583e90b1e343c1a7808d046a2022064c03f18e2047c09081568183015c6068011007a011c0e680f280af012c008803f18e2015c687820b001e02d406084e51ce6476a060c03f0022012c63880571a1e082c00780b516d6368402180330252155c14340b5839a05da02bc0110146331c3718dab00ae02d40b940bb96d60bfc6ce40b5a816004202bc0110146331c3718dab047200fc63880610116012c6d08043007a369c07d86190b0a368c2ce8e73002a1394287834f1db20492025c011007e31c40258c0d067a368c02b800f041a082c69f8d0f0146331c30c86e31b55028e09886f680af0a24008404b80221464029803d0ae202dc23e867109850046008814d1b55004602b8c0d0ae6167c01f8c710022343c0918057181a))))) (q (q (q (ReplayFast.packedGroup 6 0x369423a855d007e31c42f88043007212ac090800b1a7e00cc14b8151004a206201cc00b1a7e219c012c85b0c2236ac0bc8fb6801b002c69f800d047a368c01e8039004a36a43078dab04ee01246d38e67212219a4013843b001634fc11e803f18e200f40ca91190032343c335820b016e3032024cda3004a36a4006800b1a7e00e47308b6b09e200fc6388035007a183c6d580111b4a00cc02b81011b4201d43f787fb00924464687914b00c901266d180251b5200340058d3f007239845b584f1006600fc6388035020201d43f687ef0ff621dc3078dab00ae368401e823d04e6062402480659dda3032024c00b1a7e003411e8da30022369401f8c712296156c687932f1f75009601c800b1a7e003411e803f007a1bdc0dc8025026a04cc0ce813a8073002c69f800d047a00e40dc8193001634fc01e825480770f546d44039801634fc006823d007209ac09b81928073368c6d4860f1b5608140058d3f00723034007866d1ccd00e60058d3f1b4636a43078c291b5500366d1800b1a7e00f4663800d0c32184c6d58da9039a394c10280390a4a48a201cc00b1a7e303405a800e801b01945b5800d198e00446d28da30b12002c69f86190c2636ac6d482410072139465284d31f6e399c84887810c8e1f2439680491f7636b4243887e8073002c69f8241007e31c401a80111b4a368c23b8589006600e46d3810100ea1fb43fb886b10ee222c9928fbb0a6a00ec2d940399b46002c69f80111b4a00cc73380390c8e15dc7dd8c0d10f61fc47794065807e31c45b58035001a331c0088da51b46002c69f80331b42476c30c8dab00ae369c73386471f7621ec3f8807880af002c69f8241002236942c4803326c204043f687f7215221dc4458fa511564c2401dc7410c8e3aa46d64039807a147c8a8400d998e00446d28da3001634fc01e8557001a369c01c8da10aba3034049803b0c3236ac2cc8f8b0b8e39941a9838c8077002c69f80471cda01a201cccc7001a369c2ab8da300d2144c10f400d8aae00446d2800b1a7e156c2ac8c0d1b42089c34a400b801601dc00582330022369401f8c71006600ec6d0804300ae003401c84e50a42141c5b58da301fa01d43f885448073002c33c803900ae00446d2803b1b4211d401f8c710086002c2c582330066020c60680811b4601bc2a280650fe221e4299849b00ea01f45b54081807a0202041c4750aba30245bc8532810315e480f406580ae00446d2800b0b1608cc048806500de201a01cc03f18e200ec6d08043001600446d280330072343c09182070c9202840a7403980ae00446d2803b1b4211d401f8c710086002c2c58233012200f401c85c10b92155c2cb8da300ca01bc4048865094e03548ed406f81fa040c05d4039807636840088da5007e31c4019806f048634f4663812100720332037c00d007601bc31d8da10022369401f8c71006600f433481fd0cde006408f80b7010101be041867100dd020e02b803f18e200ec6d0804300223694005858b046602440198b6b01fa3c3a037c1dd001a00ec6d080111b4a00cc03785b7044230342ae8223037a2532037c03d206100360088da5012200ec6d0800b0b1608cc02b8da9001a2dac0378da9007e31c40088da5001600ec6d080a31a1e02442c5823300ae00345b580830486183c88c8da30b2e40842708485224a2b9485083f68147048c1038649178602865d18cc480af00ec6d0800b0cee00446d2803f18e200f41a7805716d601bc03e8da30b2e4084014848501e202846d48083244e17c41218d0f0cce192456740a180ae2dac005806f007a01f46d19021069e165c01480f10142091468740a180ae2dac005806f007a01f46d19021003a02240de8cc70022369401d8da108ea00fc6388207275621f44ba8557043d01f6005860f0c32031c0558da880df142c290816080af002c02b85091b46183c0cc405780de00ec008805723b6165c27086ef0de636b48568bb506b225fc6cd4057807601bc050834f007e3684005824f007a015c6d18597204200a407880a303a2041c2e140578066030c1a780111b4a162c01e90a90c321b6c66380571b3a028c062859b0f2201f40fb8994818b36b43a480491561028e0088da5048644d408e40a180161a646d44057807a0d441aa8d9b1b5a025c7da40498f261e34024403b801602840088da50016162c1198091007e31c4019803b16d600d407e80a31a1e090c02b864704063c3c04a803d069e03c42cd8dad06b214f202bd3271b46015c01d8b6b0146343c121809501fa00fc638803509ca00446d2800b0b1608cc0488033007a204c78787ed069e21dc0788fbb0b36155c6d685c106aa1e4c6ce40a396d600fc63880111b4a346c005403b801639540de8da90c1e00ea02bc0571b52028c6878095018a090c06893cb16d503460088da50016162c01f8c71006600f402f803501fa01d43f6886b10ee0d8c1a780f10b36165c6d68da308ee4c9433c874d0a710316050800a8147015c6d4800b0022369401f8c710c922f045b58e55037a028666386190075015e34c800b802236946d5800b0b1216046d18da700ae333c6d040579b56015c0088da5001616246d1858d1b5a15946d4803f18e202845b58035284e1fbc41c857f007a17c423a84a70aba14ac6068bc10126343c123836f01e102860088da50016) (q (ReplayFast.packedGroup 6 0x19cc08f41258e16256208fc11f024719bc4a9411f9262002449c811f12b22dbc49b8121880e344208fc009127205241ce411d8e2a257a08dc66912a6116c00489391b0e18fc336893104ea05d466b41058e1605ba06fc95112b2037c7d1895281bf257402fc66900bd033e5048977013e2712061c2a305260f341d3866f004b009444e40978632438432e91bd0e71024687083c708920192046c0c3039d022e74a83190961022604489090bae0234048865281130024044866d11750226467808d011619a4866890080b7487c13f40598c860aea006c1970e32190c3878719032e000402d87150866435c217839f001a09cc7409343012e042c3378089202e4c6465e818d00b205c495b40898e321dfc3348b8b0a9a0a7458d8a98801b1c6438a86710ce6003202dc4330862435c08c82731af619c42dc87150b7a18f4006c4c11b0e067a000c1970e323b2c0cb808900b6041438c805b032e0004001864302d24c52000c1970112000402d805d0e32025c0cb800302d2003202dc197000202241cf8719012e11bc02d811923263b5204bc17520121b22044d0d704ca3d74000839f01124dcc25687010e32339c3ca91c909161ce2044c71921ae000433882050e3a0e7c22d81970c7a361c1138de3185e21246e68097000500061cf845b0f02065c38a87190002435c04480cf07ce00346be8645256e378c5c783ff00160c0c62f8dcd050a48c2006c1970006190c0bd80df001a4ada067d373032e000486b8089019e4adc11e819c819f065c4db40898e1e1c540448225073e033c0ba8cbd246219bc08985b4820b000c00b9040811310ec11f870f073e08947e881750f2a45d402d4001a1ae065c0888f5b05f21c640cb922924860444044801b065200740e18e7f02361c5491a82ed073e153c082811d000227144e989e10d4212746414001982a00040a191ae823b26ec4b5938f130504169149243073e116c1028fc10209046e0cb82f90e3248a4176839f08b6435c08d820527b219c46c38fc4823703b49a141058ce24f64082411592723d1449e40e3812e026407080e3208d044e1cc877524d5043634489f482133cc449c4107a01246d2082d29d1636056c7e24005a0120012080cf311279014e2638053069903fe13593a281fb19fc7d740fb85fe0bf440740f9801228c207ac71102dd03ce79c82071e8903ae33f8c7c81b3002420c40d58e8247548f78ee70f0a173c2eb911719250346154807d886a01f2050c45f08c20dec0504025a70a0092066c5df0a8d03260968250818f0dbc0aa40c58d8a135a061c6bf0809030636e83ea817f23541828e36817746440b740b59fca05ba055ca891565028e7598a7e81430ea43958eb71f963a942c982332505023e8fb849d0d520d6a041c44d1ef502066a8847e80fb19cc1c2407987120c4203bc29906ee0cec1e9820d116501d62c78e70804b0094151407399a6119454a406f926e27140a389d880d32334518405780d2015c03782570ce226aa037c71900d22bc4311866f1f262ae2034c0690c463772034c05704ae18e433881850e9e10ec4be406582c643aa030ca1b135646cc523403d807a271a02fc71d16d9015e38c863912be188c33489550cf2471c3378950809b084404f9362809727144ec8633136901260d8895c808f00245014043854227b201fc951263e24c201ec383149900ee54b825b138100e6804933e806b19947234033855a0a8a012c6b9039e0a9c15b93870a9600c2009c44b0ad61e52008c8d901d5003e0578348801b3ef40c781350c15002e005800d038200fc63880131b5217c4019800f16d600446d2800d001600d427281a10a12369a009c00b0a1a0032005c00f001a002c69f803f007a009426d802d0072369c00980431b5609040259091007609dc139843b017d004e01c8da7001a004c6d0800f16d6002c69f84f71b524a544234043807e31c40078b6b006a00cc03c80111b4a162c02180131b4211d401f8c71001e2dac01a87ed0fde21dc41c84a90a661b2c32389951081010e01c8da7001a00f410b4039802236940098da108ea00fc638800f16d600d401984f526c21fb43f7887701820d0c4554025802636840078b6b001a00446d280330b2e168c6d38dab26c21fb433c82cc8027003423d932709b6369c2d18dab01ea003423d84db1122420c0058d3f0192004c08681b91f4e03fc73c4013801a168c6d5800f16d64c9c6d381011b5a15fc36d803f18e200d40088da5012200cc6638239004a004c6ce83551e1d009611c800f16d604046d6805f00223694048803f18e200cc6cd91d9011e0d643f8920d100e482443188790eb21d4c34285ad0a6d004e00685a31b56331c07680ef001634fc0088da5007e31c401980130fda207441285fd07ce11ac20e844f0df6343a009c00f16d6040401f8c71006a00cc039400f801e36a400680130a0a11ec0058d3f007a013404481b50352331a009cda1002236940098da7001e36a4279803f18e2010c2f88c930c8e0694006400f802600340058d3f007e31c401e850f039a48a4606800f0416133c6874013801634fc05a800d264e00342858597001634fc0098cc7047a06d481e40139b523684006850b001634fc17c8d79002630340238bda802700fc638812100c200446d284750086002c69f80910072009400940398022) (ReplayFast.packedGroup 6 0x63c38c826b02de09bc0c4829305e610d40cb8c5b23c20fc488682b4832f10d4137843b08da10f48f092d522ce0a2c26441898876021c0cb845b084e06244f485c5171a386c6c5878b0e922dd20c4c26b162610ec21a916503120c0a0caca73053227d20c9c5c5248d063e38c826f04ce42145b185991e12166ca17418584de061438d400b8e2a017438b816f031e0abc2e0816511aa437470d8e3f1322002c3708e06831f1c5c38a86430b8205947658e1683132e94024cc150092301460f4185a35210ec21a91650959014e512805280f701ec175418186ee1e040f4878a82f708fc82e41798f760c6a00acb5d260e005413b84432489004e29f80128107020c3ca41778c622b3a0abc72b1d6e164c1d4845f08c23f2c75281030466055a0b9c78d05621f720b8cfcb143505a63ce82a705b1055631d8cb0814305542684089811202820b3c089275d058604485ca824f0224093415b81123bd20abc0892505055604487e281a70224069415181121f920a7c5c10982059433e8dfc829b2b0c4e9830714c104ee59381d1003502fe2d788ef020e1cfc14980be826f28540834135882e006a096d35702dd04961358fde8247505c2f3832a817302e45788af307ca1c4c55340f78756463a06dc09f1b8502e605c8af301ee036a08acdf502dd03de02f8aa700121c5c575843514da03dc55c85af1e620a4c6a6843b0136109c8b4801b159e19c403040f78cde2b3c1d58d0901ed037e91b801a81b72bcc55380b900be037c06d4101829219bc56740df81be0a4c545810108ba29b2080c71715d622fc0b7847f15722fe409a8ace81b72bcc05c805f01b6037a07bc6731355037e7988a6d1f96111452340db95de2a9c06f830501b5037e553829315de1c440b7874101bb2b443c340db9a4e03d205cc05f154e1c5c57589dd0532443407a405f8012286a024cc15176e0ccc6c14005801218fc002403f8faa1cd200dc03f12ba012402f801a809319bc00dc0090036402488889528037006c01f86730cda012200dc01b060a00fc4ae80b912be1c5406e40b980360c1401f895d2182349c08289588037037c4a2801b0716006c05c80df1ba2251205cc0df128a006c4ac8391007e25744a9800912722ccc4a883d323c6402200dc03f12ba002449c89370036036c1af83330171036e01f895d0012036c07b872901df1ac408240db801224e406d810081bb43044ac401b926e00fc4ae801b052603741af833881bb0a4c06dc03f001224e405cc09d20120f4a00dc01b0ce600fc00d80db01de02e43368552817300fc00e80b901ba19b42a840ef807e03bc4ae809d06be002460180f7022a19b448241158e2a1ad460d40ef813a0c9c19480ef16c9036e01f895d003602741af800901b6301c60c80f7064e0ca44fb86b5210a30fa06dc03f12ba006c04e835f01b635fc01f801b01b625444ae809d06be002407b81150b52158a08acdd70e2a1ad206dc09d064e0ca406d8b7c803724dc01f8009201205d401c801b022a1ccc05e8d2101ba00742a78c6f065e320208ac5730229006e0048039126e006c08a8571067200fc4ae8009133603da08ac00902ea402463780f70e2e19146c38c9e803700240ba9009007e1ccc05e80db01ba006c00e83250a9e31ea084c89f020900fe0048109052624e401f8100821304544ac81bf091e048c498800912721ae4084895f020e25448718d8725ca254a091cf810212257c08a8959001224e401f893d023b0eac4cb81078b5e06fc247889504f61e1201fc0df128a10d40918931022a256408389510212257c019811d126e00fc149897302b20ce2091c0df128a10bc49d89610f7204544ac86b90cda255419b8122823b1ae40df8717091e0d6c4a5410781be25140048939085e24ec339866f020d045606f8945022a258408e843512790476092893b023a24c40048939025a34dc4a9412d8cd246ec4aa4125822a258406f843b128904763398951023a05bc5fc81238ce2254a08ec11d01be251408a8961115e035c7ae8085810a478208ec11512c219c44a9867312a2128c650811ba3de05ba045c6bf0115045606f8945001222bc08a800312750456084895f022a1afc952816e822b045449e83c30e55045600486cb01be251408a829325f603da084c1090cde002449c87191296254c6c3811b25ca19cc498411b8e2a281208ac0091f9624e2084c7150e1e05bc38c895112b232144a540df8212045406f86730825045608e8115024625643c0810912ba046c4aa895100923b9c39f8b7b0e8205bc9db91fe822b0454004812c822b002449c810912ba04541e791b50f3624ec222910312c1048e0048939024604943398931025a0f4c149825c825b19cc09641258212257408d8049023d048e49b810912ba1c2c24f816e823f479c0824109824a05bc08f89510012042449e812312b244345fc829301ee254c09ac67106d5048e08f89510246257c084893d00661c5c59c8936824b049408f812312be2544388808f1295048e387816f021224f408f8951026a00cc4ac8c85024504d638a8937001224e4977895882471c644a54109801224e40848f3108ba03da084c11f12a21ae40848293037e123c38a895f06b61c5c4a5411f823e24f43398931001224e44b68122821300240844133a35a438a096c66f201104a6886816e823f))) (q (ReplayFast.packedGroup 6 0x22e0aa8aab022a297400f8a0311ea10bc51d808b1346273a045c36d0526022c094415581322ac400f8a0302c2055455741618ce6050e3368a99022a297404c8ab1154e2d3c21a8ab2822b0264558801f140604544e7814302c204245574161803e280c08a814301322ac40aac05d147604dc3398a98828703fc4e74115803e280c04c8ab11e6202ac1498aaf0ce6353454c81650136041c2b386710cf902ae04c8ab1022a265405541158e1604546e8410d85320f343cd89ee81ff3f1c55540998e2a48d2049c6b102f1002e56f8009001628b2048c75d08221c643ee836106ce464c83081eb0a862d52042c3c511b9019618c8085069633f41c982ab00ca119c04c809080cb0c64042834b055633f41c9809500c9021604980a9015e0244032c1ef03da019203ac71903d501b61ca91f480af0e5401fd10123e9001e01f866b000e1f0c02b8a4514822ba452687171e1a28ea02bc06d00ae1f0455b816f0e322a94642871515ad015e0368715010a03fc3e0816f0b9e015c1d480750946475456140ff810a01b43e087a50eba1cd44c887190f8205bc003863b0982265433e8e25190a1792042c05700da0ea43e0816f000e1e94042875d0e6a264438c863b0982265433e8408810b173c0b791d515ed01b602b83a9007e001c03680850b9e0ea43e0816f0f6603fc2e78fa31a6a34e207fd10f1579021656b8ab7000e1f040b7805715c216bc35588fd0f661e143a48747221e3e4c8e386d123de1f2c2ed85d90d02011414b810302b501263d2804880db1f040b7806d15c2021456f91170e2e2a92042c7c1000e01b455b8ae10b5e1c5c31d85e11b2a1bfa036c06d00eb001c750406d8b9e015c1d487c102de1e94247806d23aa2b0c38b876b153236540aa406d891e015c003849b00da06fc38b863b0b82059417b8e1680db173c1d487c102de475438b8aae807f01b490980070f8600fc5228a411ee628ec2f984a30e2e293201fc7b30f8205bc02b92131b8e01b4003803f159e2b5c55b8679238e1c54570403f80da1f2401f8295017100fe02b83a900da484c3e0816f000e1ecc3d28679007e2af403a80850eba1cd406bc5291c7902168e38afa80eb035c3d1403f80ae0ea403692130f8205bc00387b3007e1c5c3d186b115863dcc557403f80da1c5c38a86790f8205bc003863b1b2a00fc54c91c7156101b63e0816f00da01d406b8057000e1f0c0428a451d7e19cc15040d78d561ac457b408580ae484c1d487b30f4501d60369213000e1f0c3d987a50f921b2c38b863b010a2a9405c80750cf21d3c2f9801b091e444430f86d9027a05f417c82f703ad02163e0816f000e035c38a808481af445c56f876d15dd02164118af080db1f040b7800700da021438b863b1b2a1c545788ab1007f134c3d286791c7a14a401f8e2e810b01b402b808501ae44443398d2481af021490980070f4a1c643ae89950e6a14a471e8a3315d5021603687c102de2b84567871910462652036d21300ae1f040b780070f861ecc0368a45075202148878ad6810b2b3c33c87810e2e18ec55285e11b2a16c4717818b1c5901b690980570f8205bc00387c30f6601b40428d3501ab19cc4d940858f661f0c00387c102de015c909806d0e2e19cc0428d351355021633c923900ea34dc4cc407588022932036cd351b8e11e202bc0070012284402b8a231f462824339800912ee01a43358a1a80d319e48ae8bf11d7d015e0048a110f4a015c15687170db2280c2478ea280af015c0048a31138a01a44fe83770e2e43ec50140698012015c5188a110b9e1f040b780070f4a01a421a85f3091e1c5c3b58d95140605542d88bbd058a286a034c009138a28b403486b10e4a10d48d740578012015c38a8a2280af0024508800727ae2b2a024c7d72195002e3769110800f4d7c0058007179e1f040b78dcb04e201b400485ff0f8601fc1d48d3300922a1c8868293053603549e6805726a205b202bc7a50f52072418c93a91d2a2d7a024c27100da1f040b791ef04e201b400485ff0f8601fc1d487c102de1ecc2f5910e8017001c5e78d871afa021c138806d001217fc3e1807f07521f040b7935f0c461ecc20b839101fe0fec21a8027049e05b400581490cc1002e3558dcb1afa139447e910d0f4647bc14b829b0bb618342ec88c902c1001e138806d001217fc3e092ef02dd0016002800b04de001c00d400b81ae10f403a4007800a1da490e846b01ae10f47c591930cee10ec1278009009209b40038a09119228c2003c0072326093c00540498ed2487404280d6800b11a4002400b8c5a002c7c98a52801718b48d98f931379001e52091b3133d00160c28007001219b433481750009001e21d81850016002400d800d0e36139402b84350f9202e41278fa7000e1dbc3b8804902864adc09e9099021a08940c4d13d12ed050e3b782f902223534938404990be42dc95b826512c9001e0c28fa70016002400d800d0e36015c024885f256e0be4291851105da18b40034049830a3e9c00580090036003438d816f09ca015c21a87c90172093c024814313221444284850316364adc5048c6914c1012617082e71c7e353402481928287006c02b862d1225015e02b863e821b050c4f6810d18c1050e0a18ec5236628da0c2c00b030a1c64137826703121cfc0b1891f168e23ea0c4c00b030a) (q (ReplayFast.packedGroup 6 0x2b7c7eb80df8012037c51641b7836e10d454941b783720024516866d004202740db867115be17443398ac3160a24642228a51236a3f2c230845f0282052c149825304be0dc41ba834d0e16026c0b790c31b6a1acc75641b98ce62b0c33680210e2a19c40318adf094617449e685f2836f018c338867309d506d653c8b0522aa06be22e89e480c328d40308a308147059405141ad810e09ac20b81d107ae00649fe41ab86261d8467d41a98f623a540e79215039e0c6451f41a3a24a0fca0d0c37508bd060e11f8c230f55049624d804681b718cc598922b0292318c37640d5945a27144fa810914610216313804680c73f8c042867101aa018c0928abd01b62bec08f862b13f1036e0928abd0b5e03540318085248e0672042c00914462b5c0428d4113650216092866d0042021453981a30305021606a8ad70012288c547845d024a036c4d981a90109036e0048a23024a2af406a8a8f01b62782092c66f035d035609280d5086a29cc0d681aa82c746ec0ce41258012288c0b181a1136604940b181a1136606b621a8c3514e5058e0b189b3086a29cc61a81ac8307060c71e41ad82c626cc0d5843514e506ae0048a2312da2b5a0b1c0091446244421d81a30ce22b5c91b814f12b104960d68ad6810b29cc0428a8f024a0a3a042c41b122202147a08afd0342053c4ac86710355053e338807b14be001c21f843d02c6465a042c911029e0214001414f88762bf2092c9e1151e053c5d58a2307560494798414f951e29340048a231b823cc2042c9e11756288c1d58f31010a2a3c092c56f08bd02165d58abd1446103c7a2813d08363f5c57d85af024a4a7404281e4824b3f5c1358671024a053c043813a834319b40d041b38cf63e6c4f741b18d82073a0d7c0d515ae002451181ad82920b5a0d5cad7001248dc51141a9834602720d3c0091445068e0d181a58cda00820d1c06513c219cc3238009144610d454785d7088a45545268afb0f7e1d743388317097a001c3d886a901cd068610086790041067e0318f92833b19a40104169a0a20efc0b48e0c833747ec8eb8ade83330e5c2938046832f25dc8dd89f483271efc4be4185877e009208ac75d0fb90396335802081bb3c34023408f813233f2030c74314590086072818515720374575802100c2128c0c9406180c2011c06e811515d5018603080dd15d62bc40c28ab9093a47ec0478aee80c30a4c0308395069a026c0c28ab901ba2bac0c7c49d226d05c69b586d281cb0394523800902e103960048a1b1e6229b4030890b0042063c0cb80e4831f002450d8f3114da063c577819781ba2bac0c28ab900422ccc0c9418f80c2008448586c280c3002450d80dd00c22baa0aac49d023d03960728aee81bb063c0c28ab901ba2bbc35c87171a1a1c54023848f06b62bc206ec155031e1c2c0b782ad0e823f9418280dc832719c4567418f8012286c4ee818f14da1c5457881851572042408e8aee831f063c21a8021013a277438a8af11516061405f8ab8831f1c545788af3030a2ae40c5c717008e16b43858af902dd04b639f874502590616339802082ef16b402340eb8942011a010c9ab00423acc54540b98e7e1e22042c62324990086010843b1e822bca02fc70b017500860108f410171008602f802101d62bca030cf6f13b900860108aeb00c219bc55c849d190a47ec0b7812f15dd018600481851435008638b80851572011c01084bb148e1c2c0b7805f0c522bcc00381771ed10086385816f00be01842d885e315e610d4010417d8cde001a010c7850e7e1d0457781bf00422352042c06113ba26ac02f809f010a1f2405c90c30a521c2c8e6816f0e7e1d0486e8aee810b2bcc38b808482031c5c02340618202002450d89ab00c2006c0be8149159e105c31741019356002450d810102fb291c00491b51435017e578805f02fa061656789ab1a6e291a0bec15502fa2baa0c0c2f71de105f6387866f157205bc0b0cc85023d055638a8af0810b1bf4023402b8d8e00ac1908085036e29a2099c4f3008d047e38c8046822b47bc07a40ff8be23d12057cb4315bd02ae251872e815318441f640038012000a051c5c11c35026605480af077e4af48708e9503de2362045ce7310621afc4a14047808e02640458a7f156223d40518999022a265455980ff0156022451d80e502a9022695280888157026455880ab026604544ca8ab315562abc6ef8e5881ff03fc4e74115811629fc08f811502ab117452e4143891e1adc0b7411581322ac40518999023e02ac53381148267028c3368998823f022c53f80991562273c0558180822b2abc05189990cda377c08f40ff81322ac4045915514fd02ae05186731331028e051808b803e280c045899901562a940a48f45236a29742178a3a815702ac4e7801f1406045452e80ff0cd2050c35c811514ba007c50181330116266405589cf1532027c0a18b19022a297455381df003e280c04c87270036105c5f581ff264205946164143822a29740458999155e19bc54c8669153a2a9a08ac099156202ac4e7801f1406022c4cc8143155610bc51d866f153225cc09b81148287007c50180ab1ede273a08ac6691bbd02ae00f8a0301322ac40558aaf1e822acc4ca843514ba045408e8a98822b3d04559843514ba007c501808b133219bc4b68aa4811719cc0458143155d) (ReplayFast.packedGroup 6 0x16e004806b00b502ce035800913ea272c029c96700a501ae08f870f00d61c54031816f0166031c1d880b7221d031e64291fd14c219bc53240b7801a018c8fe85d7004219b43348018816732148fe8a410cde291204cc3ab075228da04bcc850cde274a047c1af146d01e64e583ab07d6271a02dc9ed13ea473c4e240238fba1cfc392401f94123ecc520401794120a644e94011801a008c00f801100161c54338866f070e292c031829302aa456a008c02320c6016c8288443077e10b40ee801119fa0e6c7bd87010e7214a42a48021191e1942008c01f0cd2007c011866f00b6414404c836b12ca0efc21684430022032c00b405b803e418c337800d213613ec3388057934e0daa00fc0231496002400f8023001a0a4c03c8449088e001c831800b0e2a016c9ce8056811716ac0234079803e008c03c87151a0205bc03186ab0526022c1bc86d2811734040b787b50f9e1cfc89090cb00421eb404b4079801a0a4c004801f0046002c38a805b0e1e05bc04581dd03e6008403c8e4b158e1d2c681408b801610b41d39191010f0f3451a407983662b8a038c3c709dd016e03183871666006200fc673003d01661df842d08be07744c793b50425007e38c801f00a71c54031401f808e19ac010800d003d00fe8fe801880470c64005800d0e32011c01f871500c61ab401191f7070d008e0d28319007e1c54031800d0e32002c18280530ce2008a029d1a3070d00fe38c80470ce619ac010800d0e2a19bc031801f9e3a00665438eb31349005e69882f7027500461ca80110032003400b8275081e229a00ccc5b003e09a400b823f001a014c11f8018803f005c008823f001a03641fa866d1e52316c50c91930ce2112c091803e802f0044744801f002e316c38a80990166002c338871900c6008e33e91fa803f00340088017047e0364134805908ae0d9c785401798b608fc006805a80231c54006823f003e008c031801116ba09dc22a810b0222464c00591a505260d1443083028023005c3388010802f008c11f800d002e115486a91e316b9005e006823f003e008c03891930ce6112c13b810b069a3bdc1a4401180c6003411f801f004601c40088017010e464c003844b001647d40858078810f08fc22a90d5001e2d72008c063001a08fc00f802300e2021c6c0845521aa479417d80e116ba0d1c14991a5001600440a981aa810f018c006823f003e008c038919308961e540058765216e01e68d28293069901c6228844f0ece1e52011c23f001a316c011805b96ba09dc983805a804701c462d823f001a008c13c912900b7042c0c18cfd0526002c38a91a500c5008e62d823f001a09a413180591362023c00f8c5b120e08fc13480590e2a098c339805b001619c401180790cda00846478e130a5e06ea03cc5a30e32229402340238b1e008a02dc673047e003485e8715039a19c4043820e803f08fc006811904f209dc62d801f00b2016c0e680790b7219b41ea890c80f30d9c8f1808703d5016e11f800d023209dc00f805b00e3089c03c405b847e046400682770e2a316c2dc85bd02ba19c408c901f008e19f42608df91c022ddc7c28e6e80b3316c2238671000e47d200fc23f001a046413b8c5b003e014e3388227000e0d241b391f4803f003411f811904ee00661138314801b000438c83990e2a116c00c801b0c8a361c02982050ce619f4260800d044e08a411092291a4500361cc8ded003e0034023845b065a490c61b82f505ba2e6c6d880710d75014e38c801f0032006c006840d0002361c322804707321c54804817500b23244260857b00a611ec2ba924305ea0f0202cc01f2012011c03184a1142200de8da8a4480331c64023871500c646dc1cc8fd707f6297c387823f02de006402c87950e7e0dbc910870121a2002c1528459083624cc7b1839908b61e04196830505060d5c778834906120be47768f21006e215c1bf40598032105c387816f07f608fc52f8fd700021c648db87151e0e031c07885bd0b2e044c33e84c11c7e35f431d8e251b621b8471540198e2a1c640008417087635f431d890d0cd6057a000c719003e011c8db83990cd219c400c842f0876323c345840d0e1e000421c816f003619bc52f811325b20b3c04584d31c15006633887190732006420b83fb04de1c3c0b78059219219bc7e080c702264b6402d80050632339a02dc66900421c64023871500c60cac21a9121190a2b1a02cc01907f6099c137871500c646dc1cc873f0e024a8400540198ce21c6400f8047236e0e6400d800d08d206041b381c3248648a438780190f2a016433792fd0eba1d7c76a906f1dda02dc417801d00b501661cc87950e7e0c1438a80631ec6002a00cc719003e006c00681c3248648a42348671021e19bc80d8d3d016e00640c6805883871c6400f801b05ee00320e0c669191d06f63378669191e008400585d71c9a06ee7a08ac68373448c02341b78e1e05ba005c00b142506d612d82c682af1c547b7806281831ee439580e702ae0ea406040dfa54a0412005c0df1526002c21a8a78826b46cc09a40df81be34ba0d7c3a91e8e018a005c0df1376058c00540df836a1c5406f8a93001228b40db8a790756018c7a381ae836b037c5498009145a06dc0da40df8ce62b0c3388adf000e037c0dc8b05017316bc175807b06e202e43ee41b98ce2)))) (q (q (ReplayFast.packedGroup 6 0x28e200bc00f0ce2002404e80130e1639c433980630a521c440b2867d002e1b52085c13713a502fe51c80bf1481024609b8a8080cb05bc3de8013001228c41bb88cb00c6443c8f7910d0c9a11944b183b5076611d4022858d04be094c3a4815a801f003c222867300ca0024040819b034a018c3568090812b021493c40918bae279c7ba8a4080cb003c032800a80df2b1c0b0872b1481003e0d2800f012a01bc87087ad21961cfc58b406f8022002c339806f001e2b14297819b00c61ab408587a123d101be339800f0122002c5a7878100dd0246048800e812b06ac0ee8095001e436458a85290362002a0d5c0110ce601ba038cffd14dd003e0d281ab001600443398ac7124a2c240d3831900e21e143e5873f06e2003c87541ab835619cc56341ab8ce22804571419b94ce19cc38a800b0336069433881ab16122b1c571852f112a04948f3870902dd06ae005870b02de1fa44bc8ed1158d069e2d78b08833711140d28a670012002c04086730e1605bc35891bf27be29020ccc6bf1c7a14a439a8e710e7e3c4c5844197a1ba002a0c7c52f001506360428ebe8307271c04f8a40830325f43438a3682fb02641e7417ba36a294a0b9c0eb1d4105ae51a8149138105865628743158d057e20689ec802f158400b415d86e20e541c8807280c30024030805b0d9d01865048f6f13a500fe030803e82ab016c2b341538e12018a099ca3514621cfc030874502de044c85640cf819e039409789c512ee096c09988b3146104ce4bb825b002628d48798e630e2a1c6438780630266046a067c12f12ee096c50480cf042a05540ce85ff1f262b340a94155941225dc33c89ff023203ec38c80f882a728d400982d0825f0514097819d016f282406c80131462001c05b8bd90fb902de0098a310cee02da0a2c0e5025f02040cb404789fa011a093c4f7008d048e2d88046823f134c02341198c56011a08ac6470ce9008633380208227150c01041118a960082087c1f90041042e3db8a6e820322fc205407da70a01f2076c46b02f5033636280cc809b0cb402640d1828a04ba04bd38501a10206040866b004203b450880810bfe01a404b40ed8cde0206040800b141203b48df802081db04040768063141203640098a310cd24dc444a410181b2004c5188a090102002c2978021020217fc21a89fd20a619b44bb410194120204005852f033903ee12d88c881db041406c80131462020400591170201020606c80ed01021cfc078ca0900262d1c51840ed91a2036400988bf02de034423f80e79aa2018a040c0d9117e05bc024831922ae432c39c80630f5a1b14216808103e21f72070ca89001503667a08a34819703943398196816b47bc031403fa456002c05a800b24561c2c01f40c78b5e282205ac71d00c202d205bc5ff238d025e339897681230c640968b16811f390c4b5408387963acc9da40798e2e018a03ac48f0996011a037cac5158e19fc7898a890c821cfc62a800a80db23c40b7406ba15a05ba029c45d1305008e4b5825b1399004e387816f00261c54339867100c6008c0b08ab680470024009867300461c54031870f02de2fe45048a610d5605e2011c011002619c4339870f02de0024222871500c6008c5fc89d51421008e0358a088027014c335802300da01bc009811e80df1c540d3406d80122822009c0090046014c3358013019e063a011c7150026008c029866b00c606dc0b0806b9966274a02dc49d008d014e010870f02de1c644118046807f3d8c03140238e3210ec02380230e2a1c3c0b7800b00c600fc33791ef093a0e1a011c01308961f0c3ae8445022a4b54126859f0cae0b2c25a40138026008c03591a90eba1c3c0368f570cd2016c02980830bba043c98e834d05c205bc6be863b05ee244a036c0130046112c0358115049a46a4743806c8047004c831802280d71f0c02480228027004c3e1806a8027004c035c0110045004e38c80130e2a19ac33480631afa19f40cd40138e2a01ac22280630016469414980130f1e112c3378123068d004e035871500c6002c8d28293072a004a035c71500c6002c8d282930e1e05bc22591ef091e01ac3c981730a7e4bb2035c70f00d61c640b58047033230ac407406b80161c3c035851102d501ae4b2871500c64694149811f0e1e05bc07d83450f2a0c1439f8fe480b70e6c029c7c31eae07d2011c0230016014c02d806b0f4a1b1c75381d280d719ac462806b24fa0c8c03a919280d7231418e875d0e6a19ac03587d90cbe4cca035c1150cd2001a02dc0530046002c3ae805b096a1e94462873500d63a9c0178a3d0a9a1e54076914080d7281c21e92d71479016e011800b2352016c1cf843d02fa150202dc02300b6002a029c023001600341ca91930e32014c02dc17d0121014e69e81eb089d008e004870f02de1c74358806b00a648ac02d80071422008c33b86250b9e3af408f405b8e1e05bc38c804710460672029c11f00d6014c02d871500c61c3c04b816e80b7016c38a80631f8e023a02dc06b00b61c5403189d90166002403c806e8167128408f407993b21c647eb80472302400c4b5406f93b201bc67485f880b701ac059871500c6016c1d580791e8e271a03cc0b300b61c54031806b0e1e05bc3588781035e27343de83ab00f2039c798845f08c20afc14d825f07da390424b812710b1) (q (ReplayFast.packedGroup 6 0xf745e34051801e0efc18c83f50352236405382fd264500967fe80972136003c012806f0632038c031807103924c8c149805107ba30ec080812880e3025c4d8800f00de01c418c8009067e02043d687370e7e02243e781d315c5025e007806f00e20c643a88cfd01da41749d4824905e20bbc064813a80e3426c26c866f00ad01be037800f152e00ec230406f81c2003c4de8eb315290096012805f80120362012c0250bd201c438a806e804b003c012800b012e017c4e040978e2a009400580970176030c1f381491a123444546813f26761e7c3cd8293008a123c88186b7152e24840b787e923ce1b9c7bf84750141030e00789bd1612344454691910526050a05dc0250016017c5714097804a002c1e58715039a0742012c3cb0e2a025c0c2802480e31c541e58033001600940b480ba80df2b8c004808101862c24005800f13822a5c1e58025077e05a40b78d27060a287a012c1cd001e0204044802515c629541d480c30016072c7e582930cde01bc0ce80710bae14bc3548e490db2082c8784025839a02040b88097004a1ea40854171801607440b8819c83a705240e541d195c22b8c3258a44839b003c0978089029246d41e78a53147206dc090800a839746d452a4089811226f203ac3d105261c5c03a81be811327044be8089131d071e1e591b5135a4ed20e2cab70292267a0dcc16b15c506de3cd83a92206295209ac12313d1049e09380631ede27a2093c135152a27a409389bd00ca06dc53d809b1e623d1419a8333027a431c2e98464824f04d454a8ac513d2081404f8b1903720c0438b81650b822c748f68127253106e6562809f038d04d656289e9037226f404f81c5163204d40e3c71702ca170461641c593d2018c0e28a7b085e268c52941c593d2070e7e380628373019453d89e90372018c02e81b714a63cc41998e408373019453d8fc713d106de0328a7b158a06dc79887570acd06de38b808a826b017409a8a5283671f743b991e0810f021c0b740cb8836032a0d8c67112ed06be720872b060a04b20d5c0cf13f90566083829312e6056466041838cee009c34f404392fa010c0c18dae82db260c6a08a6482cf19e407d40498092042a086c98302922992085c6b9035218dc15140ff933e04744de407f8ce2002403f8013021603fc5088a8715c2117408640ff80fe06943388009013a41dc29480bf227e002c738816f0216285c04285ff01fe1c5c05a410b834a19c4032809d017e29940b68a1680ff069404e807f017e189450b407f817e19c404e81a500fe2b8a060c5af15c102fe3398009141201945308a811e620eac20f845f08ba0cbc4e9407f8fa232a43e8879900fd02560928094813b19e40d2407f9c9a19343e9873f269a002a032c0f100ca19c4085406580ca01fc35c80f1013a069433880bf0356030451c87b9066d03060d28671017e06ac078809d0ba2059c52980c101f1059e032816700db1c2c03641ab81e2005c0328167152e2c241bb87170ce606e456341718586040e6618a5281e31c54032409d802e06940b3842f02e1021e00587e91fc901fe007809c80cb19c40078009034a005c04e816700c602fc03f80870da60a6403240878f3e040c043407f817e0024339807f00c64dc425180f11501066e51a85ff159905c64f9900c810f28d414c808681570a4c094806280ff19cc055842f0336290452985af086a2954926867100fd02ae031816702e20a64007842f013a004c3388ffd034a02fc2eb86790356290403f80aa83570ea43268529268a443c0b7419b80c6059c4d181718ce20192063c0c71461059e007816702e219cc4e9808b03361c340b7419b801e05c433989d30ce2276438a8bf900c505c60b3800f0ce617120b3c00f002e27ac0d286f9001e19c45e740f1801e17a40d285d101e2274c5e791c082071aa43cb833681e30a640078017034a3f2c0818a5501e20272081c1a505323f2c2e883bf08c2117c0b883d3079a093c0818373094a04f40a081470be21e6c1d6819b085a07748ae90bf0466162c45481670c41066e182842919ba2d4205fc0bf033605ba086d15513b102fe05f8ae1002e2b8c3da810c817f00245088715017e018a0cdc00f013a1afc00b8ae3034a19ec007809d033614a439a873f0fa5066e00b81a515a62b8a086c1a5002e2b8c33d9250821710bc0d2801702162b8c6618a44821719cc03281a5001e005c04e842f17ce006c175837101e22c243e58ac681e319ec6cf8b17225e14a421040bf801e069400b89d9021a2b8a048c73f0e8a14a40354065834a19cc0048017146a19ec0328a311412471c00485fe80cb1c540318009142206942e8867314120024508803d8bfe470200bc1a5001e19c404e8e3d0a52005c3d680070f5e4e9200bc435001e027407883051c7a14a433885d7002e00242228013007a1cfc339819b0cf202fc0858065012227f2085cae1158a285c38b808480cb258c08589c4807b05bc009800921ba1cd403186a9035e06ac886803d1b7201944e241af939a4bbc4fe40bf938e02fc52940f19c7a14a400785d7002e05bc0048445013a004c81a873b0e7210d421680630d521cfc0ee867301e2193c6dc8a390357018c0b781af221a06ac01e8db5138906be5298a31204a3f2a0d5c8b30d36390a0cdc16f0026002403180f11b72271c01e8a531c6e) (ReplayFast.packedGroup 6 0x2842037c00900260044097805700b729947f889a480af1c540598062808305240da40239e6204341e94021803600840a38d871c4d008631f8d870012008480481750cb63d146338a65086a09d2010c673000b0084002804100ae0024011841b002628245088625025e25dc2e785f51f4618cc031815901a9008603780410046016c4d28057000a01641d58021087629143df8f3b1e8a081c05488c880df0104011805b134a015c002805901e63e4a02dc0570082008c02c80070c4a118a02ccab70b7e071475f402380820084002841b00260164011843b08da016c55b85bf0b9e17d409e81ad029e17040b2863b1dc205346ec405b8042008c0208057000e02e2011c01b0046006c0208d87000a015c8028ab72482069202cc0410042001421d84bf003601641d590051a16291202cc021097e006c0098009018e02747c340578026010457085cf1b96002451880571a6a26f202bc0410026372c0d28ae1158a19e450b405592da26f2020c671033a175c33c800500820eac0108013240619344de899f0a5e10ec005819301a205bc887811d00c5010e12783fa80830024002816312ed008e0108005001210ec79a89ec8043015c01186710086001402a86791f1e002c8dd801301fe018c4c78021008616bc004800508360154923825f1e9e07840f18e3d0a5a14ac8dd88b703123cc40d08041052e056a02bc0550042010c2d78023001227f433c86a504b606c202ac19d0045010e0028023017e058c4cf40238046010c55b85bf1d41010e021807900462adc02a800507560f3c2f78f3100861b343d187110f7605ba011c0230042001492091bb00fe009a011c00500aa010c0108057150e3e8c031811d0045015e03f801900fe001402a83ab0042015c80e830508c2096c12f8253116e0f3c79881a108be45540a58141198a0a4c14083710dbe20a44168efd068a054442880d301360c2c29890c280af001479c8055801202da021c04300a301fc02a40438042004c0b280430016014406e8d7d150e414c03f89a480a32adc042805116560412021c0050756010c1e780bf03890146031867d23ad010e0108005023a004c010867d112a41e438d4021801200140098ac514620eac1e6829300422b846e58ae91d42018c2478125037e008e384800b012605ba010c19d002600148dd807f1379005e38b8176800b008421a8445000a008c0ce400580120014010806500aa005c0288043147101460108065001201540028013236a0b4431993b50b5e071c047402380a2008c002802100ae25ac21a9155131d015e032802080a3008c010801300ca26f2024d2ef00c5008e0288005040a004c02a802300b2015c02489cd02ce274a024c377150201249238f4f00c6081c959405780ae171202cc00500262b14093818f1c79015e2d783771501008e0288005040a004c02c80230b5e015c2e24023840a014402c8023248e08247a74059802601ca011c20500a2001402a87890e7e008c4e98057935a2a02011c2050ac614a4297800b21ba491c03183e30045015600481aa80a310d4010404982b2063c4b9402194c200144e5800913ea004c53d85af0042026451b83cd032a04dc00581050e82349c19787888043004c53d85af0876390c52b4005800a00845308013001629ec2d7804900161c2c03191bf23f6128c02a4049965605ba010c435004100de009817a806b46d451c40218042002c01a91bf033900d60078386806704643534021888a003c0048081001600cc00b80210a5200d400780090102004c1688083112a479c4d281250946054c0b74021801e00240408013006e0b4404193b5054216bc0c18fcb05260144024802080a302041d4800f134a17348ea802702de3e8c750819f091e1ada024c45f06e210a41a340378012020401ad111006d00ce0078114802f07144b44005800a005c0048081009200d2002c03314c20144002805714ca00244fa83fb17ce006a02bc00913ea004c53d86711306175c2d78679248e193c103843b02f901460198a61002629ec52b80510cf203ec338898280a32994009803314c229ec04a807909462fe444a907902dd00ce009805100660ab453d810714c10146031805114c23e8c02ac19d14c901460d280358012111401a404f8da2388c3c540358102018c7b6829303920dac1b8815d006a46d43e58a40806b1f2c0e2402580123d04012403182461e12012c01125f60204008842f004900ae57181b922210096008800d1612002c00789c1036e009401580630e12048c3c28d09033a02ba015c011001a2c2400586ad0e22048c367878500b603940b04025801a021c18282e88023004400ac00f00de00941df90e1002a1d44015812b00aa00c2015c06f002a33f43a882ef00de005467e802508821d4417883bf01c600ac09d811706ca0b6c96f402b80de00543a88025077e43840078131055600c200ac06f004a0c64007809b00a200ac75d80150162029c02b932306e2016200ac00f00de00940158051077e438418c844101c600c409c813103462ec496f8035015a013c00a813a809f0b9416f81c8806b25941fc813a80630efc87083190882110c07188d9011a2ec401a81a280570efc87083190882038c09580e9009e00c446c802b17621f140d4405180de038c0128051077e43847a1810e80a30c6400780510056))) (q (ReplayFast.packedGroup 6 0x170400184df002a105c0b7811f1c0d00560b786431d9617040b2811f1c59003e38a806302de1aac003800100c1000e0018417001e1b1400385df005219bc0028015019a12bc2468735018a0e7c0bf4015801e1b1400385df1696001c2598063091e046a001c00f003a00b4014802f02de00240038003002a19bc00287c709c60f24032877f091e12cc05a4015805a001c0c8801b0d8a177c00e816f0c8619bc38b84af000a018c24687c70d56141c2878ceb00ca073c30a80bd033a019c00f400f81ae0442006c52f158d001e0038009001a001406589f5005600360078009000e28d43db800d0f0228442ff80650cfe03f44bb87cd018e01a4099400f800e002450885cf13ea003c03180cb007a2822007c00f0012001c4fa800d0f0200fc51a801500ba06bc4f6400f800e003c02f40198e7e1d14035400f800e002400286730289001e0078019000e05b2010c99700490066015802100160034544801880430054010800d086a0c6400c812d1e25008601080270532018c14980230056003c0068031006a002c01b8a89138100de01180270532018c0158d41006100d60df8717091e35f47504031801a037c5714027804600ac007800d002a009c4d28ae3254a2a24789816f00161cfc21786bf148a0ea41e88031215a14a471e81128063003c1e5800d009a01648619205067100ae21a8014804f003c0118d110b9e009c1e580150bea10d47a081b88047001c532800f021a4442003c00f0796001c8048f44800f001c7a08019801e0f2c0154007801e001c33b8015000a006407285d72406009c02186a28043003c1e589d90c66444200cc00501ca001c33b800f0bae1934901852912d60eac80e918f060a002c5b39035009205ba003c007001a1f7439f801900c61c5c0184019802a407418280190722001400a911f000e0d1c62d81b3052604a200cc00f002a4074182843b000a106c00c800b26aa03940b785d71b72060200cc00f203a001420d83cb0e3a03dc06d8b3112d6421c072400f801a00540078007004201ec17582b30fb9003e00c800f00463d0453e4023a35a006400a839126020d1a00cc01900ca00dc01c8037001600d4011800d0f020064084813480731c2c006878102de1fa457c8704806f00d41d58023001a0064102801508b60174091803900ea0214802814b006e1a7c353829304663d540df848f008d00e60068ae3035e291201bcf31006b008c006806514ca29f404281232499008e38b801980a6018c14c8fc8801b005400c800d006e019401a802313b201cc5324035806a0054004815f006e002400c8013146a330c0d24037806a00540048037082e05d201bc009002a00d401c8015006a105c01b8019002618fc6c38045109e328c33c80e4806f005401a80370082105c022c63f1b0e319c75f865a8083002401a80150073105c8044037802a00640068b13049e002401a80130336105c00480150032003480480391b0e389c5f0403580321c3c01b816f01ce00d201bc715003100d600a80190e2a018c0048023142200344ec82990e3235f431d8d8c8047006438c8d7d00321c6438a817300c5006600c8065137a2b8400a911111b604f41688a710035006607c8a7b15c2015433980051e822c2200ac057003203e4011807f00ae00646928f4514f6005422280368047015c03f801915c203e4692807900ae006403f89e9137a2dbc5704019804600d44e6805100fe263c5438019151a2dbc688848f0e7a018a01ac051079601fc01193b500ae3d1452b8015088a00d2011c07f00a2011402580410022008a020c07f00960144022805b1a2201044b540539eda018a025c04500b601fc02883cb00a601b403182990c6627ac0258ebf031a1b341f080f480db01fc00c805100b601141498053079606fc24789b5009601b40b54053808a014403f801100a60144022805b00223d04049404580fe011403b915512d501de002801900ee11fc45f807d015501de022807f00a60142022c019000a155c028805b02922a347a2848f07a634247138293008a0ebc1d6808f037e018c03b8499179e048447081510ffa02946d7405b88be016c028801906e20ddc4ec8011088a072450a8a4480b7014403f805a8033020c03f8009019e002c00c86ad01de018a00cc07f0032173c03f911102923dd41508081130605e40b787110e16021403180eb0be5020622280808107002403f93b522222a1a040c00b01022a2454b407980f20632040c07f0102020c043808900fe002406740898016022404987430119024e4b68a7c811f0dec12c8464811b1f3c3cd8d088113002c4e08983133e10dc07240878106015c03f80150012021c4b5804112ed021e004807f00ae0054005808700c6033c544807713d5021e00480830e2e01fc06781490319020e00580571686020c00a8a8712c62762040c057001602045438b43010600544ec80c111dd020e5328009150e01fc4d28ff11421020602b807f01c227040408a7d12da017a040ca97002a45544f5406f94ae3cc414c818b00c5015e037800900260204508805713b2004422e8a6480af02040048a110e2a018c02b92748103015c2e785f30e320212037c0131e822a5a02bc06f00ae2a1a037c00900de03c402b8a65142211744ec80738e2a070a020c04100e33d044e0406f80ae01bc00489d902ae) (q (ReplayFast.packedGroup 5 0x19bc25b800500261af40088a97124a270401d879d14fa0064311905300190066305819d027a3b12005c007001619bc009c005158d002e00085570116001401d80328013002400080130016003c540401785862c5c00c8ad28017000c38a801300022734005898f152a27f40008557000a2a5c032806e8017000454a8557000a2a5c0018a8902b2002a009c0070026067200ac00500062c2400a8ac48027003c002801b000600740b787bb0026005c5848ad30d0a1f34294873f21ba3bfa00bc16f000a000c4788e43002e2b1a00ec00f00360014001801d0d0a2b1c38a8b091c861c240bb401d8bae00143268529003a258c58b8b09158e4d14012401d8a520014001873f21ba002c7c7870702c1006e002800313a627ac00ac5d70d0a1edc3e6864d1c9a1cfc294819680271c54001cf41003a0084000803b08c2000a006c7191611000e000801d0006004452b8021131e003454b400380c6000400189cc801b001c94f819c800700247b789fc8003001c00a8001003e19e4001800d00262c22006c00d0002007c0018679004e048c08140138246009a000c003000e19bc0008023003e004c33c81bb033200a48e391bb0c5a006c9568070805319e453e8f13012238ea011c1bd000d008633880068027001c33780210026000435f81cf0a5238f400f40218016002400980d9001a000c014802314a60ea40108b1515890086004802101b1008e01480071ffa1d0c0114029958e46fc00f4013801e004c0328028803314a400c800a8053000c000806300521c440b2924d0e220462014c00300022b1c4f581a71382027c3888154804f046434f400d8006003c006802702c90036003819d0006003c206800d0b82009e3888000804b393400540138e160002006c679030e3862001c70f0003001c0b78003001600340098001004a46444f54025804a1c5400640258012018c001800d002605bc01292ef14690096005800700261eec3a5802383821f32006c01d0019007e0ce8006801b001c0e0800d0036001c00f8b090c5a471c3378ac6803f000c3f489db02dd007600a8006801b001c00680158cde0012006c0030fd20af420b800f001a1c5c051400d80061fa4003816f0f76002c031819d0cf21f340068ee68007000c38c816f000e000c38b80630d56002400e842f002a28c452993df0339007600380030cde1c5c0318009000a05bc35587bb01b2005400e8a7a802b00540b787bb0e8a1f3433f80158012000c00387170cde001400a8ac7034e2c2451a816f00c61aac3dd804f14fa007696e85d703390056003866f000a28d40318f6f13d5000e001800f8cde001a001c00f02ca) (ReplayFast.packedGroup 0 0xc38a8001001e001c0ce80170029000600386710012000c00080070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41425 : (runProg 6 (evenMask 217) (s41425,get4 s41425 0) p41425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h60 h61 h64 h84 h94 h95 h107 h110 h112 h116 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s41425 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z650,Z5359,Z650,Z650⟩,⟨(R u95 Z1385 95),Z6942,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2171,(R Z7745 u28 28),Z2171,Z2171⟩⟩,⟨⟨(R u84 Z184 84),Z3670,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u1 Z817 1),(R (R Z5606 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z7122,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u48 (R u43 Z2408 43) 48)⟩,⟨⟨(R u7 Z341 7),(R (R Z4583 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5866 u60 60) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1846,(R Z7297 u28 28),Z1846,Z1846⟩,Z2658⟩,⟨⟨(R u43 Z500 43),Z4975,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R Z1205 u20 20),Z6832,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1981 7),Z7508,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2878⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u110 Z687 110),Z5404,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z6984,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R u43 Z2213 43) u171 171),(R Z7767 u28 28),(R (R u43 Z2213 43) u171 171),(R (R u43 Z2213 43) u171 171)⟩⟩,⟨⟨Z268,Z3895,Z268,Z268⟩,⟨(R u84 Z891 84),Z5668,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,Z7163,Z1726,Z1726⟩,(R (R u48 (R Z2476 u46 46) 48) u176 176)⟩,⟨⟨(R u1 Z389 1),(R (R Z4729 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1067,Z6728,Z1067,Z1067⟩,⟨Z1862,Z7370,Z1862,Z1862⟩,Z2735⟩,⟨⟨Z553,Z5015,Z553,Z553⟩,⟨(R u84 Z1227 84),Z6865,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2019 71),(R Z7589 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z740 71),(R (R Z5462 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1590 95),Z7027,(R u95 Z1590 95),(R u95 Z1590 95)⟩,(R (R Z2292 u107 107) u124 124)⟩,⟨⟨(R u7 Z304 7),(R (R Z4248 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z935,(R (R Z5745 u60 60) u124 124),Z935,Z935⟩,⟨Z1759,Z7208,Z1759,Z1759⟩,(R u121 Z2547 121)⟩,⟨⟨Z450,Z4832,Z450,Z450⟩,⟨Z1108,Z6758,Z1108,Z1108⟩,⟨Z1903,Z7416,Z1903,Z1903⟩,Z2826⟩,⟨⟨Z583,(R (R Z5056 u60 60) u124 124),Z583,Z583⟩,⟨(R u121 Z1276 121),(R Z6891 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2077 u112 112),(R Z7633 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 Z3055 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z779,(R (R Z5540 u60 60) u124 124),Z779,Z779⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z7072 u28 28),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,Z2334⟩,⟨⟨(R u71 Z325 71),(R (R Z4413 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5786 u60 60) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1816 u107 107),(R Z7252 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2632⟩,⟨⟨Z479,(R (R Z4903 u60 60) u124 124),Z479,Z479⟩,⟨(R u95 (R u71 Z1163 71) 95),Z6789,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7461,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2855⟩,⟨⟨Z615,(R (R Z5301 u60 60) u124 124),Z615,Z615⟩,⟨(R Z1338 u122 122),Z6912,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2119 121),(R Z7692 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z654,(R (R Z5371 u60 60) u124 124),Z654,Z654⟩,⟨(R u84 Z1422 84),Z6954,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 Z2180 110),(R Z7750 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩⟩,⟨⟨Z189,Z3694,Z189,Z189⟩,⟨(R u65 Z847 65),Z5626,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z7133 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2443⟩,⟨⟨(R u71 Z361 71),(R (R Z4643 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1044,(R (R Z5872 u60 60) u124 124),Z1044,Z1044⟩,⟨(R u116 Z1850 116),Z7308,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2695 116)⟩,⟨⟨Z522,Z4986,Z522,Z522⟩,⟨Z1212,(R Z6841 u28 28),Z1212,Z1212⟩,⟨(R u7 Z1990 7),Z7518,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3445,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u110 Z696 110),(R (R Z5410 u60 60) u124 124),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u95 Z1487 95),(R Z6994 u28 28),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u43 Z2246 43),Z7808,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z287,Z3931,Z287,Z287⟩,⟨(R u84 Z901 84),Z5686,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1735,Z7180,Z1735,Z1735⟩,Z2507⟩,⟨⟨(R u65 Z415 65),Z4739,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1074,Z6740,Z1074,Z1074⟩,⟨Z1871,Z7379,Z1871,Z1871⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z561,Z5033,Z561,Z561⟩,⟨(R u57 Z1239 57),Z6874,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R Z7593 u28 28),Z2030,Z2030⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u95 (R u71 Z748 71) 95),Z5494,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1595 95),Z7038,(R u95 Z1595 95),(R u95 Z1595 95)⟩,Z2310⟩,⟨⟨(R u7 Z309 7),Z4282,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z943,Z5763,Z943,Z943⟩,⟨Z1763,Z7219,Z1763,Z1763⟩,Z2556⟩,⟨⟨Z459,Z4839,Z459,Z459⟩,⟨(R (R Z1126 u94 94) u118 118),Z6764,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1911,Z7429,Z1911,Z1911⟩,Z2832⟩,⟨⟨Z588,Z5229,Z588,Z588⟩,⟨Z1282,Z6896,Z1282,Z1282⟩,⟨(R Z2081 u112 112),(R Z7645 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3641,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z795,Z5562,Z795,Z795⟩,⟨(R u95 Z1638 95),Z7079,(R u95 Z1638 95),(R u95 Z1638 95)⟩,(R u126 (R u110 Z2380 110) 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z4462 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1004 84),Z5825,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1820,Z7265,Z1820,Z1820⟩,(R u116 Z2640 116)⟩,⟨⟨Z483,Z4933,Z483,Z483⟩,⟨(R u71 Z1171 71),Z6802,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1951,Z7469,Z1951,Z1951⟩,Z2862⟩,⟨⟨Z624,(R (R Z5310 u60 60) u124 124),Z624,Z624⟩,⟨Z1355,Z6920,Z1355,Z1355⟩,⟨Z2136,Z7705,Z2136,Z2136⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5380 u60 60) u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),Z6964,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u43 Z2196 43),(R Z7755 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3820,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z859,(R (R Z5645 u60 60) u124 124),Z859,Z859⟩,⟨Z1713,Z7148,Z1713,Z1713⟩,(R Z2451 u112 112)⟩,⟨⟨(R u71 Z365 71),(R (R Z4688 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1051,Z6716,Z1051,Z1051⟩,⟨(R u116 Z1854 116),Z7325,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨(R Z543 u107 107),Z4990,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1219 84),(R Z6845 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1996 7),Z7542,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2914⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z710 7),(R (R Z5415 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1581 95),(R Z7000 u28 28),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u48 Z2253 48),Z7837,(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨Z292,Z4076,Z292,Z292⟩,⟨(R u84 Z905 84),(R (R Z5705 u60 60) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,Z7194,Z1744,Z1744⟩,(R u57 Z2518 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4749 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1079,Z6745,Z1079,Z1079⟩,⟨Z1883,Z7400,Z1883,Z1883⟩,Z2761⟩,⟨⟨Z575,Z5044,Z575,Z575⟩,⟨(R u57 Z1248 57),Z6880,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2047 48),Z7608,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z761,(R (R Z5504 u60 60) u124 124),Z761,Z761⟩,⟨(R u95 Z1601 95),Z7048,(R u95 Z1601 95),(R u95 Z1601 95)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 Z316 7),(R (R Z4308 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z948 84),Z5774,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u43 Z1770 43),Z7227,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z464,(R (R Z4857 u60 60) u124 124),Z464,Z464⟩,⟨(R u7 Z1132 7),Z6780,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,Z7439,Z1921,Z1921⟩,Z2847⟩,⟨⟨Z593,Z5264,Z593,Z593⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6903,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2089 57),(R Z7651 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z156,Z3647,Z156,Z156⟩,⟨Z805,Z5574,Z805,Z805⟩,⟨Z1659,(R Z7097 u28 28),Z1659,Z1659⟩,(R u126 (R u110 Z2393 110) 126)⟩,⟨⟨(R u71 Z333 71),(R (R Z4506 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1008 84),(R (R Z5835 u60 60) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1827,Z7272,Z1827,Z1827⟩,(R u116 Z2646 116)⟩,⟨⟨Z487,Z4947,Z487,Z487⟩,⟨Z1182,Z6813,Z1182,Z1182⟩,⟨Z1957,Z7479,Z1957,Z1957⟩,Z2866⟩,⟨⟨Z632,Z5334,Z632,Z632⟩,⟨(R u95 Z1372 95),Z6932,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2151,Z7714,Z2151,Z2151⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z680,Z5394,Z680,Z680⟩,⟨(R Z1443 u124 124),Z6976,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u43 Z2207 43),(R Z7760 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3825,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z882,(R (R Z5661 u60 60) u124 124),Z882,Z882⟩,⟨Z1720,Z7154,Z1720,Z1720⟩,(R u48 Z2461 48)⟩,⟨⟨(R u71 Z369 71),(R (R Z4713 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1058,Z6723,Z1058,Z1058⟩,⟨(R u116 Z1858 116),(R Z7356 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨Z547,(R (R Z5000 u60 60) u124 124),Z547,Z547⟩,⟨Z1223,Z6858,Z1223,Z1223⟩,⟨(R u71 Z2012 71),Z7561,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2940 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z723 7),(R (R Z5441 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 Z1585 95),Z7013,(R u95 Z1585 95),(R u95 Z1585 95)⟩,Z2283⟩,⟨⟨Z296,(R (R Z4114 u60 60) u124 124),Z296,Z296⟩,⟨Z915,(R (R Z5730 u60 60) u124 124),Z915,Z915⟩,⟨Z1753,Z7199,Z1753,Z1753⟩,(R u121 Z2538 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4797 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6753,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1897,Z7406,Z1897,Z1897⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z579,(R (R Z5049 u60 60) u124 124),Z579,Z579⟩,⟨(R u121 Z1268 121),Z6887,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2062,Z7618,Z2062,Z2062⟩,(R u57 Z3031 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z772,Z5522,Z772,Z772⟩,⟨(R u95 Z1605 95),Z7056,(R u95 Z1605 95),(R u95 Z1605 95)⟩,(R u110 Z2325 110)⟩,⟨⟨(R u71 Z320 71),(R (R Z4362 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z969,Z5779,Z969,Z969⟩,⟨Z1794,Z7244,Z1794,Z1794⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨Z472,(R (R Z4892 u60 60) u124 124),Z472,Z472⟩,⟨(R u7 Z1145 7),Z6785,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1925,(R Z7448 u28 28),Z1925,Z1925⟩,Z2851⟩,⟨⟨Z597,(R (R Z5275 u60 60) u124 124),Z597,Z597⟩,⟨Z1322,(R Z6907 u28 28),Z1322,Z1322⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7678,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R u95 Z3256 95)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3663,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z809 u112 112),(R (R Z5582 u60 60) u124 124),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R Z1680 u161 161),Z7110,(R Z1680 u161 161),(R Z1680 u161 161)⟩,(R u48 (R u43 Z2402 43) 48)⟩,⟨⟨(R u7 Z337 7),(R (R Z4546 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5859,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1836,Z7283,Z1836,Z1836⟩,Z2652⟩,⟨⟨Z491,Z4962,Z491,Z491⟩,⟨Z1198,Z6824,Z1198,Z1198⟩,⟨(R u110 Z1965 110),(R Z7491 u28 28),(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2874⟩,⟨⟨Z644,Z5346,Z644,Z644⟩,⟨Z1377,Z6938,Z1377,Z1377⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7741 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z651,(R (R Z5361 u60 60) u124 124),Z651,Z651⟩,⟨(R u95 Z1386 95),Z6947,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u110 Z2173 110),(R Z7747 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩⟩,⟨⟨Z185,Z3689,Z185,Z185⟩,⟨(R u1 Z823 1),Z5611,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z7129 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u48 Z2411 48)⟩,⟨⟨(R u7 Z342 7),(R (R Z4584 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1017 84),(R (R Z5868 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1847 116),Z7299,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2659⟩,⟨⟨(R u43 Z503 43),(R (R Z4977 u60 60) u124 124),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1207 u20 20),Z6834,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1984 7),(R Z7512 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3428,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z689,(R (R Z5406 u60 60) u124 124),Z689,Z689⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6985,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2242,Z7798,Z2242,Z2242⟩⟩,⟨⟨Z269,Z3898,Z269,Z269⟩,⟨(R u84 Z892 84),Z5669,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,Z7167,Z1729,Z1729⟩,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨⟨(R u1 Z392 1),(R (R Z4730 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1070,Z6731,Z1070,Z1070⟩,⟨(R u116 Z1863 116),Z7373,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z555,Z5017,Z555,Z555⟩,⟨Z1228,Z6866,Z1228,Z1228⟩,⟨(R u71 Z2021 71),(R Z7590 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z742 71),Z5470,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1591 95),Z7028,(R u95 Z1591 95),(R u95 Z1591 95)⟩,(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨⟨(R u7 Z305 7),Z4254,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z938 u20 20),(R (R Z5748 u60 60) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1760,Z7210,Z1760,Z1760⟩,(R u121 Z2548 121)⟩,⟨⟨Z452,Z4834,Z452,Z452⟩,⟨Z1114,Z6759,Z1114,Z1114⟩,⟨Z1905,Z7418,Z1905,Z1905⟩,Z2827⟩,⟨⟨Z584,Z5204,Z584,Z584⟩,⟨(R u121 Z1277 121),Z6893,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2078 u112 112),Z7636,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3057 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3633,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z785,Z5548,Z785,Z785⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z7074,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,Z2336⟩,⟨⟨(R u71 Z326 71),(R (R Z4414 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1001 84),(R (R Z5788 u60 60) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1817 u107 107),(R Z7253 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2633⟩,⟨⟨Z480,Z4926,Z480,Z480⟩,⟨(R u71 Z1165 71),Z6790,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7463,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2856⟩,⟨⟨Z618,(R (R Z5305 u60 60) u124 124),Z618,Z618⟩,⟨(R (R Z1339 u94 94) u122 122),Z6913,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R Z7693 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z657,Z5374,Z657,Z657⟩,⟨Z1423,Z6955,Z1423,Z1423⟩,⟨(R Z2186 u122 122),(R Z7751 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z5630 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z7145,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2448 u107 107) u112 112)⟩,⟨⟨(R u71 Z362 71),(R (R Z4644 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1046,Z6713,Z1046,Z1046⟩,⟨Z1851,Z7309,Z1851,Z1851⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨Z525,Z4987,Z525,Z525⟩,⟨(R u84 Z1213 84),(R Z6842 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1992 7),(R Z7526 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z699 u94 94),Z5411,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1490,(R Z6995 u28 28),Z1490,Z1490⟩,⟨(R u48 (R u43 Z2247 43) 48),Z7814,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩⟩,⟨⟨Z288,Z4002,Z288,Z288⟩,⟨(R u84 Z902 84),(R (R Z5696 u60 60) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1737,Z7181,Z1737,Z1737⟩,(R u57 Z2509 57)⟩,⟨⟨(R u65 Z418 65),Z4745,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1075,Z6741,Z1075,Z1075⟩,⟨Z1873,Z7392,Z1873,Z1873⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨Z564,(R (R Z5034 u60 60) u124 124),Z564,Z564⟩,⟨(R u57 Z1242 57),Z6875,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2041 48),(R Z7594 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z749 71),Z5495,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u95 Z1597 95),(R Z7043 u28 28),(R u95 Z1597 95),(R u95 Z1597 95)⟩,Z2313⟩,⟨⟨(R u7 Z312 7),(R (R Z4305 u60 60) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z944 84),Z5764,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1764,Z7220,Z1764,Z1764⟩,Z2560⟩,⟨⟨Z460,(R (R Z4847 u60 60) u124 124),Z460,Z460⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6769 u28 28),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1914,Z7430,Z1914,Z1914⟩,Z2836⟩,⟨⟨Z589,(R (R Z5233 u60 60) u124 124),Z589,Z589⟩,⟨Z1288,Z6897,Z1288,Z1288⟩,⟨(R Z2082 u112 112),(R Z7647 u28 28),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3228⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z796,Z5563,Z796,Z796⟩,⟨(R u95 Z1640 95),Z7083,(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R u126 (R u110 Z2382 110) 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4464 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5826 u60 60) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1822,Z7266,Z1822,Z1822⟩,(R u116 Z2642 116)⟩,⟨⟨Z484,(R (R Z4935 u60 60) u124 124),Z484,Z484⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z6808 u28 28),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u110 Z1952 110),Z7470,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2863⟩,⟨⟨Z625,(R (R Z5312 u60 60) u124 124),Z625,Z625⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z6922 u28 28),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2138,Z7707,Z2138,Z2138⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5391,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1432,Z6966,Z1432,Z1432⟩,⟨(R u43 Z2198 43),(R Z7756 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3821,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z864,(R (R Z5648 u60 60) u124 124),Z864,Z864⟩,⟨Z1714,Z7151,Z1714,Z1714⟩,(R (R Z2452 u107 107) u112 112)⟩,⟨⟨(R u71 Z366 71),(R (R Z4702 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1053,Z6718,Z1053,Z1053⟩,⟨Z1855,Z7332,Z1855,Z1855⟩,(R u116 Z2704 116)⟩,⟨⟨(R Z544 u107 107),Z4991,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1220 84),(R Z6847 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1997 7),Z7547,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u116 Z2923 116)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z714 7),Z5416,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1582 95),Z7009,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u48 Z2255 48),Z7843,(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨Z293,Z4082,Z293,Z293⟩,⟨Z907,(R (R Z5707 u60 60) u124 124),Z907,Z907⟩,⟨Z1746,Z7195,Z1746,Z1746⟩,(R u57 Z2522 57)⟩,⟨⟨(R u65 Z427 65),Z4750,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1082,Z6748,Z1082,Z1082⟩,⟨Z1893,(R Z7401 u28 28),Z1893,Z1893⟩,Z2764⟩,⟨⟨Z576,(R (R Z5045 u60 60) u124 124),Z576,Z576⟩,⟨(R u57 Z1250 57),Z6884,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2053,Z7611,Z2053,Z2053⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u48 Z768 48),(R (R Z5506 u60 60) u124 124),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u95 Z1602 95),Z7049,(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 Z317 7),Z4314,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z950 84),Z5775,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u43 Z1773 43),Z7240,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨Z467,(R (R Z4866 u60 60) u124 124),Z467,Z467⟩,⟨(R u7 Z1135 7),Z6781,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1922,Z7440,Z1922,Z1922⟩,Z2848⟩,⟨⟨Z594,(R (R Z5266 u60 60) u124 124),Z594,Z594⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6904,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2091 57),Z7663,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3649,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z806 u112 112),(R (R Z5575 u60 60) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u1 Z1663 1),Z7099,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u110 Z2394 110) 126)⟩,⟨⟨Z334,(R (R Z4507 u60 60) u124 124),Z334,Z334⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5837 u60 60) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1829,Z7273,Z1829,Z1829⟩,(R u116 Z2647 116)⟩,⟨⟨Z488,Z4948,Z488,Z488⟩,⟨Z1184,Z6814,Z1184,Z1184⟩,⟨(R u110 Z1959 110),Z7482,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2868⟩,⟨⟨Z635,Z5336,Z635,Z635⟩,⟨(R u95 Z1373 95),Z6933,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7718,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u110 Z682 110),(R (R Z5395 u60 60) u124 124),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1447,Z6977,Z1447,Z1447⟩,⟨(R u43 Z2209 43),(R Z7762 u28 28),(R u43 Z2209 43),(R u43 Z2209 43)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z884,Z5664,Z884,Z884⟩,⟨Z1723,Z7157,Z1723,Z1723⟩,(R u48 Z2463 48)⟩,⟨⟨(R u71 Z370 71),(R (R Z4716 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1060,Z6725,Z1060,Z1060⟩,⟨Z1859,(R Z7357 u28 28),Z1859,Z1859⟩,(R (R u116 Z2713 116) u124 124)⟩,⟨⟨Z548,Z5006,Z548,Z548⟩,⟨Z1224,Z6859,Z1224,Z1224⟩,⟨(R u71 Z2013 71),(R Z7568 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2941 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z733 71),(R (R Z5452 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1586 95),Z7017,(R u95 Z1586 95),(R u95 Z1586 95)⟩,(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨⟨Z297,(R (R Z4115 u60 60) u124 124),Z297,Z297⟩,⟨Z917,Z5739,Z917,Z917⟩,⟨Z1755,Z7203,Z1755,Z1755⟩,(R u121 Z2541 121)⟩,⟨⟨Z436,(R (R Z4811 u60 60) u124 124),Z436,Z436⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6754 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1898,Z7407,Z1898,Z1898⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z580,(R (R Z5052 u60 60) u124 124),Z580,Z580⟩,⟨(R u121 Z1270 121),Z6888,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2069,Z7623,Z2069,Z2069⟩,(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨⟨Z87,Z3550,Z87,Z87⟩,⟨(R u48 Z774 48),Z5526,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1606,Z7057,Z1606,Z1606⟩,(R u110 Z2326 110)⟩,⟨⟨(R u71 Z321 71),(R (R Z4364 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z997 84),(R (R Z5781 u60 60) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1813 u107 107),(R Z7249 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2613⟩,⟨⟨Z476,(R (R Z4896 u60 60) u124 124),Z476,Z476⟩,⟨(R u7 Z1148 7),Z6786,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,(R Z7449 u28 28),Z1928,Z1928⟩,Z2852⟩,⟨⟨Z598,Z5288,Z598,Z598⟩,⟨Z1328,Z6909,Z1328,Z1328⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7682,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R u95 Z3257 95)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3665,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z810 u112 112),(R (R Z5584 u60 60) u124 124),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u65 Z1689 65),Z7112,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u48 Z2404 48)⟩,⟨⟨(R u7 Z338 7),(R (R Z4548 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1013 84),(R (R Z5860 u60 60) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1839 u52 52) u164 164),Z7287,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,Z2655⟩,⟨⟨Z492,Z4963,Z492,Z492⟩,⟨Z1202,Z6825,Z1202,Z1202⟩,⟨(R u110 Z1968 110),(R Z7502 u28 28),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2875⟩,⟨⟨Z646,Z5348,Z646,Z646⟩,⟨(R u95 Z1378 95),Z6939,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2164,(R Z7742 u28 28),Z2164,Z2164⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z652,Z5367,Z652,Z652⟩,⟨Z1391,(R Z6949 u28 28),Z1391,Z1391⟩,⟨(R u110 Z2175 110),(R Z7748 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩⟩,⟨⟨(R u84 Z186 84),Z3690,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z843 65),Z5613,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z7130 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u43 Z2413 43)⟩,⟨⟨(R u7 Z343 7),(R (R Z4641 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1023,(R (R Z5869 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1848,Z7300,Z1848,Z1848⟩,Z2665⟩,⟨⟨(R u43 Z512 43),Z4979,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R Z1208 u20 20),Z6835,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1986 7),Z7515,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3441,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u110 Z691 110),Z5407,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u95 Z1484 95),Z6988,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7799,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩⟩,⟨⟨Z270,Z3923,Z270,Z270⟩,⟨(R u84 Z894 84),(R (R Z5670 u60 60) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1732,Z7176,Z1732,Z1732⟩,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨⟨(R u1 Z398 1),(R (R Z4732 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1072,Z6733,Z1072,Z1072⟩,⟨(R u116 Z1864 116),Z7377,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z557,(R (R Z5019 u60 60) u124 124),Z557,Z557⟩,⟨Z1232,Z6869,Z1232,Z1232⟩,⟨(R u71 Z2022 71),(R Z7591 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u95 (R u71 Z745 71) 95),(R (R Z5471 u60 60) u124 124),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1592 95),Z7030,(R u95 Z1592 95),(R u95 Z1592 95)⟩,(R (R Z2294 u112 112) u124 124)⟩,⟨⟨(R u7 Z306 7),Z4262,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z940 u20 20),(R (R Z5750 u60 60) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1761,Z7211,Z1761,Z1761⟩,(R u121 Z2550 121)⟩,⟨⟨Z453,(R (R Z4836 u60 60) u124 124),Z453,Z453⟩,⟨(R Z1123 u94 94),Z6760,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1908,Z7419,Z1908,Z1908⟩,Z2830⟩,⟨⟨Z585,(R (R Z5206 u60 60) u124 124),Z585,Z585⟩,⟨(R u121 Z1279 121),Z6894,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2079,Z7639,Z2079,Z2079⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3635,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z787,(R (R Z5549 u60 60) u124 124),Z787,Z787⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7075,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2339⟩,⟨⟨(R u71 Z327 71),(R (R Z4416 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1002 84),Z5823,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1818,(R Z7254 u28 28),Z1818,Z1818⟩,(R (R Z2634 u52 52) u179 179)⟩,⟨⟨Z481,Z4927,Z481,Z481⟩,⟨(R u71 Z1167 71),Z6792,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7464,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2859⟩,⟨⟨Z620,(R (R Z5308 u60 60) u124 124),Z620,Z620⟩,⟨(R (R Z1340 u94 94) u122 122),Z6916,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 Z2128 121),(R Z7694 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z663,Z5376,Z663,Z663⟩,⟨(R u84 Z1425 84),(R Z6961 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u43 Z2190 43),(R Z7753 u28 28),(R u43 Z2190 43),(R u43 Z2190 43)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z854 65),Z5639,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z7146,Z1706,Z1706⟩,(R (R Z2449 u107 107) u112 112)⟩,⟨⟨(R u71 Z363 71),Z4648,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1047,Z6714,Z1047,Z1047⟩,⟨(R u116 Z1852 116),Z7313,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2698 116)⟩,⟨⟨Z540,Z4988,Z540,Z540⟩,⟨(R u84 Z1215 84),(R Z6843 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1993 7),(R Z7527 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z2910 116)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3447,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z705,(R (R Z5413 u60 60) u124 124),Z705,Z705⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6996 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u48 (R u43 Z2249 43) 48),Z7823,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩⟩,⟨⟨Z289,(R (R Z4042 u60 60) u124 124),Z289,Z289⟩,⟨(R u84 Z903 84),(R (R Z5700 u60 60) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1739,Z7183,Z1739,Z1739⟩,(R u57 Z2512 57)⟩,⟨⟨(R u65 Z421 65),Z4746,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,Z6743,Z1076,Z1076⟩,⟨Z1876,Z7398,Z1876,Z1876⟩,Z2757⟩,⟨⟨Z573,Z5042,Z573,Z573⟩,⟨(R u57 Z1244 57),Z6877,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2042,(R Z7596 u28 28),Z2042,Z2042⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z5497 u60 60) u124 124),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u95 Z1598 95),Z7045,(R u95 Z1598 95),(R u95 Z1598 95)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 Z314 7),(R (R Z4306 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z945 84),Z5765,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,Z7222,Z1765,Z1765⟩,Z2570⟩,⟨⟨Z461,Z4849,Z461,Z461⟩,⟨(R (R Z1128 u94 94) u118 118),Z6774,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1919,(R Z7434 u28 28),Z1919,Z1919⟩,Z2838⟩,⟨⟨Z590,(R (R Z5245 u60 60) u124 124),Z590,Z590⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6898,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2083,(R Z7648 u28 28),Z2083,Z2083⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z798,(R (R Z5564 u60 60) u124 124),Z798,Z798⟩,⟨Z1649,Z7084,Z1649,Z1649⟩,(R u126 (R u110 Z2384 110) 126)⟩,⟨⟨(R u71 Z331 71),Z4494,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5830 u60 60) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1823,Z7267,Z1823,Z1823⟩,(R u116 Z2644 116)⟩,⟨⟨Z485,Z4942,Z485,Z485⟩,⟨(R u71 Z1174 71),Z6810,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1954,Z7474,Z1954,Z1954⟩,Z2864⟩,⟨⟨Z628,(R (R Z5325 u60 60) u124 124),Z628,Z628⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z6924,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨Z2140,Z7708,Z2140,Z2140⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5392,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1434 84),(R Z6972 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u43 Z2200 43),(R Z7758 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z869,(R (R Z5650 u60 60) u124 124),Z869,Z869⟩,⟨Z1717,Z7152,Z1717,Z1717⟩,(R Z2453 u107 107)⟩,⟨⟨(R u71 Z367 71),(R (R Z4703 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1054,Z6720,Z1054,Z1054⟩,⟨(R u116 Z1856 116),Z7346,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R Z545 u107 107),Z4992,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1221 84),Z6856,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2007 71),Z7548,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3471,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z716 7),(R (R Z5417 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1583 95),Z7011,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2257,Z7850,Z2257,Z2257⟩⟩,⟨⟨Z294,Z4098,Z294,Z294⟩,⟨Z908,Z5713,Z908,Z908⟩,⟨Z1749,Z7197,Z1749,Z1749⟩,(R u57 Z2524 57)⟩,⟨⟨(R u65 Z428 65),Z4772,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1088,Z6749,Z1088,Z1088⟩,⟨Z1894,Z7403,Z1894,Z1894⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z577,Z5046,Z577,Z577⟩,⟨(R u57 Z1251 57),Z6885,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2057,Z7613,Z2057,Z2057⟩,(R u57 Z3029 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z770,(R (R Z5508 u60 60) u124 124),Z770,Z770⟩,⟨(R u95 Z1603 95),Z7050,(R u95 Z1603 95),(R u95 Z1603 95)⟩,(R u110 Z2322 110)⟩,⟨⟨(R u71 Z318 71),Z4318,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z952 84),Z5776,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1788,Z7241,Z1788,Z1788⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z469,(R (R Z4881 u60 60) u124 124),Z469,Z469⟩,⟨(R u7 Z1139 7),Z6782,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,(R Z7446 u28 28),Z1923,Z1923⟩,Z2849⟩,⟨⟨Z595,Z5273,Z595,Z595⟩,⟨Z1316,Z6905,Z1316,Z1316⟩,⟨(R u57 Z2093 57),Z7668,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3254⟩⟩,⟨⟨⟨Z163,Z3651,Z163,Z163⟩,⟨(R Z807 u112 112),Z5576,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u1 Z1666 1),Z7100,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u110 Z2396 110) u112 112)⟩,⟨⟨(R u7 Z335 7),(R (R Z4508 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1010 84),(R (R Z5855 u60 60) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,Z7274,Z1831,Z1831⟩,(R u116 Z2649 116)⟩,⟨⟨Z489,Z4949,Z489,Z489⟩,⟨Z1191,Z6818,Z1191,Z1191⟩,⟨(R u110 Z1961 110),Z7483,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2872⟩,⟨⟨Z637,(R (R Z5338 u60 60) u124 124),Z637,Z637⟩,⟨(R u95 Z1374 95),Z6935,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7723,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z683,Z5396,Z683,Z683⟩,⟨Z1464,Z6978,Z1464,Z1464⟩,⟨(R (R u43 Z2210 43) u171 171),(R Z7763 u28 28),(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨(R Z885 u20 20),Z5666,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1724,Z7158,Z1724,Z1724⟩,(R u48 Z2472 48)⟩,⟨⟨Z386,(R (R Z4722 u60 60) u124 124),Z386,Z386⟩,⟨Z1062,Z6726,Z1062,Z1062⟩,⟨(R u116 Z1860 116),(R Z7358 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2719⟩,⟨⟨Z550,Z5008,Z550,Z550⟩,⟨(R u84 Z1225 84),Z6860,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2016 71),(R Z7578 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2945 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z736 71),Z5458,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 Z1588 95),Z7018,(R u95 Z1588 95),(R u95 Z1588 95)⟩,(R (R Z2290 u107 107) u112 112)⟩,⟨⟨Z298,(R (R Z4116 u60 60) u124 124),Z298,Z298⟩,⟨Z928,(R (R Z5741 u60 60) u124 124),Z928,Z928⟩,⟨Z1757,Z7204,Z1757,Z1757⟩,(R u121 Z2542 121)⟩,⟨⟨Z440,(R (R Z4824 u60 60) u124 124),Z440,Z440⟩,⟨Z1103,Z6756,Z1103,Z1103⟩,⟨Z1900,Z7412,Z1900,Z1900⟩,(R Z2771 u125 125)⟩,⟨⟨Z581,(R (R Z5054 u60 60) u124 124),Z581,Z581⟩,⟨(R u121 Z1271 121),Z6889,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z7624,Z2072,Z2072⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨Z88,Z3551,Z88,Z88⟩,⟨(R u48 Z777 48),(R (R Z5530 u60 60) u124 124),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R Z7058 u28 28),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160)⟩,(R u110 Z2330 110)⟩,⟨⟨(R u71 Z322 71),Z4374,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z998 84),Z5783,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1814,(R Z7250 u28 28),Z1814,Z1814⟩,Z2626⟩,⟨⟨Z477,(R (R Z4899 u60 60) u124 124),Z477,Z477⟩,⟨(R u71 Z1158 71),Z6787,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1931,(R Z7450 u28 28),Z1931,Z1931⟩,Z2853⟩,⟨⟨Z599,(R (R Z5290 u60 60) u124 124),Z599,Z599⟩,⟨(R (R Z1336 u94 94) u122 122),Z6910,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u121 Z2115 121),(R Z7689 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3666,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z811,(R (R Z5586 u60 60) u124 124),Z811,Z811⟩,⟨(R u65 Z1692 65),Z7120,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u48 Z2405 48)⟩,⟨⟨(R u7 Z339 7),(R (R Z4581 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5862 u60 60) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1844 u52 52) u164 164),Z7289,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,Z2656⟩,⟨⟨Z493,(R (R Z4964 u60 60) u124 124),Z493,Z493⟩,⟨(R Z1203 u20 20),(R Z6829 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1973 u118 118),Z7505,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2876⟩,⟨⟨Z647,(R (R Z5350 u60 60) u124 124),Z647,Z647⟩,⟨(R u95 Z1379 95),Z6940,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2166,(R Z7743 u28 28),Z2166,Z2166⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z653,Z5369,Z653,Z653⟩,⟨Z1421,Z6953,Z1421,Z1421⟩,⟨Z2177,(R Z7749 u28 28),Z2177,Z2177⟩⟩,⟨⟨(R u84 Z187 84),Z3691,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z845 65),(R (R Z5615 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z7132 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2441⟩,⟨⟨(R u7 Z344 7),(R (R Z4642 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1032,(R (R Z5871 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1849,Z7302,Z1849,Z1849⟩,(R u116 Z2693 116)⟩,⟨⟨Z514,Z4985,Z514,Z514⟩,⟨(R u84 Z1209 84),(R Z6840 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1987 7),Z7517,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u110 Z693 110),Z5409,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u95 Z1485 95),(R Z6993 u28 28),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u43 Z2244 43),Z7800,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z285,Z3927,Z285,Z285⟩,⟨Z897,(R (R Z5685 u60 60) u124 124),Z897,Z897⟩,⟨Z1734,(R Z7178 u28 28),Z1734,Z1734⟩,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨⟨(R u1 Z402 1),Z4738,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1073,(R Z6738 u28 28),Z1073,Z1073⟩,⟨Z1866,Z7378,Z1866,Z1866⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z559,Z5032,Z559,Z559⟩,⟨Z1235,Z6870,Z1235,Z1235⟩,⟨(R u71 Z2023 71),(R Z7592 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z746 71),(R (R Z5486 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1594 95),Z7031,(R u95 Z1594 95),(R u95 Z1594 95)⟩,Z2295⟩,⟨⟨(R u7 Z308 7),Z4272,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z942 u20 20),(R (R Z5752 u60 60) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1762,(R Z7217 u28 28),Z1762,Z1762⟩,(R u121 Z2551 121)⟩,⟨⟨Z456,Z4837,Z456,Z456⟩,⟨(R (R Z1124 u94 94) u118 118),Z6761,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1909,Z7427,Z1909,Z1909⟩,Z2831⟩,⟨⟨Z587,(R (R Z5220 u60 60) u124 124),Z587,Z587⟩,⟨(R u121 Z1280 121),Z6895,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u112 112),(R Z7644 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3639,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z790,Z5550,Z790,Z790⟩,⟨(R u95 Z1637 95),Z7078,(R u95 Z1637 95),(R u95 Z1637 95)⟩,(R Z2347 u125 125)⟩,⟨⟨(R u71 Z328 71),Z4438,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5824,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1819,(R Z7256 u28 28),Z1819,Z1819⟩,(R (R Z2635 u52 52) u179 179)⟩,⟨⟨Z482,Z4931,Z482,Z482⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z6796 u28 28),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7468,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2860⟩,⟨⟨Z621,Z5309,Z621,Z621⟩,⟨Z1341,Z6918,Z1341,Z1341⟩,⟨(R Z2131 u107 107),(R Z7696 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5378,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1428 84),Z6963,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u43 Z2194 43),(R Z7754 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3818,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5641 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z7147,Z1712,Z1712⟩,(R (R Z2450 u107 107) u112 112)⟩,⟨⟨(R u71 Z364 71),(R (R Z4686 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1049,Z6715,Z1049,Z1049⟩,⟨Z1853,(R Z7322 u28 28),Z1853,Z1853⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R Z541 u107 107),(R (R Z4989 u60 60) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1217,(R Z6844 u28 28),Z1217,Z1217⟩,⟨(R u7 Z1995 7),(R Z7528 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z2911 116)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3449,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z707 7),Z5414,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1580 95),(R Z6997 u28 28),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u43 Z2251 43),Z7827,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z290,(R (R Z4044 u60 60) u124 124),Z290,Z290⟩,⟨(R u84 Z904 84),(R (R Z5703 u60 60) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1740,(R Z7192 u28 28),Z1740,Z1740⟩,(R u57 Z2515 57)⟩,⟨⟨(R u65 Z422 65),Z4747,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,Z6744,Z1077,Z1077⟩,⟨Z1879,Z7399,Z1879,Z1879⟩,Z2758⟩,⟨⟨Z574,Z5043,Z574,Z574⟩,⟨(R u57 Z1245 57),Z6878,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2044 48),Z7607,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z758,(R (R Z5501 u60 60) u124 124),Z758,Z758⟩,⟨(R u95 Z1600 95),Z7046,(R u95 Z1600 95),(R u95 Z1600 95)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 Z315 7),(R (R Z4307 u60 60) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z947 84),(R (R Z5766 u60 60) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u43 Z1767 43),Z7223,(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z462,Z4856,Z462,Z462⟩,⟨Z1129,Z6775,Z1129,Z1129⟩,⟨Z1920,Z7437,Z1920,Z1920⟩,Z2840⟩,⟨⟨Z591,(R (R Z5256 u60 60) u124 124),Z591,Z591⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6900,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7649 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨Z801,Z5572,Z801,Z801⟩,⟨(R (R Z1658 u94 94) u128 128),Z7089,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u126 (R u110 Z2391 110) 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z4505 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1007 84),(R (R Z5833 u60 60) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,Z7268,Z1825,Z1825⟩,(R u116 Z2645 116)⟩,⟨⟨Z486,Z4946,Z486,Z486⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6811,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u110 Z1955 110),Z7475,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2865⟩,⟨⟨Z631,Z5330,Z631,Z631⟩,⟨Z1370,Z6925,Z1370,Z1370⟩,⟨Z2145,Z7713,Z2145,Z2145⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z679,Z5393,Z679,Z679⟩,⟨(R u84 Z1437 84),Z6975,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u43 Z2204 43),(R Z7759 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3824,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z873,(R (R Z5652 u60 60) u124 124),Z873,Z873⟩,⟨Z1718,Z7153,Z1718,Z1718⟩,(R u48 Z2459 48)⟩,⟨⟨(R u71 Z368 71),(R (R Z4704 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1056,(R Z6721 u28 28),Z1056,Z1056⟩,⟨Z1857,(R Z7355 u28 28),Z1857,Z1857⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨Z546,Z4996,Z546,Z546⟩,⟨Z1222,Z6857,Z1222,Z1222⟩,⟨(R u71 Z2010 71),Z7557,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2939 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z720 7),(R (R Z5429 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 Z1584 95),Z7012,(R u95 Z1584 95),(R u95 Z1584 95)⟩,(R u48 Z2260 48)⟩,⟨⟨Z295,(R (R Z4113 u60 60) u124 124),Z295,Z295⟩,⟨Z909,(R (R Z5715 u60 60) u124 124),Z909,Z909⟩,⟨Z1752,Z7198,Z1752,Z1752⟩,(R u121 Z2535 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4782 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6751,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1895,Z7404,Z1895,Z1895⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z578,Z5048,Z578,Z578⟩,⟨(R u121 Z1265 121),Z6886,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2059,Z7614,Z2059,Z2059⟩,(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u48 Z771 48),(R (R Z5519 u60 60) u124 124),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u95 Z1604 95),Z7054,(R u95 Z1604 95),(R u95 Z1604 95)⟩,(R u110 Z2323 110)⟩,⟨⟨(R u71 Z319 71),Z4338,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z958,(R (R Z5777 u60 60) u124 124),Z958,Z958⟩,⟨Z1792,Z7243,Z1792,Z1792⟩,(R u116 Z2602 116)⟩,⟨⟨Z470,Z4882,Z470,Z470⟩,⟨(R u7 Z1141 7),(R Z6783 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,(R Z7447 u28 28),Z1924,Z1924⟩,Z2850⟩,⟨⟨Z596,Z5274,Z596,Z596⟩,⟨Z1317,Z6906,Z1317,Z1317⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7673,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u95 Z3255 95)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3661,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z808 u112 112),(R (R Z5579 u60 60) u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1672 1),Z7107,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2401⟩,⟨⟨(R u7 Z336 7),Z4542,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5858 u60 60) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1833,Z7278,Z1833,Z1833⟩,Z2651⟩,⟨⟨Z490,(R (R Z4950 u60 60) u124 124),Z490,Z490⟩,⟨Z1197,(R Z6819 u28 28),Z1197,Z1197⟩,⟨Z1963,Z7485,Z1963,Z1963⟩,Z2873⟩,⟨⟨Z641,Z5342,Z641,Z641⟩,⟨Z1375,(R Z6936 u28 28),Z1375,Z1375⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7727,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u110 Z685 110),Z5403,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z6982 u28 28),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R u43 Z2212 43) u171 171),(R Z7765 u28 28),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨(R Z887 u20 20),Z5667,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1725,Z7159,Z1725,Z1725⟩,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨⟨Z387,(R (R Z4724 u60 60) u124 124),Z387,Z387⟩,⟨Z1064,Z6727,Z1064,Z1064⟩,⟨(R u116 Z1861 116),(R Z7359 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2731⟩,⟨⟨Z551,(R (R Z5010 u60 60) u124 124),Z551,Z551⟩,⟨(R u84 Z1226 84),Z6864,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2018 71),Z7580,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2946 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u95 (R u71 Z739 71) 95),Z5460,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1589 95),Z7022,(R u95 Z1589 95),(R u95 Z1589 95)⟩,(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨⟨(R u7 Z302 7),(R (R Z4246 u60 60) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z932,Z5743,Z932,Z932⟩,⟨Z1758,(R Z7205 u28 28),Z1758,Z1758⟩,(R u121 Z2544 121)⟩,⟨⟨Z446,Z4828,Z446,Z446⟩,⟨Z1105,Z6757,Z1105,Z1105⟩,⟨Z1902,(R Z7413 u28 28),Z1902,Z1902⟩,Z2825⟩,⟨⟨Z582,Z5055,Z582,Z582⟩,⟨(R u121 Z1274 121),Z6890,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2075,Z7627,Z2075,Z2075⟩,(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u48 Z778 48),Z5536,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z7060,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,Z2332⟩,⟨⟨(R u71 Z324 71),Z4408,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z999 84),(R (R Z5784 u60 60) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1815 u107 107),(R Z7251 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2629⟩,⟨⟨Z478,(R (R Z4901 u60 60) u124 124),Z478,Z478⟩,⟨(R u71 Z1161 71),Z6788,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1937,(R Z7452 u28 28),Z1937,Z1937⟩,Z2854⟩,⟨⟨Z609,Z5299,Z609,Z609⟩,⟨(R (R Z1337 u94 94) u122 122),Z6911,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 Z2117 121),(R Z7690 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3668,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u1 Z814 1),(R (R Z5596 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z7121,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u48 (R u43 Z2407 43) 48)⟩,⟨⟨(R u7 Z340 7),(R (R Z4582 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5864 u60 60) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1845,Z7293,Z1845,Z1845⟩,Z2657⟩,⟨⟨Z499,Z4973,Z499,Z499⟩,⟨(R Z1204 u20 20),Z6831,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z1977,Z7506,Z1977,Z1977⟩,Z2877⟩,⟨⟨Z649,Z5357,Z649,Z649⟩,⟨(R u95 Z1384 95),Z6941,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u110 Z2169 110),(R Z7744 u28 28),(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41425 ok41425)
