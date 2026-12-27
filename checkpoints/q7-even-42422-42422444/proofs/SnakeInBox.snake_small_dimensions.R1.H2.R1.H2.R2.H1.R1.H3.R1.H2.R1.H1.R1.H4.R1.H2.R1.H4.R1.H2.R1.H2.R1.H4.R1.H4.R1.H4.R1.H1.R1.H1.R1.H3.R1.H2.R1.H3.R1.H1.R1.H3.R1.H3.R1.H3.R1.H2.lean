import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37741 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326251) (lf 10738270240) (lf 90117)) (node (lf 1318945) (lf 1026932871938015239) (lf 1318945) (lf 1318945)) (node (lf 55530236715013) (lf 9371972912422530613306) (lf 55530236715013) (lf 55530236715013)) (node (lf 140202833862863) (lf 134705073422430) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 9740205143287027277830) (lf 3277151) (lf 936856486981271620) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 1117018061242564708) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 8265105225299742343240) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456909) (lf 1116976279532273688) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8043744270026546003992) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 9371981933915436531796) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 7453250299084138692628) (lf 811059) (lf 811059))) (node (node (lf 1261025489527685128) (lf 109960491499584) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1414164371814629418) (lf 8265105209906579554348) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12618104422856248672278) (lf 1103489670777962516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153061708313116862) (lf 90170288537626) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1597573) (lf 3211583) (lf 130852890460196) (lf 1597573)) (node (lf 123705863905425) (lf 1026937269984591879) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 1026932871938015296) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332689952801) (lf 6125012661583527231496) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155085) (lf 3309929) (lf 130854232637544) (lf 1155085)) (node (lf 101166882259080) (lf 7379472332187444281368) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 9150620998433449492552) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108016365720617126) (lf 7453205258689818394636) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161191059) (lf 954857684640038923) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 9371972893730832941080) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 8412724223781565628506) (lf 14027448525) (lf 14027448525)) (node (lf 2007253) (lf 114359142055956) (lf 2007253) (lf 2007253))) (node (node (lf 828750302635278472) (lf 123151745286155) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844155546) (lf 9372062976718496792620) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275530) (lf 1103486373048336416) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 12349292570) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 909828291207708714) (lf 4630585349)) (node (lf 11476983971) (lf 1035945568885194759) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1144031961552699456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005126304) (lf 91268592222216) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 253963) (lf 3473785) (lf 122058944790596) (lf 253963)) (node (lf 26941055131661) (lf 8412553050711841521688) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 8265123241897275113548) (lf 114912724082885) (lf 114912724082885)) (node (lf 827437) (lf 999900281742016524) (lf 827437) (lf 827437))) (node (node (lf 117108257235077) (lf 102263641604154) (lf 117108257235077) (lf 117108257235077)) (node (lf 3422855189) (lf 954857684640202796) (lf 3422855189) (lf 3422855189)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 7453223278585886048278) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539877081226) (lf 139647305891904) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 8412616119798322495546) (lf 12819325103) (lf 12819325103)) (node (lf 15101305051) (lf 1103512761730449446) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 130852219371546) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3342673) (lf 999900284157935664) (lf 1105927)) (node (lf 11611185285) (lf 1144034160575987719) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 7822338331533634011208) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778806309) (lf 7453367386077380771848) (lf 6778806309) (lf 6778806309))) (node (node (lf 1695903) (lf 136348502523915) (lf 13556842570) (lf 1695903)) (node (lf 103915460010125) (lf 8043681219631762702360) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 8412679184486756958292) (lf 5436465223) (lf 5436465223)) (node (lf 17114718439) (lf 7453160227091591118868) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 1026922978682372154) (lf 10268893331) (lf 10268893331)) (node (lf 16577454247) (lf 9371846803936382615596) (lf 16577454247) (lf 16577454247)) (node (lf 186922681647124) (lf 1103492968507588616) (lf 186922681647124) (lf 186922681647124)) (node (lf 1810621) (lf 108861718052886) (lf 1810621) (lf 1810621))) (node (node (lf 4228112411) (lf 1035937872303685639) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 9150539925943575281722) (lf 5033746499) (lf 5033746499)) (node (lf 52232909938767) (lf 1103490773510832196) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 999900283084193824) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 96768029491236) (lf 286727)) (node (lf 53330676293663) (lf 1035940073810214988) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853827) (lf 954873077803057216) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610245099679) (lf 7453115184498247565320) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 13490069641) (lf 3408225) (lf 936857586492899398) (lf 13490069641)) (node (lf 12416589991) (lf 1117019160485757030) (lf 12416589991) (lf 12416589991)) (node (lf 110514207752328) (lf 9371909869724328706120) (lf 110514207752328) (lf 110514207752328)) (node (lf 108203214782563847118798886) (lf 7305586270103599759372) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940553) (lf 837764092583575559) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 9150548914451132366872) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 8486484176279750525014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 909828289731313684) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462613) (lf 116553870213127) (lf 101715094462613) (lf 101715094462613)) (node (lf 105016045559987) (lf 9371909854331165917228) (lf 105016045559987) (lf 105016045559987)) (node (lf 122609976533143) (lf 1103469879702585366) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249067233) (lf 91269800181786) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597575) (lf 3326271) (lf 101166210678822) (lf 1597575)) (node (lf 123156108132496) (lf 1035944469373550603) (lf 123156108132496) (lf 123156108132496)) (node (lf 7822338331541218279556) (lf 963886874261880896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457250336) (lf 7453178234893030866952) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112709673787525) (lf 3342703) (lf 108864402407486) (lf 112709673787525)) (node (lf 10994520702000933650442) (lf 8043555118842196099096) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 8043735291414593568844) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 828752500785184780) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013756563) (lf 1008900883591462956) (lf 12013756563) (lf 12013756563)) (node (lf 1450157) (lf 837764092986343468) (lf 1450157) (lf 1450157)) (node (lf 123709085556937) (lf 8486529214475047567450) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 6125012669280108625942) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107160603) (lf 125351036977163) (lf 6107160603) (lf 6107160603)) (node (lf 12685099180) (lf 963872580610555962) (lf 12685099180) (lf 12685099180)) (node (lf 12765570287405265141786) (lf 1103512761327796256) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 108861986488346) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 7453376411968333201450) (lf 4630814725)) (node (lf 15235113123) (lf 1117010364392734806) (lf 15235113123) (lf 15235113123)) (node (lf 118211393167559) (lf 1117012562409111616) (lf 118211393167559) (lf 118211393167559)) (node (lf 6913040483) (lf 96766150443016) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187979) (lf 3219847) (lf 111063962566726) (lf 1187979)) (node (lf 3288703013) (lf 900803493190172696) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 8412724216084984234060) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 7305793435686459179020) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954846693886673028) (lf 900822189384204346) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 20669825044) (lf 1026915279751872556) (lf 20669825044) (lf 20669825044)) (node (lf 6107586579) (lf 1103458883646619656) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161192) (lf 93468555034646) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214764557) (lf 963880277192015879) (lf 2214764557) (lf 2214764557)) (node (lf 140200551866527) (lf 7822338323837052616762) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 1103503966308384816) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 7453223284083444187168) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3490133) (lf 107763951239216) (lf 581639)) (node (lf 1026915284114751620) (lf 1026943867054456843) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 8412634141893413404744) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 7674755336560062316552) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957193) (lf 83567178874887) (lf 14899019870) (lf 1140957193)) (node (lf 846771849111306380) (lf 9150485864056349065240) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989323) (lf 8412697198885266473044) (lf 6375989323) (lf 6375989323)) (node (lf 17248936145) (lf 7453178241490100633620) (lf 17248936145) (lf 17248936145))) (node (node (lf 14429659287) (lf 1035930178205564986) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270054) (lf 8265060173910305767468) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 117112149942421) (lf 134699302060040) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640414) (lf 111060741341206) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 1117002667811340360) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8412679170193105797178) (lf 15235326147) (lf 15235326147)) (node (lf 69825364418639) (lf 134703328591940) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522845) (lf 7453367399271520305184) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 7453340379872779288612) (lf 286739)) (node (lf 4362346513) (lf 1144026463994478603) (lf 4362346513) (lf 4362346513)) (node (lf 125908377182403) (lf 1026930672914726976) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699579551) (lf 81372987424776) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 106507) (lf 3539297) (lf 936859785516154954) (lf 106507)) (node (lf 11879620745) (lf 1144040758250029158) (lf 11879620745) (lf 11879620745)) (node (lf 50033081294923) (lf 9150566955237920948296) (lf 50033081294923) (lf 50033081294923)) (node (lf 127008828350631) (lf 6272586616372495335436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7674638256168252833928) (lf 94562295316491) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 9150566928849641881624) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 8486511197877514797142) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 7453367392674450538516) (lf 2023635) (lf 2023635))) (node (node (lf 88520954912905) (lf 117656804573248) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648923) (lf 9371927868729675431980) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917328870719638) (lf 1103496267982045206) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 7453250302382673575962) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3440961) (lf 108862791794726) (lf 1335443)) (node (lf 2885984291) (lf 1144030862645379156) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 1035944469373550656) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 141302345490641) (lf 828750301493461000) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918813498284261508) (lf 3424627) (lf 909831585313407038) (lf 918813498284261508)) (node (lf 11611234467) (lf 9371720692151699734552) (lf 11611234467) (lf 11611234467)) (node (lf 5436448843) (lf 9150539935839179931724) (lf 5436448843) (lf 5436448843)) (node (lf 16040681643) (lf 91268860657676) (lf 16040681643) (lf 16040681643))) (node (node (lf 1677893651) (lf 1035922481355735084) (lf 1677893651) (lf 1677893651)) (node (lf 483379) (lf 7896044227642150830124) (lf 483379) (lf 483379)) (node (lf 14027432081) (lf 9371981937213971415130) (lf 14027432081) (lf 14027432081)) (node (lf 17114800375) (lf 7305604289999667413014) (lf 17114800375) (lf 17114800375))) (node (node (lf 102815008776339) (lf 126450682822667) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956091) (lf 1035930175722225722) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066955) (lf 16443015204) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 111061009776666) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 909820590197129258) (lf 13221568645)) (node (lf 6778298403) (lf 1008926172358901850) (lf 6778298403) (lf 6778298403)) (node (lf 127008023044291) (lf 1117015860944044096) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 936849886690279432) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 3408255) (lf 122059079008326) (lf 1695889)) (node (lf 103915728511147) (lf 981868287690801176) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 8486529206778466173004) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089199) (lf 891789699013197836) (lf 2089199) (lf 2089199))) (node (node (lf 47830433718291) (lf 954865381221548039) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819308711) (lf 7527172396562072010796) (lf 12819308711) (lf 12819308711)) (node (lf 14295916691) (lf 1103472077786349576) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 999900282413105174) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 156132396138508) (lf 981894678989979720) (lf 156132396138508) (lf 156132396138508)) (node (lf 35738356162593) (lf 8412634134196832010298) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 134704134553680) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424537) (lf 747685506053357600) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1630343) (lf 3490135) (lf 114361021104176) (lf 1630343)) (node (lf 1324114368157466630) (lf 1117015860944044043) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729259970569) (lf 7896161336625625464904) (lf 57729259970569) (lf 57729259970569)) (node (lf 134155788370084) (lf 8781559980984648679432) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 2214731785) (lf 954846692946640920) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 8486421091800106762264) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 17181819088) (lf 7010483405318030360596) (lf 17181819088) (lf 17181819088))) (node (node (lf 14429708439) (lf 1116994971498381370) (lf 14429708439) (lf 14429708439)) (node (lf 1107989973884518550) (lf 9371864818334892130348) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1098995421161226388) (lf 1103489670241091596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358953199) (lf 130851950936086) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14966595743) (lf 1144024264971190283) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 9150566947541339553850) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424395685918) (lf 134703462809670) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211559) (lf 7674737335355692335136) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 111061680865316) (lf 1106053)) (node (lf 53328528744465) (lf 1008922871206674439) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377215173) (lf 954875276826345536) (lf 125908377215173) (lf 125908377215173)) (node (lf 9371954918371161129118) (lf 7453160220494521352200) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1155211) (lf 3359079) (lf 14899675230) (lf 1155211)) (node (lf 101166882275492) (lf 1144050653250650123) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175202411205714526218) (lf 9150593976835685220424) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720846534) (lf 84671790792716) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812127763) (lf 918828891043889196) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 9150593950447406153752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 9371972927815693402198) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 108861583835156) (lf 1728691) (lf 1728691))) (node (node (lf 6789122479188201341064) (lf 119855827861568) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911211163) (lf 8486529189186280128556) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 1103512760656707606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 7453277323980437848090) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3195205) (lf 11140923430) (lf 1089541)) (node (lf 11208532131) (lf 1008923973335646294) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 1008923970718318656) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345375905) (lf 87970057289736) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 139275) (lf 3375481) (lf 7453376426261984362564) (lf 139275)) (node (lf 12550758563) (lf 7822257240352062128152) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 8412679180088710447180) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973564586) (lf 7305703363693911605260) (lf 15973564586) (lf 15973564586))) (node (node (lf 5704458261) (lf 1116987274648551468) (lf 5704458261) (lf 5704458261)) (node (lf 1466531) (lf 9150422824656682041388) (lf 1466531) (lf 1466531)) (node (lf 15101206673) (lf 9371972933313251541088) (lf 15101206673) (lf 15101206673)) (node (lf 17114783975) (lf 8781343815899115896854) (lf 17114783975) (lf 17114783975))) (node (node (lf 837756402512576650) (lf 136347495432203) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 7822320309438543102010) (lf 69823216705567) (lf 69823216705567)) (node (lf 999920078253867210) (lf 1103492970520854566) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 114359544709146) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 130853293113386) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1035947767908483083) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 1144039658134208576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 7231979435594699227144) (lf 1859779) (lf 1859779))) (node (node (lf 1302663) (lf 9060220939) (lf 1071965570348154950) (lf 1302663)) (node (lf 103915460059277) (lf 1143997876692058136) (lf 103915460059277) (lf 103915460059277)) (node (lf 990904631520952460) (lf 9371981929517390020684) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 122055186694156) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 981886979388424203) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577405095) (lf 8265042159511796252716) (lf 16577405095) (lf 16577405095)) (node (lf 14698569923) (lf 134702523547656) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 104463671476246) (lf 2105565) (lf 2105565))) (node (node (lf 2214846487) (lf 1026930672914726919) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 8043735281518988918842) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690001999) (lf 1103490773108179006) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 792721502327144480) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9739988966106397196292) (lf 3473755) (lf 909831590682116158) (lf 9739988966106397196292)) (node (lf 1433767) (lf 1035953265466703883) (lf 1433767) (lf 1433767)) (node (lf 12101532530700077006856) (lf 8486457146985404858440) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 57731273482311) (lf 130851011411976) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 5436088337) (lf 1008889888743620632) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 8412670144302153367576) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 8486529211176512684116) (lf 14966989007) (lf 14966989007)) (node (lf 17181573296) (lf 720657311219318804) (lf 17181573296) (lf 17181573296))) (node (node (lf 13745439023113) (lf 1144016569262653498) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 8412670155297269645356) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470535) (lf 134699570495500) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773386943) (lf 7305631313796454940698) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095703) (lf 963882479503720524) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 9150593969139103825978) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025195679) (lf 134704133898320) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 111061412429856) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 130852622024736) (lf 155653)) (node (lf 2214846489) (lf 1026932871938015243) (lf 2214846489) (lf 2214846489)) (node (lf 55531042086981) (lf 9150620990736868098106) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862815) (lf 134706147213416) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10268778629) (lf 3318163) (lf 13154844740) (lf 10268778629)) (node (lf 11879637157) (lf 1144039658134208519) (lf 11879637157) (lf 11879637157)) (node (lf 114362699792580) (lf 8412679177889687191624) (lf 114362699792580) (lf 114362699792580)) (node (lf 61029808136231) (lf 7674512144379207122956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940557) (lf 1116976279800709144) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 8265105198911463276568) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 9372062998708729348180) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 93468420816916) (lf 679987) (lf 679987))) (node (node (lf 1261025489527668744) (lf 112159246352448) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1414164371814629402) (lf 8412679162496524402732) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976631495) (lf 1103492969312894996) (lf 122609976631495) (lf 122609976631495)) (node (lf 1148553160883421374) (lf 6272640667264605274138) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1138823) (lf 3244351) (lf 96768163708966) (lf 1138823)) (node (lf 88521290481808) (lf 1026937269984591883) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840311429) (lf 1035940071326974016) (lf 125907840311429) (lf 125907840311429)) (node (lf 193520556818512) (lf 6272586614173472079880) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 5167751181) (lf 3342697) (lf 7453367415764194721854) (lf 5167751181)) (node (lf 1400875) (lf 7527046284777389129752) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 9371981927318366765128) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 87970325725196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 963864887317676076) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 9150620972045170425880) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 8486511200076538052698) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 122055723565076) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635262088) (lf 123154631229504) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846779546229620890) (lf 900822184887844922) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224275482) (lf 16442982432) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 7453340374375221149722) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 12349423658) (lf 2483134469)) (node (lf 12013854883) (lf 1035945571099918422) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1008926169741606976) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1153045214564843680) (lf 7010528434717234380808) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 647199) (lf 3506553) (lf 13154189380) (lf 647199)) (node (lf 3288703019) (lf 8486340027006813945880) (lf 3288703019) (lf 3288703019)) (node (lf 121510062301387) (lf 8412697194487219961932) (lf 121510062301387) (lf 121510062301387)) (node (lf 630829) (lf 101164465848332) (lf 630829) (lf 630829))) (node (node (lf 83572884127876) (lf 102258876825611) (lf 83572884127876) (lf 83572884127876)) (node (lf 20669939748) (lf 963864884029161516) (lf 20669939748) (lf 20669939748)) (node (lf 6107619411) (lf 9371981942711529554020) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 90170020102166) (lf 2023639) (lf 2023639))) (node (node (lf 2214813717) (lf 918844284206678088) (lf 2214813717) (lf 2214813717)) (node (lf 12819325087) (lf 8486403096093294919738) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 1103492970789290026) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 8781650062872800903194) (lf 3162391) (lf 3162391)))) (node (node (node (lf 73735) (lf 3375445) (lf 101166881767472) (lf 73735)) (node (lf 15369347237) (lf 1144034161180262490) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 7896125307828606435400) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 107761266884616) (lf 7047258181) (lf 7047258181))) (node (node (lf 1695919) (lf 837753097467133959) (lf 130855440597066) (lf 1695919)) (node (lf 846773498580123812) (lf 8265042148516679974936) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6376005711) (lf 8486466160781729382484) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 82473304375316) (lf 16040911055) (lf 16040911055))) (node (node (lf 118207768879251) (lf 1026922976333217803) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577454231) (lf 7822338316140471222316) (lf 16577454231) (lf 16577454231)) (node (lf 1531270608053633044) (lf 1103496267042521096) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140753864720572) (lf 8191246163922941165590) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 6375596059) (lf 1035937874518523976) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 9371900854828492554298) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 1103496271069052996) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391773) (lf 101165808025632) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3326257) (lf 909828290805055524) (lf 155659)) (node (lf 2214797329) (lf 1117004866834595916) (lf 2214797329) (lf 2214797329)) (node (lf 125907571876035) (lf 963880277192015936) (lf 125907571876035) (lf 125907571876035)) (node (lf 140202699612367) (lf 76974940848136) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 13490135177) (lf 3440993) (lf 13289062470) (lf 13490135177)) (node (lf 11879637129) (lf 1117019159478976523) (lf 11879637129) (lf 11879637129)) (node (lf 114362699792520) (lf 8265123239698251857992) (lf 114362699792520) (lf 114362699792520)) (node (lf 108203214755541699262988326) (lf 7453160222693544607756) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11879587985) (lf 837764092583575563) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 9371909843336049639448) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 12349243412) (lf 2007251) (lf 2007251))) (node (node (lf 88520954929289) (lf 116557292929088) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559979) (lf 8265123224305089069100) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653068439) (lf 1103472078725873686) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105593) (lf 8191102050933888303130) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1071957877524906022) (lf 1204363)) (node (lf 1008894837821472912) (lf 1117009264881107028) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 981901273039798336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556703776) (lf 84671522357256) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 112711552868493) (lf 3482023) (lf 891817186803892286) (lf 112711552868493)) (node (lf 102816082665643) (lf 8264916047727113371672) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 8265096220299510841420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361843598295112) (lf 7231862344203410636812) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 14161240211) (lf 1008900880973791243) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 7379535393577343860780) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 9150612001129799385178) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 6272586621870053474326) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959644179) (lf 125353654517824) (lf 3959644179) (lf 3959644179)) (node (lf 1564735) (lf 981886979388473402) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 1103473179177041956) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 8191246166121964421146) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 108863060230186) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 1117010363385823243) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 1144034160575987776) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504023779) (lf 882806691161735176) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 3416479) (lf 8191264204709729747014) (lf 1187975)) (node (lf 3288702989) (lf 918817891968090136) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301381) (lf 8486511192379956658252) (lf 121510062301381) (lf 121510062301381)) (node (lf 1648378493358686254) (lf 107761535320076) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 116558232961156) (lf 918836583665713159) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819308723) (lf 1035922479140831276) (lf 12819308723) (lf 12819308723)) (node (lf 14430150867) (lf 1103464381204840456) (lf 14430150867) (lf 14430150867)) (node (lf 25233924214) (lf 96767089967126) (lf 25233924214) (lf 25233924214))) (node (node (lf 1279039888104259596) (lf 963880280480464968) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 17114325167) (lf 7896125300132025040954) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 134703329247300) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 90170691190816) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122439) (lf 3539285) (lf 108863462883376) (lf 1122439)) (node (lf 1368103) (lf 1035951068658057312) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 8486421118188385828936) (lf 57729259986953) (lf 57729259986953)) (node (lf 13134550210374361710628) (lf 111059801817096) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 2214731789) (lf 83571943931928) (lf 15972810856) (lf 2214731789)) (node (lf 846773498580074636) (lf 9371846792941266337816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731147) (lf 8486484175180238897236) (lf 7449731147) (lf 7449731147)) (node (lf 17248936113) (lf 84672327663636) (lf 17248936113) (lf 17248936113))) (node (node (lf 10671546515) (lf 1116994970222804999) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974287270038) (lf 8412634126500250615852) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 121510330671253) (lf 1103512759717183496) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640382) (lf 114359276273686) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805829787) (lf 1117002668079775816) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 8486466146488078221370) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418591) (lf 1103496271203270726) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195173) (lf 107762877497376) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3506485) (lf 104464611000356) (lf 548883)) (node (lf 6509830161) (lf 963886877550231636) (lf 6509830161) (lf 6509830161)) (node (lf 117111747322053) (lf 1035937872303685696) (lf 117111747322053) (lf 117111747322053)) (node (lf 9371954918371161194702) (lf 5903633718300100444168) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 221195) (lf 3375461) (lf 13557497930) (lf 221195)) (node (lf 12416491657) (lf 1144040757645852683) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 9371927884122838220872) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941383) (lf 828747003226963980) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 900814488306286599) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 9371927857734559154200) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395921) (lf 9150593984532266614870) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023603) (lf 7674728321559367811092) (lf 2023603) (lf 2023603))) (node (node (lf 101715631349909) (lf 117653516058635) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399583387) (lf 8412724198492798189612) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108007568553951382) (lf 16442900502) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 93468823470106) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3506497) (lf 111061815083046) (lf 1597587)) (node (lf 2886000675) (lf 1144030862041055243) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1117009263874179136) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 7305631303900850290696) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 114361960628286) (lf 7527046280383705464964)) (node (lf 12550774955) (lf 837753097870065688) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 9371900864724097204300) (lf 44535388921869) (lf 44535388921869)) (node (lf 15235375275) (lf 7453250294686092181516) (lf 15235375275) (lf 15235375275))) (node (node (lf 172051) (lf 1035922479140667403) (lf 172051) (lf 172051)) (node (lf 417827) (lf 8043618180232095678508) (lf 417827) (lf 417827)) (node (lf 15101206729) (lf 9372063002007264231514) (lf 15101206729) (lf 15101206729)) (node (lf 16712130791) (lf 7453178242589612261398) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 126453166161984) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956079) (lf 1116994970222854202) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066907) (lf 134701181108260) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 8191264180520473935898) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 114360618450986) (lf 10000375941)) (node (lf 3020201989) (lf 1008926172627337306) (lf 3020201989) (lf 3020201989)) (node (lf 127008023109831) (lf 1144037459110920256) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892579) (lf 12349145096) (lf 1892579) (lf 1892579))) (node (node (lf 1302667) (lf 3441023) (lf 13288407110) (lf 1302667)) (node (lf 97318390292621) (lf 1026904284635594776) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 9150611993433217990732) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1958095) (lf 8781541968785162420236) (lf 1958095) (lf 1958095))) (node (node (lf 47830836387863) (lf 954865381221548043) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819308695) (lf 7822320301741961707564) (lf 12819308695) (lf 12819308695)) (node (lf 14698602707) (lf 1103473177297993736) (lf 14698602707) (lf 14698602707)) (node (lf 136905708437688) (lf 101165136936982) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 156132798791692) (lf 1008916274136809479) (lf 156132798791692) (lf 156132798791692)) (node (lf 175926223028272) (lf 8486421110491804434490) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034767) (lf 2007224) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 7453250305681208459296) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3359067) (lf 122057602613296) (lf 1122313)) (node (lf 1324114368627269638) (lf 1117015862219309152) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729796874249) (lf 8043735289215570313288) (lf 57729796874249) (lf 57729796874249)) (node (lf 1099004218327990436) (lf 114358336749576) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3288473609) (lf 954846693215076376) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 9150503878454858579992) (lf 4228259887) (lf 4228259887)) (node (lf 100949364644900102929465414) (lf 8486511196778003169364) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17181819056) (lf 7453205263087864905748) (lf 17181819056) (lf 17181819056))) (node (node (lf 7895918115861830975622) (lf 1144016568389681159) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515673) (lf 7896161321232462676012) (lf 1515673) (lf 1515673)) (node (lf 9003002017000365523092) (lf 1103490769752735756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358887615) (lf 6125039693076896153626) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671579287) (lf 1144024265844047944) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 9371927876426256826426) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195735) (lf 1103512763877933126) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 108862389141536) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 114360215797796) (lf 1138821)) (node (lf 53330676293657) (lf 1008922873824018516) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853765) (lf 963882476215304256) (lf 117111478853765) (lf 117111478853765)) (node (lf 9371954918370892693662) (lf 82472499068936) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1269899) (lf 3408231) (lf 1507432) (lf 1269899)) (node (lf 96768164659336) (lf 1144050654123114616) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175256455500754599946) (lf 9371954905720602493000) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720846502) (lf 8781343810401557757964) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10134659219) (lf 918828887084204043) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 9371954879332323426328) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502292496) (lf 9150621006130030886998) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1108019663920054450) (lf 7674755343157132083220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 720660063086346376) (lf 119852807749643) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 102816351084699) (lf 9150611975841031946284) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 16442933274) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 96767358402586) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3227973) (lf 130853024677926) (lf 872488965)) (node (lf 11476967587) (lf 1026938369496236039) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1026938369496236096) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153045214564942032) (lf 720650714149552136) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 253969) (lf 3408249) (lf 108864805060676) (lf 253969)) (node (lf 6862972516324592599178) (lf 7896044216647034552344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448781) (lf 8486466156383682871372) (lf 5436448781) (lf 5436448781)) (node (lf 15168258218) (lf 96766418878476) (lf 15168258218) (lf 15168258218))) (node (node (lf 172037) (lf 1116987273641295883) (lf 172037) (lf 172037)) (node (lf 1466515) (lf 9371783753541599313964) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 9150621011627589025888) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783959) (lf 828750302432985110) (lf 17114783959) (lf 17114783959))) (node (node (lf 981871590588432522) (lf 136348770959424) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732417495893935505438) (lf 7896107285733515526202) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253867162) (lf 1103496269055787046) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 8781587012478017601562) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 891813893100847152) (lf 13221666949)) (node (lf 11611185315) (lf 1117012563415990362) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489772093574) (lf 1117019159478976576) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859747) (lf 7453340364479616499720) (lf 1859747) (lf 1859747))) (node (node (lf 1433735) (lf 117656804573195) (lf 114362765934666) (lf 1433735)) (node (lf 103915728511141) (lf 7527172385566955733016) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989720716) (lf 9372062994310682837068) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040911023) (lf 9396092940) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777031044749778950) (lf 1008908580172857402) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16577405079) (lf 8412616112101741101100) (lf 16577405079) (lf 16577405079)) (node (lf 14698569875) (lf 1103486371437723656) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 8191210135125922136086) (lf 2105533) (lf 2105533))) (node (node (lf 4228128799) (lf 1026930675263766600) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8265096210403906191418) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 16443228222) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 891813892027105312) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 12752191550) (lf 79791760533807327459983364)) (node (lf 1892519) (lf 1035953267949748324) (lf 1892519) (lf 1892519)) (node (lf 114912455614661) (lf 9150539933640156676168) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029942616135) (lf 5903624713299868942348) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436219409) (lf 1026904286984699928) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 8486457120597125791768) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 9150611997831264501844) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 7453223277486374420500) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 109955995140103) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 1103464382010146836) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708850118878) (lf 7453205266386399789082) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14966579351) (lf 963882476215304203) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 9371954898024021098554) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025162959) (lf 16443490398) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 909815092638990368) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 7453250307880231714852) (lf 286725)) (node (lf 4362346527) (lf 1026932874555457612) (lf 4362346527) (lf 4362346527)) (node (lf 97926681079912863791333380) (lf 9372062984415078187066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245099727) (lf 5903588682303826657288) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 13490004101) (lf 3342687) (lf 107764488405060) (lf 13490004101)) (node (lf 12416508069) (lf 1144039658134208523) (lf 12416508069) (lf 12416508069)) (node (lf 936859236700815496) (lf 8486466154184659615816) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 65427854647335) (lf 81373255860236) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10805715081) (lf 1143997877296545816) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 8412679151501408124952) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 8265123247394833252438) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 96766955749396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88520954929301) (lf 112155286831115) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814563866) (lf 8486466138791496826924) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 118211661586583) (lf 16442884116) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067257) (lf 7231871359099246788634) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1204359) (lf 3277119) (lf 891813892429758502) (lf 1204359)) (node (lf 1008894837821472912) (lf 1026937272601968724) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182341) (lf 1117004865827602496) (lf 125908377182341) (lf 125908377182341)) (node (lf 193520556818464) (lf 7010456377123196321800) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 107764890763326) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 7822194189957278826520) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 9372062992111659581512) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498697) (lf 8191075021639542636556) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013723795) (lf 981879282806915079) (lf 12013723795) (lf 12013723795)) (node (lf 1450159) (lf 9371981900930087698456) (lf 1450159) (lf 1450159)) (node (lf 14027448521) (lf 9150593986731289870426) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 9932963860) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 125351036977159) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 918836583665762362) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224209946) (lf 1103503965234642976) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 104463939911706) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 7453340383171314171946) (lf 2483200005)) (node (lf 15235080355) (lf 1035945568885194763) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 1026940568519524416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214430625952) (lf 7453250292487068925960) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 647215) (lf 3539321) (lf 130855037943876) (lf 647215)) (node (lf 24741897609229) (lf 9150422813661565763608) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 9150566957436944203852) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7453340366678639755276) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 102263910039610) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 20669939732) (lf 981879282807078956) (lf 20669939732) (lf 20669939732)) (node (lf 5839151171) (lf 9372063007504822370404) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 91269531746326) (lf 2039929) (lf 2039929))) (node (node (lf 2214813709) (lf 954873081225707592) (lf 2214813709) (lf 2214813709)) (node (lf 17114325179) (lf 9150485882748046737466) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 16443064362) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 828752502127362080) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3391829) (lf 7453340386469849055280) (lf 188423)) (node (lf 15369281669) (lf 1026943867054456839) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 8043699260418551283784) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 7453376393276635529224) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842271574581133446) (lf 837753097467133963) (lf 13959495760) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 8412616101106624823320) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 9150548947436481200212) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 5903651739295679725588) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671562903) (lf 1026922978950807610) (lf 10671562903) (lf 10671562903)) (node (lf 16577257623) (lf 7896125292435443646508) (lf 16577257623) (lf 16577257623)) (node (lf 1531270608053633044) (lf 16442785800) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089087) (lf 891795196571336726) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 1035937872303685643) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 8043744288718243676218) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 16443277380) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 7453340377673756033056) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 936849888569327652) (lf 286731)) (node (lf 4362346521) (lf 1117004865827602443) (lf 4362346521) (lf 4362346521)) (node (lf 117111747289283) (lf 981894675969933376) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612319) (lf 828743704423596040) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 108864000032838) (lf 7379382255801213173892)) (node (lf 12416508041) (lf 1117019160754192486) (lf 12416508041) (lf 12416508041)) (node (lf 114362699776136) (lf 8412697192288196706376) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407143526599) (lf 82472767504396) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027071633) (lf 837764098019508268) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 8265123213309972791320) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412365) (lf 9371927891819419615318) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 101165002719252) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349911) (lf 116553870213131) (lf 101715631349911) (lf 101715631349911)) (node (lf 105016045559963) (lf 8412697176895033917484) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804116066455) (lf 1103473178237517846) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018081) (lf 6494019610548032061466) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3375425) (lf 104464745218086) (lf 1335435)) (node (lf 123156108083344) (lf 1117009263874179083) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670170696942895236) (lf 1008922871206674496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025212113) (lf 8781343808202534502408) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552835717) (lf 3359091) (lf 7674755366246876266558) (lf 112711552835717)) (node (lf 11745468587) (lf 8412490000317058220056) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 8412670172889455689804) (lf 1679437) (lf 1679437)) (node (lf 16040878283) (lf 7453223273088327909388) (lf 16040878283) (lf 16040878283))) (node (node (lf 7748434236364146507923) (lf 1026915279751708683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 7527109346167288709164) (lf 1450129) (lf 1450129)) (node (lf 15101206733) (lf 9371972930014716657754) (lf 15101206733) (lf 15101206733)) (node (lf 8523800663) (lf 828747003898052630) (lf 8523800663) (lf 8523800663))) (node (node (lf 6107389979) (lf 126450682822663) (lf 6107389979) (lf 6107389979)) (node (lf 35738356244527) (lf 1008908577555349562) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610379350171) (lf 1103490771363348516) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 8781541976481743814682) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 7674755355251759988778) (lf 10000343173)) (node (lf 1351717) (lf 1144031962157006934) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1026943867054456896) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 891813890416492552) (lf 1876195) (lf 1876195))) (node (node (lf 1302673) (lf 3359103) (lf 909835983359918150) (lf 1302673)) (node (lf 3020201997) (lf 954846689523925016) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 9150593979034708475980) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648386740299874350) (lf 7453376395475658784780) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 116558434312324) (lf 918836583665713163) (lf 116558434312324) (lf 116558434312324)) (node (lf 12416606375) (lf 1116987273641459756) (lf 12416606375) (lf 12416606375)) (node (lf 14698586323) (lf 1103466580228128776) (lf 14698586323) (lf 14698586323)) (node (lf 25233924200) (lf 909828289865531414) (lf 25233924200) (lf 25233924200))) (node (node (lf 156132798840852) (lf 963880277192015883) (lf 156132798840852) (lf 156132798840852)) (node (lf 17114325151) (lf 8043699252721969889338) (lf 17114325151) (lf 17114325151)) (node (lf 1008927827197329612) (lf 134703463465030) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3359063) (lf 891809490222497840) (lf 1237127)) (node (lf 1324083581831888902) (lf 1035951066443415563) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 57729796874309) (lf 9150503904843137646664) (lf 57729796874309) (lf 57729796874309)) (node (lf 125909316706469) (lf 8191264170624869285896) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288473613) (lf 900803497418096664) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 7822338305145354944536) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 9150566961834990714964) (lf 6375989319) (lf 6375989319)) (node (lf 16040730801) (lf 6272613642368306118676) (lf 16040730801) (lf 16040730801))) (node (node (lf 118208171532435) (lf 1116994971229945914) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107986675349635222) (lf 8486421102795223040044) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1098999269653364932) (lf 1103478675124649996) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884563509310) (lf 122055857782806) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829783) (lf 1144024264971190279) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 9150548933142830039098) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 16443293766) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227941) (lf 882793494874718240) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 108862657576996) (lf 548899)) (node (lf 6510092321) (lf 981901273039798283) (lf 6510092321) (lf 6510092321)) (node (lf 125907840344261) (lf 1117002666804314176) (lf 125907840344261) (lf 125907840344261)) (node (lf 8265145767599913156766) (lf 828744803935240200) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 352267) (lf 3391845) (lf 13960151120) (lf 352267)) (node (lf 12416589961) (lf 1144040758518464614) (lf 12416589961) (lf 12416589961)) (node (lf 50033081278531) (lf 8412724213885960978504) (lf 50033081278531) (lf 50033081278531)) (node (lf 131407143297191) (lf 7305604284502109274124) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 900814492534374444) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 8412724187497681911832) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 8486529212276024311894) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 107762072190996) (lf 1859795) (lf 1859795))) (node (node (lf 101715094446217) (lf 117657073008704) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276715) (lf 9150593961442522431532) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108003719927611542) (lf 1103503964563554326) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 828759098794573850) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3522881) (lf 114360350015526) (lf 1597603)) (node (lf 3422871587) (lf 981902375571374166) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 1144030862041055296) (lf 47833655337027) (lf 47833655337027)) (node (lf 141302345490593) (lf 7453205256490795139080) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 918828891648401546) (lf 3539315) (lf 122058542137406) (lf 918828891648401546)) (node (lf 11745452195) (lf 7379535382582227583000) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 8043744298613848326220) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973761226) (lf 93467883945996) (lf 15973761226) (lf 15973761226))) (node (node (lf 204821) (lf 1035922481624170540) (lf 204821) (lf 204821)) (node (lf 417811) (lf 8264979109117012951084) (lf 417811) (lf 417811)) (node (lf 123709085524113) (lf 8486529217773582450784) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130775) (lf 84672461881366) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073901723) (lf 136347495432199) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956063) (lf 1144016568389730362) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245001371) (lf 1103512761596231716) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 909811794104107034) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 122057199960106) (lf 11074117765)) (node (lf 6778363941) (lf 1026940568519524363) (lf 6778363941) (lf 6778363941)) (node (lf 7896134315035445444742) (lf 1035953265466703936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007363) (lf 999900281473581064) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433739) (lf 3506559) (lf 130855172161606) (lf 1433739)) (node (lf 103915460059301) (lf 1035911484024553496) (lf 103915460059301) (lf 103915460059301)) (node (lf 936861435992506508) (lf 9371972922318135263308) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958063) (lf 111060070252556) (lf 1958063) (lf 1958063))) (node (node (lf 10256524826167014998022) (lf 963872583899070522) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16577454265) (lf 7896107278036934131756) (lf 16577454265) (lf 16577454265)) (node (lf 14430134467) (lf 1103475376321282056) (lf 14430134467) (lf 14430134467)) (node (lf 140754200461496) (lf 7305766419586253045782) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1302559) (lf 1008916276754251848) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 9150503897146556252218) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701915) (lf 134705074077790) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 93469226123296) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852209157) (lf 3391835) (lf 11812012080) (lf 40133852209157)) (node (lf 1368227) (lf 1144037459715145824) (lf 1368227) (lf 1368227)) (node (lf 12101532530700077023300) (lf 8265096218100487585864) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 134155788124324) (lf 122054918258696) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 5435957257) (lf 963853892201398296) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 9371864807339775852568) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 9150593983432754987092) (lf 14027448523) (lf 14027448523)) (node (lf 15973613744) (lf 87970862596116) (lf 15973613744) (lf 15973613744))) (node (node (lf 1253401) (lf 1144016568994218042) (lf 1253401) (lf 1253401)) (node (lf 2039993) (lf 8043735273822407524396) (lf 2039993) (lf 2039993)) (node (lf 1098999269653250196) (lf 1103496267310956556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304358756543) (lf 6272613645666841002010) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12819095707) (lf 954875276826345483) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 8412724206189379584058) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195727) (lf 16443326538) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 891800694129475616) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 122056797306916) (lf 1204357)) (node (lf 53330676293649) (lf 1008922871206674443) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907571875973) (lf 981896874993221696) (lf 125907571875973) (lf 125907571875973)) (node (lf 9371950412022486253726) (lf 5903651732698609958920) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1400971) (lf 3424615) (lf 15973417070) (lf 1400971)) (node (lf 101166211170440) (lf 6862963498122637312024) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410416455883) (lf 9150611991234194735176) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071983720075411622) (lf 828750301761896460) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403094675) (lf 918828891312324652) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 8486529178191163850776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502259728) (lf 9371981935014948159574) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 111060607123476) (lf 2040053) (lf 2040053))) (node (node (lf 828750302635278484) (lf 119856096297024) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 855787295844221098) (lf 9371972904725949218860) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 1103472079396962336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 855785094605422618) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 7453277332776530870314) (lf 1409359877)) (node (lf 12013838499) (lf 1026938371845161046) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 1035945568885194816) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013431976714698912) (lf 7453223270889304653832) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 385041) (lf 3424633) (lf 8781541999571487998020) (lf 385041)) (node (lf 1417261) (lf 8043618169236979400728) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 9150548943038434689100) (lf 5167947789) (lf 5167947789)) (node (lf 130857051963562) (lf 909828289194442764) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 696341) (lf 1116987274916986924) (lf 696341) (lf 696341)) (node (lf 12550824099) (lf 900814488306450476) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 9371981940512506298464) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 7453205264187376533526) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952621706) (lf 139647037456448) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11732696719620923834398) (lf 8043681238323460374586) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 999920078253801626) (lf 16443031590) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 122056126218266) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 909828291610361904) (lf 13221798021)) (node (lf 15369281699) (lf 1117012562409111563) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 1144040757645852736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 104462731952136) (lf 1876069) (lf 1876069))) (node (node (lf 1695879) (lf 123154362793995) (lf 8191291228506517274698) (lf 1695879)) (node (lf 97318390243469) (lf 7822320290746845429784) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8043744303011894837332) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 130851279847436) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777031044682629126) (lf 1008908580441292858) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819259543) (lf 8486403088396713525292) (lf 12819259543) (lf 12819259543)) (node (lf 1744981) (lf 1103489669972656136) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 7305793441184017317910) (lf 2007261) (lf 2007261))) (node (node (lf 6375612447) (lf 1026930672914726923) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 8412670162993851039802) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701903) (lf 1103503967247908926) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 909828290536620064) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 104465953521726) (lf 9740205138888510980100)) (node (lf 11745419427) (lf 1117018060974129252) (lf 11745419427) (lf 11745419427)) (node (lf 110514274869385) (lf 9371900862525073948744) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029942616103) (lf 828743704692031500) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9731940489) (lf 1035911486239457304) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 9150539907251877609496) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 9371972926716181774420) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 90169885884436) (lf 974931) (lf 974931))) (node (node (lf 18143619751945) (lf 109960223064128) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 9371900847131911159852) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641372183) (lf 1103472078591655956) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708850118846) (lf 87971265249306) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14966841503) (lf 981896874993221643) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 8486529196882861523002) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202833862871) (lf 2007144) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244331) (lf 114359947362336) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 93469494558756) (lf 548869)) (node (lf 6509830175) (lf 1035940071326973963) (lf 6509830175) (lf 6509830175)) (node (lf 112713432342723) (lf 918844280247222336) (lf 112713432342723) (lf 112713432342723)) (node (lf 140202699612375) (lf 6051162634893771505672) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10268844169) (lf 3375457) (lf 909835988728627270) (lf 10268844169)) (node (lf 11208532105) (lf 1144039659006836836) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 9150548940839411433544) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108203214782563847118798918) (lf 5682272791614206427148) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456905) (lf 1143997876691730443) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 8486466127796380549144) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 8412697199984778100822) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 891813891221798932) (lf 2023669) (lf 2023669))) (node (node (lf 84122774184073) (lf 112159514787904) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414162721943142426) (lf 9150548925446248644652) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804653068487) (lf 134700107366420) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105599) (lf 7674593216869081333786) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1335431) (lf 3309887) (lf 999900283486847014) (lf 1335431)) (node (lf 123156108132504) (lf 1035944471588290644) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670172896167502018) (lf 1144026463994478656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457250336) (lf 7305604282303086018568) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 95117487743109) (lf 3309935) (lf 7453376422963449479230) (lf 95117487743109)) (node (lf 10994466657705893576714) (lf 7895981166252251250712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 7896161338824648720460) (lf 14698537163) (lf 14698537163)) (node (lf 66527500755017) (lf 6272631652368769122316) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161207443) (lf 981879282806915083) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 9372062965723380514840) (lf 11879686289) (lf 11879686289)) (node (lf 15101206735) (lf 9371954915616207143002) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 130851816718356) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959676955) (lf 125353386082368) (lf 3959676955) (lf 3959676955)) (node (lf 12685107373) (lf 954865381221597242) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 134700912672800) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 8191210137324945391642) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 104465013653546) (lf 4630683653)) (node (lf 12013887651) (lf 1035945571368353878) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 1035947767908483136) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859683) (lf 93467615510536) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723245044590002182) (lf 3187075) (lf 7674755370644922777670) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 9371783742546483036184) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 9371927886321861476428) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438291535) (lf 104463000387596) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 116558434312338) (lf 900822184887795723) (lf 116558434312338) (lf 116558434312338)) (node (lf 169328146415636) (lf 1008900880973955116) (lf 169328146415636) (lf 169328146415636)) (node (lf 6107586627) (lf 9372063008604333998182) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161192) (lf 7453250300183650320406) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1812111373) (lf 954873081494143048) (lf 1812111373) (lf 1812111373)) (node (lf 140200551866543) (lf 9371846811632964010042) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305045) (lf 16443113520) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 7305649331493499338784) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3424597) (lf 104465416306736) (lf 319495)) (node (lf 125905692565637) (lf 1026943869403299936) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 8265060189303468556360) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139018789) (lf 108860778528776) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187857) (lf 837753102903230488) (lf 130855843250256) (lf 1187857)) (node (lf 846773498580123788) (lf 8486403077401597247512) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5302214727) (lf 8265123246295321624660) (lf 5302214727) (lf 5302214727)) (node (lf 17114718415) (lf 828747003763834900) (lf 17114718415) (lf 17114718415))) (node (node (lf 118208171548823) (lf 1035930175722176523) (lf 118208171548823) (lf 118208171548823)) (node (lf 855785096216887446) (lf 8043699245025388494892) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 186922681532436) (lf 1103503963624030216) (lf 186922681532436) (lf 186922681532436)) (node (lf 69826438225983) (lf 7674755344256643710998) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 1035937874786959432) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 8265105217603160948794) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451359) (lf 1103503967650562116) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490077) (lf 104464342564896) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548875) (lf 3391797) (lf 12349374500) (lf 548875)) (node (lf 6509830169) (lf 1117004867103031372) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 1008916274136809536) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699579599) (lf 7453151213295266594824) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1138699) (lf 3514795) (lf 1071965575314260038) (lf 1138699)) (node (lf 12416589989) (lf 1144040757645852679) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 8486484168583169130568) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 6125012663782550487052) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027202705) (lf 94562295316487) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 8412697165899917639704) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 8412724221582542372950) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023651) (lf 104463537258516) (lf 2023651) (lf 2023651))) (node (node (lf 101715094462601) (lf 116557561364544) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399648939) (lf 9150566939844758159404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108007568553951430) (lf 1103490770423824406) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105569) (lf 828755800259641370) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597579) (lf 3408193) (lf 8191210143922015158310) (lf 1597579)) (node (lf 2617548835) (lf 1117009265149542484) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1026937269984591936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212065) (lf 6051252706886319079432) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 774698310208405636) (lf 3391859) (lf 111063425695806) (lf 774698310208405636)) (node (lf 102815948431523) (lf 9150359763266782461976) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 8486457149184428113996) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040878251) (lf 90169349013516) (lf 16040878251) (lf 16040878251))) (node (node (lf 1220629) (lf 1026915282369413164) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 7822257251347178405932) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 9150621008329054142554) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 7010456384819777716246) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 126452897726528) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 1026922976333267002) (lf 35738356244511) (lf 35738356244511)) (node (lf 121510733373595) (lf 1103492970386636836) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 7674755346455666966554) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 111062083518506) (lf 11074084997)) (node (lf 3020202019) (lf 1144031961552699403) (lf 3020202019) (lf 3020202019)) (node (lf 118211393151171) (lf 1035951066443415616) (lf 118211393151171) (lf 118211393151171)) (node (lf 15369789635) (lf 909828288926007304) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 3383707) (lf 114362497499206) (lf 1433745)) (node (lf 97318390292645) (lf 963853888912883736) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 9371954907919625748556) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958119) (lf 108861046964236) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 918836587893719098) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 1144008871808335916) (lf 12416606359) (lf 12416606359)) (node (lf 14295916739) (lf 1103469878763061256) (lf 14295916739) (lf 14295916739)) (node (lf 140754200477940) (lf 12349259798) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 156132798840844) (lf 963880280748900424) (lf 156132798840844) (lf 156132798840844)) (node (lf 1144019321196232862) (lf 8265060181606887161914) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1826911) (lf 134703731900490) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 91270202834976) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1368199) (lf 3424599) (lf 111062486171696) (lf 1368199)) (node (lf 10847144907794593103878) (lf 1117015861950873696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 9371864833728054919240) (lf 44535120437257) (lf 44535120437257)) (node (lf 134155788370116) (lf 909801898499457032) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 5435957261) (lf 918817895927611416) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 8412634115505134338072) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 9371927890719907987540) (lf 7449731143) (lf 7449731143)) (node (lf 17248690353) (lf 828750302298767380) (lf 17248690353) (lf 17248690353))) (node (node (lf 14429642899) (lf 1116994970222805003) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287171734) (lf 9150503889449974857772) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1098999269653364884) (lf 134702523580428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884026638398) (lf 10067181590) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12819112095) (lf 1144024265575612488) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 8412697184591615311930) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424664186910) (lf 1103503967784779846) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3162407) (lf 7453376406470775062560) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 891802893152731172) (lf 77978150488493595035746308)) (node (lf 35736342700049) (lf 981901276328181844) (lf 35736342700049) (lf 35736342700049)) (node (lf 112713432342661) (lf 1144024264971190336) (lf 112713432342661) (lf 112713432342661)) (node (lf 9371954918371161194654) (lf 7305586267904576503816) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 614411) (lf 3506533) (lf 114361558171728) (lf 614411)) (node (lf 828759099600830600) (lf 1144050653854679160) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 8486511190180933402696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 7453178237092054122508) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 900814492802809900) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8486511163792654336024) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 9150611998930776129622) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 882786897804951572) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349897) (lf 119852807749639) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276699) (lf 9371954890327439704108) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568553853078) (lf 134700241584150) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227907) (lf 7305703371390492999706) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 122056931524646) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 981902375839809622) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 981902372551442496) (lf 56629748359235) (lf 56629748359235)) (node (lf 123709890896033) (lf 7674566185375712411656) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 918828891447050372) (lf 3252619) (lf 12751536190) (lf 918828891447050372)) (node (lf 12550791339) (lf 7527109335172172431384) (lf 12550791339) (lf 12550791339)) (node (lf 5167996941) (lf 8265105227498765598796) (lf 5167996941) (lf 5167996941)) (node (lf 15973761194) (lf 765688909446594572) (lf 15973761194) (lf 15973761194))) (node (node (lf 5704458261) (lf 1116987273641295879) (lf 5704458261) (lf 5704458261)) (node (lf 1532083) (lf 8412553061706957799468) (lf 1532083) (lf 1532083)) (node (lf 14027399313) (lf 9150612004428334268512) (lf 14027399313) (lf 14027399313)) (node (lf 2040055) (lf 8191048005539336503318) (lf 2040055) (lf 2040055))) (node (node (lf 120409073868947) (lf 136348502523968) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 7527172404258653405242) (lf 69823216705583) (lf 69823216705583)) (node (lf 120410684874907) (lf 1103490771497566246) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 8781559990880253329434) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 11409358890) (lf 13221601413)) (node (lf 6778298373) (lf 1026940571136852058) (lf 6778298373) (lf 6778298373)) (node (lf 8486430125394151096454) (lf 1117018059967332416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007331) (lf 101164197412872) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695883) (lf 3539327) (lf 999907975907491910) (lf 1695883)) (node (lf 95119232770189) (lf 1116976278525181976) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769868) (lf 9150621000632472748108) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718439) (lf 114358605185036) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 963872580610506763) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416508055) (lf 8043681230626878980140) (lf 12416508055) (lf 12416508055)) (node (lf 14430134419) (lf 1103478674856214536) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 7453340372176197894166) (lf 2105589) (lf 2105589))) (node (node (lf 2214846491) (lf 1008916274136809483) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 9371864826031473524794) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034719) (lf 16443179112) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162395) (lf 96767761055776) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 130853695766576) (lf 40133852274697)) (node (lf 15503515811) (lf 1035953267681312868) (lf 15503515811) (lf 15503515811)) (node (lf 12101532526851584983048) (lf 8412670170690432434248) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1892455) (lf 9127657480) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 1008889888475185176) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8043735262827291246616) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 9371954912317672259668) (lf 14027448519) (lf 14027448519)) (node (lf 140753461969072) (lf 8191075026037589147668) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 18143619768341) (lf 1144016568389681163) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622809) (lf 8265096202707324796972) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 16442818572) (lf 1761367) (lf 1761367)) (node (lf 140204310257855) (lf 828750302701420570) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966579355) (lf 954875280517398604) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 8486511182484352008250) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 16443375696) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 7674755349754201849888) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 11006705700) (lf 1335429)) (node (lf 123705863954585) (lf 1008922874092453972) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 1008918473160097856) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 6051225685288554807304) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 3457383) (lf 122058139566174) (lf 1663115)) (node (lf 101166882275464) (lf 774702703086764056) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893214411) (lf 9371972920119112007752) (lf 13893214411) (lf 13893214411)) (node (lf 1108012517094375590) (lf 7305631306099873546252) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013707411) (lf 954857684640038919) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381430800) (lf 9150611964845915668504) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085573325) (lf 9372062999808240975958) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 909808495569223700) (lf 2007269) (lf 2007269))) (node (node (lf 828746454143238280) (lf 123154362794048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295844221082) (lf 9150620983040286703660) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 50033349713947) (lf 1103473178908606496) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 909828290133966874) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 96768432144426) (lf 2483101701)) (node (lf 15235063971) (lf 1026938369496236043) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 1117010363385823296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564941984) (lf 90169080578056) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 647185) (lf 3449251) (lf 114362363281476) (lf 647185)) (node (lf 26941055131685) (lf 8264979098121896673304) (lf 26941055131685) (lf 26941055131685)) (node (lf 12248998395249496195084) (lf 9371909871923351961676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 827469) (lf 12349177868) (lf 827469) (lf 827469))) (node (node (lf 117108257235091) (lf 1144008871808172039) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 918828887084367916) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 9372063005305799114848) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 87970996813846) (lf 16577781975) (lf 16577781975))) (node (node (lf 981886983751221386) (lf 139646432968715) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11732696719070832476190) (lf 8265042167208377647162) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 990912328639266970) (lf 134701315325990) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 10335617050) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 12349472816) (lf 7231862348606289805445)) (node (lf 125905692565667) (lf 1117012563684425818) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1144050653250650176) (lf 1646665) (lf 1646665)) (node (lf 7047258211) (lf 8191210127429340741640) (lf 7047258211) (lf 7047258211))) (node (node (lf 1433759) (lf 126452897726475) (lf 122059347443786) (lf 1433759)) (node (lf 103915728511117) (lf 7896107267041817853976) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 8265105231896812109908) (lf 5436465227) (lf 5436465227)) (node (lf 17114718383) (lf 828744804740546580) (lf 17114718383) (lf 17114718383))) (node (node (lf 87421443301523) (lf 1026922976333217799) (lf 87421443301523) (lf 87421443301523)) (node (lf 12013854871) (lf 9150485875051465343020) (lf 12013854871) (lf 12013854871)) (node (lf 186922681647172) (lf 1103490769484300296) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007229) (lf 7453376400973216923670) (lf 2007229) (lf 2007229))) (node (node (lf 2080595991) (lf 1026930675532202056) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8486457139288823463994) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701855) (lf 134702925938750) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 12349341728) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205143286557491204) (lf 3244383) (lf 891820490707484740) (lf 9740205143286557491204)) (node (lf 15503515811) (lf 1117018059967332363) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 8043744296414825070664) (lf 114912455614601) (lf 114912455614601)) (node (lf 65427989127239) (lf 7231790286609372577804) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10805715085) (lf 1035911484024225803) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 9371900836136794882072) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 9150621005030519259220) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 91269397528596) (lf 974899) (lf 974899))) (node (node (lf 1261025489527685140) (lf 109955995140107) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 32439015923739) (lf 8043744281021662281772) (lf 32439015923739) (lf 32439015923739)) (node (lf 12618104422856248672326) (lf 1103478675661520916) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153061708849987774) (lf 8191075029336124031002) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8191210140627843104918) (lf 1008918473160097803) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 9150611983537613340730) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025162911) (lf 16443621486) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309867) (lf 122056528871456) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p37741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc464884ea4f3027418180e4a3cb0cac0724841818e47940ab47bd818e1ee43de88c7116e1e9c4209279087d49f628586f8a4f714b437c527583c2024c93a5279800e01f293bc4f90c3949d608c921aa4e700ec05252718f561ff23ccc0f309da1a043cc526f82021be2936c53101c949ae3b383bea4d3031c3dc88c70f4e01f2933c06302f6055a930c0cd01a649823ccc46b00c61e62932c7b9018d471e8e3826ea4b7496c06348af919622bc382525d80c64972931c37d0775498626680b0a4bf05ec078808180c6020292ec03f00f147c60bd80f105e2473a310c3d1063d1476310851ca39f018c8f888830fee09b40088005239d47c603187af0f9647c292dc7bf104b229441251d1802e031c8e887948fff220c3ff483b916e20ea423c82b108d477e8ef80c68f771eec063525986121bc292bd24307b149563d587b6a4a704640aa42a586fa0a92928c5430ba2168a927c5d11a7149360fa924b860e0f3a924c0950549491e1d883d2a48b234440cc8cb10311fd604c810105ba1fd2921c8bd10614906441879ca47f15048dc47a38f4621a291ed14d0c4948ee3928748a473234443ac8cb10e922f645f88bc8f831f04063487190e2223c46a48659196219291bc331068944f63fc913d063148d607f8222a4670e0c8c1c3d3102f460c40b5231a34a0d0a917c52d0ded48b639685db0ed948ae1988342a45303fc8ee48cd919e23348d45227971e178c5c3522589f60392911c317053d488628386188f3f03f43cf51c1819a034c8e0521f832e04141115219866248628f1c0c723c6471290ec8b70fe51eae45b87aaa41b019c906521b80ca031c8f2815ca4330d0c8b98382a42f233c40b521585860a9a909c343241f46943a447b5a41e1ed2908c7fb241f47b418d5137809a44da906c03d00f1469e8d38748a41703dc8f9520991921ed2903c2f523e5481646487faa3c7478c3f951f780ce47da901c099020602ba8efc7b9118e1eca3f7c0ed058e0c6a3cfc099009602ba3c9c7ef0fee1e4c3cf87a7108a477a900c7bd018d1e6606387b90f7a1e4c3cc87a71082477e8ef807ca3ff22dc42051fd8fee220c42251fb90120c6a8fcc4ff0c3947de119826ea3eb0f842be8444a3e7031c3dc87931007200c18d51f180f2000c0aa51ef8f6a47b64648804a3d7027c8f4c4f501c9479e8f280c6a3c3478406347c7916e1f1a8f2c7c723c722dc3de51e18f7e44cc0aa48098f3e20228efc0070881477604c91c08f87231c3e151db80ca00fc078817b238701e406391c30f4d1f7645287dca3b311ec21551cba3961fba8ebc1df02a94756188836ca3a7231c3f747d991921f6241ec8c71079474646487ba8feb015405747c98f9222943fa51cf82aa01e48e6c7c32397231c3d351c98f3e1fda8e3c7f7018e1e7c3e041bd813606f28e2c23304d9470e46387b8a383014c05750fda1fa1d1a8dfc50b09a5070604d81c0a2031c9488051bd8f0e1b5c3be51bb8e42104c2e5856ca2e745cc40b42438486091438d51b98ac221a43a587a38f46230a3d2c7a5119946de1078624a36b0e0c38185a2a36712ec31351b182d20db28d7c7270d4e1d1a8d6c1ad039946ae43483310f46204c1a251a98e4a1db28b0d161102d469e1a291a59176203e465880ea34722ec3a547a1917a1e8441883d28f4b1e9445c874aa3430c5c1e9519f8f26217428c519d821a08a28cdc53f0ac14666397843b0afd465e071861aa32b1e2c8c9c73722bd46460978344a31f1e8c4468624a31b1d0c8c5c71d0f161d3a8c4c7030689461e392874aa30b08f401b51838f4a20b28c0c6250a7e222c8bfc8670ac145f62a085a2a2f7086c1ea517990ca232c4445177842a0f52408c81107aa1e844185175919a45ce467880ca2e3022c245516f8b8a1d8a458c8b10e0945b629886f6a2d71f94433c8bf10cd21ce43988cf0fc145a6398877c8fa71e8c3e9516790f6223c40e516590c6458e4678872a2c3233c45c515f8e3a1d3a8aec57f10c621b6467886ca2b71f948acc8bf1021455e18682baa2ab172c20f84d2a2a7171425284d2a2a31d1c8a7c623229b22f445f888a8cdf1c7c337514b8a7e157a8a4c01d006610a28a3c23b05aa0aea2c1c5890b0604b22cbc3eb0b2d45160c291438236050a8a0ce7308ce399a3aac78d0ea944fe18d87ef227b231c401513b874e0e8a89cc07108ae1cfc22a513780d604140c8808ca26b210c899c8a50f9108fe06b80dd006d08f611e823f0e3544c603884fd08a944be038874f0e661cd422e512d820a07b40c58222a2571bc437c83092253141c07251278b92135a892c70f0e2a164a3a9c7330ea5448e2ea8626a243064c0a6511f8b92136a88ec0cb045b03641144227845a0334113511b969a0e9c5d951198e3a1d5288bc71d0e621d4288ac0df0451165e04f84fd095516462cb87110b21444e31c86370ec54446318862d0ec5443e2c985910e7e185a884c09f07ca442230bc4f700e211ec1f184568c27185c0708612a21b07c431984f90c31442e035810909020232884c4c109ea12aa120c241057522564658894a20f1c2c882c5c90ec5440e2f285a909d61da2291c5230a6a0392880c74921ff1dac87ec8b921f7233c46650f98e521d2a87bc12b037543d62a78551006d43ce3a586ff068543c62e890ef8a861682876c43b08e9) (ReplayFast.packedGroup 6 0x44cc3cd503d89ee14ea2f2c5e5209d3bee3d392a68bcb17940818efa9f6b0b0c94c45e59df640cc971903d1d4217947148faf06a63ccc0bd92e71f69179677d8ea1206640f495c85e502ea436c97390e08bcb0d4c2f28f4182f63da22f2c5e5243e3d0494c515587c610a27a0c2bd06a645544548f409e3f00d421545e58bca4b5478f92e781ce0bbc2398081259f4b5c3d345e58bca3c6a77dd03325c640f47508efb1c520d4c4548f329df73a84819903d25724b3c029805506a63bec0be817b1dc14b560be8f1c9df7487c0e18efa9e3f179478f52cfa59e4b52972c75b0df14b8e837904f00e64ae2970c03104d14a6607b9298a57b03dc94652b9a0664af47504e6589ba138c27084e51cda399473881fd00e24ae295ece6b05264af480c52df8d76193432d8268a57b03dc95e52dd87c6117296dc19304454b6603c803b1d794b5e11991d304d94b5607992989d4340cc75092d381e60b0c94c52d1847a09a295bc07d256b472c42752678f5601f290fc0f305de0afc933451b906e146a750d03d256a03b495b8ea11c1203b490f8ebca59f0af405752b7a56e39aa966d11304514b2e3198228a5834b04889822aa59313dc22e52b7a56e40cc11982ef119d4b1639d877aa56b40cc95a823305de4b1470482c1119f233c15352c5a58a0a4c1198ebd05824a32962c23310bb217494652b5a0664ad49628e34a58f14ac37c52c5a57a3f241498fdca57b08cc17782bf23bd4ad681992b525794b0e18a8773079d4b0602a80ff257f0b8405752bd81fe4a6415e82bf1c7a015405752b5a56e4ad295dc84f0f92475a95cc31501c94ade15e879ea56b40cc94cc233251b0bbc8ef527582061334059527387c610b28aac053029a050c05780b70062040c8aa8268a4e347ec3d75267846200fc153927100f1232e04a82bf0462232a932c3e907ce1c6a88bc785222d48460f78222a3eb1e2439d85fd0ef547c617782bf0462477e90882a6a3b71e2c88c51c78fda1ff289ec88d0c454196086853aa07b40cc832903ca25f05ec8eb5065a09e40cc857823305e2213c3f8920505520df47d8503da0ca3e6481e912185f20df411982a9119f1ff41b7d21d04d90d9e1b3871306dd09ce13991fd088117860f485e091970bbc89e48c98122477a463c067238d1e6617887988f2701a43c948bf83b2476a152c09505491476271851c8c430bcc310449b812e126a45bc2fd24e922d627491f491671c7489748b183b24a62456c071251922ae0ec9266915307648f848a7812249ca452c059224101f6031807c80f3018c03c407f80c601fa03dc06300f509b6033826c814b024405242a7812a0a9a0d7c093035d110603484408933025c24c443f80d210fa222c0690889110e034844284e3019c138427380ce09ca0aec06502b9055e032815682b301940ac415b80ca056a0aac06502a9125e04b849685530254154474f8e3a1d3a44ec8bf1161223e45f889c90df22fc43747d1917e1f4242ac8cb10a91f8e46587e28f2f22dc3cb47ed916e1fb241bc8c724c91e464638790906b20dc41a481f906e207a40ac83710291fa641b87e88fab20dc3ea488d911e223243dc88f10f521a64478868909b223c42647e7911e1f9a44fc8ab113d215e4558856909722ac425479d919e1e7244cc8cf113120ae41588a8914720ac451488590562212430c82b10c1220e44188a69143220c4504881914a22023cac8c90f2920e646488388fd723243f54705916a1c1242dc8b30e091e76456870489e7216c27940178f3a005a3cdc79b002d1e5e3cb80168f2b1e5400b47918f22005a427c067109d475e08c806523ad498602b9260a43f07bc90f5157813a455a3aac71d0ea91d4e38e8752a28f02748a344ab813e12aa05bc099016d02ce04c80b28ce31c7c33842bb813a0aea120c09d048115be390856e88af01c422b408d80d60232058c099016102be04c80ae816b026405a417380da05ca33ac71f0ce919ce38f86728aeb1c842ba45718e4215c22b6c7210ad915ce39085728ea31c743a850f7813643da0ddc09b037506e604d81b8837f026c0df445980e2116222dc07108b511560388454a5671ccc8c5513187d644c2906c315244944f689e82a68bcb03dc119809305e205f42f2920ca56338d40e28e08a55f383c0e38e08a55b07b40c69234a557196401b52a987a23fe2953c0f324194a963c786f8a5471e3c31d525b83da088a929c1c51d651d3e39a874ea42b07147ee51ed82363ab675681c503863a02756cea1038e3bca18ec2f301ee0c7242ec2c1057e3ab23fdd1ed0ff51fe60f0806724a50c761e8831c8bcb1e9c46387f92429146e42e851a8bc3178490d815d0bca1f2c41383be8bc3178c2f0925b077d1176038845ca54307c430e529f8f8e208a94ec6190c36498e2a985bea38b1b443c0c7870f01209e44188268fe70bf403381e124c647143f988b710454a6e29584d28faf231c3eb524184da1fde00b92410fed4a6608a817702a94a5e019842ea52b07b4072529382c204b2948c44d0b29442e028910a84df019c137528f89f21bda3dfc5330455031e3df80c6a51b043c27b80e4a517043c944c4f901c9477e8ef80a4a50f14cc37c519f907a1e9a3dcc0c7233e1ee2942c32501c94a0e0c68222a503088c31f527f86e60da224dc3e10935213e17b91c4907f)) (q (ReplayFast.packedGroup 6 0x41a2784c04b01613bce01281ba9dd31814770c5530b713ace0f981230371190e2d990f68c7b190c3ac863c9d5b07940aa4e458aa617042f985b89b9f0474467c1eb037118e61f185891f6917960dc81bd025616e217bd1fb0f9501fe03f904e8553444c113407f80fe40cc154900b01e203a47fc90930bca3b5417b88ce8bcb18e49568ed485533ec403f903320160aa42f24dc3807e01f23fac65b255517963fa85e506a6424a427c84f09c613b4863484fa1ba138486547bb8d1a1a4c38d45e59e823fe2154d03300fe05d42f2884f055207bc0f681f11f463ccc7d987bb05ee019c04a81e523c5213e2f2810b00fe05d490890330feb448485746399e3a05e47b442a98216088a0c8c0df0445061639e877a817b17f431d40bb87de0fb438d40b98b92134a03fc5e52066061407380bd0172370c7c880bb1c8a03c407a80e91fa64134759807f24520b7c16e92cd200a07bc0f6822f208a06447a3407f9f2201fc802828f208101fe780803d013208bc154830703de22b4824905108d61a0403f91cb04dd0aa6117904503223d1c71a904083231fe43e4826c817717943fa80b9830a02ec05e80e7206608cc80580f101d202e47bd8e970552064477442a985523ccc71a8f9e8553045442787c902a902e60c2900b01d23b540c2900b01ea03c405e80e72066179405c82a91b9e3fdc7ee828f1f9200fc31c4dcf9d5a424a154c0b9030a402c0789033046602f44678fe506fa0aa43fe87c70ff23cf408d8fdd0312014c0a148cf8466064646792288173061480590330bca02e407a80f1017a06447798ff7007a18e61838ffb0c720264238846b1fd23fbc93088ac8c734b3c03f419181ea039c0c8909100e607bc183809901ce088c11486370c72067c736851f016a0b7c6e74791a4ca10a20c8c1ef06e6088a05cc185201603d40789033046602e405e806703223f947798ff706fa045c01e82a90ffa1eac90e879707b601fc8fb845f086e19dc8568fee8323061480580f5017202f407390330bca3d9c0c88f09022e00f483c823300ce0df415487fd0f5648743cb807f23ee0f6c22f84370cee42b4843419181ce38d407380bd01ea3d9c05c8ee1022e00f47af8f57032208cc05c80bb017a019c85891df0042015c851847100fe1e9c3e191d30f22055c8fb83dd0aee19dc96490a6a3bf02f407380af01620af426691c70cce428a7afc23300ce0df415487fd0f561f1c90e879700fe1fe48fb83db08be10dc33b8f5f215b13dc22b4ee1a5763b827b3c233215a0df415487fd0f8e1fe47b38e352121402e80585e4a023152c2b6500b9cd60a548494dcf9b9e1d8a7dbc89d10ee16827d7c6010f12382275ec5410b413ab60f792da830b06148274e69845e49748e5826c84e3477c13847f5852a41020c2d0330bca06143fa8e6905ee3ab2734c2f725ae1e9c92e8e689d5b4b5c3d392d89cdf04048ee4e6d80da07e407247f5a56a49743fa8e69851e40623fac7f520153996319822a9cc31cec3c485fd0efd393e02c8e3d823606240a14e3583da4a0a70cd1d3109d383e375876283230a3c8084185a06617940c281911cd93826373877a8f7713c42718fb70dda3eba0c8c191020e040408592b0832306443dd8e1906a6393a3ddce4f0f76382470781c51c69383e0f792db255d1eee7568e350132077c17b8233012a019c97c81c30fea0af47078e3d054e014c90280b10f76399473484cd1cc201248e386651cdd3ab60ef8ead03de02646b0830709ba39940728e6900324b3416f80ae8323064475e52158da61ae20c8c191052a48528f6c64d0cdd064614a81ef038e088c0c88f089e9b1b4435c4ebda5d63af2756c2f7046602540338e8b86de48020c2c5e5030a041c080810b256238a20c2c5e5030a39b67368e289ce3019c45887cb2392213a736c2951f3d061681985e51cda061405082f7046607147568e351fca01341be82a90ffa1f1c3fc8f3d23da061c0a1418581420bdc1198e711cb64abc1be82a90ffa1f1c3fc8e1903da06141114e71a2424a52736c5e520660bdc119809500ce4bdc74592fd1e9a396c704837d01320aa43fe92050f8e1eec3fc84dd1c3201b407281fb1cda138c2788e690dda39c27a6cf4d1d7b0a5475e5295852a41e27a6c23305ee1e7c467c2bd119d3a2e97b903305ee08cc04a80671d16396c704837d03c2026415487fd240a1f1c3dd87f909ba3864762c06d25293a2e81982f7046617947a68ec506fa0aa43fe87c70ff244b47454f4d85ee08cc3cf82bd054e1ff43e3912d052a41e43fc8f4ca5fb07840eb8fe4a5f71ff43e387f8a5f31e7c0578e3500a6070c70752f78bca0c2435c46ef8dde1d8a97ac0e9007601e2979c0e30a754bc62e58762a5df0cdc1d152ed860e07f4945512983fa44a28e3c231054e471c12c52eb86521e7a974c6530d754b562a591baa0bb0f7421f485d8da603922f2c5e510ba4172969c05d085148360fc806d241921762f2885d2081494e932842c86c70d8c1ae871aa2530c5489451fd8c9a1aea8efd1fd08853ed628184549d43438c27890de90bb40cc7da8ea08bcb41bc2f2903325aa217407b8f9104660bc474b82c123bd217642e92d324a54b9e198838090bb494c42e8e6aa5c7172c2b7485d846603dc149885ca5ab3a8482745e58bca41ba95cc4f708a94a663e4826ea43f) (q (ReplayFast.packedGroup 6 0x4740dc4147829a00740a344bf8b521f9c0488093039e080443d84bf214e29b486e93208b5324cc51488551516237c53690a30fd222443c585a8948b193447fc4150cdd16a642a8a8b0b522a4c88c874f148a176c53c91b711fd29e642a83771515237e049809111be21f43f4913491bf12fc46f808f21ba4c949904a078fc62222499c81d097e24cc53690b10b964bda499c4bf10aa2a2c3c685c7259e29e436086bf1266281c8249107237542c696790b114f14b3e25f84190ada437e38a866ea1631b0449990b1259d29662a691ba93cb0c3c8a344bf90aa2a2c3c584be90b30fac22b44bfa1be04bc4f285a91526024c04b8091260a29b442c84bf1452170c52c92cd10fa1fa40e8530593ca4c1442cc85910aa2a2c38e8762a60b171c25f8a28a16342c4824443184c64142213c427004210c286fc9e521be28a442c84bf259f2154545871d0f161d8a95ac103016544861f2842890f3093482848598eb621548c98a8a897f12fc53690dd0b92170443b8a0714b2219c1fd88578a8204f42b244bf8126025c048885700ce29642e28a070a220fec25f88590fd2428a42bc097012221e442b912114b21714503851107f612fa890c87710ce1d6442a8a8b0a82157c1fb83ff14f219bc387915ea1bf16a45498093012e02447228a5921be172c2e38a0714da1444966887910ae12fc35f83f723da29e286fce4514b216a45498097012215d42b7854b2242291443a85e311124ad453686130c46437c76c85110992281a95ac71110aa2a2c3c6875110aa0dd454552b18baa1892722c5c30a9a15ba6c1c4a51c8921562d48a9310aa22ec8c3485590ea215453c85a91526024c04b86bf140e360c86e85c5259e29b26c1c81910aa29e43608933209221d495a809725622964982931314524c243b1813d1b054c263f19308a627215453c88190d8224cc82487e30e421d8c984c78f214629b2958c5a91526024c04b8067259a28a49898a6ca50714fc432855e90ab2154536878f256222ec43a885514da437438f8763256222ec40c887510aa29b49418a0721ba22e487d87e30b522a4c3928093012e02448248933039e080429686410b9e1da42d286c514b2129498453398a9a15ca99ac3b107094a0e95888bb250621d442a8a6d21ba1c7c985528390324124941485590aa0fdc8f64855a56a4ac445d885510ea4cd451488650abe1c0c99bc80f0c9a19c41268342a66b16a45498093012e024489092cd14b2170c2b983f70832107c4f28a070a2212fa999c41f0ae54cc60b4932f8e861662996c74306d54cae20c93298a9615c2993c5db0c494c963c792870a664c8e085863b03e244aa990c78f0a66191298fc5cf0ed14c7638a86710cde01741f38428a637171c98cc54b0add4c5e20f8672a62b206c8ac9236a6271c8498553118e8605a41b5530f856644ea986c5cf0b754c2e3c78762a60b1afc98253098d8229e4983c64d0d694c162528a06a6070eac1cf53018b8a12942dc52ff9112188a97ec74325f305a42c952f7940e1afc53c92eb8c9a4b6e20c866ea5b3194401b52d78eb61bc2967ca59259b17542d251218126025c29e854d22414b2e045848ca57715048bfd17f10ed4ad6097809301224ac445d87e303a14ac62d4918715254abe18683cea55b22244458865117a158437e874aa557086c31545a98f0e16a28fdc9b106893fa6328864f006d26c637f874a92cf15342dc45a9936229b47f48a590b8217dc2d4887d103e024c04a91fb238a1b442dd83ab0ef60e14387896707321ada94ac71f0ec541260498095074e41227f4c6d1136229b47f48a07251314b437851e5864647927f4c9b114da3fa430188df011e4a5494487070e1e1d8c36189330d6e0ab416888450ded4a263be83ab136229b430086030b5221f440f88df011e024c04a838512ce0f1c42280e525121bda94ac9b114da180430188df011e18b437b873d0efa0c1c072928986564a0e36189329fd316a443b89b114da4a0c2e485c7140e28a42a086d10ef61c3c7f452838b5221f43f489b114da024c04881cf040218fa930c3a70ec544862d38a588b5326c453685a9224247ee38891f78da21dea8f1c6df01c944864d88a6d0b524374890863aa3bf1ca43a591cba4860f52890c9b114da16a439e877b0dba1b7c3bf90dd11be023c29c80e503ea16ec8908a58a33f14b431d45a98126025c2e785f70bfa296452285430b5144d609e81d0a24326c453690dd0126025c03385a50b4e28a42e7853d0a86291439d858f0c76185c2b650dd8126025c2e085c714b2019c51449b193623fec3f38833042a432c1d583d4a1971cf4863c6d10ef942c640e90a78fce428e7fd89b0a123485c3f0508785661ada83cc87b0b4941463268670a09b0acc1ce504992ce41161988386a0173f943f24ffb812602447fbc215039d3fbe9288fe510ed3fa6433855f07ee100c3378a789fcb22f43a5484589f214e407240678a82169a006c067108a47fc8e49201001a09ba7eec09709d620da7e9c09901fe03927d9c76109a53e9e2e285be9e6f015c0584f2f9e5e077c7d94f2f9e6e3cbc0f38fa69e6f07940f081e91e6d3f2608692ca9f67078c0f08f5a888311047d1d19f00f93e7e0f8810d25113d9e032857d116a44d40ae4f5f8f861eca7abc04101e611c403e4f418ca61ad279ed06b08ca) (ReplayFast.packedGroup 6 0x3a2e17880611d15510e7ee87a6917f025c45f50a385fa473a3d4d4230f52428ca148938a86f1cfca03542988be0374065846521864394874853b095a130422290e0a14711ac49cc0dd01b201c486893ed0c361cfc9ff47a9a88250eca118071214650a43d494371fe51ea6078847108be4ff406e80cb00e201b47b090bb219e05ec29d84ad099a3b3c01d80790f5248244538215004a00640a582bd00e20064013841f04d2405449c86a7135d428e232846b218611aca20943b21464004a1bc19327f5428e9fe845f08d60374065942321ca14ec2668edb01d2130487084e7012e01bc81c90e900da3dbc06c806102f650dc21d8683214643ac85b87790c361d0c9ff5437a86e2a22a20c6a1287f11ac7924497901e0d22222c3e109ce037406c867727da186c30c85770b36125c22246a180e23c6234ec6a10e1e1a72a1ec5cb2631470e01d91c2a87701c4a1cd08b08d6426aa1bd14f0e99420623290809d3f50dc7bc81c71d3d50de0e481c31d2950d63c38762a8671e1c94a54318e061bfc2bf542f82f63b8aa16c54b2667172c99953e98e7e4fa2a15c7250ed1509e25286b4a847509c23994232851428e17e90a2a85301c48695427a846509603580711ccd508e2348467284301ac73b53ed8e724fb2a0fd23d0e99125e41f8496a83b0ec48d4535f83be4d7a779c0d91de5506e39d9406927324e412a8a7ca833203c1a1539ba7361d32a0bd07f1c9950564089236a7eb445c9fa5413a2f2159a220c015000a1102783c43b1e0d41fe234846f20fd50463d3883d087d476e1bc91daa81f01c40358e790d06399a9ffc0dd01b201c4036861b27fe1862a06c3ab06e1502e7a18e3f02f63f2aa04c06f00da01ac7208f4502f63f3aa03c07100da50162a58594a7fb0dd49fe540380d639d2a00c7310f0a457a9fed09901ba0364038806d27fa1e1430d86190e6a4ffe2a98594a7fb037406c875126e61cc430d4e1582ee385276fd3fd02f605f476f53fd9dde05e479d53fb81b2032c11253f994f2221a9fbc76d227b44f446a53f581b60364037806d06ce1cdc1b68337079d4fce41a88d6a7e3203c1a253ef93aa23b410d897ca7db01c403786d70d414f3609a93cca7d701bc03683c5066e0dc29f4c07100de4f9e325869e80f721b444340078f5a210c234843f000e01ea006c2f100191e4e3c9826ea7cb1c5438c824aa7c70cdc933c3a7073d217e11782ff04dd145e28b926710bd4f8602580fd011921460108029005e00d487a8570907720ec428423f847e115a9efc50508ad1af632986bca7bb1e1c70453db89924f661f284aa91071cf43be45b38b660702429c4990d96220c42953d78b3a06ba935c1e9060249aa9eac1df02320572774c05b091610aa24ec5c5093a3ba29e9c21b2743472c3a6435d8bfa47d47308789274218ec1ae854b0e42163c2b686170d1a1c6a9e8c135027a2be29e7c52d08554f3609e88f090e7168c43981cea767028c9d953cb8dae4f2639c877aa78f1c9c3a353c58a964f0e3a1871aa5931224964848ca7831d0c2c953878dfa1bfc9c353bf8a9a18cc2dd8dcf1c894c260f7930893cb19348fe89e50d694ef6325866ea24319c4337805d22414eee32682ad0d6d4ee63a1858ea76f00dc87a856f027e088a9dac5d50b411076205841d006d4ece0e9916b0ac94a5e00e9296a763015c05b52e9813e027497453af81d200ec46453ad8b9e189a9d5c86d0b014ea609b919aa74f0eac8dec73923794e963608a80a7470f848e8538d8b924e329d0c54b0bfa1cec2c9485b90b621a42af537b8d864dea9cfc6c50ed54e7636786f29dcf027c04e91fc9cfb3bbc77381c51cf94e6e45d880f246d4e6648e9393813e02749c95397868a4e5640a88c50e954e4e35f91fd125d4e4613182e4a5231cfc948538f9176203c915538d813e026429684d6a6f7027c04e86c126f54e2e2a08560a703027c04d85c3270123ce09a813d11e54e26409886923354e1e2b09385868a205443553838132027417353818a9a16fa9bfc099013a0ba29bec5cf0b454dee8fe8a04a6f3027c04e8f4ca6ef3c3c0e38ec6a6eb17542d153738e6a1d429b8cfa11d7e4dbe0e28fdea6db1b4437b536b838e3a8a9b4c73b0efd4d9e8e68154859b203c1668348848f091c124871aa6cb17449b1c875111218929b0c09505de1f029afc11910814d7604b84e9106d381607680f71c094d6e2c283ed08b94d66395876aa6af042c9aac1ef01c94d4e085935183e203929a7d08308de42529a6c50508b54d2e18182cf269308ec15d534787aa20bc418880f117a43ca9a2c04f01194d0e3c786f2919b233445c53418d4e43ac81c868321a50fbe2aa858707de1c6a99fc447006d4cee036933aa67b4c24072809b074539fe25984af1cfd48e691c85a2a67701c42c853258a0a1dea400c82b10014c4e02c8148a613027418680e4a60b03cc03c52f78f2a1ea2967c82f07a921060328840a3cf017401b51198f121dea883c65521bb1d0438d47fb81560b9a18cc2ef06321fec92450b18f6a0292853c50308b5216627e8858a14707648f3815aa0930e648ab4a938c4622244458865117a159c2b084630dfa1d1a545d159106129e687d8768926714fc4994a6d8bb648b4514c625111a2352499d22d0ac2219c46948df8b8e1d8a42ac5c70ad916a62a985ba829b)))) (q (q (ReplayFast.packedGroup 6 0x14ec3f592bf1df642e437785c503763a7a377c17d01e200f403880610ec61bbc37490d908e201e43d381c91d723b4c76482f109823f7476650b980e207246b94efb81ba032c22f853b00e2133426284cf1bda05f4078803d00e201843b186ef0dd242f417f8efb08e242e4a2180789df70bfc0be80f100e20184866906d1fba3bea95fc07100de40c286cc1c91da11fae3f59425001a05f4078803d00e201b403080790f4e1f0c0e488b11d111fae0658019257e032c00c87eb065202ba85ed0bd08e243629f4c00d27d207240388ecea7d3032c00c80b1099a1724097806d00d6066c2ba93cca72b1d0c1b851cfa6762922860c0d9004a0e361c681b8918f00a400c85c7118d3a2e3378e798e2a15ca426c747109a11da720c07100de1cfc34f4e3f858e0292549c78f0c8129e62f68923910a1f322b1c8650ac5004617880f31d16004490d48bf845e09b2265c86b049f20541a4400d801a117c01480250032093c2e485c70852052c491424f849e003422f80dd019614ec26588bf124701c40358e111e32119478a48bf801a117c12780dd019614ec2e580250032052a45ac2150c55093e0068071004a00644918931284a433c23790bb0ad6052a006c85f00da003471f846b1ede117c12788bf001a22d45498e3f08ca11ac72094370b9e4cec792907514f2000c889817b2001390603790389c7f01c4037903100e201b47b088bf00e241ac12788bf001a22d454985cf00e238fc0bd8f191bda3fcc53c91129c7f0bc400680f3049e079c8e7400389da01840f3857d11b603cc178883710821e9c00180789527117c06e80cb0a7601bc0368061004a006471f846b28a63c9483a90391ede130426680f305e2079c8708a931db538fe22f80dd019614ec038806f00da018401280191e3241ac7b0903128a203cc0f382f1098213348648ecf15274d7401d87a700f205d40a148b5a87600360358e53117e093c549845f01ba032c29d807100de01b403580611c92399c70d8e4109da079c73b84630d02398c26084cd1cd6382c45a80ed00192a4e127807100d6399c0368e1b0afa01bc7208d650b9e2a4c53c933b1cee1a04521869d0dd21d8a53cc75b14f218fa45fc06b117e384445f9440924701c454994231e3122fe127892310be01c471f94390eb6173c99d845f01ba032c038806f00da0a3c53c863f0a761bb434e88bf08d640e47b790eb0afa1a0c52148bf80e201bc0369451098240547f98f612062435486484f105fe22fa71fc07100d61bb4733806f00e21a742e7933b00da01ac70d8e41281e15f452149239246217a498c4450d41248e49187570ddd248e22f80710ec6248c9ca94531bd9217e35084451cf11a86038806b228239da222c46908d64392127c45f0d42111412793e908d2119423589311c7e43942358071288e50e4037806d051e407c80090391ede00fc078817b00f21e9c8e986ed21d61a0c42f49319262430431690be9c7f093c9f484690d4211143c794551c7e4252a2ac6a1088a093c9f4944708d601bc0369001289b40e47b788a920e9511e3198a79213150de4918de4a7d31a84222824f0f1e4fa4038845f2116433c23790bb126238fa9f4c445049e4fa4038806f00da18cc8458f6120623fcc078817b21a650dc454906aa86f01c41479015007e01c4037903100f21e9c8e986ed21aa19f442f53e980e2434273cc071289d20160f291ce849f1114350807100d6093c733880500d6117c73984611cc624c43c78e3e9c8f233491d4e3f8c8a29e60c98939804a00640a14931805200642b588c78b9210a2402c06b1ca5093e0358e53088a1a84a018939049d1fae03794468c631fac4024439858e47ca127c07100d6399ca26806b08be50dc7058029003210ac73b862d0c625154319806b1c72036412783a7029a4fa2127c06f00d639040388e670d0218b431894550c6638e4075809100da386c0ec843914f21bb434e8e79051e24c417f84ef1c7e093c463443980de01ac72080711cce1a04075809100da386c0ec80db004e0bc421c82c11c8e0aec1c993e9838a38aa21cc061126247cc9f48438a8ab01ac6b28762a86f032c00c80b0a7d7010c464539580d6359253cc06b1c9124e62968444924700a400c87210e3e10b221cc43912451ea639e93ea8d0b4e5491b444592721ea42228a7908d211ac342942914d51a160378685207129e622287a927fa29bc0358a7914d61a9c73b4a7981ba0364a1b940327da186a342d3fd14de10ec342868314721d1ca0d88b914f229d2222c93900d65154222944d9cc6118c73b44458f524ff45378a1b00d6515473a893908be01c4014801907ee10a4222914128991116256806b098239ac037806b1c8239dc222868114d551563d493fd14de24e4232846b14365136a26874ca8a711ac23290c2a8a342ec23890d292731ea49fe8a6f00e2434c49c86a714d5513e867847321a5513645d88650acd50fe26680b08d431a84a1f8a92a84711a479054218e6a457e3c6915e952701ac7084237846e08d43ce4a778e8e1e7445c47a98c3e1ea4038806b1cce1ea4a11845f27fa0374065806f00d639cc73a8e41284214ec2318681095a398c2608e6b088a2a245498a77083e289aa10c7a92841512e325867094ef1a9c3548a76a8931c543878594a88f01ac14d484d909a230aa22c215136d) (q (ReplayFast.packedGroup 6 0x178c2d054df827e4a4aa6ec13f006d535604f94d50ad9536e2ed8d06a6c708549b154d587ca535401b54d99036535e3928fe49b9f373c31f54d5823a15baa69c41f0ad9534600689e892fb00344be54cf835a4112a66c1f5079d4bfe43a92fea9971c0c2d354c987561db2a63c555006d531618b83d8a4af495c3a5523f827248faa61c32905d553061e28780a97f14b43c794a4a97b479437b54bb827a52da8b9d17325cd467e2e4878f233d52e61d8923b22c24b9aa5bd237234a48ea1f9c3f307ca19baa46c249291952d68ba876aa96707cc09181baa9631d2ca29c8bb101e2194a295165a1e245948cd54afa4621d32805d00b28d552b61d59176a95708540e954a9827a0d22a53c3c306d533762ea85db19b9529619486f6a947125c45d52bf8aae1c6a8a0d141257d52862a094a100cd132e2658564a94345942af549f90d620d41e9549d8756391aa4dc5d51c8d526654583d8a92f03ec3dc549587b2490c3a454818a7e52029a7d34f1ca5524e8b18886a923136c3ac86f8a37314fc8dc514da29a1d32a47d04522e648aa466c8cd0e95523611d8670a9171cbc44e548987622ffaa43c86f0afd521609e919aa90714a431d5481827a46e639491b8a8ff108c1338672a8fb07ac072547b86524b1aa3cc681218151de1d89218a8eb098c33a547384c619c2a38c20f15a551be09e946d8996159a4e2c00d138951ae10a81cca8d304f410a8ef4a8cf04740a5546583d608a2a31c3290df1518619382eaa8bf49143b55453a312158228bc0f50a2d214e2758852800f03d40034f678aa64bf20f3c1e71ecd38fe0218e3ea8a3514ca2853d783c64f5a9dfc5c7277d4f1639093c4a6af0c1c9ab52878f1e4a1a152c2f90549147607c851c8c4303dc310449b89ce126a818c1f720611ffe0fb87fe9de70404779435d8e760d72702c0f31c09517608180b09f9307c47e4545b821638d2458c0651161229e07488a6825707dc09546a1861a1a829c9c6c3272551663c393caa8af07dc32151698f0a45a2120c30b04815156a238962a89f0a5437a54478126025482254438a0e510618780e48f471e8c87c543f866e0da2a1dc72d0ed150e63a0836d286f1c5c34f542986861c0c2af47938e320db2220c4410f25509628381fd0ef21862a11c6070b51503e3c4877ea7d301640a5537799521b0c5ba536ba6ee3e922f8c5f126d63df29b0c5c70add4d7639787290e5a351a9a0c10f021618f2982c7430e8211628a0c44522814afe2228e76926704f463b4445888a513a2d9c13d126504ae09585b284db08bc17e826c9e1303f478451478a9a16ea888c1f7029943f607784e51191436632b8036a1831c9487e8768a17b0f8c95c50b9830a0f3a818c4ff0b6a18627fac65909461ad27eec03d26093d8601081429ebb0acc1714ef385a629de02b80ae871b19243518a76801b01b41c6800d1de611ac7b74ef380da01ac70d4ecd8f6e1fb412c4eb98b9615ca498c70b0e0e166246ecf6111851e963d287688fe31fc413648db8f6a38fa42fc7a10e991ffe2da81ba8d430e2c8a3422d8f0e1dea008d2490ffe4d82006c38d126208b41c6846b08ca430c1c6800d045a00442358ecd200201ac097806d033617c47798e45279917c60e481c31d310046008838d045a00340bc8633267617c447a857d10bd17c600680110c664cec100861f071a08b40bc846b022a3ae4030885f03ce13b42be8e9f0d42236c4c887cd110a1d342f685f1118a20d41ea83d907660ec407985e090bf0e3423590e88d4315f43504011801a08b40bc838d1d72004442f85cf0afa4cec35088f490bf0044116800d02f204bc036806b27fa240488e819a80230e347ee8ff500d60034097806d045a05e447b819b0402117c42f94531eba2374235846900e201bc81c90e109ce50a4535843b26821c9c376874720ea23140088835133e07941ea4ff58b9e15f499d8a389fbb217c1c6822d001a11ac234874d11862234a298ecd1db607243154f61911a18aa350c379149108b6035800d045a38e41c686a11cee118c7318ecd0392382a116c38d1262032c006838d1ec208b408a80d9019601ac01280190c3e18cc73a81e709da15f474f87cd110a17b42cd81bb1c56071c2ce8e0b1cd613140584f638e221c641b84f6180d600340ba81771c723cf606c80cb04453bee0368f4e9d7301aca1d8e529d3f079c2be8156871b01c4845838d284a00340388e9f20d63ae41c6800d284a3bec097845f00e2513c7ae817901e60364038806f00c240c486482f1254e1e9c7e48f3d21a13d760148019098244247aace4508513cf60f3935c9df701c40368f609d9b032c00c943e900b0bc407988049d730e34a12800d00e23b3475c4ed385e22012766ce9f00e201bc0368f3d1bda3d848188179022a4a9c3d387c31d5a42a488e91132182475c7d44e9f80e204bc22f80dd019600a400c8e9f289e514429d8429085618dc2b787151d930a3c3384eb9a17611bc8674e9f80e20364065944f0a5a08a2744c4711bc10e361c680711fe5363e0f290a28fd711cc7fa438d871a217a377c5c509ad0e3606c807100da009437781d903ae076c7988f55071a1bbc0ec806d00e207747b18d8f284a0034888806d00e2117c06e80cb0a763d942388f5d099a072474446efa84a003422f80dd01b2032c038802527d2) (ReplayFast.packedGroup 6 0x49d602b927497132e5c5c885d1171114ee27d853aa1ff0cec01b506189f214ea82bc72521fd409e82b90b706fa3efa7f0c7690ede1cac60183b118b51e9639287a49ea31bf42af4e55a04e39548308f5111523f82b33c5110c5559962ed8d0a961b3374586566385fe03d47344a6394ea298c2e88a4cacc3102c38f807108ba597e20e965d8e86155c19d871aacb7150c2f19198acb3173c860565782d24bf42c8855508ad4e56a1286190c2607ec9ca565582ca066ab04c7432361517e0b48366870b0ec4a2f838499bf0ec41c04b0d99be178c6734b03ac122c342f18b02aca72c4c2e88b0aaca307ec1b3564f82e24cbab26c11f02421c6ab25c1f10c3559260f783ceac8f48ac1d89172ac8b4e3c91d564380da03641e783668b3317fc0b88598ac831c9c68e563f8a06122ab1ec73f0d3524560068914ac771e348c956398e56346ab1bc27506d958d61f18458a67b149c29c933cac670a7c9a282988b031cb42c0552f8a66122a1e3d459237a54bc1e38844aa5f516436b91bd0c021bd41e3952eac63150429f8c36ac57100cb1540bd8f1202f2438c72d10e21da2b17d3f30ed51cce399915ea4731cb42f1854324721da2b16c0d10c3958ae1ff8c6cac530f1c36f877caacb1504ab256278d822e3ab12c52f0a3e0392b11c6bf16cd588635f8b70ac3f1c542a795a8a81b1cfc38d90d98caa436294dc4132535160643690fb0a86178c2c0876d029e5032b0ec5e317014c0e2f19302ac3710342b9487190e21602981c8bb117221d487d93030b45586607c87b8aa4f2194a9348cd8e4a2332a6bd22d29ae234a9d5d3ab1171576e3a195daabcf1e1c36b94590de64bb4378401185de0042903c0fb240d46fe2e892ff237e579ab0bc32d0a6e1bd2b0ac86d117157aeaf5880cac27150c2f185a2ac23031c44085ecac1f1cb42a185e324721db265bc5e3196d28a6514876cac1b0164970560b8dfa168a9fcd3f90c4958262ea85db160156be2ea95ae8ea30ddc3a8560787fe215ab02d17b2c072a2c1a256018c1e11242c855ff89fe1852af3d5e722f957f62e88624abf7164c2ca85030c314e1609c9384abf3034430d50ffa1fe1d2a7f7c7291fdd46fe1fb91beabef038429d55f58876434aaf9c555088e0fd2a93c88911a2549aaf8c5550e3557be0d29374abdb123c03355eba2c6168aaf4c21b0c49579e43b886710ad549e39685db2a4d579620e866eabc71cac642552d827254b2af0c3f70ce9577e460889f0d11577636e85250de1576e1b991b0abb3168caebc5cf0efd575610d83d8a29f453c3a555d382722ba2ae8c1692729573e00f80350851437638f864b21b94dd62a09374ab9b099433a55cb9a4a150467a55c989fe186a476c00d11d9571e035806d03415716ade839ca5ff49442e892fea90f521c44555c3873e0e8404e95bcab83026c04e83a0ab7f034430a55bd867a0cfc01b55bb9f960f4480455b987561dfaadbc39d0d5e1c6aadac32f2b671c949cb5189a312168aad8c74104f6192c34d51918a7a1c0c8c855af8bb630daad6c32f068549fe3a0927ea877178ca1d55ab8bc650aaad4c69f0d36569e2828454ab4b176c86055a388324ef28c8d1910ae553862a194e0ab430cdc1e2839eab3f0cdc1e2839cab3b20bc1ec559b8f3e121aaccc1350691565e2ed91b6ab2b21bc43b55298f0a54a28d2d1a50691564e2ea9591842a1892ac7c41f0cdd536e2ea94daab1b1d04ac5c6570e3556262f185d51a25554e19b9553023a0e8aac3c5110c45561619b93c4a92b0854a4a55838bc6343aac0c717073955fe91e874aaafb170c2a6856d1c8a0f9402d842aaaf7194412e8670aaf3107cabbc54d0b8615b2a51c74b049a528aabac7250e4e3362ab9c65104be19c2ab8c73f0e3555be37f94aeaadb0cdc1e0839caad704bc72255698b861534ab3c05d00b215ca981d1a9034a4c0aab2c54316e51e863d08748aac71a9c63e5561862e1bdaaafd14f2475557619b83a4a9d353a43a3555b82721582a93c7692a4e188aaacc329250d555e02e842ca68f08049a35555827252c2aa9c337074653dc0dd55518f1e1bc2aa7c7070e121a62aa6c50b0de9552e29986f4aa9322ecaa3c135092d55169c28566aa87176c3b4553f88761a9ca9f874aaa83226445c553f9182227c343553d865a1be296cc6750ce2108c96c553b87564682a9ccc2f0d822d0292cd2590df154de3a0836caa6b0934338553385224502a98c7412a1554be19680e4aa5b4e149d446418a5a1902942c32d250954ae29586f0a4ff09ec93f55298e621deaa93c50b2a4b1b1437855238a16548636286f6aa3f015405b551d8f161bc2a8dd44b0d3a0a0c37a5519a73e1bc2a8bc31724f9545628080e4aa2704f4a58551180aa02c2a87c4f123e5543618b82e2a78f1a8c9e3550b84f61a7aa58d38729610f5e3f48835042a0e9c89d839d034a0eac7fb83d701420c5c173550985c60b9c37c826128b9541e3948c40aa0b04f49c394e2aa0713d428086f6aa03156c0db85baa9ff028417554fd878a1cf43bf54fb827a53e68c48564a303176c8c052ef83764bbaa7bc33729eb0f0c1ce54f3a2760e740fa81baa9e300344ea54ef862a1bdaa76c0a11fed53ae05682e6a9d322ec43a90f0a9cf08541068b14a9cb0b4437b54e3a9461d2a8d2d1a50e99534e2e594d2a9c3))) (q (ReplayFast.packedGroup 6 0x343dc84bb1fed23661d591c48a2723ac01187230e1e037406c80610e9622ec461880f103221d444694f10aee1d0439e861b1caa23644d789bd119a1e9436283010d8e1adc35a82a3091e43c44cc84a51306188c312851303b6031c41283bb246e070c8224e558e461d2c462883500de01b4035973507aa0f4c10083171caa0d548178e5f11523d6ab9ac06f00da0eacb91c37306cd18a646288351186223410e86292d1303ec1ec54f181ba03643a1873d2e46186ca7848eb91d61c8c01196890e955cce35b82a3208923ae011872311d61d2c4619729911a5642b91c7430e7a2932b44c8c3111a46daabfc48f0d6953c6038806f206e434453387411485527e1d588cca8f3206451e4f458d9e5c8a720c1ad24a129f691b81c3147929be47784190d7e23ea51ec331070527e620c89f90d7e28f2535c13d025e39145094a678d0651e2531ca8900de01b47a286811edd12161fb850b0909294639187690d061d045444a398046298c2ed85d51469286e48285db11e927564e585db13dd267e54b85db1491256e35f8a7c9253172c2b648f7840255fa3d4c13d0acd008e3d48a390e864654537892914d61c9c038806f00da0064011802728921654a03870b0e32154c50d968914a20dcc91f88f692531ea451c86531c811ea64948a6b0e825ccc8ca8a6f0e5201c4037869d2e4a256c36283ab11ee267c3a587a9118a4e5c41a817707a924a6b99919514de1ca42bb806f00da01aca4f8373001a23dc4cf89d521f222ec4628865106a24a43518a672e521c5c387837107560f4c1ea831702ee528c14d4929a93e4654537837311ee43e4462883511762194407899f001a275406580d904565ccc394857700de01b403594f12e6a0eac8d28345049a0cbc14d837106521c3c494972904aa299ab9ac17902ee38eaa78c06f00d61e841ea831702ee0a6c12691a4a93f5cd4037806d06ce0eac035829f062e15dc1948929293e1b04533549f933e53c4a4f9728ae6b01bc03694398e2e1c3c1b64a7586621e724adc07100de01b41b994388f534654537806f00da0cbc198837112b60eac3d4905714e95cce77d837300da23dc9fd8f3f041a267ab98c5c30ec54bde97b807cae5f1e1c441572d85460b8ab95c6d1260d5ca651c866f07ee10648a58a1aae4f4a0c45d572580e201bc03687412d761c5c1b8504d874e4132b91c07100de1a72b14d087056656023fbc22f0fee09b2a41c5c92905001e2708006909f173c427529b8f0e58a27aec5cb253538fe1d38f5c9c2b03b471f478d8b8238521aec5c706b91d4639b878d0ea1178603285e0a3c301948f056898e8659c41b694b52d114d7e049935ea933526491b559d85960b34ace57218b8e19129c2d3a906624e12b8fc05b22920512b8ec65508a95c6e106916aae3301340465717835a168ab8ad5e723795c4e337957b08395c4609e9236a44b0434912570fa35a456e8ad9236ae1b04bc9b051cba3961d22b85c7890ec55c261989707826a4e5a8f1c6dd23c55c163c488dea2d7150409b856122d646b2b81c30926a55c06b019684adff022c0b4819eadfb3c2c72981791e9d428e7158fa51f12428c79a56fb8132027c26c567d8136027c2df5451a8a2398cb3e8e76adf3216485684d2adef05bca2456f582de1654b79d6870b255bc63a0827b2ddf05bc1b656eda1d243442358e74add70dac1428370add342642be908aa57f43fc95f56e786aa1c6ab72c28f2d995b8e0b0836cadc305a497e871926595b7e143836cadbb1c44389812cadb7108cae656d98fb61f1c9ea56d78e8209ecad440b381fa02cab6ac64f082219bab69c16503415b4621295ccad9f0a241b856cd86ce0a0c33896cb8e2e1c3c1b556c984ea092ab1cc7252c715b1e2a08564ad8b173c31f4029803200a421456c38e8605a42ca56c18c9a4484b5456bfa896192c13d96bb04ca4552b5ec1fd079d5aee3a0869ead7315342a881c0ad6f016c0a456b586760702b32d5892cca3492b59c55507e9590619b9608abe30b3c37b54b58e8657c29aed35d2c813b7e1d894b5245538562f985a89c1b3b7c7188e151c195ac621d8d1ead5f10442a78572ad5b1b3c35b56ab8dfe1db2b4dc2412d355aa6b409050ad4f026c04e83a2a087410c82f82c11d7d50be04f942ead4b07f41cf50078eb61bca162d007207e3aec1629008a00f401c15f82c71d69401e75782c1200d5a8e1d88382ad4343fc9e1569f89f2186ab4ec5cf0b515a6e34e963d22614f0e2a993c2ad334a742de569786060c2435b55f7819a57dab4ac1f302e55a4e02e866ea85f0f9401b482b87ca540c2554829ad1e3bd4a178e108d9b1b344158828ad2304540ab568fad1e386c0be8f3ead1f05dc0bc8e38909f13a4427568d8baa43021f8c3f109555a2e1b6836903f205ca408c81106855a260368036ac5b0334b165639a6ba58e2ae4d5c90b7d5a1e2818456a89b4004a268e76ad0b0ec41ea5683a2ea48aab40c64d260e1aec11d9668acff40b48338e5d1fce22a47ac567d88c6399ab3dd0ad27be1bd229dc6f90a761bcab3cc16503fd59de3a090ff0e3559d68339013057e411ab39cc3307622f82b38c36d2cdf049c38d566d819e03341e7500fa0be403c15f90429c9b119c2398e4ca57f1d0c95f566b8d4e4402b34c6bb0daa0aea87fc33921fd590e03780db2c85) (q (ReplayFast.packedGroup 6 0x2d8c179891d2bfa2d9c2e18573025e060c01f8e5581e649c403e491d8f46160448c87150cde19945b54919a32a2dbc43c8b6515461ca409a94e28f472cfc43c8b65232a2dbc2c0808b21f2231441a88bb101e1ca448c891d06e61e8c5b586a316da1d0413d829d053e093418b922b07a62cb41d5943e8f470dcc045866f2b9a55ec33a87170e1e193c01b824d02c2538c1b5812f07564d1c0cc4581a32a2dbc2c08b6d0d462dac20c8b6307ee21e45b287a32295160672a84090836246448e874104f643fc8c78b670b022dc4a2c86d7237a585c34e81fd07963ffa2c0c87916ca46545b78581117243e28c7c4090836247448c90ff0e821c842a68eac9cab0fdc72a8b629fff112c0724e5590f22d948ca8b6f12322474b8a8a3116e123de9158b2c90f31d0c43c919516de2d443548b6b123a24643538b6d2e2a2dc4392944b04ca09349de864b29c604bc09a827b2d7e391498d8aa32d76397cb1e854b25fa114c87f939490f346545b78919123a463c5b686a30e4e2dacabd8fff0892111c43c808b1caa2da48f4921f083a155c47b521f811619bcae68715006e23de0b185930336173c47b51e990f23ffc223919516de463c5b686a316d655ec48c891d23d22d8cb6894dc9cab022cabd878f0a664a1c72a9259065a1074072855702c617fc2c951e9a32a2dbc8c78b6d0d462dac8f48675049a54128f4d19516de463c5b686a316d61c7cabd8919123a1074326964c90f33ffc224919516de463c5b687270d462dac48e8aa323d22d8c09c921f028e55ec43c8efd0cda598290fcaa323d22d8c09c919516de528c33a51e9a32a2dbc2a584190cea15c48e7c24d239304bca714fffa32a2dbc8c78b6d0d462dacabd8919123a3ffc55191c916c6152c20c96d10b2a450c2b84fff8116122420e85571ffd472609c919529622dba8c7c653089a542a8bac05d04d143462999550a05f171c29992a2a01704dc2b34fff82c61652756c6530e35397e32a84510d3d3956299848c952f222472a4a6f8e761dec3038a6b89fe12aa533c7190e26164a531c6530d35296e15192e694a3540c36986b4949b12a42dc4a498aae165251cc05d285d28c6b939186945701b4ae18123006d286e341867d2119282e7cf84f70b1d27560f5809b021a47a23cdc3df00921e6a405c06324d1146607d831b0a322184405430b813a0c2c072499f89ce0f8421f49558576092435a490583da063411248eb820613d426280b1004212aa470c64d0d6d210e36886f28ff351e441747cb8da21ada2bdc5c3228d1216aeb862488874e2491b43dd8756575a1ddd237231e204a1bcc143105109b62098a6e846f0eacb9240dd8ca6421a030c0dd01b2186c011826d00c201b4035819f2dfa286c84c406184da037406c861b004601c4037806d077601843929187117243ec1bc85db245a500c86890371eda3c8c17e857b14ce04540f2817902aa08dc94c437980c20eec13680dd01b2186c1bc8a391c8a284c53594b086f30034038806f00da01ac86890371eda39d479187a5119a299c2778443022a07940bc88432266055a030c3bb04da037406c861b00da01ac0308a4906f223d49fd882880c3008c038806f00da01ac03085db0e5a4ff4a0190d1206e3db479188e1007a15ec0bc81151202066c10083dd1456391452d86251112221c43a90fb046e43c4928922d07c2487c3fc43dd8af61cb42ed86251112221c43290fb046e452c91683dd243e3ab21ddc26d00da01ac1dd819b040212141bc8a96890b00344f78a4d004601c403590f91176230c432888d0c4a28e4722848514610eee06c80cb00da01ac482822b105109b62898025003209b41dd8143149a04bc011806f00da0de454b8729272e43e419788c5106a0dc4a5689bc877709b452680dd01b2186c475909884db009400c814b0a260eec51c93fd04da2924392812f00de01b446683ab06e20cdc342895484db0eec51c80dd01b2186c13680dd01b2186ca0193fd019601b43e589011eda05ec1158ffe8f97037406c861b0f9642624adc6c52afd1f2e9fe80dd01b2186c0118193288a3ffa136c72d025e0364037806d004a006481b8f6d028606ec0ba8fbd23ae1f2c8e488cd04da538a1ddc0dd01b2186c4ea899f0a9a55dc01183bb27fa53448dd841912b6282a1ddc72d0a9a170c2dd81a5025e0364037806d004a006481b8f6d2016050c0dc817506f64e5c466833505fa0794756929f0775267e9fe80230a262924392854d0b8616ec0d2812f00de01b44c8946b133e1f8419790fb29920dc24eac0230bb61534abb800d13aa27e68dd89f8933f0d1440987e728d51cc68ba92368a271cf45318513133e03742bb80d90c364ff454b80230e6201c403790d1206e2944b9488d494c7144c4cf93fd0e8629224cfc5130b9e267c39b91ce933f1cdc28980230aee267c39c8e5f0afa298a72fc513004601c4a22911d1fe523ae038806d211615f47a74731804626dc9fe87310e6a26f42ed89908a2723ac28985cf00464cec4c885db0e7a26f2475c51311d6397a242d14b090a18aa7adc5cf2675397e3a1873d147123ae01188eb0eb21c8c3a588c5106a230c44682151cab0f644ccd5170c5523ae4758215004523ae289872300461d2c462883507b2230c446862b01f601841ea82f303d2138c38885cf11761f8c7fd85bb034a) (ReplayFast.packedGroup 6 0x35c06980c9013200ac00d809b041e08949bc8a9b0c3217547528f7f038e050c77b500d865209a2778c09f0132135a1bfd37906fd38963c3952a89ab027c04c841509a90dfe11f8e7b06fe035c069809f01363b9c5408ef1253a18642e28e249de3035c0178eed2eee1c3c32992f908b93bb638a97769dcb035c069809f01365a6273dc37f01ae00bc959918d08b9396e04c809d0eb60ba272cc28505c91cce10d9180847f0dfc06b802f047e5084399845c847f0274aeb823e9c870ca4379423f86fe00bc00d802d005608fc9c68533141e4e4c35ec32928c64e0a201c09f013a1af21bfd19513760dfc8ca807301320274721867906524e0c25982e50eb62a0437986f908062a3435289eb0a56389635f8a0e880725c406a80d30e8209ec36b8403053e0f3cb7583731c9e38944814e439dce46549d2893c914700ec355972511461ec2717c3312e01389606980c9013a026c106813504463b94776837d1de1387e27393a29c0f069c0d591d08cff0cdcb534679813a026c2cfc33722750dfe773837e8967026404e939088071c4ca1b437fa32a0dfc9bc8a811536027c015801b013a575c35c86bb151a1b1438b86a50e5627ac04584b30286100a259c09f0132027404d938d250e14cc507829105160ca414a807f2afe3aa4259900c880726ec48180d30132027404d8a7324d2086cb178971026a44ec73d959d12790dfe9bc92e906fe4654546437f9c0e399c33f867b0cf2387c8ca8a9b12e20354069809f005e006c04e809b079e26ec1d88e431cb638949ac837f11a25ddc45787150b3e297c9c0891d145e10bc50784031cb1387e8ca8a809c0f4ba404e809b066e5a9c89d875b2f52381c8c98a809c0f006c016826901a6032404c809b0d4a464cabf89eb1c3e381ca9781c5045238babd4c3372d4e1d6c8c98a8caf4f1ce436b86530d31518e3ad9462a9cb1d6c36894e50f955e9642c90ad09ad5e8e13d832905320a6c1b993e105d61d6c9ce57a1827e058c0cf4e798b96107c73c9316ab171ce4ac553fd806615647d393fd0b715e7e1d382d3060e0e8c0fa80e4af3b00dc0db95c2af37193401982b3067e421c8fe913b0a0206dc255579985660e9c71f82e9020202c2328c65104be4c5abcbc607258958be1d8962f2d095e5619a813306895e4e1d887f92d095e2e6b4978b1bf1495692a88a6af2317cc31d578f893e1ad2bc6c7570df15e2e2348df0a8332254a0c87010cd55e26224859482b304540ac4235845e08d41a157878d7e2bcabc2c6bf18c154868bb9243278d1da6a908768af0704f463a5781899210babbfc48909165d5cbbec4cd1e6d145e2598516aed7087c2ff863eaebf183c9ee4a0baed65d7c383870b14160392b29c5392ca55dee09e8c7aaef31c24bbbc09d013e1aeabbac7570de24964baf87070e1644ac07285050b1d5dce09a8adca4e71c7c3909272aee31afc636576f8a0a1bc2bb6c0e10eae13e4895576b8e0e1c2c0f881ed0b255da612a8b1eaecf1afc66b57658d7e332a36fc6df0de55bfe1b996feaec71b5437957618eae54f629b953caebf1c1c385806d00e21652baec32504f20a7abadc6cf0de14c8e3ae875726455d66b8186f0a64714cc943932326415d5e08180fd09155d5629a96538442191258dd67d0c292c0e5819653163554763a08370a2d3194c35b47858f0a54748b486f2aea7593401b57519f4e5d3e88885b8ae9b0abc89d4f1f803e3c7ab8ac0f324b923e647c80232e295d2e0979318a57f4afc01b57038a0e5c0aba4c73b0c221dfaba3c50709fe3d02b52c1f72d49385e0318e169c6f03cc71b574586660d1271bc0f701f638da70bc06500d2385aba1c06301e60bbc06354df8a9a0cdc0db94deae83153448e57318a965b0aa94c7212e6145a6a9492ed22d15cfe2ea942aa2a31ca42e89150907717040dd449987be126441d84048167012c059573d80aa4ad2b9dc54b263215b402d8e3cae73152c97e5727a636171cb56c05b0ad945768a5853f22b9575e32996ac9d3b5c9caeb8e9cae6f131402992b4ae6b047409085ba817314b405c57298d9e3d02912c09d061e4892b93c1c91d3909ce34082fd04e55c96074807cad7713dc22d560b8baa43ec8b1960b0ed15a562e58574acc318ec086863eac7b3a1477581c51de93a7674e81c31d25575e0e38f76aaff2a0412a893c9d9b010c1638ecd1c29545e729817b1e9d543e724817b1e95542e0188142aa0b00bc21541578232055a945c64d2d2e4a2aa81c247057553c627f93d8a9bb171c31f54c9848e455aa56ce2b02f63cd2a51ce2b08d63efa220c6810881511623d90bca807028c5575389803a4e229fec1f703714fee40486209d2302540498e90863308c415f8318a71300cc2155347820e1be2951d10b0c894a7e0919694a53301348a15269820a08aa27ec4fd07d6117290fc2ef2a1d47a62ed918f842a083c5674ad9a31e314c1078ad8a31f08541068b1a9fff13c4272862296cf1a8c345491d894a3e9a48cc5c10bee16ea43cc5c328451e8e0b481a08b0346545b788790b022d4435486a716d62db49de864b2dae5b54b5f4581a32a2dbc43c8b650f462a8c59f90f9118a20d42c08317041a0f622c0c581250e2da22c0c5810f4624648ca8b6f10f22d945518b3f21f2231441a88c3111a1f4c45d886508be086c9d4917b07b2))))) (q (q (q (ReplayFast.packedGroup 6 0x5d442b9450f8a1e1774aaf5823882a19d2c10c6a30e4e484a99fd3c1277205bc99f581fa35223448dac81910ea46d2c0ecf051dc6384477a88a91dfd606e0dc81bf03ee16e2ae7c0bb08a906460678190a5b300c401a95cf25b210b2929c05b24a54d1e9a3808cb03304f409a8afab02f03fc05a541180ae494a7a8cf510e950c6607b83d106fa0c6297dc4f509550bee17d84e128213e8e7d1899e9c3f025c70f423384664bec15258158192034c114581384ea5822a63c121298d013e1b9804ea9e70e9c159979b29e560461079666ae9f5d3c931580f823a07ac0dd580d81fe02c602980b0a3632b641138fde809f1cfc13d91b128be05a4b2087190e1a1c5c2c985952cda140c0fe845101ca59dc1838083009e0a5ac05c6d130131cec3c3877ca7f317549fc4b8d8d861afc5c65493998a1b0c5c753db8c4a524c2d042e98d760ba428093dab00f599469f5805806a0aec1878ff4b00712947a658018cb65f62bfcc61303fa46f2b89c2b3074e0ba2ad8c78f2209237e3c788deaadf414402e91eca94f0984a6146df8f0e0c9436f441dae2655ec7f4841d2b99488e0b28337294d037636780dc90bb1b5442e4d0988423ae2682c75909b52dfe106813529312c061b9945e94a755bc51a87271a4646f451a87271a465fe4ad88d21146a55bc1e683cb14a61ca468280232ff21c8c36086bf171633043c3975f23ca45b49474a379a0e1b045bf4a35aade5fe48fa87290e4e3424ad88d070e461e243be8c370ef6180c51b8a350c020f2c07283ab24462c04c00961718fd600635497ff841a4e82911d56f2ff247d439487230f121df43bd8603146e28d430083cb01ca08840438373244604bc0d152238e5255bcbfc91f506e61c8c3c4877b0c0628dc51a86010efa0f2c0728087186e1c9c684827b07561bfc1a2880f105e488c1e9556faff21c943938d310e523434ab797fb889a09ec34e556f8e4a5fec69687271a62324c354956f049a0954bd18b90aed71d6c3b0976aaffb19542288698809f0164027819eaff71c9439395b11a615fe639387250da21b3c69857f785ca0bac3b086b109ad5fd6110863c9ec300cc7b05515813e01bc1899514a6a3027c27f9350afe714a488f55ff83ee57fab5ac3372d695fc6388871906d5399ebdf846f1ccd594e3c48faf2ca60392a8bd5171fbd5fbe2a594d2afdb04f48d58566afd7104cb4a57e988325f9e86f8570afcb1b1447053038a864c0abf1c6bf179d5f8635f8bf4afbf0ae420e91ecafbb07f430d57db85661aeabecc4a50d7550fe1b3943f2aba1d0c94f57d784c6512abeac4e303d220da9aac31526a95f4e0ba81471c195f3e08e81baa4bb03dcbe751cd898a02d20aac155239a4972be8c3e308a90bee23482faaf9f0bd490057cd88ba15dc9ea48618d221a5c38d47b18ef61c3c35a427389ca0c0490042718f62218428e40158d0211ac2be8273002a09c218fc2f5063d5f2e23980f509c6202abe4c0f510155f1e34a850508b959be43087cca3cf042c76247c9846609bc3e493d4824b0494b374801a4ca479a365c03f05f703d403e42a785f60a9c40086caaf8b05941b557c3a62a28f20a6c14d0add4a3e3c380e523c64a3c9ee57c18e7a1e1c1e290c6af7f5efc7318469217d5efe23084651ce55eeebdd8b20af735ee4bdecaad0d862bbab10c6c12c415eee67e8c0122d634b2bdcc6c10d7e2a8abdbd3c72a822d9a73ece9d1cf95ed61e88fd4a913522462b57b3985e0ec45ee4b678c922d9aa93c3a72a4d5ec609e8c32af5f1afc5b757ad827a2bfa78dc58d0e353c4e87f932c9d0704d409e8aa49d0305c49e04e7f8f0e5d2225ace7f1e2512be2578f1b096a3a0a257c4b9095e3a02bd5c0f723e15ea63e2920505495e0602e842eae4b014c0a5570180ae1c7c3909700ae33016c0a5570187ca5e02b4cc37f05d137066e0867d0d0237ca6e0cdc10cf636da0afc15f025958f617c87b8abc7015c9395571af16119c2398d5e94c71b3c5314013802610faa93d13b03ea0e72a1bc21f0c79419631b9064a767087c31f53a583ee16b40de53a38206133c83053918652093471f517f8a8245fc2d052f98c323b940725269825206e2806c1092e313dfe3608b3c9def1b0c5b04b518a8615fa53dd6972ec5289639695e294131b0435f8b508abf14fca93855e936711b48674949a242109a263c4c70b5653c249ac215235905167738144925f152cab846bd93e60ec44a442258a824eca0a2c145044a1a8c35e809d0d82575c49a46bd813a29ec0a282250d46027435e852b2bae2822112c099013a0894194938305ca0e9c12689652456203487d89b2844b051404f809d125e575c112937b1eba289253dd5d7044926ce77389b2844b051411289df0d4e29ea259c32909652896a898a2494131afc5044ea5813e027404d83a1074a1d8438c85be952b1504aad49b3828a027c04e8f4d2bae1ae454a86c50e4a1dac0a289b30d4625941d889aa936725a41d889b289ab14ac26a45f18be258f273dc02b0036050a54ac145152a1a8c5434a9b8832437c42a49e78b96107cb7d447f883240421bfc01b005a403211fc47f0df108960a286a90d46279a0a2c0d3019208fc73d8a7306fe2a6c52f822512064e045178145041e3a920a2d3810056006c0a24ea5826e3bd254dc59b1cf60dfc481823f14e6) (ReplayFast.packedGroup 6 0x1d842c193150ffe61ca98ac227028e17c22c1c76112c2606c3a1803302de0cec98a44a18b5217cc0138147074e61e44b087430aa61d84b3e875f0942621cbeb958d311262342ca988b085a43fc01b84d92062160ac46c16f006e622e13097a2b113621c17097a2b10f1d841d384a10b5218143a1855308ae1654759891cb10b544c65954d9a9b261eac40c75f10c20dc2c3fc783230e5ec2c3cc761021161d62a99465045218242dd5751a2b66112ba7c13d159959ae5f195131809508e4098acb8fa622340c184730c55113609e813515710eee09e844c8213154c303987f2845009e1d380270aa61d840849751287904262528027874e1d84ba78e450eb661f4808841b08121d3cc3a8109077659ac01385530ec259f43af987887773914097859b30ca5cd408e85cf0c0e6204c4283bb0e4a2b2ca7186850cca45345e743bb999e2b641dd8bd6ae9f61d41d387612afa5d3ac42caef18422f4466a954319915d3e2a9974f30e64e242b958839c8a154c3a197310b2a046cc32588197aa3094666844d19b561d63b083a70eb651d420898752ae659aac3ac75f1c8a61949cfc64d2cb92b2e5658af5273e21e4579581b86420c9c97c566b8aa659f498c987d30d2501e2899406a7ff00349f744bd897a074a398c731283940f60e19684821310c40844879876223322c5c3fb0a2218ac8bc87a8889b085471741098b5211342c585890c0a17cc30389610aa61d84b3e86090d7e21e48f2918b021114eea898cfc8213154c3b0967d0eb61be437986cf10ba14dc084444da07a16a430285530ec259f430485f30c0e25848f2853b24c621e43ad84a927fe165422b86cf2bae1bdc16a82d908994ffe4b091e50d7e1d6c39f87350b0e1bcc084c4ad084e0e9c3ad86c510ba1be408494512cd646cea898c9ca07b16a430285530ec259f430485f30c0e25848f285530ec259f43ad86f30eb646ca4b0c51327fd14ee2d486090c0a181c2f985cf10f21afc25685530ec259f41d3875b034a40c48888eb3303600948f29091264a2584c3a93d10eb614ec37c810d0212066a4b0c6bf12c240f298ac75f0eb6165438d84570d1a1bca848c75b0e9d25864b08c4d2e520ec4c3d8d35103e1cac9b9496192c24c5482282a30d72465436287a518ad2586a35909130f516a62a98761074e16a475993c090f3154c1d389610c0e21e4c3fc73b1d66164a4b0c75b0ec20e9c722987d0aa615b4c3f85cf0c0a18244b0587f8ec20e9c2a985a91d66443ca31587d8f1a17cc6e7530d834a4c32bcbc6d12f2d61ee1d88a3c92c31afc25685530ec20e9c722812f2e9e55f481e896117ea31348c683b11a6e1cc48d449618aa61d842b683a71c8a5d3c02d812f12c161e632d96a092c3154c3b0967d0eb625844d39877a3ca61d637991b38df214dc42e496187ca154c3b0967d074e1d7c3ad82151c5e2584b5091e50d5a1bca81ec6bf18b2300469c8215246e204c3f3888d13ab46cc0e9444d8d9e1134087900705d51136aeb82ad095a114cb94859725d2113403880e5207a18243c7878d0b82275431f566b98ee33f46178cf917ba33ec1d8966aa64b2f74a898bfe8c1f183c9925873b03616fac38c129037d61be2a185e30afd585639485430ba21d1cb0a857eb0db1ca43928d0cb0d759946995869827e050401b584d821a6132aa1c21b30c14ff63969542925f1c8449744a189424ff25b3c72716cd5d0e04a9742afeb03cc0404e6583e23992af3d5e723791b2e23986ca8a6b14d4bfa50c78f0e431abfec73f2ff94e8e31693a2ac37172cb0d5299830e4a62c33c3072c91397e39f8e5e861701bc18556398eca58e29aec74526b9259e2e18966aebf1cecbaf4e9181223a42b93c54b2e4d5df6081977c9fc350ac7f05671867659c29cac5072729481e2729206aa7f1ca4a9f438d8e4e0e32af3d3ed2bcd4d76392935c8b331d0c2cc55dd8f0e5772ac6c3392b190fb61f183ed0ae531fe63f8c930bb6322ab48ca792d2142f689890bd09ad510635a86bb0a0a5102affc5b52bfd461602c9184860b0c149a958658286051c02d957682af077c0ab586386ca02ea806c19520195efe02c8142aa37015c1f284c9085510e607684388f271c443c9444b8a4a1b64225951a9ccf5efc73390baa82f505c84451d987c647628a6d14d236d6186b429243230d4fde2ed93f6b0bf0ec453654eb873653acade585d917a4f1a91ed23d21f1182e30593dcb0b7123496e848ab0b3050420d8570b0af09fc1255855a7e61db2c29c4090ad94eae9d58746b0a30834b42584f8b924982c26c4fb26a9612e730935523e95afeb5f93bcb09304dc8dc48df8e42237a320c78f0b921902c23c41f2779399e73390ceb08b04f40e65843884e10b402b9126a387024403180e92385610639f8594b07f07740ed8e468f0704f461a46e78c1a60fc2de85b903ea1c443c145e581ca182c37385e5307f1d643d845e58b7a53042f2583d8dc23d02bacd7590df160ee1b98146b0730ae4125434786620d1ac1bd1ad140e57f2b8bc5e32e2d60d63038f66ae83154c980539f957a5d0455b46fb8c8e1bec9cf86b6b0675f6438a891c830301940318180b06320d4b42582fa71e461ac16cc3306ee2b329b9c8d70ed90dde1bb9372b0570ec491658298fea1aeac13c17b1c15609638b833b06725792aafc54d094a)) (q (ReplayFast.packedGroup 6 0x1d9401383a70ec21d6c15e814702b217fc2fd81bd035601b42c480451dd63c640498069026219142f88ef511d60b6417082df2efa075c78e8f031dfa3c1478a84e707c20bbc118804901ee381c008413180d20e9c0de8eeb00da0af40c88633044644b47e983cf1e42039c0858e1126d63a142708f050076078417989771192082c78e4045874e06f40a38765089a0bdc0d68fa9008a06447e98493079e4daa022c069074e113417b81ad11e606f40a387610eb619142f888eb05b20b8416f810301ca0bb47be8fb11f363e4c7c080f7008a08c409982030262387a099c069027a04cc56682051c3d0bde09a813d15ed06ae1d3802702b217fc0de8147034e1d943b0875b035659b41e792af04460c5432285f111d61ae20d5c3a7004e05642ff81bd0bf6051c0d387650aee1d843ad82bd0356191411180e701fe042c9b584931dd63b8c78282f305ee4f52249c44d07620f7e09a974e841712b425c93d91e2906ae1d38027037a051c88685f1013223ac16c82e105be5df408181ab01ca082c18986b88417082c1ef8f7d1e6a3e4c7388f8887bf024c0e181171e7e3f9c7fc8fcb1fd63f3c03283df008a1fda105cef51dd63c3c77e8f0306323c120d5c14700d601bc9e6981c82b3051c0d380270aee0e9c3b0875f0eb60af47ba863b0c7e45ac07081ed03de06ac249809302b23d649b580650232055c47582d905c25df489990af208e404c85282310f3505663af83a7034e3dd43ad87610c7618fc8b580e103da07bc15e80270356124c8928a670b22051c3a18371296a082c0ac8f23038e3b6447586b482b3009c2bb87671e4e3dc40e3811502b23b743e288eb05b21f64871905906fa4f5a249d12514ce16447de8fa50ece3f043a18371296a082e34a853308ad06ae0a381ab026a3baa0d5c7610eb618fc8b581ed0b2207bc0ea863b028e15dc0d581351e1e0ec43a7820a835704d47878ee303560464b6c81ae83573c8c77187670b3a3c9c78e86b10b2e128c4758f030a525e9417c86770d2a1f2477f41a78c3e009c2bb83a70ec21d6c0d38f750c7618fc8b581d503da07bcba48a67224a06ac09a910f028e3bac7718f2309262f8ca589280892706b49ea89230bdd06ae5898ac7278a440c57f41a7804e15dc1d387610eb60af42ff85fd037a124c3228973034e06ac58981ad12ea2dfc0a38e231dd52dfe2a5885492eb4424885977d1f6238ac2f88e9900b6050c089811b1e6a22ae45587c5241212dc45341ab841a04d462581ad1dd6051c2a588552e4e442c0a1811b2959069e4b987610eb6124c32283a7004e17fc0de85fd0aee3df404981ad0356069c6258b13026a3bd491b8fdf028e204c2a588552e4e5cec3e991092efa050c79f81831ff23a8c08f80e9228a2dfc4ba921a92e71d843ad84930c8a009c1d385fd0bfe06f415e8bb5158e2fcc10681351efa3bd40d481470a962154b93910922165df40a18ff91c723a8c08f80e90076451425b897292eb0bb417983cf1fcd25ce4bc897512e62f5c46482ed2c4945163af84e709d63fcc80187bb0c2d124e01383a70bfa17fc0de85cf0eb60af410081910c66088c1e780e7020a03fc08591fb12e62b1c5f98135231206a4249931b1e4238449b58e851e0a2f8c01d82f322fe25de25d84df1191124e01385fd074e1d6c2ff822301fe47ec5f985cf04022b1c09a91890352039c0c883cf0c6615dc0a38f612e4e050c8a28113023e124c0e9897710261f4c0c1817f00764932940d421180949362fd857702ba1d0c9e283712266501434887ad08ae117c03e49778bfa0e9c2fd8349049a1d0c9e294050ca6115c82892d518021afc5eb4493826a46240d4897312ee1f943f091590fa2458c1a297450692060c0bf870302ba00fc2d087c5091e1e54893849317ad46260e687e50fc245648b19188a3f717f431991faa48b456c0e651fb840247ec0a38e231e423a14b878cef2fda12ec1fb911f198d47ee100931b025e0cc430f970f0e9e34cc8d5ca53272d45aeb309280a21f152c8878854a20704f42b0506184025b127c6c865271523a65938c052e3634ca2f3c3d5105e20c440788bd23f515868d5938a868f173c9b4420b8ac231246198f5f223626d456b81ad0a822a548b5886310d6080c1059163242e1fa440a85a70b4628f489a834709d20edc25b93ea8ac31c947c68ad111d22b3455981ad0a8204f42b0886310d643ec8b192170fd220542d385a3220628f48d69135068e179c1db84b7008603ac4644f8d826a1a147c1d4b1174d3dd63b0875b2cc218fc0f582229ebf04d409e8afc9e5761f498d4e23826a5eb24b0c2432ba11ffea0e924530f516a618b82e48b070ec4b5596a289431c9cbdb41b99ebe029205dc2152d09009e2d485f3004e182430283a730f2154c3b0967d0eb62584c3b40a79f1a3dd47c18f2b1152388a013c7430aa6009c0b485950ec20e9c2d480a724c62164c3c85f312c21824302967d0eb647949ce40a78c1261e43a185530ebe1d6c93480bb2d0e62043dd924d0de5009e1d398790b5217cc4b086090c0a154c3b0981b0942009c0dc92630b0612a416c83a730f216a42f989610c12154c3b0967d0ebe1ffcb5086b7014e21723ffc75b0cb61ab401b86f7014e41820dcc5a90c1218142f983a730f2154c2c181b8804f16a430486050be60e9cc3c80270aa6) (q (ReplayFast.packedGroup 6 0x304c0d5c2a32bad064eb43944882af0f8cb9840ef835a04f4ba840dbaae6579206ac74f189102f60d695eb246d0126038848b12f901160d6981e802302b420b97f2800f009c1d387610eb60af4008976b008a18ec32280bd0bf608841bb80db000e055c077911b0092544c5d3404981aa05a4b93931b16fe5cc40c983e3009103be1d380112ed601143b080bd01b603ba0cbc59707e216520c5d82d18925ec42b04157837a3f4c0729351128a267489381ad130e3ee42588fb081b705a43a1806f00e2036c2ca83cf0e325742003c011000e03be1b980112ed61d6c3b080450c76191405e85fb074e009c0de815701dd058ebf883110f25055e0b4875b04f20c84a77836681df08841e780e5013a05148134007802205a43ad83770e861d840228645044218ec2fd80bd2ed60e9c003812f0326590c077972716fe5cc41f18133079e03941b589712b6a25e2099c0d5009343fc02440ef874e064cb2180ef30ce0f3c95783112c120cecb9293e905c903be0c981690ebe5b2ca2f965d0616052cb9293e900360c141724007802205a43ad8377004e0e9c3b08045017a191431d85cf2ed606f40ba8577057a4c6c00381310266058c36280ef1ed63ee48598157038e0ecc3e28ed7240a0b6417090530316406a0b1c1310f4a056609e8be081df0af40ac82d105be0b6c748816309ca03bc0cb81c71d19065e0ab81c70f8a4dac75a8eaf240a0ecc0c5c231249103be7d28f351d320ed41d9811501de21020b1cedd038e3f020acc75b0ded04cec3394ef079d001e0b481750aee3bac7718f210126077c0ab87c72266001cc3383cf1e0a0bb418a80fb26be1394793400782d23b8c03281750aee3c3c0038e11032e3c2a003c7ad01ea001c1398f191e4e01c4792814508e65c0cbfa8f04826304f45f140eb989630d43c18560808b0e9c01380112ed606f402281311f4101fe0a5819e808b00440b4815900fe00443ad876101d64ecc99d9661034a01140ba861f004e15dc2c891251e5e058c09983210b2213dc99d81750c3e15dc072801b005605140a590e91e4a3dbc870859d09d25a420acc07f00221d6c3b080eb27664cec31f966102ea187c0138577074e05a42c8912502c604ccc3386ed23e904ce839906f02b23d2a03fc0110eb61d8407593b3267618fcb3081a5004e0e9c09981690b2244940c584f702c64c240d583cf062201fa0d5c4f730960514870418ba676164427b9309224a123c35d415983c6075a099c0110ec21d6c075863f02ea187c0138577057a04cc47582d905c205640f0818b035607640e2905503ae3d220ecd01d1e86075e2ce84e914f2055a0e2c1750aee08c415287fd0f561f1cb8a81571c36065c7a741aba09e40647b482312f52055a0c5c577031a062c84982f303c2394c03180f32132069e049859d09d258420acd0b5215e411c0f1859d09d217b443f88810f8e5d0c0ab8e5d225a3d62099c0110eb61d8407593b3267618fcb3081750c3e009c2bb8133216a078c0ac8f590b2244940ab81630f9a42bc442859d09d217b20acc18d20f504ce008875b0ec203ac9d9863f2cc204cc0ac96e082c71d6c0e2415981da0bcc0f080110eb61d8407593b3267618fcb3081750c3e009c2bb818d032e164489284f702c6069c0ac81ab038b47ac1f5859729060ab435b86e5215906ae7b48e6b1b1e40ca0d3cf6d1cea3b4c81b4163862e0c2c72c415981261674274961126be018c70d413385e605d42bb8ed91d7e064c0c681971d0a3a34705815701e644cc9af87ad09d213c49538ed51dba545475840eb81d604c475f8011008a18cc09885fb0bfe0264081813300d6012c07281592e4a05a40ce41598066058c0ce811f009104ce0d081a302c65c92098c373002103ae319801126de0714319857701d5044e8a4971881d702840d2817501d6055c79f81890be103ae05081a502ea03ac0ca85f080931d0c8ea8f12808b004401383a70ec20af498d973916fe4444319977d008a5cec9b8404596fe4424b9c863326364444b938045032a3e845bf972726365ce43199109008a0654bbe8ebf26360654b9c863326dd0116bbe875f008a0124b9840eba2661eb40e292f51c7101262a580710b0e185c1f18ead034205d41a580eb30d2090c123804881d702741a6804980923a347638eb504663ac2024c049038a3cfa024c1c51fce3f541198fce808b0684bbe9111027e05d479a8f7d1f623a6471581d901d600ec022861700e201241a5834d214501262a5875f1f7e0514a0640459c5615dc7d494a31f4500460138577074e1d843af875b057a069c3b280112e4e4c6c5bf814312723d84018802b0226046c08f811d008a3cd4098910922165df40248fb11c563a644558f7c826301945bf97270a9618ec3228fb90bfe17ec0c893b71fa60f3c9a980e7020a3a647d28f9b1c560bcc0f2803b12ee3ec49ec84ad25aa232487e84e11f823ea43dd8456808b0af40138011263624e4022875b0ec2069c3b297270286046c024863b00565d62024d10d221d011698d97270286047c08d811300562dfc2a585770ec21d7c3ad863f0c8a17fc884910b2efa01142c386172c9a1eec32591d9095a589417680491e7e3fe471c8ea300ca077c8a293ae8093024c0e281d71d1a3b5476e8e0b304e13ac0788840808b4c6cb93814302361d0ca024011834e) (ReplayFast.packedGroup 6 0x189c28592e482af075c00480f9004e055c91b94b1101a205490b88c5038a0d1c6158c2f035a4f1c82281ab1861071691b8815118a203490b81c4868f03e40049237102a23144069217000e009c19887610ebe404420d931925aa501c1a38c451356175c0d68ad3104a0e0a1a3c6bf278e261c4488c22848b501c80882452e62605423e87a28643022c3d14157804e075c00480f90ec21d7c3ad83210a9611fc4be8981181a175c5649319027e05047f481570ad90c86a589237101a485c8b18331185606b43a1832083af001c0eb8347181e009c0038c430ec211fc61685410012268c01180f90f06313c3938331246e20343ce864728e50d1e004833101f2009c1a381ad23550d1e1a380f900120cc401391aa91d705a41b9932c868f03e40049237101a485c1988383075661ec82288130fce458c0eb80070ec21d6c0e888f308fe23ac25b80670b4a0d1c67b48f38546326c39d877f0b9e169424791fc91d703e40049237101a485c1988383075661ec8b180070ec21d6c23f8a45195662142a0873b2bb1075e004833101f2001c013875b03ae313464a8d21035a48dc406881322c6485c3f3838330f607441d58d390e861dfc2e785a30b4a150425b8cf125aa33220ebc6bf001203e4003875b246e205446293c703ae332ca3d8c9683af03e40049237101a485c35f8007004e1d6c45581ad1916075c66048ab835641120ebc6cf2a5500260048007074e23ac4558009000e0e9c3b0847f03ae2fd2475c8eb17ea1afc4798bce9273074c17989239c2a47bc3f748f39156152c003800900460e9c4ae87610ebe4c642b68421081a1d0c0ab84df0ca65bdc08d96f291d722ac2a583a7000e0024011895d0ec21d7c98c856d084a19340ab48ab800e0e9c07c800929622f6a0ebc3a70eb61afca3d8bce801303e400481d7074e03e47c1488187c65a1a0ebc3a701f21d844408945128215dc15e88ab17621c9ca71874b272e22ec46181d70fc61f4c44681b91566196c44241b9841e060c0bf81cd03a618ac07a803f27aa12ec0dc48ab8ebe1d841d38881128225142a593190ada016c448c65302ad22162a593192e6261a41f1856c910303e4004c215001207861ec9257105e1bfc9f84009842a1d6c18b888100120d24409888d24fa18aa004c2150bce0bcc33288850e961bfc1a288130fce22340e681d31ff6564431581e109c612ec21c80091d99221645d88c30fc6203c44681d32e8a18ac25d8ecc910308542f382f3062e0e9c3ad82bd0e9a469445d88c3049a1f8c44681cd03a6564431581e10142010c076850b09c612ec464894b10ff5fdc37b4841956e1afc56048258756208e0a0854b0e865cc40ab83e30e2e2584c3447fd85463d323fcc6d10de1175e10781ad235a1f943f087e9117a1f448b1921711221d2c3a68181030646dc31586fd0dfe11cc07a85d70ba6169c1c18387012e12c4b1e42458a964c6480898590812055cc3490ff048a58223e4d36322f916760f797488a1b61c40de81f52621137e87f80370cb64f121dec01b2a0903e60978761263203e2190ca3d070e0eac17c87f90b4903e6190813d0e86009c09a8acd131e262c3e483a70ebe03e429e864d077a19bc38d83e521fe51fc535859726610ef64f2905081f30c8409a813d159a05a43a1859d004e30ac0d68007185a1f241d3875f0eb61934b2e866f037e1ff444488bb10821d9407c881d10f6168c2e791f685f3123c15191fc81f306b44c4898d066228f41c383ab05f21fe4311862501f2081c0e483bd104620943e380c71162143426f8e871832132479948418e8a61fa3fec81910ea28f42d183ab0ff3173c2ea877f18691f2609e84b9000e0c84013859d025e04d46178acd185606b40b48c2d06625bfc1b98c090d521d3445d881910ea28f41c383ab0546602cb6586bb01d6123c9664321825e0c843b09319027a04d4218875b2dfe4f4435f947b15d91eb61d882ee8bf72224417821b0bf645ea3c1c75f2ae64ef4325965e864304f419045fb87ba1892190c5fb004e1d8409793190b3a1d6c10a9861064233bc63987430f061e6e3a693a111860eac44684848f07285c35395e719d50c862ce85fb042a618409d80270ec204bc98c82bd035a17bc1d587830f36602c190479b842a06b42f783ad0d521e6c9158813101e1f9c446882f1fee599c1ec80ed21611e6e10a81ad0bde0eb4198875b0f3620bc54b479b9032471c1c34783842a0cc43a694af1176231412687e3103220d47fb838707b2028415245fb8ec204bc98c859d000e009c2fd813d035a339a2fdc13d0b3a001c3b0812f26325e0c2fd83ab29b2602c67b45fba43228f42f7881b103a22f43f3874d235e19940e4913519e65f5c67845ed8bda17be3fc83d48bdb0eacc05459d825e1d8498c859c8b5304d455f459d827a1d6c72183a7000e2f6c0138bd9089a04bc3a296ff1772167435386a917be5f5c992459d874e1b14368968d02611646097813d26322e9a2c3c5d5008912e63b0974a89271b44a7291090d69105e0d69792869717fc740432198fa03bc64943118c9a1c6a172c09905c90c160d6813d19d90bbe1ea924324750a9615185a884670ab435c420b806600840a5420382de04b20ecc131069101fe00c802500d601fa0ebc32f2789055eb2e93c50286055c87f41c5981a30440d693c7208a)))) (q (q (ReplayFast.packedGroup 6 0x210a1a3c2b311c104ae0959111274a15ba182c4d714ee134a122c24519a609263618b9a848b1b04bd741d78d821afc2c041b9ae8e1852073c50127b10356158865b2d91013e3ad832924f5010e2a88142804f534c38a931680130cec9494007800e0024013909101aa013c1d3804317f21d843af875b01ce33d40dc812f03ad06e66928a73246e204c3f391ad041a091458c40e79a4a06b43ad855d027a5c44406881322c6485c3f387430609010e01390910012039c02184311a55010e00480272122039c0218c910eb61afca3d8cc48087009c848800901ce010c09e80d5042a09240dc858b19890926126826328da0ffc69541b98086039c09e80d5042a002401390910eb60ca48288d2b07fe1ea443588650fd222240e9862b0142142c43f40e781ce010c2ae80d5042a002484883a70eb606b40dc886511121d0c31292b10a92173cb3583cb079a1b4485c41b982b2010a073c043027a035410a8009004e42441d398450fca4564433938b2e222fc2021c0d5042a00240139091074e010c6768be1035a03ac073415b8e5617543b640e7874e009c004909115fa03545f083730a1a05a400385770eb60af4bc985ef1eee3cb468183af075a1674114815b01ce0c9c3e188031f2906ae35f8cc48087010c06a80070012009c848804f0ec21d7c3a181a903562c44ba584b8835708543ad813501d648dc717880f0bf634ca0d4c3730355010e01383a7212200245f880d50aee1d843ad82bd04922b141a3870306660cd43a18135042a151c1a48043037220ca021c135042a151c1a4896b12de45ec1ec83ab05e61524444888b0fc61f440e681d302fe06a4076804327aa486c2f087c527b612543ca4549842a564495885cf0efe30120dcc7d30fce22340dc45479026203c44685fb256230121a3c13512d608541a296051026203c3e987e7111a20bc0e681d307b206a407682f3068e2f14c0895910306174c03a88c8868f11fc96a8bff0d7e2f52124c761004e0e9c848800912e2001c027875f0eb609162a581c526320d1c2b641ab848a07120c5c80f0bf503ae09a84b881ab0024003875b01aa1d3c62840d581d6009c3ad800901a903ae2189091001203ac619854b0ec215b4004909118ae013c62d80eb18661afc61292d5182a1a942a5875b074e0af488d81ad136e26ec01383f7084210340c583290dee1484298861722121ae435a8249055a1c3c01b80e502da16520c5cc5b0c920cc44da89b90d8a1b4462f872b0baa3f84b0588d111a6224c45791b5111e19ac2a485470d12095c3fb40eb8012009c1d382bd01d6062c0d6911a83170af41d3875b0ec2440c2bb8591271621ac43287d511120ddc0d540eb8aba15dc3b0875b01d61f3c44481ab02ea0ddc0c5911a8357056443587e9102a04f491b834903722aca0acc13d271503ae2a0855d1032219443a938b0b464dd4bd885910b9e03ac39a95b91479055e40d88672715013e0049091057a013c88d8027189206b40038c5102ae317c36791691e820a8c247904522ce4b320abc00921220af4027911b004e31240d6873f0eb646f41d58a3d103a1b843bd8f410b9e123c83c404f804e0e9c848800903562fc40038bf9042a013c0ac8157180a175c409888d2561055e8488009074e06ac027896d12e2055c562800717f205642b085d7868a0cbc2b2c653125d1586407882f274e45ea0d5c04f02b2001c0048027212206ac10a85651c5e15822b2c027000e00248488159009e06ac25cd15b126906ae0118a731a4a055c0d5404f82b2001c004802721220e9c027873f0eb612e45fc8bf117c22b1410a8565111217ec95888e889731cfc2eb404f82b2001c004802721221cfc1d385d717f22fc45f08565105e12e44b8896d009d15962a0880f10ca0d242b283f70cd24ef45ff44b9842a12e22ebc75b246e2034409880f22c6485c3f3882f060a06b46928215017615866999237101e20bc25cd3a707a90c1651e987b28d60eac69f8d252b9657620acc0070012009c84883a70ec204bc09e81d7042a12e40ac83052f2617bc9d38d0283af4c6467a41aba46e06b44068813242e1f9cc3d91ad15b2083447c41578ec21d7c2a5958d110903e609c85608013009c0d58157001203e40eb85d7273507162a581c48baf1a9c35487830f3a06b42eb479dafae31123c1c43118a9175e0a2875b2fae579c1948c590df21bcc2ea850b0d8a188cb05888683af06ac0ab800901f2001c0138c43035a075c35386a9189e5f5c62641d79886075c39d83310eb648dc242880d0dfa458c90b85a307ba0e0a242d20f246d075ea5b8c52838b15b4b9888812e7106ae004833101f2001c013875b246e20348b192170356075ca5b91a70dfa1c8c39381c483af055c353875b004e03e400481ab246e2054462880d242e458c19880070d0a461c37e8723038b294c0d683830b460eac2e7877f115634f20d5d2371026223410a89992931055e00480f9004e075c0ab81c503550d1ea03854b2e624bf4411847b284a1bc20e2d237101e20bc409888d0fce1d6c10a9177017624d40e983ab038a324c3a18484838b1d843ad847f25aa0d1c3a181c4868f1afcc058cc6838b34b4661877f09764eb20d5c0f90012055c91b88130fce075c01389350eb652c491b880f105e204c446821522ee02eca4c83ab19de0c5c39d877f0b9e) (q (ReplayFast.packedGroup 6 0x1ff644e8fb71036123c3fe8380922b1afc48a498380061b443c386f1092a4de43d886b525da1c3c86349158d862d6c480c329092923f6001873d11064bb43bd48fbaf4e165cc1e48f58e220fc44bb8e0891e3000c32684a50d760ae447896db128923c600184a50c9a1aec15c891d11da23bc1c98423081e5e72477c003123a06d498084a50b8a02e48a985311366217415b86b891db000c48e81b7260212941cc98290d7244a429880a90ddd231e15995812fb5215e05b93b100a615ca3facc7b2c5632721c5d1bd0716575a3d5c003128a293401b47698b8217dc38a870f0b721ab4139451386f21c6a241c21515c50de600187f484e717dc88c4237894e17920ded3ad2389055632c8a6a824b04f463040d9881a24a2065c0f302a901fe1cc81bc80e304940b9406f82721a12036c7212e0901ae2e0930a8093170c99c40298eb21bda012d15f0e224d82011c09701263cca00cc3d509c603ec17981e9001b47cc36187b880070064001800d00920364065807100da01ac01293ed2802278c47e8a89091601fc28580230456086cb47862b11164ab445e8a2721f2506c5214025803200940148f45152100a600c800d005201fca6889e300de01c434e86c5046e415a014c0190006003406c80cb00e201bc036806b045600a4a6888ed27fe278c34e940920023cfc71c8ff30d8a1e9482b801589da0052014c023003201c4035848b0a163d14024800311fa2a2410d88dd230d009600692b313c601fc0124019a32a006400689e900fe036400180cb0456008c024807100de240410d8272804b144c8c540198e4e468c00c8003001a203c43280250ed223b44ed866f0cea0de438a824d10aa0d2409c89c4804b00641fb8727000601c4035802511da23ec245807f0832142c01188f12296453c7ad88f4804b1c9c001804901b2032c0388025090601fc011822b043600a4a044483801a276c4e2841f138610c4361891486f3000c00680d9019601c403793ef045609ce7e780299fe61a04800402587ee0124006855d0e96215c012878f00fe00a44e888c70a5a467c32285cf0bee080413989ee804b000c06c80cb00da01ac115968f0acd0066241800301b2032c036806b004a006411183788ed301c403584888907000c038806b11da122c29588ee80070dcc00142739172231487d883507b20c5c3b4426d8f5609ca03fc07100d654ba001c98b00e2000c24189911306262c03f826d11e123be35f88ee8007264403f898311e2501c9fa89911306240401188f521f2230c4468729009208540019590930726bc4c5807100de01b44db89830f265cc44fc8854930726dc03f8983142526de035806d1316068403889b72dd23bea4dbc07100d63f2424549afa23a571a001c991009201c4037806d00d6447479d8fdb1f9a38c4001925680ff01b4035807f025e067c2ae93cc934f03c4079925680ff1574012801900fe0524785407f80da01fa4c8c06d00d6545c0ba8f3c9317262c06c80cb04460364065822900da01bc1b383ab040201249fa94d1001a260c8ef89ca931701b403581a12a2e23b24c1c06d00de1e4c0389641266217f4b21497d8c92577a030c5c70c75012657b802312fa01844de93ed135e01c40358513231626dc39380490912142c29583f713061afc4d3841913161d2c8a788bb0b9e219499d914b13212b36a138715260125ae4b58f5880c301844c8918d136e1c9457b8023159a142c99d85cf229d2bde57b897c966f171c9904af78a662b36035804880c315dc3b2897d00d601842998048952f153487b4a798d6a1aec187950294ef1afc5e64a7397a21b0c59b4a678d822caa50dcb2b0d862eda50bc6bf0d822cb24ddd7e1179d26d65e786c31669085e10b925701e6060a4d9c5210a624be24d1c41f0b963a2a2b4c7212c9a15a48c2499d867623aa3cec3cd1cfd1a5e3ab86f08d23026ca3e44039a56175469b427781463a12121c28d048609ec23e805107c658d422b80d102d20232121c47d07c60a2cb3d869108fa01441f1828700d6268c12180d701a2038413b90f530d24d84114819c84870f8c4d186970d2a49cc22a854b133a04fc1218403006d1a4623e805124e60f8c143808d0192034489c845708aa1a4413b879d133b268ca1e899c9347512c216499da89610aa4ccc4631365261e86190d308c243924bcc091012e3a5a4bbc5b109fe0fc20e0d6b5111e07021c2c1ad070925d60d6960e92e70e9c1ce48398e861654a24871912d910163e28839080925c62e38574907f43d42b9449b907e126a4b6d4b5257d25ae85a857d215125862a18c2a92971c6c4a2c55b0ab200da4a0c1ef045124d609093e8925f19140f8863a890714cc24148f98f12503c31f984d0c7513462688f3691e75f6c280908691d302ac44848c984420442455c5390ded0a5e13a82969127196c15886b691230e9c15982e6911f06ec1d2488182f2470a433c1b70ab604b2421c09d28850e5e0fa839724d1209607992711ead208eac18d38900717542e88c888fef196432d9868832f05a40cb47d5a71e1d1a3e8c72125e1064e0c991248f3b01ac02697528f07154c2c94735a142286c81445e19d0a3c0c1608f048baf3bb4b3e459d89ca525a2c8d0ff2dcd162e14886f88ac300f4078817d00f115263c785c90a5a151e37c850d89ae040418244958f0e) (ReplayFast.packedGroup 6 0x12e63c382ad11be1f44a9485e5097228222f2c787055a54a43e888df18d21b0c5ad84b9944e1cec1e34493a5363c4a1c6c60327650a663c382ad053230445d186c10d7e26dc59e8c07000e26cc11b8c0b181e06e46068e411826617443b42998f0e0ab456d84b9137a0a642f28a0885331afc4f78299046e1e1c3e880070b961b449bc88931fea3dfc1c681b9192e323c7d48c8483735164bfc81b8871b4f1c1c688bb118a14f440c88350ae6124c38790c7075645dc51e81ad19150a6635f8c67042a1b4414c85c30212061463185cf24790a6663382150f0e319444181ad053127be3c38bbf176e085411b87d1177a001c3738bba937b12e435f82ad122a373c4de89b313de1afc47d8c6a93df0cc43518727071a469c29e970c937b26cc5db45ed8c0226f225cc2ad0f0e12e45ad86c318d217961d487d089732f043c382ad15c2325410a85e5000e17b4a94812f097232322f6c2ad1c8a32340d685ec93d327bc4f44ae1855a1e1c5e085c706ba320c6e78c8d035a150c570812f246e203440991630fce168c83091ac95c30ab439085c72e164d842ba871509252b6e0c58787055a2b947d78aa10d7e2b6c4d987d1046e2b8c0038ae1042a1b9c56f4faf8d822b927d4c1ad1fdd062ebe0818a93d3325491e8c82936f1afc3e88c06878f1e1c4f4418b8f0e062c60a8bc510b60eac865418b878e0ab40c589b713022e8c09a86850e4e3f4a4dbc901136d062e0ba83c70f0e304464a8bc11f3e04d439d818b246d26de4db8fa9046e28224dbc7210d8228245ac980b0756172c4db93d29f5308343608b5916aa1b9c5ab4f9f9f5e2f021e3c2ad06ba171c3c387211f9e3e7c93087fd1f5226046058b3d0e52095409a8349102a23143a386a3078d3ea63c3820d14121b4429681350dee0c5c0f04f9f855a3ea460a8bc5041a04d47cf92449f533f6c7e782ad06ba1afc4d98bb71f52318a1e3c3c718253f6e48a8fce9fa7579c6094fcf855a0d742e381750f0e1c846088c9d1906083439490f924ae22ec4078faf026a2f041a4926105922d6a4dbc1450e761e1c368980b0ec612543bd8a6725ad24564db8a0882ab431c3bd891502a93e7e0d281ad1f3e32427e6c2b307ad3ef6521856e91f323e43bd4dcf8b8e1e242a68e45123217dc6e74fb7ae6a61927d7cc9d19062b947d4c7292e113e7e2a689189f37033c88a4f8981a203841114f83aa1e3f5a14cc3ab0bdd041e14e8299020e02322b4c93329610f1ea2c8603078d000e0018568907f000c41f48438006210a348c0030d2120e600188389297000c4a549458006251247cc00311f125b6001896c8fef000c3fb48858006221226fc00309bd3e0600191849eff000cc34459180061642099c00302653df6001944081b7000c06d4f75800661327b6c0032eb13d6e00194ea9e8b000c9424f3f800660a279ec0032fbd3cee00198249e6f000c9a84f3580064b62799c003298d3cbe00190d89e5b000c99f4f138006594a42ec00310b93c3e00191ea9003000c4004a39800628e2781c00326a93bfe0018f129dfb000c9474efb80065e7a776c0032ced3bae001979c9da7000c7f44eaf80064be2756c0032ed91e1600187849d2f000c9454e8b80064892743c0032b8939fe00193229ce3000c8f1441d80061072735c003285d396600196a0878f000c1e34e3180065892715c0032679387e00190fe9c37000cade4e098006570a703c00329a933ae001927898a7000c9a94be380064d5a5dac00323c92bde0018fd2908b000c4224a9180063e7a544c0032251299e00192ec949b000c89540e580060392291c0030a4500de00180369487000c87a49e98da20acc4f44a278da21e1c84382b30e2e1c3c7a6913b2bfe1dea509d1792bf927e6636955515b5179664a8c830bca222cac889ef8b9e0612156d7c1055927a60aa877a93b70de484346e78ba248f22f2c7291fc90ab6a0082ac898704f422142ad8986276c11bc0030f0e1b449bc84a5300608dc4f186e7055a47948b685e493c71b442529803284e2554387830d218d276e4ed978518ed276e8d986bf2a2631b211bc00301c60344070823693a31b0c5ad49c5990624cc8dc42738da21cf4139485b841a04d4a0a465f8cbe198c42d49bd80064e3429687870c0647949b644c3a802130a4d7cc9d0ffb1b045af47c994ce2f02261c4c318ee1f243608b528f93130c6048bb90ffa31cc0d68c7b136631d410a85ef1fde0eacc058c70898726bc4de84c3138a27447bf87870d822d6436881ad0f92173c2e8877b0e762d524e8c787182232540d687c90b9e174464189cb8e7647da4e2cc8d0d822d5a261c9bd135e1ff426195131921130e00187870da24de44e189c506521bdc29884c31e9a1ad43d882ad0e1e4a3c0fe90c6938b1d8c00389c5181e302c09e81ad237e123c8b249c5aa263264bbd8c87042a60da4e1c00326f21b443c387070e120ca4863877b0f96294437b81fd061a49b24dec7fd136f000c9c6852d0f0e1b4437b81850c06180494241858da21e1c0c249b38a5a1e1c36894a4935f544c5e249918756173c8e2438d86620e324c5c0030f0e3ebc42294bc922b0c344aa88f529911ff6a0087fc82ab3d340aa87ca8ffb24546308c65176e23ec6368c690a8231ac39e87270c921e1c36888830ef60eac2e783310ff923f624a88fd0de1))) (q (ReplayFast.packedGroup 6 0x1e8c9ae8fd28103020459244878d46398443c8045162e08242b18cf3189e2c5c392874b11861f4c46786bf041a04d466581830a563d74209807309fa121a2b1c7250ac521e602282090d521a8c730891512aa12fc00688790dca2c1a4aac4bf001a544c57d4915808a1a8c7308ad50e4a3f4a467d2d52ec91e8e96a87a290f34b5435f8af081035554680404584121a8c7308045085e020468e8fcf1a0218a43d1c6bf19b11e0e35f8cba810339841048045085e1a8c0408d11290233cc35f8ccb0c5314ac20992ca8abf13f47be4081841201142af87251cc210bc045837302ea1aa435187830bb605d425f90f9122a394c46688c30c520c040318081076a22343d38fff106d1e0e25f8a41134d1a1610a923c885f0cdc1b9808b2eba05143a1816918a65bfcb209311244609d488691712596111c02d842f1e6623b4afd455f8d46398419b87250d0a30f4627855f18621b0435f8b4b18460e9c1598a592aa65faa2afc3371cc21a8c2d9855f07561d6c360839d05662d2a342cc4f01160dcc3a18169262206841d582011452173c2ea8783188d01161b9820901165d743518e610a32011469e8e610d462a3c62e935d01160dcc0ba84bf0d52269a022c20906e6022cbae85191cc21a8c0229187118a20d4461888d0e4a1e8c5fb986129b2070c34247a38bfa02ec5f5465f8bb60854514404584120dcc045975d0a321aa43518e611762313c61e865f18620114309911b0256391434c89551e6e5b4c30d40459762176c4d684bf0cc639d46238045035a4bfc1db83b92472139407a86bf0f71197e392865e8cc739142bd85c32e6a3acc46781a08abf198c2af451981160dcc0a28c532dfe1e8cb24899d2dc22a44b8c92ca8413398435186a91826325c65182090a322b9a104d1871186223473086a30d52325c6098209190a17f62ed95908413082419b83731cc21a8c3548c9726220eac46685cf0baa3d9c64742099cc21aa435189e1192e304c25f8bc307622d743ac94d7190a071463c85fd30c221e482b80f705ea1b0410485dd23e52d7635486a31cc2304c1d890570d821b147218b5ca28b1c9492b8317250d44ee15983ab12e5003610d918711861f4c0c088c5106a223439295910c56495c1ea85df0bba03ec1d9800c8a33461c46288351186223410d87252b221b04315925707aa177435f83b30a31021620d8085090d44cea898b78a257327c3538d42a253208c69049558af613fc34c46d992aa1ae234cc54d0b8661cc08e85be88a71b642298698a24b1c542dc511d819a034430c511b819a57e21e5c3cd0796443288cc7210a9a1c6a887c41b221e123288ac72114863bb2887c04d0ae14436292853701c9440e94188d0831f0da40c78370a1ff2c34a1550fd8796039287ac05305d543661e083c301c92c2e19b836906da0f047364aff9616520457f4e07a122381a865c5cb219615bc2b6840d1efd432e2e5854f14863dfc21085748cab195c32a50b18c3607dc2df46558e2a19547bf856ea14b171437785b90152251234ec69d0d36140cb8e50a389a6504426b50a18a5a610c05c46958f1e4a22347c6950d1e61040b8835f27864882848d6ad0add421e3c79341204d41e63c781450a5a41568cf8f6d071140de1968690a0671c942ea914ea0531d6437950278a721be280ed72708562dfa809cf810ae53fae2ff860927293fa6590984919f93f9e09a8aca9ea30cc4126923095c3153457044f789ee573a730c27b0e82298a2fec3d3105e20c443288bd0cc63d4229ac1fd01c9148e0a281690a460dcc0458e610bfa47d4b0087a30a6a3c0a629c54b028a0dcc04597312e725e84c2c87a30892111c01b8f9b18a609d414f4fe585e639540c1456382721d2ca7193971176199c38185629f9f43e445d88651f9d3f6e0a2827506be00dc204986309113f4e09a866529c53f3e331914a8cbf0cc429f865e9f5f1d0c018816f1e5a0dac2e783ab30aa0f52291c16906e6022c3d18221043e148c13c83672c82492c14f4523828a148c072844922e13ea62e086450c7e17e42914f5999fa2c840378c009b9f10247bf4ca18aba4f44a584c6586765b8a545d22b1516491a47cc78911f12e8e1d594d695c31c84ab492d095b70ec482b49a7842a495c3a58e53118623144d38081111a20d43d3862b2b2245dc17997d493df04d4a11834493d3046c2f849bdace25a2a4dbc7150fee61640cf816106f126ce70f896c922b176c3d246e5842a1b8e2ed923c8bcb0e9cb1444b98e4a2a845a9923f16ad124e17a920a871717cc3c143898f1e14b4156c5c90c890a6663f85d50bc632020dec6e30dca03920dccf591cba05ec7f3418ba802062c64e81b909721b041d38b5e8373062c64e8787055a2f140de8c9906621b0435f8b5f18da1f4411b80071922321c0dc85431c82328443b8649291506f60c58c9d0d7e24544d98c6c83171e1c1568299031630444db86c1074e2cf20d4c787071a124a0c5c299031612e41d381a90d82282455089170da217945ac81bd07162d720dec2150da21e1c3518727278e525446188c5062e223441a86f722ee142c1d581bc83530a6425c83a70ec20ab40c5872113be2b945ad86c318d21b447fa85e5192a08544f4854b30124c641c481a92b163dfa0d4c18b15ca0ab439081a88bcb1d843c3852d071a467c37b86011e89) (q (ReplayFast.packedGroup 6 0x1a9c60b427f808a05143a093bd2896192c02e836904fe0114b5f8369090e01122c7c0d101c208a21b4c045277a512c02e864b0e3e05141b493bd289601740a2840f1c3e0174325871f028a09744b6427fadaa56a413f9114890f4ef4325840f2dad0da61b496d50a963bb21b4c7410e3e10a498e8e5f2ffa1144347858e808b01bc022426d99c6555458341d78e7a0f34301877e81033d148134045890e09b402281d70b8e1c843c78e610e8a18141b48823225641e4040832924c21bcc7cf86c50d4e1e8a411d72726362dfc83c87ffa712050a243c26d03ae01147308373090e4d741dc912b06d241e42e387210f1e0514040832924c21be437985390d8a1e8c3538bc107623b7cb17876b049a080446882a10c7e21744078f0903ee3a7491b47a395b62ff2040c0810d4e1cc64e88c68810302045cc45ff80c23db459b426d8d521a8c0eb80451cc241e42ff826d0c0b171c3c781450a662cdc4978f891e8a4a1a2ffce61008a075c83c86a90d46121c1dc826c890f171c29181c4853f2e743618cd483af075c022829f2ab2398424383b920f218143d197bd041a4512243c1d7008a0a7c29995590a4641e424385fe8d0b2de43618cac8c0b2d243618c208bff4f440a38e850bfe55545bc80a3195917fe57780a31559121e9d880b309190ee6299878f22e24b2cbb792dc83af011414f955920f2075a14fc29f07721a9c63b89c5053e0ee43538c771cc201143c781452aaa2b9483c8c690d862d6c19486f90de614e4293885d0bfe595a1dcce61053e121a1b4cc550d4e304214fc6a91cc21a8c022907904db1afc63542478a7e29d2104c52b0b963d74209947b09fa566c26d4045808a01be3c381450da223f2022c04504da34e410486a7192a31345348a6500de1c9c730829f162a089c1238d0f042f083487c88c5106a0f541da83b311861f4c45c886d1176203c39381352e0e5e540c1821729c65d14381803f25ee202c21e85e90afd091e2a58b15041a34e43908145026a38bc5fa833706d20ee498c8e4526521d643b0841b048e5a9430c92210ad313e43784247866e1d0c9e08f2d1d0205bc1a98247111d0ee6ac28337162a04d496a8cc90a960ee42e786051a4246240d2930f0ad118160a285c3310655dcc3286090c0a185c08e929d1e8a1ab437a43b98e8605149e0858f1d020d5c727929908920e767a2829a86d30cdc2a5814506d23bbc1e083c3221a443c7d78142853f01141368c4d04121a9c64a806f0e4239840a2837318a6022cbae862919920e7419b83b9053e09d433186130d0a1cc40cf816102ca3f6c886841b25951cc6664980f301a4c3c76080a317251a1604583730e4206840d1816102823f6a331ce451b9e55da14fc29f065215a63618b92877305142e788231a4215342e18e452aee16ec2dc8409036a13f4467439d9a722fd41d8839d23521ffc39888d7038660c21cec5cf1046198c690426d84121c9c353804504da31645428a83073a2c8400cc74b118a20d4461888d043646dc315801924ad045e08b81ae873b01141368a83150a316410486a7193e1c9c0ba8373077109b648a826d041201141ce87270d4e1d2c45d87e30ad200367fd800c8ad31b9458243698a9656143a18337028a4cb41b4817102de09e4886910f06f10e7603785692b0a09b41138915066e082439386a7008a1a1496a874b11862314446883512aa086c8bd92570c4a18ac1d583170ece142c97290030d5e0e724aacaef0d863f3455649158ad209b403782090e4e1a9c0228c1115a6083c48a86e31875245696a8c2115a604d436194e327222d222c3c3291c7d15a62b4826d04121a9c02285868d0b27740068ae48b0f1a144b1800d158115a61368209008a2b4c5d787272e110fbe3618b4884db39842b4806f066e0fbc1b9826d041201142c348cfa21a3ba22c3c7270d4e1b940ba8a3f14760ee4641456984da0dcc10487270d4e01140ba86851782258c4af83b98116269a136c37300de082435380451822314c13686a7182218a4610808b06e639840a286c316920ca444882b3136e5dfc27e86ba84db30443148c211876176c04589a5135205d40a28baf0d862d2419482a104b615a43098c451cea41cc2c381ad2fea03cc1dc923904da4bfa2b4ce450d3255dc1f28f7e80df01142b4806f1a1e520467848798d8633223d1cfe91a3115a6022806f0ad233f402294811a3115a6022806f0ac6544c3728ce08a331b0c65c442fa2360c12037c2090d4e01140378519192a10bc58a955519e1146628c80450ad22c84aaa8cfc8ad315a428c82090d4e01146508a23001a2be22b4c0450ac7544c617451980de08243538045085e158a037c2090d4e01140378bf51a72313464a8519162a0834c30406f84121c9c02285691eb201bc3428bdd2aaa2b02342d187118a20d445d8819076260bcc30924725ce08748f8406f8e4e2b4c5d7806f185d15a610486a7008a14642b1c56918ed14661b9808b2eba1462104c0451cc2350c69a82091a2a176c3428c548413158c0228e6104122ff419b8d431a6a0fbc58e8e6118aa086c25f918711863f9c00643ef8e42314cb9c973107de5a1a2b1c0451cc2121ea898cf8841301147308c551a8634d4aa18b1d07621c9410a8587145229b469485cf1ece3452040c6c319a1011673086a3008a121c0408b250412) (ReplayFast.packedGroup 6 0x149cabd96d11486387c01b831103ce4d741b49051049a19b453d930b01ca0ea40b581b1239204b21b7c3a911bd0da6abd81452da2290c42a434ba1b20ea2188c71f028a192c776426dadaa1c7c0a2866f0e2a1c3c80941e7adaa171c2a5931b2e4e07140cccad5028502de2a5834a803301142188045001a1e3c0a280190622223c05b86f90de24964196828305220a3c0cc91ed0da65b0442e811321b20da41b34199911e0114006878f016e1be41478283065a1bc418881450e861b4c58596c0816f011400680190622223c132957b0f1e051429c852706de1bcc36280b7269a19348f696c110ba44848a48113066e43644a0819906e60a4c1ad89a5028a20a431986370f56079c51d95552ac5079e3a289a50f4a079c35384b90d8627e463041e7b03209b47718f191e3a05440f34199833205941b2963283330d9c14381992dfa269205bc539028a02dc42e436f8a4e01141328145064a0a0c148828f1e8a02dc1b7866f02260da40cc8367134a07bcbe9436f8e2e1c3c769836d82d60db205bc171016d0da60a291e702ca24544d24311aaf61e3c38f81450d2a49ec2e485492db60cb4280895520a24c2c42e828f075205ac86c96cc80331d049de864b04f65afc20780192b51066610f8198816f1d0c2968ae680331e3cbad864b00321d0c22981450a5a14e498e89d101ca11442cc400d816e00340228145083a0074abd8a4308320c440b089b70ae10c4605b800d008a051479d841d0066568c20c801d2af6290c96d870f0cea5bac1888281a022170c14085928117022c1b982a086c71c7c9cf421783fa186205bc0450862085c36d8e61001a01140a2841d148a3cec05b836f253e051420e816b024e00cc00e871f0c9a41441b1955d1c120adc3ad910d0df20a441b4436fa6ba051c05b874b117243ec45d803310ce0c441fb951306de2df43618cb286df184c432836f161a1b14326905121321ad414792fb0de90c4633a92c9052620e205bc01d016e089c188814726ba089c8f689a723622bfc56c88291dea1204149944f052a3a0c33886af0589269e828824d305e1134a7148398cde19d4964870f2dbd1b6e0068045028a1074019801d2af61c7c32689b2842f00340458e61008a051420e801d2af63cec38f864d12da085cc2d80e106d1157e60c86c31681085e7308045028a003479d841d003a1c7cabd864d12da4d748f6855f06e614948e782168abf011400683730116051420e81610ce220e4b65436f8f4a43fc8058b0286d30514c2d848b01a2157a188d29f13d1001618d800506de201a140c1fd2bf509fe3818342842f14dc24081a3033e3e6c76240198e821b6c140869a801b09fc18889e1001a2b641b4821715d627b46518c9b13e21c9c00c42178d4e2a3c5928d3d111622f44d889ee801b01144f0827f0622089cabd8145134e27145658af12daa5b44521803715aa003457189d713a6085c640400da30e230c44688bb0fc6564400685db15bd2bc65788ae32aaa31d2578c147230e22ec3f1800d042a2b7409e8ef495cf4c7434785950cde0f8c4e84acba30e22ec3f18c97001a2b9a4e2cc070d8610c459e49a7808a278413f8311044e55ec0a286a7138a5b54b688a43006e2b2c56a845914da3f7c7f989a708d638e256ac7432de92b2e3538c4f15aa04d48c3820f1596230a4e2c227028e60644e28ef514db083410a8b1693c30114abd814506e62784b6a96d114863dfc70f803702c229b40964aad9dee31ba547c6a71a7a3364541c2152ccd29b60ce819f010e5192532cc670d862d624f0c04504fe0c444f0988514761b0c353843116c12786022827f062229941b98a6d13c22a0c54780210c9e19bca39912107c602dc849908b1d7e19ec25b87a518c6176c6334a8f8c9a2742541d51318f129b6a898c0894cb011435389c506e6278453280210c9e082c337947322420f8c05b909321163afc23384b7212a332c65789ad28d1299622c908b08c611ac8418e53010610a24f0d31d06e605a4b61868f13c20f8c3374a3baa2634024f0c7250e96231441a931d13a25b2c1d588cd0b9e4cbc8d0967a93a319bc9698670938b308c3618431169526de08d814300b20e624d6d5f723391e8ea8882e68c2f5df437a4399828a19d433884251da50c4613f80450e3e1e8c30b88fd2af65b6c113895506760e64c1d89a5134e20a4093835b0621269e1499050873309fc30b80452af65b6c4aa87a311fa089c1cc929f0236269448a93e10be10e66022957b2db6255419d87a304fe23f41138617111e098c0a389a51c1a4f849a28291050e033c06683670f260f3c09683991e16410c74149a5934a1a9c57d9481160d269656f948115b925560a288ce92831c7c0a28ed3100219ba48ace531e1605f47ef48fd883e437ca69461784fe01140a2957b2db6185c0b788cf806e3b4c411c40f0cdd1e8e02281451046103c2118e1f2af60dcc01b8161111e1e8c0cf819d010e0a1ca32879302591e8e44787a304fe04bc126935d29c5223e828804490730a840d0832d1281208e02281450cea19bc38b870f28ea57341b98ed318ca058413c8283050e06841b5819f245207bc30294908f47011413f81690c2f1c7c0a2868f0cde103c211957b0c2e20e2347c64f0325185e42c86172cf64f7c378832d06521d6418246058a621484072436998ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ada1fac94507e942e6006909a853f588414f5097a99a5af42dd4a6b806e12a479f4a678e7a1b443c39379218e1dec3788a6709291e063c38a6b09561e0407090b89f53039410f8fa89f9f58b47e75025a70240927f4c1bd0d6d3bde7f48ef6a11f1f5c0d741098b8604220aac7870da20552844cf450929420e1478494a1032aa49c58aa4a0ff08340e650798d9e5fea5b4c6bf0d822da2839d57d0bed41565c68cc2a08f3c9481ed00103923b6a815c6bf0d822cfa812c379223100a601484d2a0273cd456b500b91ae4d627ffc5cf0d8a2b327f9c5070c393fa601898729ce715bc98c87112c3d1fbe7398e0a8c6318c43f74f5ba69a5aec3784f1190b23c4401a8f5a825b06cc0964fe7a68a0a448134fdb80a2442c9a34fd38ec21d6cbaa4fcf925e088c322442fad3e10ba7d7c6c3155d3cf635f8b1e96c71964c028ed29333021c11081a0930f26644c346858d0a1afc504c6c116c51cc650487309333266485f846721750fd625483f49e6f3cdc79e8cfa9f3f1b3c8684f5b8cb23bda7acd37b27313cf61fd83ff19a53cde1fe83ff19613cd6107820d18a13cbe38a977714853cb658c821515ad3cae6a38d3b0bb6346a241c48315913c4622b93df10b2038c36c4efbabae194cb9486cf2d353bdeb3486b49dd700cc2e184a930e53ba63608b1e9dc75e1c58f4ee1a49e34b2752c6131d493b7ebbb896c9da7128c35d4ec189fe1ae2756d5c90b753a9674b90989d3b1b0c66b4e97acca601cc3585d11a3d3a1e5c786c11a553a065bf9265203939ce7408ed693f33c944fc8e76896b45048aa846e895f12bc25a8f109c9300cc2164e439c9241c4234906a88df390c739846d08de39da739ce7308e24392740c4691d9d39e6898934d260d39b665e8cdb0bc63312732d2271741398e2e584d88533184c14c467b8cf619f4340908e8cf7409433d902a9ca31b0c5af429985324262726c6b70d72027c1bc4e4ba00239dc0bd8f6e9c87430c85f84731cc531fe02d842c90074d341fa4299853231fc4018c9a9a8700f401d8e84928325046a14dcfa82e373c8408e509a87395c84b8469211922666a1908290c722644314e0d9612083c6894dcfa0fe11847254d439ca61194845438b8e8605a41c5436988320da269eced31c3e4f1269ad5410e9117b629685ed15253406b16863c99b324bc91a46d7a20e3cbc776469d8e7a09eca2c86d70d3932bec3d903d246d328629992ca993f04fc0a08ed2896343c425891508ca339e420f865104ce20fa64bc09d01325a641734c8fab224c34a354c75874e5a9c63a8f7e872f0e5c38d4c818a5a5582136d6d504d92586b1889608af3230c44688c11096188c2bc847498f31b14aa6914e98eb0cf415783a32a4e5f3a635c20f168d3196113900098c31e1c9304c5d88ca395a62ac7870ded314e0c88af6989f062c63e4bfd9e4a39dc0be90008d1f400419fd4e728e231320afc33f02bd192e325868e871b1e241c648ab8f1e22aa5e1c5c11e552ec6396986e961700b458543978e260e5a331d3810cc501fe0fa807e973b14b488f48c7874e231a5aec7872f2d183e39d860e81af034406b4b25821a3992411c18b193d075e3c481d68c9f193c4114979812625e258ec54f2c351ef603487bc85d30ba435b439187223d6a2cec2f50b392c5e04c8efa888311ac22042fb88d20bea58ac09d1e792c2e00f8f34960b1714aaf414dad720532581cea51dd5282e0868a0a9457570451540d781ae3ab257fcee71d2d2beeae08e8695e31c842e38ae78f1e498256fc0ad294d2b2e30e916a953702aca3043978e320e5c48c4a8f8a5a4e3482a4a3b87fe0ff45e44439812210e24fcc1791edd25864b08c2893e31d6c17149ef841e18aa0d1c1a3023606824f4ca670ef5278620c867493af0bc472a49d3883601642ba44099486274c0a18037081220fa4e9c56f30a63dfa4e8d4db2251271630892c4936f06d44d885bd0e325a924d8c1b50b7d269639d80e51cda26924d3c2910919269630885928bff14cc3c785fe90cf0cfc43349558bf23d1234cd10d0de9185e09e95448bef1a6472243978bee0e5ca0742dd85ba185a4a0ce4d1ca211ac844488f8a96172c06c8f7f263102063c781450101057e0d8815e90f321e45c948398e4a1daa3d5c1471d091e8e26086f48f270e9c36dc7a305c516663c7927a80df1b7c3c3873d0b8e075c789400d80de0032293cf890c79148e88686f88103020407244b9879a5f12229c0ab09ad049e093836a88a3192c9f383e32b51112e82397b5207d063e0c7985a883b0a841a8829a87cf1e1c3ce975f0dbe54f407243998aae2b5200cc41100310db63038ee086d3215433a854f06bf15441a5434d8e861c7c0a2864d20a247b41b194732af60d2c51c880107ce0cdc53c434baaf6099401b426d9486079a022c34d06be067a00cc64b084a4452006c045001a0064943832d0a6643440a2841d1e761e3c92c826d06962a6c828885d051e0a0c0b5879306ce07d40a3812c8697148c1dc426d865a10743a0944b089609ec147836d01c9006602284310031079e7bf936080330064022800d0f1e079c378826d0623171c283863a84db1e3c2e3826d2daa0514abd80370df20cb492c871f01ca41440b5930b06965b92136c01d084a09b41cc41e7808a0064b6a800d0b8e1e3c38f81450a72) (ReplayFast.packedGroup 6 0x1c840039434947720ec305d3810e7a41443c386d1218e182c1e68bb50dee0f2c83949f78d7e20ec39089f717ae333c10a8a3b198e1b9cb87974b197d28ee35f8bd71076003451d87292aea32fc83c97a294770cc4ab591a693ef003460f8c27174a1cf419887870da250d4863877b000e0eac2e78c1b0e5243e491e91a71176070ca3c494f87525884479c73d23c91ce6102883b0d7e003491d88bb118623144078819111a20d439c88f30ec2170c4a78caf183a06b4194972d2089253e5d28bcf2b262f32479c00d2476231441a88bb10ea206440789f711e632bca5b8c1f183a04bc7209319183523ce4a788f293ef00349c088f32ad652da479c00d247622ec3f1872520a22e945e78215292a0c5c15886e317950ac600382e305d60ac4050888503a604d44204205840a20ec35f905111e6133c59648f38b8e1c8400689f714761d2445d88b9101e23cc4c58bd691e723cc91b4a3b8e524c2c4c58007197d27de1d4806d23f5081641d86bf001a1b0410284cf20561ed446dc00d15a91ed691d88c5106a22ec40787e3154646c4106834903a60bbc1ec825701da02941d987b4840b1afc41d86c1001a48ec4628835117243ec45d8819101e171c39090510e7227dc3c7930b000e28ec8308bcb247622ec40797950b8e231441a878f117243ec830894d10ea236c1008211040a2cdc31f90730b9e2f348608e4721de150c18084eb23c245f246dc5c72476231441a878f117243ec83088bb101e1f8c39282ef24ae0ecc18b8aed025e0d240e9825701da236a576c78f0b8e39149b08575179a1c5441595ab0d8a1ad251dd23b11861f4c45d880f0fc61c9410697ff24ae0ecc09a83490306074c12b80f311b527de91d88bb101e22e43928ba5296e23ce915812f0cc229d429e936090771afc82888f3310a20ec19b83c5209a2cb241dc8f310761afc00698850e7a1e1c36890c70ef60eac2e791b918322f24655885b042a2bb42f7923d035a329cc1a8ca891e71afc0069051247622ec4078865248648ec4628835117620644079227195e544c5e445f5866e17d241dc6bf20a228ec4fb8337165a17d6b899799261e413471f8b17003a07d40dd883b11e617d42539124965b5f0414f49f78d8227dc596498b8f1e1cf40eb86d126f2262a4fbc00d0f1e46e465989f7244931be0c58c6e965b0a7c596868509861b448fa8b6494770034828923b1176203c432924314754916826953b1c7d490e2c38685247f04f41a4866929f128ee006923b118a20d445d8819101e1afc39c9227247622ec432880f2ab248d45e48a3b29f548d691d9231918a20d445d8819101e32ba51dca3b176d489e60c94bb17491da609a939a872f1c842a68769072d3bb63298eeca3cb1e1c8f252258e7a075c368898b8dbe262c3bd51e58e4254a40aa4f418546337a3c0c7810f952cfe5d3858716811ce63608b3f195e2cb2370d7071581065e39c86e12796065c7a051c98fc6083c09a90a5859a074a755c25501463aaa3ffc56f21221ffc2b648f19dce23c2190c37306413fae32d98389dd7153477545ed8b9217b21ccc03307313b4e3c791e48caf195c8e4454f8cb23b4a06cc54f01b1065e27f81968503152c1404f13871a3c4a3c9c0cd0f25082696a820883c7032485241a783c6069a308c6111fd5055e09e8156a4371cb49fb439181360e4258bc101162d3ede2e18fb71c8943fe8dc8bdc899f0accbcc91ad21fe0074010804924161c5c267930ea4175f6c47984aaa29b2b045fa914d17dd4816a898bdca0675cfca919032872b0e5471551fb8d822dc28fbd1b919f947be04d809f0b7947ae82a86c12c45479629985c12f21478ea89868480331c7c9c0854d2aee563400c51df8e8605bc2ab95faa3b33d34421496787560c5c42f436d8bea129c4b341098b860424303836d2b0a1ab4a6051bf8b8e07148df51d584ea60e28e7c64d0d76039c4705061a83a4184b424ad586e6426a47ac73d218d109647a86b48823152c2088ad5084a104469e51c98672615a8e3c61b2d3e141c37b51c38a961d0c0b495fa8333152c98c9091033146fe98d97270a9606667b08198a37b07ec2bd51b9827a4e1ca298746a36f1b4447051b387564b9a8d8c13515450ba61d382b305d146be92a92f4a35b5e6402b9712a35707dc07251a3843e088442e51a194d639ac4a283930b7d462e27d8304a29b17548a651858b8216ea8bfccb101462dea28cc519170545f639493aaa2f31d843ad96609c63181497242ad9c62459457b82ac9e9b0334adf47818cb21b443c08f4ca23321649ef86b88eef1ddc3bc898a878f0acc88c83c6899f549c0dd4323819e0c8c18686db05ce133c37b45198d8214628b6cd37042a315a46cd591042a173c46c83d4a2d73f247b651698a524bea8b3c6050de945967189126a2bf10ec574515bad62329225cc73d097145563688e24a2a30c5ca7f4fdb9fb60a6a8a2d63f30b53f4e14383669f531d6c7e98fa89f9f339467f843b18f53cde2e38fcf00c11fd679b87f4822352246a2408981120442895cbaf042a2fd2894cd17233633ea1fac3f5006d447e38a8659085615ca88cc70f0f9531563688c54a21f1adc35c86590955441e01b8f330236164a87fd79900a65c4a18ec2c90639437e7518ebb1c163ac44548e8ca18714ac28692c6a17f1bb435a50bb90ba)) (q (ReplayFast.packedGroup 6 0x3e9ca1381f70daa2174302845286db5cfc4ad93b486bb1294bed88c70e2a23b2168c4a50bed0b36a1393010d8a596213ec21505dd08162b9805903af4b840a141979e3e45d20aac2b30db5042624793b481d741440c2820504fa335400681d71992308410a80eb197248f44c893a081d70614828820504fa33540eb8cc91842544c65681091986152c39e8721042a28140aa84cf17a25c3c075812f15de4ca498c96c32e721d649d283e30c1e065c00484570836137a13ec00d20a208140c28c2103ae332410a872524761eb4a4a88bb17a20cdc1688b6b23920b241658aef06e63aa4c0b8fc483af0614828820504fa335439e800d0f1228140eb82cd0e420d741cb806d02aa32e466183a70e52150c5e88749035a22ec43a937d22f10b368dc8cac84fb4144102818518421c94006923b117622e491887e3101e21d487d8bd1066e0dbc65c9481195a17d45b5827d234e0d2416687010e060b240e987a1040208341d58b3715de31a40068a03140249fc1b68cd084fb237c8288a05025e04d4577827d26c2330c29e87150bc656ac4ad85a086df4144006923b24622f4419b88c5106a22ec407872506de0d241c3924516d50e1e00682c90f420f641d5820d11d62bba1b7c12f027a4c6c656436d8e521d2445c886d1182227c21d953f23321a2c27886c90bd61d9c45f82ef0f42487492e433d867a3faa158c7150849061636182b1040a41441b6818506de0e1c19b800d20a22cb471f896720990e1e5a48a2718b10dbe8288205001a0cdc1b7923b118a20d4922820520a22e4c3728b8286df30ec5a48c4d209a176ca4e4185a0a20814158836d0d8600340c2836f070e0e7c39494810e9222ec46188c51032223441a84bb07de13bc39e86df0c16431c3c083ab14b513be39487491176203c91b812f10ea34e47208e451a590fbe1f78c00897747dc46c8cf0873f08148288be91a32343c39e9513042a431c67083ab0c1617bc0d68d06870f414410282b1001a0db4361818506de478c1d488f3053d0dbe91d923122562fd43718be8830b30ec5a48c4d175e1ca419897070e8e2b4c45d88b91186219443a90fb111a52147208c2f188a0dbc62c86d1030a224c2e786632b0e30421b7c5db27fa561c3628c111126198a1b6d05106de17d4596800d247622e487d88bb10ea0dbc15886c30976081482885f527262e0c1cf88df070e09f45c685430bc656ac2d086c50e7109f62e3833706da1534a6f95772122468478f8feb04fa3ea21c3d23b11861f4c45d880f0fc61c94bdc820d026a5ffc92b81832e8a0d240e983b3007e18c412c436fa0a20814277862705621b0c006820520a21b841b7898b1a320cc439491a70e9204bc45d8e4526c2206443a8d2d0a7a1c540d685a7070e123c15186ba8dc300341029051073e262c8fb462794e6262c60044ef8e4a00343a488c5106a22e487d82b10d8612ec31385c709de1e3c83044efa0a208145f486e109de391a370c5cf0bc640bc8398bee89df0ecc1da820520a225941b787250e9222e443688bb10ea203c3f190c10d8a224c27786e117de150c2d08739891e1ad438a87f726c11b86331907289df0814828895f10821b8410681352862495c0e9834909de10e2313c725001a1d2415886c309760814828923121fd12ee006820520a230ec5a4898b0bea31645d783310e52469c3a484c3025e22ec61788751c8a4d84622853d2e2d0fbe46c8bf4873f0814828868529022e0a158d0510e721c843a182b1021205549bc89aa82ab1d94596815485630fbc39c9051040a253c006839f099e0ac4600939b150e04bc09a8b212e7204ac3da42b1899e001c006820520a21c9491d8c97117623143f1880f103220d46578bf52256525418b82eb056202842e18ff703a645340d2812f0f690e7e00686c317260a7c10a923b0f5a0bbc45d88c314e60eac3f1880f10ea223419b89f728d60d140e981a50e0612dc25d839f276a189c3b0969d20a927de19b813511d65ee24d5c743000e1c8436886df2ebe1e1c3ce94350ef603945da82eb26da585c9d1494f8e7241443a187210f1e237c00383a927260cdc740902f166e14cc7b6483b800e237a39cd051040a0fbc8f18007192e1ce4a898cfd0dbe1e1cbaf879d176a0394175810326d91ce6006923b117623144078819106a32bc9028563866e49121f7c00d20a208142b183ef099e2ebc39c89ab2e7204ac3da812f27351ed6b9c97310a964ca4722800907c653c426f972908365a1a39cd051040a158c56981350d8600345a4939b099e2eba1f7d051040a0fba2b1d051040a158a300c0070751075e0eb873d1ce21dec441860121f90b4610a83a70e4a48ec177949511760eac18b87e324ce0bac0d294ec840b20ec16886c1066e1afc102800d20a2133c596902b16d21ed410a82ef07561ce43718b648e731594b9895d116da10cc13584a085a31ce435f82051076253c16885c313ee1cf45768af50e7a1b7c47d90c70f020eac15192e71036206445e882f278e45dc6654af5979e23ec8638bd307565482576cba5183a23ec86381ad18460eac51e8a3ba2c24f1a4fbcc2717ae333c663821501d61b9cb878af5197e04bcb98973923864ca42cb81f12caa0f8cb94847d2d0d0b4641d872113ee28ec576873d0f0e1b7c9bc86d1286a431c3c0877b079a0b447a68efc95db) (q (ReplayFast.packedGroup 6 0x29ec88681ff114a120422f909b1ca63afc00688a2825b1c443268f3b0a6e04b488690bb2d2e0c2c39b412d82d604b239bc7370e2214dc4e896dd0b7605ac42e902893a314dc32692db23da12040d98123221a21741b393bb28ca0dcc4a5c829016a0034a26423ba3da414402e871f013e193479d853725b61c6c4a5855b0b6e08e411d8f63217605940f693130be121169a586f28f3340b472e90a9216a42dc3cc906680f3350c03c44c7a0a20974263444189da1102263c64d23da13d49ec89490a9a000c2bd85c31c0d04a638d823d025228e2001c64d013e2744001878f14f62112001c4f523da4f643268d19129239141f2809f20a2000c38984ff13a22bfc2da84c714da5a7c72486e90d624a541d286009c9347b4828805d0c9a1c7c80394730ec6382437493490d6d34664e884f523da4f64828805d07ca193427f809f0e3e14cc72c969e93a313d48f693d90b6a131c32681fb13a2346437486b1252a51ccaae83a89a33037c8f6905100ba0f9432686b7200e3824a39934893d35fb4b3949d18c9a3b24b6644ff8f0e471436884ff23da1bc437993d90c1a2bfa469c0ff2a2101a6034809709ce4802458c2f1117d21e672489d11a3121c6292889c8f972da443c453fa7be42b437843c984760aec9a59762860708ec134410f8da21e1c9bc8983092a1b9408784f50a7e0c0c3e5870f13d2431a181c30319d618348e283c9269203aa29fc9830dca4bec01a802107e609a4075443da61e1c5cbed44058e023d0437d40478a7e1cac2ed93fd165a21c446888d311aa2194437888d233615fc3128047116210f42024eada2625aecb1a84d29d4b22ec45c887521f60db2220c0f305e2110241ec7430e7a1872009c7c3107a15f427680131d3d39264e88ee089ef11bc27b9450885700cc2154e0d803a3922536c0cf25e51dee52185708ea70fb422c469da1721d4c34e87530e7a445c3bd475394da1d4c7528e0d140a6192706c7531d5929b6706919514d938368ca8eac8ef71e1c70690a7269a1dea48ac22714da3f7c48a8f2c94db29b47b0845921153ab67528e451cbd38368458a6d844e3f7c8098e0d041a457c5364ea98d820cfa740c64d150d397e7af8f0a9caf483c1a44e3faed22aba4dec711137904567a78e532dfa3c2c7ee811526cd220683e90631cae423484f8ec31ea63c3417984ed03d22202687c0eb0489341e957924b05cd197e67f8d0319ea3394b39872b0cbd33466a2811112ea2ffa428c76105c2136239ccf6110a1058e0b1873896db1d0c5b64127824e1c6a665c5290b920184497851f0c39080e19d8202949b2a24b288a4c9993106442a495bac5a256a13bc5c7110902d65578af3028e3d7c05a8276993f443444e4c17a5b6327cbf445b3994a321c5af8bc5076216cc3618c7b06be31b230ad57b0e3e193460b8cc8879b1e1c38f873d0da2431c8db877b260e0f341e294c909fe16c430a4cc39986512a467d57b2db6233a664d57b20a20d8cb408a3923d9330e132827b1cbe387cb78834a88a31d0422893bc8bcb04f495d85e498d31cf486391b7078a455a228c27b08a11046132825d2daa3dfc521800906950066abb80190821308e5c981c48ff31fe47bf435f81b2009c1af94d298431934a134c17866e3006337867100ba25b25f4c8230baa3232211c40f0846387a5e9ce6b09ad26ae3a089aa913b21743784877856641341eb83ab11ae48b2323c3310e5a06b42a192391c821b1443b887d113a207c323973297a304f467f4bcd827a2dea120c7412bae09045314baf8316305a5c9c54b2b1a22125c6c62b0c4647a456c43ed9ec20fb25c1c135155d2db619d96ee811302ac04446d981a2127c8c586d896d73d8458e420f972a083c5574b49ac721db206ac33901a9147e068849f0a3e0c124dec7150e3226f252dd29f237a296a59bc73d218e0f2c372442ba5c610ac2b84a058676046c5024b2da2064ff21b7c00704660dba590c33720992c5e12a8b6095eb01549014aefa26242f426c41938cb2064a0abc1ad02ae28f252dc5c314b52bb619b83c52099035612d80d4950f4c04a1397d9123a446c0fb884294e7456c6a34a5b8a9a3ab2502c27b2a6d28060e1925093ef016413449abaa6e046cb454967893e43624afc3393025256e8fc8304929f1c94a8348f3866e4752101c5570405231e2aa803690834b542e581c481070f34302405f8106017a401c3ff07fa3062017c01b005e10b4b7d43cf879e5af49d9405f815a0504210805e8ff310347fa84a310051ed63c386d126da431c3bd81fd0c091ce61e797f085cb02741724043a376010cbf546e58f0e1fe2371c26904764b7a370c4a3006d18c68d78ebe8c4f395c8d78ec2880f128c20386592be50b362a982cc8c1f3fd435b82b9006d182e3608b2e8beb39c4bc745e5835a4dd2277d1011ffe391a26fc3f70cd512ee1ec859d22450e8624f86b887230acc2a783a70bca41341d08e0f07211276b899245015a386a119c4a50b8a3b942a9849d24c64c040fb84bb09ae02ac757885d046512ee37482330c09114e324953e884b14b43c786cf29490fbe9c6852d0f1e1724252836f22a6135c02b80ab05be0b6437b98331e7e06cc42e4237a6f21b4411b94270e2a1c3c47690c6873f173c5664397a2aa062a1c3c5c51dca0d721b7c5c5094a45bc38587090b72) (ReplayFast.packedGroup 6 0x52c09e89c682971e3c0308081091618f205ac0b5044a052a245c13d026a468c56e42258f1e1be41478754829702d412680810f1e18ec2e08061233e089432e87f5091633140a58cb089171afc112c78f00c202d412680810c7617048cf863d044a132c05a824d0f1e01848cf863d0402122c8cf878f00c218ec2e08081095e149c05a824f849e21ac9c5452799da33141fd8c90895f02d43c7863b0b8201842578ced027a093c4358566895f1e3c03080b5233e18f425784cb827a3d7c51791a2895f0934100824f10d65b1c245c34910261f9c0e9826322fd093e126824e844b1fd46958cfb0297150409e84ca816b41448ca878f0c76467c31e92a50652605c0408061084e17043fa80b50a0a165c0a58f45286e051c7af8f14816b261c33a8c9d18da2d7c3fa8eaa8103467c3c7863b0b82122c31e83f7016a0884a1b808101d601841009559250e476c19291710a0a03945078a2f14be24f409e822489174b2c05a414b803600ac5078a2f029604f425740b58c7a02d4943832d091a088c896828b052a07bc1b340b58c7a3e243c78061028e467c04080eb250e02d424582950eaa397a05ac63d0f1e4a1c196822303de07b4aac919f00c2051c04080eb07c611f445980b52dfa0a247b193c11f3e149a040c78f00c2467c31e928726821bac040829109160f8cbc0828f044607b40f796cc810350dc9438309051e45c4282808121351bae4d392868d9b176c89e93fc8a6b13e429a4527b0b64514293465f8e4e25f49e345bb803e542a2dbc5b71c7211a47fe45b79fe21fac71945b5806e387cb1b45b3860213c493587670d9916be37791652239131e16483d8895745cc91b448187424b3a174c64d056619d417497d923590d96407886506c90e86432880f247d08ee11d8c0a86cb0d14381955a84770d9464486d10476320c470864d06ca32243c383a128e608ec6418411879241421d0c23b1906273c3c2834708222d521b2c23b19060e845dd83650d8a0d1c5aa91950823321c11d8c8323da1b0c631841f2a2631c21b2c3a11776104419b8e61144a08ec641836507564654643800d0e9222ec4078349025e04f463884811346318a240c6c3209a2d521b2d05706c91046126823b20a2320a1d0ce61144a0ec41d0830b86161daa1d0c23b19061b1432688e1054654d4b23423b939227347308c850cba062c6448a2504762eec60582db06cb4654643430b82da235a16dc3b10d461eb4a5c86c12202391c3d080f703ba487a11dce610cba062c6448a25190a273c8ca8c870d461b045aa82b30b0e0ca4126889124261afc1978c63209a549c055885d0742436211cc3ab164107fe2be8f6e831f53c4884863a82db20d440a881f195d04a64078875068648ac3818bbf177a4ed45e340478e9248ec0234127994a30541d88bc4808f1c9c651400380060fcc02384ab23da4144280805d239e1bd496b948d269628acb72404787e6000c04f871f02da1bd4356866f0ce21b3c02e8047050e396427e8127091610a2093c00302da1bd43568671008e08e41f986cf050e0a14337805d0e3e027c72c84fd1282387c01b812706ca51cc35892e515f61be43c5812d09fe1064a8f8129082204fc81881ff110104a685c8914808f011c001816d0dea1ab4338866f00ba0fdc1f986cf0df21e2c3ac86b10d8a4b9409684ff031e10a422f809f1c3e1c7c72c8afb049a08ec094418f89fe000c096816d0df24b9437a86c50a021ab41f986b10f1619bc3678047031e19c402e871f013e396427e8afb0af6106452d911b2c964d1436d9141289a07fe0068c150b6632620c7c67100ba1c7c04f83f31cb2387c3ac84110ce2017457d824d07ee10a422f81290e22063a094c71f0cba16ec38d85cf22361c8c36d81290f4a0b6a094c4c70d861202023c3f3000605b437a86b125ca16bc38f86ad0ce219bc2db81290e264f0c391812d09fe40c402e8afb008e07fc7db4047a5ca19c4337805d15f610a422f92e505ce0694338824d0cde0fdc37a86cf0df21e2c362865d008e0b6e16d865f069107fe7599722808f07fc023830a8b5f000c0b686f50d9e1c7c35686710cde16dc0948713278613f4a8897570b6907fec1789e92431011e0ff87a50d8616bc5e78bc9008e2f2a32fc13124560b6e409881510d223143a582db1a3d16d600186f50d5a1be43ac912128e6215a2d7cf2b001a60bc5f595a517ed16ae1a58670898f2e1c5ca8b7b165a2e82240ccb119b6335c666804719790c2e59c86c317a905b6194905102da16bc185934b0e3e0ea470788e0861741440b685af025a13fc81883f3013e54041a542dba296197c61941b38e1e1c5cb6796ca82db1934338864d07e6027c0b6875b0ec206cc16d41ff96622cbc5968b3482db000c0ff86eb07e61404bad95292242027c1a582911e8a0a3cb66816d30b507fe1f981fe85b716ec11dc55b069507fe32691ed0d6e0174704934a836716d42d5905100064a5437886ad05b61ac404f866f07ca01741d4816b9c360e92096c003013e1e3c37c86f124b21404356866f0ce24f6402e812d0b8216d481b8a92825b25548c2825d1289000e04f84f50c9a47b4828800327b20f9409685330f1e14e44a48a7b0af63c3c0d9834a825b47b482884f527b2000c326809f0cba131c96d85372a2208ecabd8a39025a046cb9a811d0eb2)))) (q (q (ReplayFast.packedGroup 6 0x2a62e284a50bae60ccc0098030d761ae425781b50e2a1b5442e86050b7202a42d7419b894a171416b8763071e0e4c2de8fa70e2215340cd86ef09b214ac7e492530be1066e2e282ab05ae1d8c1c985bd24c63e9c2ac83810ab615343cf9725070e02bc18280570a5a14ac7e48531108607ec3069451033620a411d8ae315ba0aec5758483230114c67d38715284d0e1e16b85c50ec6040429892e48703140c861845485af171438589b10b720b5c1c086ee85af1c2c2e285b913620b5c1c0c5210a6233ac42186f285af0aac2e2926f06090aae2e283a70e4612944db8387252a325c19482d705d60b8c05582ab1086181437b42d7894a17141d383870ec64a5464b89b70e461d9c15582d707011d9e194870d074e325c173897301562a2437943878f0e1e3c1c34755911e2daa39bcc5f042a34fa391c5c523de0d72389c5c10b724c0489044a99ebe1eaa133ca591995087610e96890c55097e32697db04be099cbcd84a9006d1bae2a08ea48d131c845bf97270a964b542068eed237d16ce10a879a81071b7c3c386f70106220a01ac7271a6a1a22010c035004209a2249c2851d7d0d1e8ca824199ea30b41a38bdb04821b1456d86d119ed090667a8c2d068e2f6c1208b77143e124c67b873d0b6633c435f86df19560ca43da45b391c20a8c828824d24562034b9792172365124e006834717b61eb41d888cd03ba415c91d88c5106a0f4c50c824109e22874249434784822ddc0068a1f15da0acc5908cf7075648ec82b88c50d8a20d41a386b907a633c418b86bf112232ac0558966848330b48ca824117b65f0467b824117b61b0467886c3195616cc67a800d057a287c3b290c111e2185458645b38d8233c432686c3195633d4006824117b60af4362930711c2308424782b919ce31a467b8725247622ec4628875106a16cc18b87a30cdd16ce1e983d90b6616942d081c30e06469a120d19519ea00341bd82bd06621b04678824119e61c9c3a49337117518ee2e480ea8b17062498944e1a162184a230c46109c23a7c2be87cd108e41722b3c3e51eaa165a090c147028604842b645278f761bd228bcd870ec50e0630286ee85f30c5c8c1838085873d1471842bb827a5dca0bcc179235d0896b88880d22c6485c03382f9208906f60f38d3b058606f415d8c0305660ba48db825f04ce351c11285268853085441a87e907b24544a5541e783ce06f2161c1bd03ce350469d82c31a8e1afc1128cd6858706f415d8aed180508960de822519fe0aec6018c5b151a0acc1ae8d2f066e0f5c987887d2bdd08960de81e70576300c0de83a70852172c1128d470e42316c5468d3b042a0acc1ae83911a5e0eac1ea882d21f6554ca1e82c28853335c21481bd04c6145a293c1bd0576300c54682b32f3629ac19b94f28a2f06f415d84cf180508961128721037a0aec6018c610b960f1a112c721037a0aec60185c318c106f65cf8c5b037a2f4411284cbab3a074c263c7e50fce456441984c70691089662d82151a7608045cf86c30712335a0decb9f044a06f225ac5cb107d0f3e19b88ea8587346c2f18b4885770b0c1d582bb18b6079c69d821507aa17bc41781ad101e34bc91b812f1c8a2f42161c2c311ea351a15dcb9f037a2e7c74e82c31a8e0dec54688cf00621b7c15d91b6854f177415342c398b6132c1e7922b2c8e203c41784b5058634ea1e7cc5b0762145c9738819105e12d469d881b22b248dc1e785c717a1145e12684cb05460afc5cf83cf0ec25434265cc5b07620f4c545882f049a203c40c923725ce0a8c2658cd70d7e350433a83cf17a2170c8e744cb879e172c5e844b58176316a1e7cc5b076205b446b83cf246e38bc406880f042a485c4178d3b25ce491c161c2c303ce2e7a1e7c12f17a24c6468d8b490bc6391469741e783ce0eac59083cf03ce316c60183b10da2351a1e7c1e707561e3c62d84b518060ec44418d4683cf079c67f84cb096a0f3a265c6d103ce33fc28b84cb0d8a2a346a385270b9e141c0fe876f176a0cdc4688891261e1f8c05081a52269149e28b83a70f1e149c6a0871f220a018429c86ed20a25444448452780c214b4bb3451783ce33fc1e7c5171805079e265878f151a1c842e392611806079c36283150ace203491b812f026a2c8c9b083cf0e223c4a0f3c78f0e42171c9308c0311be001c68d85271a5e153462d8a8d11263bac0f3885b1645149e0d68543147a207443d85a30b4e173c2f1848f0f62351a265c78f0996149c67f87210b8e498460186c50ace203491b812f1c8a4d846978551035a06fc7d24567a1f6485c51e81a5035a34bc2bd854d1232173c3b78d468a4f145c5908c028a2f04f4b88880d1026485c4348a3d034a06b4697878d2336346a265c329268512d6194878f0dee14b466b86bf068e3502257c1b714d5089611288fd19ad122e32685c5094a154c4788ef688531afc6a042258d862e7a0dec6c11a81052e97481bc816b2b14593962f15ad0186112814b233e1e3c05a80eb00c2421c37c842910ba00ac0a293e91e4910a60309437028e0a3c7854081844a052c31e919f0f1e18ec05a80eb11a602042c585c100c2187c089805d01ce10a41f18e851e463c847088f1d109e350c28b42258f1e02048cf80b501d6162c030822500ba12d2112d19f0f1e02d4075858b08dd052e040878f00c2) (q (ReplayFast.packedGroup 6 0xcdc64e913b02a90dde249882318220ec40b6885b11ae2b943c588230ea20ddc64a982b0475124e4118c9d0e4a00343a488c502da3042177c8230ebe1d841d38731015214b464682ef2c2608ea177c33713be1d0c34490a32bda31da13ec337001a1c943a488c5106a0eac1e083c322020f4c36283170f1e38ac37b4155801a208c46685cf182209f464a83a71046440436287250e92231441a82ef07a6080418b86411156055213ec27d1045124610a91ca8337066c828445ba1b22c82217d86103c51046baf80070f0e1b4486389c506462ed43da43e9a18e54ec3da42d7894a0b5cb5443c9878a0cdcadb86432b41099e36891b7260e0a8c8d984fe8413097c17441e788264b54294885504ce34142a691dd245234020f1c1e304120d1c0f38bf507d20e4e1d088ba83cf0e4c104834703ce2574af393bd17f60fdc518907917cd0e4e0068bf70e4e1d2445d880f04120d1c1c9824d29510e4e104834703ce0e4cc1183a117e90e4e5e790512fc108268ca8bf907260f245fa83e91176125c73081e7232a2fe43608b35049a0ca4075852b1eba082437a86b113e10fa6006895d278e48ec5fb95e717f50f260f3919517f20034ad189e117ee09343938e568727079c4ae839317ea305c2d44393825e079cbf597e286cf093407541e7a32a0d9c5fc8347177e079c5fb86a72371079e1b38393068e079c9de839b87ee51ba1c9c24d20a2079a1c2c5cb0ca10d9e0f38367308e079cbeb89b486cf46545fc800d03ce2efc5fb836717ce39e4afa436783ce41444ae96d507320d2a0f3cbf5232a2fe45df86a903ce0a1e8dc834683cf0a1c5fa89bb232a2fe45df86a903ce2afc2e586c1166a0d9c98c8b1d17ce1ca43a388bb092e09341b997a317ee1164783436783ce2afc0a08bf5232a2fe45df86a912ba2cd43a688bb06ce0354521436783ce2afc4ae87f7166a04fc0a08721050e26ec4078345065e4f1436b80d50ff10a1e5fa89bb03ce0a1c55f42b78d521ca43a388c1113e212c45d88950c9210eca9f90ed0cd62d9cb318476850f04f41a386c1166a2574136c0d5219507fe70a81af0395079e5df8bf5232a2fe43548bad02ea083463241e3a32a2fe20dfcbed187e38bc68f41a79ad237c42328de8833b56740e94185895a06120b5c6bf156d04b69bc8b36822b46e456e4113ad2619c2076cff324ee1bda073c72b0e5e347a00ac78f002a14b407386f8816b2c9c39580b481cf0ca4073810b002a172438f864d0f1e14b43b18ee70cde5b6c378840f113a151c1d481ef03d603b2073c64d002a1c7c2e4878f0ec614b4773864101ce0ca433796db0de20cb4207889d151207dc2a383a901db1ac40b540e78b320056ab78014814729cc21d96391a1630fc1c28bec80ff1e3c31b80618c5e018437b401581ce1e3c37c85390c9a19bc943939d03c6294422d80ed0b82171c31b862d09a220ac08a8015022617c200ad05105260a14326866f229206fcbed91cf00fe52cc24a865d232a513486f967f001a0054051411581ce4a1c326866f01da171c2e091cf0f1e1be43798ee70a7221740ea9051025a52cc03f8367050e044c08a412d8f1e039c37c853901da1934943866f0b82473c268862d0c6e171c3798ee710ba4144096971f1cf904b6b3c83c304c61042076c0e70f1e1bcc77386f90c9a29ec8289287273a078c528871f0cba1d8ca2e812d0d762794a4682d50d420e3c1c9839b0e3606748c980ec8147028c73a40ed8a72217415b81d5092a116c3c7861f0c7e3b148d1808d1c2e079c1ac84932132422c83d905f21263e847a7857d05e603b40d341e792f21e640f3800d002a39d476c80a3adda228a00ace651cda028c7468e0b1d9e005475841e79f7e41d48708edb20723dbc86990e901da139c0ff88b6833b1c7c326878f0ec604b435d905113ca0e3c0739287273a52341cd871b0de63b9c37c853910ba0e4c15b82d528ba25e435081d50a161b14337824d03c6294422d85cf0c6646540fd819d04da15bc951812f1c2e079c1ac84932a2e426c00683c883cf513486f967f001a079c1e48f831c0a0bcc1f48581184a0834ace43e981462e3c5c38b5f23e60d2421d849122b213ca1e4d40315e50676089819d06e60a14149894a833b06749518115822a417a1cdcf2f26390ade2fc85bc825b039c3c786f31dce1be429c885d0c9a29ec3379287025a2524415853503ea451a073c64d1dce0adc1cd90d10cde14cc00186d301ce2f8c2e08a93065a2a221cdc2b70c9a3b9c3c790510cde04b44a485c711be1a8447086d30dda2f8c3224225835a089215bcee7260e1b4c7a293070c9a414414186ed1d920334773878f149a0182155c78f204d078e38f81e30c9a3b9c19b94b52786482c30a41e38c9a19bc326867103c61e3c32682ab0be62f0c2a9871285571e3c32691cf28e60f220f1c64d20a24a1c3378ed32696473a0cdc84511c102a605482ab03361e3c2e287871dca1d6c25281e311de26dc2a9842e81530aac0cd878f0b8a1e1c772875b0eae129405481e305720adc93a8057060a251488d88ed123a2c0c1cd83e927850ade2e2819b0f1e1e1c772875b094a02a44db84d7056e18121c3c67b0e69078e2e2819b0f1e1e1c772875b094a02a456689b705721ba40f1885c87032bd426c419b83360b5e11b88f0836b08545a0419b8336) (ReplayFast.packedGroup 6 0x50041138f8907e2009489b80150eb61d84003808128a2016c1d385f71e6e3d849e740258ec2001c7c4808100ca0094113408187da1152032c75b044e001c1f882b100ca4e3405c852d297e0ab404040658eb60e9c15883f1044e001c03284e4814710e468b406587e213ac362875b03220e9c15896492e52089c00a8f890ec2001c1008633277e1bb456587ff03aa07b438a86bb05460b5416c80eb00ca08ec093896a80cb06f4051806508561a940df843999a234aa032d0d720da42ac7b290cd1da2405c27482f300ca10e2275c227002a1d8435a87150ffd0ac61f882270da252fc3ad822704e61d8498382b10ffd13962fb8f3687e3089c00a83f109ca1d843ff43f19f1215341f884e58976089a110c2210a5e5c8226cc73d074e56841e2959f29fa07dc8ec877c89a348dc0f1442b885604d413e442b837a1a9409a8b1e8817102c54f82151555102e1068c6a80bb017496841b5836a0d1a1f4d22b03c5067e0cf8f332bf506ee7228a97085606ea058c0992e4a1d54058431d9e12014c0a3804327c103c68008e7701e2407c85b8f2517fa15843d7880921360fa418e907487d30a2481c82fd1cd107ae7c481ea859b2804afe416ba32a044e0898abb02322b1c56282cd09a222e487d816b002a078cad2922d0d8a0eac983848f090e2af4610800282d70b3426888c3111a044c55d8119158e2acc0b585fd03c505ae56082cd09a222e487d8113157604645638ac50d822a740b583ef157a56ac36294be859b00345624113958a0034089827d09a2230c44682cd156e0fa4560801503c62a0c559411389a20fa45608ac50e3e046456388e7002a078c32692eb23da044c55c840b0dd6396455e44d182322b1c91d8ac4859b0fa45608ac50c9a0b3447f827d0d4e2b0cbeb8efa859b0fa4560864d09b22ae408c8ac7158a48ec26881e30dd60b3455e44d187d2134226cc3e92fde2b021f4c119158e2b1426c923b1186223445d88e70d822a741d08ab902d61a240f1836f156608549588abc823304641f48ac10d822a74003873b11ce1afc55b8411138650d226cc6a30d522b0c83c827c87d32b141f49051049a22f48ac90f2896300343a443e99062046439d88e70dbe12c41f48ab289632adc82886c304c62a7208cc4b10232134600a8ac089632b142589513157112c655d8ac502322b040068ac520a209340f190f9117621d44078349025e268c7228ab709622af208ccac509b2078c55d90f91186223445d87e309a223944718119157a15342e18e45025e323c5594119801a43e445d8875101e43c42e88fef0dce150cb0a917d07c2475c08c87c503860d24ba282570f291366360898b1539134655d872915721d2c45d886529090486090857489770ca42cc427d84fa0554241c64d20a251cc12e8c69022909f6564827d232a2ba213ec00d04fa19740c58aeb2476231441a824d0d822a842c38ab50f5a491cbd594b884fb19740c58aeb0e4a1b04b228aa1156a0e9c59083ab04fa120c8e544b78e521d1c461888d264e56942ed983f0d921b1cb0c8622855b06447c481f10c3a1294156449990d621943f4888913a9124e0a0813f1dd6387c81243fb95060feca0942099dce08220f5c1eb18a5121e39494e88327194c0c944298b92147a207c65b11e50fd6bbb90ba87bb02a44f1438582064732073c72701cd0d7e4f3838486230dcc4af42998c061dda140c64d223d097e3c78fe684272dfc140420b89f60c4205ec13d0a8206b405e83dd2f85076e214886a82930e9c21441298eb2308a092c33704be53ca08ac155002a3b9c094864d232a0cdc08a93c50476049400687290e92414445d824d04ca09744078a43069204bc999905104c6093439487491176203c1a183350e060d2409a8aad14ca1ca43a488c3111a4c9c2ed95a529ae076c10a8213229e45f4272830112fe4782092cee70c9a0d7c63694731ca10456773864d066e1c7c092811506c6082a08ac373047605242438299001a011c45d8865022a2bac9d48c7c822b08ec14c800d008e230c44688bb10ca04549d482411812086c99342999932329460a8c7b15d2574c399414986e61934764871f20a247b4089912105260a141fb91490f224c1c0a4835b06aa1b1414c800d20ea39dc81c89f91ede201485b4299993232945968c7a824b3b9c19b81251986121c98e90dc824b124c773864d066e1c7c092820ba96a16aa092c64d1cf20a6433884931dce1934131826504ba0d2c1fa8e6b081e082c84993b11e163afc25b812489273b9c3268031003a0d8c14c8945150e45243374129802a46548288ee71cc2093413196810c2a123c11d8377001a011c45d880f025248ac2528a1a86ef32646528bc5182a0bbe10a985e84a7544c5dc415585de31dc0aa8b5b06ee2f044118493095a02a425d8c8d232a32740069187218222ec407886510ea3af449984eb069253e412984988977173c1bb8bc101522fa48cf8c9485df0bbc8ca8c9c85df0ddc5e08c11104627644ee8725001a48ec45c88c3118a43ec4468835092612b40548c8d05de3254b9f8be90eda0ed410a84ba85df0ddc5e0800d092602a464685cb104648ec45c90fb117621d439289df0f1e237c29682ef034a1a2411d95ab0bc61b143b690ef0dee0eac247955d1f663bcc26b449382aa1cc2191c6d5064505568ca83771782))) (q (ReplayFast.packedGroup 6 0x2dc04a809303a2523c4a180a91336088c4c685cb0e4201ac573805713423fbc4c941d1849a01ac18d89a904aa24447308587097e28ec0e8431b816e01aca898027131902de05b88bb05ba01aa05bc985103202dc3618910816f01ac0758985011e074409280b685bb00343a642a1902e491a121c6c102a9088e049809705b90746a238942839f56842d694fc816f1afc4d4406ba32a26e4049809700d629c47fd87e122c602dc52e9251259a16945258a990b9e1e1c4e540b7937201ac5388ffb0fc2485ca23896f015202dc53f8a0d0fc2485ca23896f04121b0c49d40b7937201ac5388ffb0fc2485ca23896f01520a82035c1cf145a1c8405b8a5d00d6074449d83a901520c6a0e8c0b714ba005453f83ef0541073e05b8a5d002a29fc12186c1127502de3c780930122166c05b887d0fd207440e7812f0402088c89a8a2c8447171cb90897126c25df4884863f28ae25e205bc093012e019c2d285a7145a173c29e85430b8e292ca6e80b72cc24bf411143218152091218dc6c314190c367e18f8b0d063eaa080c4c5256903f63418e94814f023c0728093012a3a447c78af701fa04041a98351014d0b9e54286bf14210b8e0fe8eae85bb019c43e87e9059f024489a42a18d7e2832121c093012244d43f09217288e25bc0548a0d0d7e082453f423384364ac210bcfef21e20694247843c83d748ec461888d0bb6561c45c886d2b4a391c1808bb1090e596c0dcc43510a506ce91b816a833f309410a8ccc832700dc70d974c816300640a1405780560ce419d8057032602c404f803707d65cc40a140b180561c5c19c833b00ae064c2a586bb013a00dc05883e32d86050a058c19300560ce419d87170d76027401b86b500ae067c19b87430e422dfcb5995f3089e06ccb9c8493110a04a4a1280b1059e05a41b981a30342419437c40b1836600ac38b86bb013a064c19c833b006e1d0c02b833709265ce45bf86b5000e1b4488e80b1298506ce015833b00ae064c0a141a385263f4a0cfc19f0d76027401b888f1ec1067e04f86e08327015c029819e80af064c0d180572651068e0c9819f800e529a0c9c02b0e2e5ddc01583390ef600ac19c833b006e4c6c19b87171dd6064c3a1854b1cd60f8c35a859502e21b449104193ae7200ac19c833b006e152c39c83e3277103c607982f1227e22c2015c02b278a1964326865b0e86001c390932901e205bc0c9937f006e015ca534193992e2002078c02b0a964ca49e2864d0e86001c3908193016a106c64b851280571d0c9e2865b0cb200ac19480070a961c849c18f7f033d00ae0b793c50a964f0400c87431492140c01580f103660c1c10983271349067e9c18f611f0243d40a140f18676152c2b693c52aee05bc3a193c116fe001c81494250d5e5bac17140b5816a05bc3a18a4908f603c4194978c81e30d8c05a8721252e1c240b78743005600c42ab80190406164c0fb833b01e2412435b97d90ef239fc91040f18eae1d0c1b8932d04f20a2429140b582de155c00c82030e86164c0fb80b52636391498c812b23be1d643b083c507921df205ac16f0aae00641018363003a00c4015803313661d0c524847b07e2067c2c981f706764a5c05a92d1000e5bfc12681a52dd62ed41d580f11052022486c921902d503c60f58227224e1acc17340b5803a00c4015816f0aae4a44101874307e207dcb7f9195034605bc11388290406155c01587431e8a125437a841d2bf61b140db80f1037a066405a40f1801a03c20d1c5c9264218d48b5419f88fa292200cc1a30032067c0a3841300560da4a1080312ab245d468741a3803205bc3a180310aae164c0cf811d0676068c0a387210ad610648ba96eb000e07f43b1930f0eea4b0c16e8d068347068c00c819f028e104c07591950331068e00c816f0e86292423e847b0aae164c0cf811d025e051c209841902de00ac00e874300620fc40d181fd1e8a10720d1c7212cba1d0c0b78557252200ac00e803107e2292422f80330366465437280eb044e068c62b8d45163e38bca058fd717fe0b24bcc8b9a834703acbc381b928163f5c1798e3704aa095c18d8e55100e387470987c72f99066679a8f2c803306640b7801d0e8629241cc927300320a3c0d14019833200640b7833b0e865baa00cc16f0e8629241cc801d24e6155c19d80192efa149a00cc743006600ac00e8031220e07f40b78a490a060e640cc819f0676051c1198019002a579c10b4233803a49cc2ab802b006245d49c4800705ce1eec18691668333067c2ab816f06761d0c0a387210ad629240cc8a050f7608cc885944e84670cec0a3819902de1d0c52480330056007401891070a0609ec1b881fd0739068e2ab833b10c22db20cfc031005600cc7bf819f229238340d1944b0731068e00e802b0062108a0cfc33b2bb60d8c0b7802b006200740d182830e86292423e847b0aae5e242c980331efe45d4bc08285133a0c8413c81fd15ee03944648f6d048608cc0cf41a386e6068a121c7791c49068e19d816f265a2db4019801d026600c401587431492441c281824303fa068c072810b0541108e38f84230cda25b2215d75f0f3a3b9c84443e787ce13542598f5887e3112452488c70b290fb62ba80511f7901362ba804d02410ac68a0963508dd0ab6bc092c8837f1afc65940258ec2001c7c4808100ca) (q (ReplayFast.packedGroup 6 0x34da02cc2b3095e4c3a01acad7006a2bcc79e864d006a2bcc3619473155d00d601a816b00b22c4403388fd044a2bf2035c6d10f0e066a033c03500ce2c9c368808f02d60cc402c8b11035a01ac18b9232811f0eacb97406b9206020a033c03502d6016458883b1035a51dcbc997c32c1e38fc0cc8f5f10762c2201ac06715fa172c3908059162200d455788fd1dd100d606e8c6107222b9c0de8b2707562c6401a93f302b5019e09e805916224e2c4358337106a20541a4824d248a414471f405980b22c9c0358119015201645938af300d604640338b1f04123eba035c067163e0164593806b1c8a04bc91b880d242e55e4133406b80b22c9c57e8f5f08862d745844067af0e016411b8b2680b3016408980a915e63ebc02c811300ce02a4104406780b2044c0548ee280b3016455780671dd205b446b8903002a5b4458c81992af65b54c158e2f2f2600dc584812f034a080a033cf5f0d8238bc58f8015033101660338f5f1c5e01640cc406782da235c02c8b193056015c584405987de00547714049a09a0acc1d583d726e500d656b819907a900ae0a3856b0cda16ec00a8059028604743908e4f1cf63d84b26802b083219b420f8293051e0a1424a865d14861c841138591260a5134001800d0b7e045474b86132dd900ae20c873f0731008e2ee86c72181002e10385df0c490006035800111760b72000c00b000201ac167802315da461c258833714661ca40158a4e80470b3c0058001103201ac2588729288e254c02b89568017008c12690510016019c35f833a8047000440790f300d5002e000806b001612fc007c7270961002e3f180010046002c36080352896611c0074035816e3fec534402380d6237c00a83a9004600d425f95d7071e159487c8a3e806b0054035808f0e4e1d2435385ff02a9008e035918709625f0419b93c70e52293c2b284be801702dc7fd892a80032064a2380010016242c360831b28a9002e00580010446206401a824d0046009ca2a4023844600040058035057a172c40c944700d61c84460884b011e003402b895701aa1ca401183f70842104c2068a43128e3bb425f8ead087643b4250884d0a160ca403980f11c85008e40c94470b9621d44078093012e2c148c88022806b12b440c944700d6157443a880f112a024c04b8349068604bc380870303a20034a2a866b07ee2c14011c5a712b1002e0008819288e2534361890b0d7e10c4a2a4001800205dc007905100161b0435f891a801f547c035800d01223b6a005c92d0d86280a000c17700d6088c04880950002002c210841f08261b8c181951b001a3ada005c223101e00041268349025e2c741a18703011e172c0bb8573009215441a5800a8003088c2e58177101e000421086752322003c252800b90ea024c04b800a801f172c4078421232221d404980971cc6014c024800b86be1b042d389268003088c06c808f101e088c10b81771182227c17380010b96023c01a82b91f7900060478217006a0ae401b8a43001603040498097025e047408d8349123a029c9149203015e1e7c73791c101a200047bd80231c523e640bd80ca8003046c08e872100d6003c00080930d621acc264964d0e861d0441e800d09fa12fc135830d01fa033c7dd8f391f5a38b42be82fa81fb1bfc38080fd0d1509ae05b809306b20d847bb8f9d07a23e5207ec00b01260c347948f851c423e1c7b9817b08c1033e3418e271ef23cc44548f96814f023c15c8037023a1c84049809112f23a4c35886b31d364454b269585097e0d6427e80fd1d1d00d6380808f04d6033c0538e91023a00d401b40cf811e024c04b80951f221aec08e8378814f023c24f8035006e047405791c1074a033c053426b8e02172c047826b067a132401a883e867b025c04a900506823c02135c091012a3a9c1a08e84806b01ac006808f00620cf432d86570c1e09ac25f86c500690b9e111808f05ce103c52142e78446203c1a2812f25c5085e38c832f068a04bc58e8d091c3505de05b8223118a20d4407808f0566085c2a7849d074e1f44047835d0b9602dc03582b3012e02541268349068604bc197930f209a53d41d583d507a60c5c4488a97296615cc26486b920823d1c362877306e605dc82b8906842f203c111806b06720e9c45c90fb011e085ca9480eb049a55a41a1832f261e41340db83ab204a276c3b886c510720b9a10bc06b06ce203c111806b0672015c1d3887506861c0c1af86bf13f627f410b88df13fd0d7e04980970b4e295219cc2e9049a0d241a1812f065e0d7c193c20929e5088e40c808f06720c9c16789f5288e254c1ae82cf06720c9c4628835142a21d44078093012e088c12694cb0685088e05b856304450d461d588f4864f0b3c03387e3016e00547fd834680cf019c167832680cf21d440c80b70126025c04a8a231406019c52a83dd01522a1499a896286731afc19c433b8d8624b219cc2cf095a20640478a2320a21b0c4909447024a254a193c6c112410b3e3f18093059d088e43a88190126025c193944704450c9e40c944712a50c6e828890b10ea203c0498097049a0d0c3618703129a169cb4084a512b1088e033895883a325341af8952816f01ac0498095016e0744a4789430152266c111898d0b960c6c48897c1137e1b048c389a91176005420f864d101e26848c88ea48637) (ReplayFast.packedGroup 6 0x1a2487c823a818705d400680c3230e22ec15d8496818719740c58c7d02724692060ce61049a003405fc65d0316552402340b7967a2d845ac80bb165502be8428c5d2119029e04c9046813b3aa420540938842290a03cc015074e1e1ca1981cf09b10156aca8e40801f014c00780550316500469591550355015602a940119210156aee80551305003e03c8093001e062c5de9051066209341a1880d242e099a007c09d0f0e003c5f786d10335003e1b3922b102a23144069217013a23ec133800f1a51027604e86bf1839027653b83310e7a1b7c9bc90c70f020eac1e582a305f23152049c093072d025ea898ce8812b2dd43608ce880f301e41cb807901272914a8988fd18e501e61e3810e80ab19348f688ff27b1014e01c91951a6500e601c8095172100e600680392a2633ba01cc0391a5a015c686986d21f222ec828824d0faa2fcc407833880731d140298c93189600e467786bf198e18a4aac80931625014e03c805323b634ca029c00d012a2e440298054812b1b0469695130d8633bc47e8cc680a700043a688c1113e22ec407807914c2544cbca8cef00ae10c46868d2d0876114c0298b6705fe10041fc8235248101e662591951a662c4c03c80939a4e086c09a81e1001a1d349cd91a5118a2fcc12682c902922e4203cd1951a662c4c51a874b1176230c46287e3101e1f4c41a820d026a5e54b84925702fe0f54a7181e505e609341df818510421f6490481fe80e304e41b2405382ea476c0298cef1a661b045c880571a1a0adc02ace611a61014e8ca8039827a52c4699401d803a01c404b80390dda13a427680a700f2424c83784dd00aa014c76a82c72032024c7fc81c91c9e3c72049c1ed1d15014e18786af013a040c7be8ec503e63fe47d881c31e3a0624029914280ab0af48fe904f05820afc76a901900aa1b8a03cc0bf057a01e46e386b11b8a232c1608db1019635da03cc0790d62575a03cc4ed09d2029c03c86d509fa059c42c809f221901e635686b109da13a405384dd0126410c0578079012902be35680f0812b3aec16290431fae072404a4093857a0e1203cc0c309ba173c82180af00f212940498ea3016e3a6409181f306a6070205bc2c50386025672785e08127027c08681ed069e3fa406740799d6a3b6c16282bd0b2e024c2bd80791d9647b47ab80950f4e17843eb80c0815f173c0578597012602dc2bd807988f6252201cc09700e213a427684f1017e13742e78ea11bfe435484e80790072048c08d8fc103863c9a01cc357069e0d6c81d80390e2a1a6c9ad4039813e1c6c28986530d6600e442c905908be4ada04bc4f11ee213a47b48071057a1bb407e8f4a812b58349894071803a138c7b584ed09c60af484a90cf00e216142c684e31bee13a486d84f1012e439a038c4ed09c6433c27490db07d613c4873909500e644c41a997c7216640d42468071031a06247fe8f2103923b5c26493b080e34a7c7dc87f30d62414a00ec4e309e20074873801d09d213b427880c509ba0af403890e3213a43541f5809510b244c489c858502323c9c08e80cb1dba072403cc079200504761f58859227244c42c281191e4e575c1ab90210cee01cc81d822f04de474c3d38561200604340f68ceb0535046604f8dff057a046cb9b8f811dba40841639077022f0a24531409589da13c486a909d09d2438c05f80c5057a117c23d90c5008201f43d391d3022e046c0c497371dba5efc81082c7012a41da08bc4f109d2438c84e82bd1e4e045c0658edd0392400c086818d03da1efa08bc4f1017e117c27690d508f64314020807d0f5e228487590210cce00343554095851222fc81d4071803a13c47b8401d89d20af404a8071003a3d2c7b480fd8d623d2416082bf1d1a032c7a1401d80e20254274801d057a424c3589043201e032e02a8100803b01c404a84e909ba007483780cb209e027418780fd021a3fe41e88353215d03f69068ec5255242ba065cdf505820afc76a90190132040c90690af07a23fe40c681ed2581007605f82bd003a41d40659275098a5cf483486b1201211c481f8dc30f4e38641ab90228197007475d86b101960b12078c10d03da0d3c0a580cfa6b63c6c27e40cb9c9e3c1403c81c91fad01e60868e34803b13b427480a705960fac358809f017e1ab400e84c52fb23ad4162807906a63b1c1e88ea3021a07b41158fe922d2216200ec6ad057a1ac405f859701960afc00e82c500f20d4c76383d11d46043492d407982ea062403c87a7050a386475840c19aee166c04983531d323b1c1be8116803b027c15e810302025cf4906801d1b6259d406095ba8197027c6e28eb502060404906801d089603060c681ed069e4f0c0b940b781420b141609577016e178408d858a816f37140e38f93012606340e48fd4815f028416282c12fb252cc7278f93038e1782053d0c920d6029c76782c10d62412a053c2bd020201543589015057e412a038c09509d213b427184dd1ed601c4867935b21b613f42c690951bee025e1a786ad0e3501c684a9071219e37dc349868d012e0d4c85983d11ffa06340f68070812f37dc2c2834f0f75025637684e31ed6439437684e3212a173c27490db013e0c2426e91e70c7a3ff4006828f06e60dd480d8035043609548288d3681274a7c1a793c2812300347af408f89f246aa033cd4504e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b14aa8410f8f1e05540c589170e620e8429680a908522d4cb9086892542467a05bc1550d7e012439282dd118a20d4461888d117243ec006818b024e244c5ac8b3d016e1cc48bb9495042a02a41da8b572e7e043c891412780920b7446288bb024e303c63383a102da0d1c0f18057066e0e9c054823b2606322a093c04905ba231441a88c3111a049c09c80bb042a094c02b9327047504e602482dd117600344bd83a10196015c730823b0002304a093c04905ba22e487d88c5001a0cdc06e82b316420f5c1d58c071826056c2778c0c82371c9416e88b921f622ec407800d24565074a5c8adb0272094415340cf822a062c024824316c2055416e88bb0742313c02b8baf13e6231441a88c3111a003435f8c6f019e1e3c023852d038609f2067c23b0e5227b464d821522ee5644a4a862b03d2176417980fb019d045632e84828093012400a81550ffa012409383a711be31ec00a818b194a05541d0807991a20e9c3c7833701ba0acc59081bd2ada53dc1d5872b1c565462024cc15024e0cdc0ff8c911932045403c818b194a175406e80490e5606f203cc127066e07fc64889eb064e01e432682e901ba51fc652957323da108cb1c85d50091045608a811b031504565af86c10229049e1018b5f0862080c5af81ff031632940938c99178a32442f28c7b00ae191c11d412783f231b40c58127182a32941018b5f178a10940de94bf0d8a05b4805420384860af432e820683ff080c32e81ff040f046c08a4203935e07fe21881552ee207fc0cd818a83ff0fbc05489eb03fe0ddc11d41ff9b060dba0fcc6bf02a907ceb9489770b62109430941e180420ab20ecc2b51c99006e016801b04d1063e2e3818f10a90626397824682ef05dc58d818883a30b7445d880f245607620e7c73d001a16ca0e3c7e7111a323a06dc64d2f360acc8fe80db224106360e38d15086206320e3c1c7160e46540de82dd1176203c0e78beb026a48da0e7c18d038e2c1c8ca81bd05ba231441a88b921f630f45768b211a3a4d741d5876b0d7e45ec3628cbb297e34420e3d195037a0b7445d83a119c61e0c0c69195037a0b7446288351186223415e8c3d1482071c688821522ee564431583d903d2138c07d82f3017d071e0c68a470f1e14b40e1d4bf0383468cb90418d970a07045c29195031a06f20e0c6c11a2906360c688fd2a26338a0c6c6c3197501e6215807881970684617818d019609545a08329131e1b7c39e86bf0f6a30620d0c0cb033710c408d40cb819639846188c35232a30cc0cd8b412a7219340d090512af6099433781c10d4e302420a86c318310706615864d068e263c91d8ea50abe108c4b041a18342066ca9c90512d0212942af41a1833602a42af419b833609340c68263185d066e0658347186a066c2ed8c290baa30ac8ca8c33131e0dbc075419ba32a0ca46198e61186230d439580cb068e31e43d2418d831a4654619418d8cba54e416e86bf117622e460c880f21f606349158ba6831b032c1a38e6118625f0459080a9186a0eac0ad8c2a819739846188015185e19240c6819b18661a8c065982106622e9c16e83a71176225435f866b18320fdcad88b9d05661c2405594f707e9032e00a8c2f04a2095c126818d2ab230241948e611862066c61986a30e4e0af4324898905ba22ec460880f113e1afc60c852d297e31543628b3f186a440432f86872f2a0edc21b80ca8337063400a8c2f1cc230c4aac84bb1812109c4018751028e0f7c3528f16831b0054a9c418982ee1e1c0728e710de60c1c3be41778f0e1b742b493dc8237046cb9583f30da21e1c00a91ed083e29bc1e6411b8c9a19bc77386d12e560fcc32687870312016c828834b126a051ca338495210605dc08d891d094e3d1414881a103de000a0c4d72b07e61b44b95864d1dce1e1c828866f0de205dc0cd84950696130427a88671e8a07e400141778cde442437840c3877e209c06141738aaa0facb6141678c162f720a5d31b2e4e02c45bf41498e42017611e805d13ee15c2035c06b04c6059c0a5406b986605cc6818015068e098c5bd824d145e1b0c65888cf00d60a8cb238be101520524676406b9a060054aeb88e10d8a01aa0b9c26316f61b0c5228cb080d706f43958c33068e08541a3806b27f233b20b3c64f145e29143c395e718f614fc0b39083145e579c0de849505061bb41c34167aa6631520a4c215049a175495888891116203c43783431cc20d8c38186ff1f9e15fc672406b84c62dec035814882972dec0a4c6c3196101ae517825d04ca251413180a9029201ac7404149815201ac24540cb81961fc2000c001096d04e600082da824700043de411d80025f2208cc0012f95043e000859c821b00048e841038002202a07ec001240d03c6000851a819f00043dc40cb80021e52063c001018d03160008836818700043e040178002005a060c0010f2d02fe00091f280cb141c3bc97dc808f02fc060865d0316003473080471176230c462880f0fa620d412a825700ca05d415d92370186161caaa8bb880cb02fc060865d031600340328b170b0e1da45e3406591be02fc12b82550cba062c0068e61008e231441a88c30fa622e487d80c10c7605d43a2872501d646fc3a980c3297e0194362931f0c81030e59e8135041a5ffc7f283d8817f003406180c1017e551c97488bb01d6) (ReplayFast.packedGroup 6 0x4c028875d0e3e1c8421384cd07c65114256802f18fe555c6d88d771b0a248c0e482ed1416368a00ec03f1b8d004e009801d00a214ac22f8dd31aca018c01f871f0e4237ec6e38ddb1bda03cc17981e909da03143d384891bfa4a5cbfa844100fa048c0ba8dbd007a15f4b5b83571af5004e6fe801d00a2149429b845f1aca00fc3ab81450de648347818d931bf6368c6f6817b24be004c3d3401d9aca014423d801d008237946fe803f0eae1bcc18a85250a6e0514781910d03ea371c7ab87a70f86364c6d1912f1b3501066ed805108f637946fe803f1b8e35940208051003a37ec0f487570e0e1dfc3858593007e1bcc295853308be1d7438f872101e60bcc4128103057a13a436781e109fa36bc2dc866710f1007601f805108f614cc29b8dd31aca0d4c00e8dc91bce38046ee8f570f5e202431089051b4900760288d651ba614dc299803f0eae1bcc059801d120a368200ec0511aca00fc0a7845f03d202dc0208dc701e60bcc72a801d020502de23d8de4816711ec6f2803f1b8e37f40a28f57241a1ebc9fd8dda81230b1c0bc4051807e5e32025c03f01e603a46b640498d0206f201fc03f0122011c028804b016e02cc28297d100923574376811c816702dc025805101220ca437680cf1abe37ac14880b301c1033e0258091016e1bb4028804708ce035c6b140b780a2045a025c05100960a2c1448d588097033c048803f0eae3d6c067804b0122011c38f871d016e370419481bd0d522e6205bc11500a21c2435a8d6900a200fc04891311abe011c38f872108ce043c05b8d62819f553c384803f012244c435a4051812200fc02891310eae5ca47ad40519bfa0244023846b1bd9012e0488047007e1c7c38487070e420af402580210522555c14195a908b20462025c2bd019e01440258d65012200fc0809445008e05566f2813988e237f2080c04b0122011c08092750233069c0878e891abd043e231846b1ab904066bc8d7308d63522025c295021e35bc0258100821f1c2485f4051821e014406bc2951ba1014608780cf00a2024402380d71ac637ac2358df8821f033c02882bd0122011c059957101af0244af1809108de011a059c091007e1d7405980d72262578c26940d7852a373414a8091008e119c6eb40518122011c01f875d0e3e1c846ba80d71ae2109c57784d71ae60f94234842d00a2352206bc091008e11b46bc40cf81420244023803f0eba1c7c39080cf1bfa035c0708aef084e046408e810f1ab90476238846d1ac5046638f872101221d7401f80a1019e37f406b80e115de109c02382951b9611b46fb40e1808e1d7438f87211bd611b42398de101c2357a06bcded012200fc89897292d75033e048804701ae11ac23284691bee033c6f440d781ae045e6b48115852a375a06bc0a10122011c3ae871f0e42118c23380d71bc6358c070c4271c1a2c2c0288bd281af024402384631bca033e048871f0e121c8421384c1217d0246bbc871d0e42033c06b8dd3052a038408a81470122361208ac75d0ebe1d5c3908da71ad205f408a40e19bfa1c74006803481af035c07087070e1a07bc0f6836a81c31c24b4b810b0eae327a06bc0cf0512042c383870d28b648441b840cf819e1d5c07080d110e1033e73f8f45007e1d74383870d0e3a1c2c06f83732446059425c8dd706d600340fe90971d2e375201fc03f0e0e045c01f871f0e0e1d5c3908dd720f25ca4531975b008e0a2c6ac84711b9602de2608426807f00fc024c2951ba500fe02487070e1a1c7405b8127019e06f401a8139049a0a7408c8dbf1ad200fc06b80e102e2365c1b8817b17c6369a06bcd69064a1c2c7a284dd01ae38040e08df1265e1a0c1a98e031bbe1bb417e81e92f1604746fc4119816e012438e8127019e06f401a8139064a04646a9803f02aa062c7a281c1915a141434b418b8e0e1c34070817106e236345f1817b1b3d05562bb870d0e1636dc6e0846b0dda36ec07a8fa31b7214047a286112c9d046605b80490e3a049c06781bd006a04e4126829d065a0c94340867d02aa05c41a98f4501ae062c01f81c11be637646f786ed05fa07a408c8dea838322b4bba418b9abe14146b541558e3a049c0de867d0d02012419680cf065215dc383870d06e2062c0aa8d6b1a961bb454485051ac6359c7a290d917c607d47888d4f1a9a117c28e966f27a9062e6f98a8912610556024870d0e0e02dc38e8127019e06f401a813906e20cb40aa8d990dda2a242828d911b2a2f8c23986cb04e236220aac0490e1a1c1c05b871d024e033c01a8371064a1d5c0bd81550de236a40f788ac82ab01243868707024e033c1b8832d0e162a242c941398e0e1c3409c8dd3051e35446d586810cfa36b46da85051e8a05c46c5837102f607bc6ce41399b660a3c6eb4127801a37f208ac1470a2d043e2398de2819f0ca438f871d028a0dfcabf8db2816f012438695da80930a246e94047a32a04540248243019e0b7405b81550d7e231408781270a5a011c59e816d0f91049e603816d176d011e0248155008e09f43c782dd1176062c0938139084a1b3caeb95f101d504e63c794a500920b7445c90fb001a1b147f0910115b6173c35e8bb723461902093c78f02aa260460383a1297e0704065410f8092045412180cf05ba02dc45d8337021e0acc59083a72ada549c1d58e2b20ae)) (q (ReplayFast.packedGroup 6 0x5d417b8147232a3124676820d2a8a01c4bf687a9066a1f3c435817f0fd241fc0ef81af0fb61f1c9ea85771dea3e240174069a32a005c034807d012b0054695407da32a01a40ba82f719da051c1ff8f1480d305d417b80170c3e294c53380532b66461cb8494e3065e22ec462824d106a018c1d086c101962f649228b7480c7005c00a955519d1017600a8016805f01c43e78135030601d40bf818108be4ea49c2952d02a2054c43583330fd261140d787db01820f6c21a84551e31005e8ca802f132e310c62495130196017462286c105ba00345a288bb1172015c4078c372f2a1ca40318bab0d7e48dc9158769183a04bc09d82510cd219845688b1d2fd629d402383291cc20dcc2a28579188e116400b85150876114c404831f20b5018ebe08b211746014a02ed5130196066c32692eb00a64144023824d305e461c5d588bb1172203c4369585068630dc73095af0e064664623402f80ba3494529806300d2011c03e805303361b4469097c10d520b74b9781e311760eac4078819005d01f602e8d2514a61d2c02e8d2500c601f445d9231101e078c19c8b8b0d8623f4660407d80d2011c69086c10d520b745c588bb118a48c444a883503c60acc19b8033074e0374a7b83a32aa6491469190f7049a192426f8eb880d3117c975800f1a421b0416e8b8b2462078c159833700660e9ca7b83a32aa6104c87b8eb880c7544c1a3405d80ba018c5f8821500d2066c326805300fa33b409e91811a160d8c04a80470cde23fc58a91ce812b33b409e8a5f07f6233c662407d80d2066c029864d00c6085402e8bf1012a01f4ac28b8f1d2e5674a558a072b2102560cd8053042a04bc04a83d5105e20b440790fb067248b4a49942d1a1502561d58b2111fa524a034c0631a5601745f880690d822e3c03e80530123015c513407d866e015c43b8d0a80d333b4b13821516420eac240406380ba018c034807d05ba231441a951322ee08e404a407daf82014c0198725066e0b7446288351186223445d880f001a08548bb949507560ecc1da8b21264e28dc96a8565008e2104287862b0a2a01f449280be80fb1b041649599161d01a616e88c5106a230c4468bef042a544c3608bd91666015c5f288d9264e014a031c05d033619340298063042a544c5ec9051049a461c45d88c3101e22341a19327065e4f145f240638336014c326806325d6011c8c388c3111a563cac2821515064c9c65a406380c6544c218937680c7066c0298ee7230e230c44695132b2233741b188ce80bb0cc402e824d2456203c417806280bb0174915880f105e0cc4031c215017620441a8805280bb017410a80631a5609545c7806930be38bc35f8d0b025e04f4662943d19d901a61948a5f00a61afc66280658da2020a031d44b037a018c0cd805280c708540b683b130be38bc39588d710b61db4685813d006a173cb9c8cec80bb0b74462883511862234918959122ee2644029405191ba0b72025c01517dd0126009984e8083079cbf54033af82010438780eb049a0b7445c90fb117621d44078033053e1f2c8f5827f06d900ce1d38b210566482c1e1803325dd010602483a72f82010416e88c5066e003459082b301ba0eac9ae83290db6034488786c52202012c35f8d3907ae3162025c00d184e1244667404980265f0407582dd066e0a7c3e580490e3614f475291ea80931c540a44041802603ac02b854b0e86017201fc65b0062007c449860f075100f6865865b0062007c2e48789071a08842fa8e7103b20392017ca7d2395007607d82190c55004e00e81271ba6004c01f8757051a08fc6de8dfd0e121c1c38e8ded0d3e012200ecdd306e6049c6e98013007e1d5c38e872105264f847af801d051a3f6c01f875f05d61d7438f87570e3a145c6be8d7f1b023a1433382c7173500760098721032a051a009c02f003a004c01f875d0eae5e34943976109f20104379402f807a0074009803f0eba1d5c38586f90de614dc017967d0c122172017c03f003a4a1c3ab86f30e1a00bc0099395301600f6383803d218e1c3401e801d00a214cc009802f0e0e5a7c0fd8370807b004c00e80510a6600fc3ab80650de500be017801d08be004c02884f90a6600f46af8063009607dc818969f0c3235842bb859b0936267a025c01d00a214dc01f875700d2012ca8a86f2809701a401e8d4d007e355c00987070e1a1d5c0fe81fb03e2356c6a7836b050a1bcc358804b1aa101a6031802f007a357c01f8d57003a0144299801309f2117c3ae870b1ac24a7427084e707c207540fe81f10aee10fc6ad8d4f23fe0bcc07b806880c704b400e404b8632355201ec01d00a214cc29b801309f200bc01f875d0e0e1c343ab870b04f21bcc0208a671d5e07ecb75803d09c21224b8086b11b8e36c402591f11b8900f600981fb005e1c1c3858594805f359400e802f00a211ec01e40418ef20c54171403d807e1d5c379801d0a6e004c6f28dc71b2637f47ab80f3028a1ebc54488091bb618846d18a91164a0c4c0ba8d8f1b7900be01f978d002616240fd801d007e1d7438387570e1614dc2998177238d00766b28013007e1c7c390801d005e371c6f284272bc60f8c31c84ad1aee31fcaab8d931b0a02446d8402f8272011a00ecded005e011a009cd650026011c00e8ded005f11ac6fe401d8026011c6b28155003a) (q (ReplayFast.packedGroup 6 0xcdc08e80a9003e091208ec0f9209a2e6a088d16d1a6e0f54417882d0fc6203c43290fb245a345c8b680a919a6091402b801f19f612f4a7c40bb9a8a2ffc08880bb1a2e047469b916d30bd0476396816d11ae1db42e78123023a4612091c16d11ae0cc429e854d0e0a33ecb88880d242e101205dc11117fe35142a9813b173602ec69b878d023b069409197c32e1a33ea05dc0bb105e20b4361881921f60474669413b9a8a2ffc088801f2f8638bc0d2878d22d9028e0d6800e803f2a040978135027a2c7c67d801f1a6e20ec72285c701ae01bc051401f827a33ec097801f101a204c8b1888d1c8a003c02b82cd1a2d007e09e8cfb025e391409e8cfb042a003c00f8bff035a48ac12680571a2e39042e8854310fa21cc41a881f01420f641529044803f04f467d801f00ae133c1e38d17049a3514ad68876803f04f467d8135163e2a0410b801e825b34dc5cd824500fa172c62b916d008e03e409793191a2e17442a193db0c4a123c445972910de46640de40f9ab3a131ca554067963e04d407c85c700ce04b45ff8c57041a035c09cc4cb173504b600781352e1e083462b40678c3e2c7c09a806681f3187c58f813501f2019e033812917fe48dc407882f30a2315a094c5c101ae0c8207ccb1f001e03e45ff81350f1e04a402485c90a5a2e6c62b820d2b3a00e42544129963e003c07c8bff19f604d4122824f0b0d03e607c8cfa824f0e9c407858711be0934a548cfa824b1d941bd800f0146315c1d8883b02ae33ea091c13d2f8504762a9891d260206942e7858282330a84c3d4115849a076a041c3d1127100e666c8644802346544ca8c3f05ba22ec4078011183603ac126922b17521afc61d86c3024a2d0a008c995023230ec3608b4300221b441948082802330fc00682dd1176046461d86c1168631040088497296e09342c38ba88023046461d80110c9239840c64011807204bc58e8c41187e253c16e88bb023230ec3608b43117243ec40c8115159e265408e824d068222bc1b983290a7a4d846848c3901aa161c01b8ba902c200240d28a3d208a0eac15196cb2fb227c4008411d987e00e400682dd11761b045a1880f112a19ac01f922b07ee30e45d48b212aee56bca4f4119807230fc16e88bb101e41441268349025e268a01cc039187d045e61f8115801a04d48d2939b049a2ea48288c3b0d82161c5a1401380260aa2087c0130251040e00984f68203004c4de40ed80262e4a074c0131801038e0098ede81c3004c63040d780262b9a068c01314f1033e009896c818f004c2c840c5802656c2060c013261502de00992608167004c88240af8026444a052c0130ec5025e009871a812b45b4b878bfe810b004ca1a407d8a5601f420985cb0c52048203ed2d50826172c26984a3093e398422e808480eb19e459082b308b62a24760406d8cf243641e74063808e4d3c5bf92b9015d01762e2800e80a71b44116404f8026559c968404b8a9a170c07581970409005e07186d8802340cc007c04b002e003c3a8801100f9012e0098011002e012c02e8d2b0d7e331402795b08097005c3a8800f801e00448ca803480870ffc023401180860174008951319d21afc65440438022299c02182dd00a648c402e80170b92025c00982dd11761b041d08b7515ce2f62021c0110073544c0654011802e004416e800d117600e4020c0eb049a00fe4078895092e0d0c097870109be25c201cc017007e00e49c690ca8073004c00882dd0d82231400b85c7001e2b445548ae702d605b44c58038807f004c00886c1002e171c0078041007e2b9c554403f805a00fc00b4041808200b400882dd0d82231441a80170b8e003c599816b17561e3c037852d10765c848cf892f040253140764041805a0044360800f008203545544041802e004416e88bb101e48dc097931b24560cc436088b90c3e294c9b0853d14ea1924037801700a601045a28c4703e6467a020c8c5106a22ec40c9685248e5eac66f4011802e005400b85c7001e295c5878011006300fc865401fa19600c400f80d918ea0abc0c995272fd606ea01fc0132b6200be1c491a3007d004600982dd1176203c00b80eb049a48ac8f58ae70095003e00b8175005e011c007876500da010400880eb049a552416e40418082018c036404180da00bc00786c105ba22ec4078765008e05d400b9555026a0d2412680eb002255645ba401180820044021406d802e58ec009802f001e005c624820d026a38bc5f8806d0b922b9c03e406d802e06ac04a402fa32a01d402e8d2b0356004c052919500ea31241068135002e00bc2e3845f02ea2b9c5f88e2f00a601b401285ec814b465403a807d80ba3a1a03ac135002e187c529807d014a0834a7185e724ae1d2cb849707049a0bcc45d88b911860ccc19a81850fc621b43e98181030605fc766807500ee07940e581af0fb61f7c3ee87c70182209c063815d086a0efc2f49430814b005c00a8c4480fb004c00b861f14a604d401785c70d520b7424288bb11861f8c40786c1092e1f4cbca824d04ae061403e820d17562b9c5a2407d830605fc03b81d3039a02940ef908f0f6501a649181d2805f05d417b80170c3e01a41fb802f14a6299c02991872e1222ec43287a901962f641068a6700a6461c462883507aa0eac45d87e320fe074cace81a527c62dd2017c06907ee) (ReplayFast.packedGroup 6 0x2d2c070801109de43b42a283b70a2a0432028c2dd118a20d4461888d0d8205b410a91772b2224fc1ec8051075e0eb4271809d8a2a02fa00ec06f007a0ea400e87870fa2027200ec2dd118a20d401f86c1007a2ca48bb821507b20bcc484890d00de0ea4461888d001a1d1459d86bf264e0ed40348b310b9601f40528047021e143c089801d017d01be01f86c1007a01b4037409d807a285a01fc03d007e0ea406286bf00d303ac12682dd1176203c01e86c111ed00fe05d86c1168e00f40f182dd118a20d445d8819101e2da42e583a9195e02145cb403d8cba00f401f86c100d2027400786bf05ba230c44697c1015203ac5b897b92b2e2d94a898a090e862b8204ec09d05ba231441a88c3111a1f4c006837b2f824ac45a780bd156101a601e865d007e027435f82dd118a20d445d87e30d822d1c55583d507b20bcc09a8069092d030e17a80be817b4aac9e995d5043608cc07d82f3283e06040f485d3018500febe0803d017a052c085800f05ba22ec432803d0cba00fc3428a952f7100fe085800f095a00f436082dd118a20d445d880f0fc63a0c7c680cb154a08341a4803f07a9042e05e803d0f1a069408580a905ba22ec3f1865d0d0a40acbdc813720fd042e6c18116817b00f405e810b0152045e2a6865d01d655a40eb936082171b0405e82dd1176203c01e865d021603ac1268349026a5ee2085c00f00fa011c25682dd02162ac407e8aa682170b7445d8745026a125c041811701fa2d3a041c2dd118a20d445d87e3001a020a07ec8b910da43ec45d88752b56178c0778301235102f601e80bd0d82197434286bf154661245b240bd895a00f405486c1001e0b7446288351176219440787e3001a3a0c9c5908101960d24041d7ff041a00fe04183d8807b01b416e88bb117221d487d803f01d602f453380fd0c7600f43c780a90a5a003c3608b7d16e65594ad585e30b421b14247850d245d00f632e803d071103f603680bd14ce032c16e88c5106a230c44683370d8202ec0da8b7d22ee4c9c1d588eb16e502f6be08337007e03ac08580bd00fa061405480e18d82011c16e88c3111a22e443690fb117621d400680e101fa2e5cac88b4e8217159442040fd801e03848d490c1060203bc5a19591170103be2a18bb1233206e487740bda71a103c865403f8d8202f412682dd1176003401f80fd1cc203ba07ec65d049a0b7445d84972ad600ca077c84106e60034be080a90c26427c070c00f17121754b0e4095812a136a05ec65d06e6008412682dd118a20d4461888d117243ec45d880f112a00340368a6701961b0448f8b7d06861c94342870101523984335800f07ee02f405d81b522ee5cfca4a9123076a03f205ec4290a5a32845ce8457008e02563cf8dce80db0e4c16e403d807a0b7445c90fb06e6299c036833726220eac04a91a90b9e5ce400688c5106a08041ea91b9019502561b98a67007a01b419b931107560c441c582dd118a20d445d886504020f544e0809504ee011c0078c592c0e032a04aca67007a0dcc036833726220eac16e88bb101e003410096ff025e0d141a486ff049a472c0758c5900fa0e84065406d82d20dcc10f8163278218bc31a8601014900f604a858f007a01b407f810b1121011654d80ea807b299c01e82dd1186223445d880f0402011400780bd049a0fa495881d0817b299c7cd964902d20dccbf88095000e03ac54d822903e24bf2022cf9b017a299cb248095000e00f402280eb15361714c3a4045933a1d0c0b4837306d64fa40d18044817b299c7cd96491601025601e8a6705ba22ec3f182010e8a02542e78f67001e02f4899853b0baa090409e90a4817b0b7445d88650d8202ec2ea815916f902ee16e88bb10ca203c3a2923f04810256100803d001a507c143403d94ce05a43a180572e72152c0f895fb270200f4570884101d501e61cf800e80df032c533891f16fa046c3054053989a10bc69c403d8b8603b200fcc57007a0804029801f0712091201ec03d19f604f400f813880a700f467d813d003e2e6c69b916d01f100f600f803d0176003c029812c80cf083409a819c80a7007c54082450062019a00fc06f003e014c159803d0176003c6a2840322da46240d2859e80df014c01e8d45024e01e2029cbff007a02ec0078d4500a645b420b405397fe00f405d800f1a8a04940d68b9b02320b24a3b403d8e7a00f401a813518ae014c69b806f17fe48dc40787870bf501be01e803500a634dc09a8c57041a0cdc1e2811c80a7019c01ec06f007a2ffc198809506a245b462b83d5003e580a01ec06f00a600f466980bd144e092205ec0570489014e3c3873d19f601bc69b803d19a6315c10a813d012a014c2e784992252181c00385cd0149025601e824480df00f4037878904e6003c05e8bff078e0912037ca8100dd00f604a878904e6003c01e80bd17fe1cf42e48a81035100f604a8a810079025669b809501c215342e28c57010a02a41d48bff003e48dc0e3881281c3171467d813d010a02a41d480071a2e110c5ff4095801e34dc8b680ef19f604f404a8d17142644a204acc571a6e45b40778cfb027a03e45cd80950e7a2a0420880e081df025400785cb01c204b204ac00f1a6e2ffc8b6809501de04bc67d85cb2632345c088d3651c8102f667d873d017902ee6a280bb025234dc8b681110756)))) (q (q (ReplayFast.packedGroup 6 0xb7c01c8373052e432a029c04715de1fba01cc001009a172c090803b01b2011405b806d00fa015c023800b0072546c19f82270bee16dc75695a71f6a4f24029403b809a000406c800d00fa015c95c805f2efa3b6c29682bd095a000403e8047001a013406c80572572017c1fb850b05ba2304425806d0016021423c88a70f6e1fb401d85cb008a02dc26085f7001e230c44688bb10320cfc1138fcb0c5609641188074810b013400080d900fa015c95c805f2efa0fdc28582dd1182212c0068047095a0af40ba83730c6211e202fc00101b201f402385cb2df624a42ba81210e2215441b985b5030e2262026c00100fa015c02385cb00be1084848804d0e221c6408140458002022c13d8e5b010a10842068e1f0eb60114036800d00ae025c04c809d014a38f4a8e83ab242202ac005831710be392c56940ab84f60a6a052c00100fa022c13d85cb1ce5027608089ab25c502660008e5b04d9025e000808b1cb60214210840d0eb6011403e80570b96023432a96d68117000404284210eb6011472d807d011609b4046408b8002172c03e80571d5a0af4045800100fa015c210800d095a0af402382b1213639dcbbe80131db646bc5fe8e3d1c95022e000800d00fa011c256817506e62504bbe8626810b1d6c72d80d5000224a456f8a4280db23f400040678a9a003a032c2dd008e002c07e8cb880a30cdc04b404182960006a89800108620004533800b19fa28846178041001a1c9400082bd20ae23348e587a109e20774032404187562c84bd94001801a0004828824d00820b7445d8865101e01441fb942880a347b4000404194ce010416e88bb101e0004828824d06922b547114041800255ec020834705ba230c44688b921f622ec43a880f0c9a3b9c828956f049a06841a18703065e0db4067800f05ae014436181b5264e2dca028c5fd194d010600a8001aa26002c6178a6719fa2de4510800d05ba22ec45c88c3118a21d487d886d0fa6223441a8041068e1b0c342923100a239840b383ab076633e419b80a9001e02f4b9f85d515f20dcc9888ce101de0002020c00b2a26299c67e8b7905ba1b0c6568041066e22e443688bb0fc630bc0338af91cc202a41b98cf9001e01b41d5931119c20ee42f185432332011a036c78f05ba231441a905707a61b14640405380160b74461888d067e01b402b88790c4a014a036c00b067e01b4007408380161462020c00b19fa01040654075a99e078a037c2d501d501b6bdd92b100a501069188bdc80535a0400183ab22ae5f943b540238b9e5d04007401d87fa4212005c6bf0046002c00e8029008201b41d3805711be309c60d8c1f17462c82036c00b008200a4075824d001a309cb228ba4808300a400597c100822e92014c06d0052262c00e406d8052010403681e30f0e073a036d7c100530104014800d0046002c00e8bd7074e237c0058023003a015c65f8ccf066e1ca43a48fcd1189010600580eb1ea20b72014c00d246a003491d88bb0046002c020802903c600340058023003a015c5e5923b118622342fe406581ee030a014c00d0016008c00e805716420eac46691010d8a224c5788029001e526c65b4029866e19e402c956901d5008e036802905ba22ec011824d101e002c03786bf245601945e4406f94ce002c0df40658f1e00741d3833716420eac1e183c120ae38aca92402985ba22ec1d087450046093400e800b0196090435f82dd1176203c462922b06862f241978fcc804703ac005c029003a0ca400588e900d1002e00e82dd11760034032824d092e04bca0c83f701aa098403a8a671cc200a402383ff101e48ac15e83430dfe01bc098800b049a214417082d5094a2e74052400b92a20b744628835118622340068745018a09045d39495042a45dc011800b05e6027431540758b965bec41f406f97be25a425a40698cf20374159845b00ea153c88c849f0da61484284406591b6007419482e501aa00a4034859900de01942e583ed063a40340414069803a00a4034806f00ae1a72034c3290b9214b43c780390105019600e832905ca01942c38e6101aa00a402382dd1186223445d880f001a01bc16880570b96003c3a980690106142c5c684d1025e15bc049969481070bac3ad887e80d3172c11380ad02423ef4bbe812f0b6e134456c81eb231d00a600e808301560264034807d05ba22ec407800d0a560214a0c83f722a602ec07083430e06022c0078a6705ba22e487d88bb10ea203c1f481d12e7e1b14084802881c30e9c19b82b308b653d4ab686d30d3102ee055809905be0b4c06280a508b6127c90a40a594ce003c16e88b921f622ec43a880f07d20744b9f83430d8a1c0c08486b8810b007404280688117172499091a32a95021612683290115020e041801d0eb251ea041c52b003a518c00682dd117614ac26d83f728320934a61801c80d301f4034806f94ce00743a2806f07be388c03c805107560ec4590844c80f304f4120406f85ba22ec256801d092e09342c382dd1176203c0d994b10106032a034d5590039014616e88b921f6003482b91a929361b1403c403f8b72003a01ec57b001d007616e88bb101e007491b812f2456094412b803f00de1afc034807d008e00f41d485cb010a230c44688c11096187c36088b9001a5e54330866900a22d3c48787250a1e002c730931914ea) (q (ReplayFast.packedGroup 6 0x4c642a580492022424400c805b0d8200cc188840880934c640978057066e02ac01980b300b63d8402480970aca089c0028fec8093015c0208033016600d404b87430a96013c19b80010092016411386690aca125cb7c87cf11123f1c0c180dd13dd007e2ea80b7236a1bf400f40b1827a003204fc09f019d00fe06680b1007d03de10f94dc81e7015c04640ef817a00fa076c02d0d8600e2075c6c30075001604c80050001020e04180250ba2009a064c6d301924c1a007c05d019a003a023c477008d038623a804681bb11a4023407780ee011a06dc43b008d03662cd8618801f16f400740cf8b7e003a066c4a5001d0326253800e818f182400740c3836e003a05ec5c3001d02ee2e0800e8163154c007405b80b602c2035d19500d5023e04d808e817305cc7b0407f8d7e01fa00ec01d164102de2d1887d10f6207c46a8582816703b40e240af827a4602052c04b009a029407c40a98f1e14b4bad4091842a00ea044c18900a501a635f804c80930ff4023401d803a0124048801d05660e9c044807d00d20cac3fd4089803a012419b8057064e000435f804d009600b443b805281031444023401d803a01241d580811dce036a040c0010d7e017c030c04d014a120200ec061003a0e9c5228c970a560ca404480e080c3018403fc4310001018602380a9001e0acc02483ab2bae0264352864900c201fc040824d0cd6225c434960681030e9c54d806880ff0d1c065821507aa20bc9c8941880c30eac1ff8347019608541ea882d21f6056c1e2802080930ca403083a70f1e035c19180492a120e5437c406186521e3c02482b30f250076194808100c200741aa83732422064403f80c92cda0a6447c4081803a0dcc113406180c202ba00ec1ef0102007437c92c30de9007600e80af83de08a407f8890810300740f7919c803b4a9400a80010f1e14cc29680470de63dd40a28081077a0072030c78f074e02dc0578060815b1afc01640ab8d82000200fc8d10ed90006000801e80d7000403540a780022e0a01ac00100690296000819e814700040cc409d80021cda04cc0010379025e000820e812b00045e640938002456a046c0010489022e0008f5e810f0004bd84085800259ca041c0012b1102060008a0e80eb000449b407380023392037c00117d901b60008d1280cb00045d940638002314202fc001196101660008b6e80a7000465e404d80023092025c001199901160008b7a808300045ca403b80022d3201cc001174100ce000893c8063000462f402d8002336a015c0011809009e0008d1e804b000469f40218002340a00dc00117a9004e0008b38801b00045f0400b80022e1a004c001002a1b0400f40058d4a011a000c001001203ac01388db000a089c005833f001a4002002c00901d600042e580050f1e14b42a38001001203ac5b5938d0036108470f878f00261a54105800511be0ea420786b10d5a1b547358093018e0e940d882c280370024075800116d6010403e86952b4e14b402385cb000a136c3cf8e668027000400480eb008214b403e80470b96001400980b922620252009c001001203ac03e84210036004c13d81068037000400480eb08420104296878f00fa172c002808d019a0414059864107525f04054895a8027000400480eb00822dac03e8459004a011a004c01300120054002801a80270024002878f0002171c00980c50b321a54296854707520cb414782830d62140401890d9287d004e009800905ba22e487d8015001a0014010878f0002065c80e88db0096097c00788df00c60ea414797c10de61b1404195ab053d004e0048005002a00042e389d304d200b42ff4009801a002456a80448013000400997e7000a01b4a8f82dd1176203c006824d06920024113903c801301b40028f5900021064336824d05ba22ec4078343065e00341b993c51cc258d4002806d2a3e3b0c0098349008e5b5412e96d114860d2c00481c91fc6163c4d68f9b0d22021c4a0401380025b5412e96d11dce3cbc8f68f7f0ad6003400087450ade15b4015909a800b00cc000801301d6098c02b825b00160ca4aac800d000a198c24a88790c260dcc84f400580665564113800b002603ac131833f0652117c15e8fe31fb20a141498fd11c760bc44eb80f3000900ce4808001002603ac131803320e6004c075800105ba22ec407826104b60934797803b0b8e00e4140812f069100ee00082dd0016004c07582630066003c461888d1176203c0238057049a21e41f4958700ca335201cc0130002237c3c7806f031e1aea019c039074e000433f8337002603ac130825b04c6035c02c80328073000400980eb04c6171c2e1803280270034009909a804b14b44a0401380720004130825b001a172c142828f0526004ca268e3d014e3ef2009c001001a00e403e804700ae00ec1498e770b963e240408445004a004a022c00b067e319201dc0010072098c12d83730016432c04d93810cf225940518fa0807300042e5803b001a01f402b803901422bbc0268ad500890136000807d2282011a022c0010b9600ec026804500da003403e800b011a0414322868e807300340298edb000201f49f0803880a7014c000804d01b2172c01d8ef11c3e01141b990cb1d7e394c13a87d105b24f9412592e3253250e2029c0010b9600ec778804500fa015c03987d100a6) (ReplayFast.packedGroup 6 0x440038017004e0ec4037401194ce00740078009000e005c002800d0106008c2a18011004a00ac04e811080230ec439681e3290e17f2007c007002e0014533800d0106008c008803100c601942a1872d00aa15fa004ca67003a0034003801700120044018897500c90026533801d000e005c002800d0106004c004806f001e01b2009c02b013a06b42f7400992ea1cb40f18009145100360038a670042007403380050b96005c0668013019e446c006808f0609008600380670b960334009812b019d001625d80010d82001c00285cb0066432c01780c0800b299c01f8007002e02ac00580ab007600d4053820d00ea001c03e85cb0046000439680a901320014324852d008a1f3c417889b030605fc1ea83d90d0e01dc0a983b3004101163f1887503a6028426b848f29c2033201fc0010d8200e201bc6c10075008e011800100d200dc011803f14ce007400080ad0087001c00b816d0762235c35f885b00a600d4396982b12ea1db402580bd0b9e1e3c01e80f7029900fe01b801d0046000400dc6bf003500de011808c805b1b0400540238046001c03e8001002e1b0400580db0085008e21980230132194ca98402394ce0074003807d002e024c06d806f000e005c00883b114ce039c33b816d11ae2d243b585cf0d8a004c34a808280270334009401f81b62d42009c06701dd003606f9196801308540f14007801a001c046801500261b0c0208a670072011404a801f0012002c8cd85db0122126200fc00700261b0c0068a67011a00540354013801a001c046803f00be1934828866f049a0fdca364007801a007400f8013057a00345338023006e414400086bf00be00b41d8803f0742001c71784ab105e0944108928d248d00de0118013001a299c126826300021afc02f802d000f0ec4198834307420184b23880d11a202ec15180c12bae1bec00380890131008e006807f0099008636380be8027003400e8013003f01fc00d4013801a299c009802d003e0082009c013001a007402f80850d7e000400a97d720a20d1c04c824d2d06056a009c00d0026007e35f82250001004e02683b102ad003e0d6801e801b0034533803700ae0004198800f00260082007c023001e010e73080988047003401b833106f6015c00080850762010c0439544801f1cac006837b00ae00043608023001e1db446888d7101e206441a8051246e4b9c04383d32d0a094495e400f834a173c0d6800e80471cac0068331008e0dec53383831036207c8ac88d7009e48b40ad876d00460172023c00d06f600dc02b80010d82011c0228b632142123c0668001008606b4a50404780ae0004062800d06f6299c01b8425000e0264a5f80e70d8a0cc400980cb0042021418540138086185a006ca67006e015c000805b0b920314009842501ae001c04c8005297e0034037864901ce036c36280432296218c343401380b6187c533803700ae000436084ad008a01d401c801300860024005872d0c2e51bc1d087010cca212444d8e610132036c8ae868b0d0e038402385e90bd60bfc07a80f080b7299c02b80010d8201c4022803900260104004805b001501c6533803700ae000400e8065001a078c02180b100e651bc3d48007022900de533805700021b040388045006e002c01c80790082016e00086c100b501e602b80010d8201c401b800b007201141d088d121a21b14a1d80cd0a9101c601b80712ab201ce00e806f0056019400681e3042a02ba038c01d006e556402e955909860d1c01082ef019500de02b80010d8200dc0048a670c0203140354037800e015c2958407192e0ca456f947b01aa387c3ac80370dea038c35680b509a501ae009803b0082025401c80911c5d0176036806f00e6009c1dd801080b702440574049819a193402e86730702012202bc64d0ce219bc126839b00d5014691580b10691013e03c84d08093017406684d280130cdc00b8009012a013c0454009866e005c5338009008a00e401d805100ae0104024809126220eac1ea882f101e21941d0834929f2000412695e080af005c3a1800914ce00e4028803b008a00cc19b801500020e84417805702d2576c0469223133209e421480e480af0cdc00b8147006a083477783d907aa3e240c8831707564cb41558ec480a300ec0228373006a0834024801500020e8441783d9062e00542cc808c809300d4106804500ea010403887cf105e22240bf821d22f6575445a95e903ca0ecc27180be80130cdc0048049009f0c4436080010c9a3b9c0744049802e051c05182270d8200041a68ef8807f04f402f4017a32a005a00cc0810081005e00b96d1003200d409a8017003200fc98d822701460124b6a8ef9028a34f201fc03f00930d8c00b403f8286006600c813f007d00663a1854b0032005c0b4864b00a25cc4bf780572652159c068403f8032005c0b4864b0a961d0c02897ef00ae3d6469e80b901a1006600b854b19924cac23f83e7017a0064b9c9731027e140c22380d901a634f200cc01707ce4cac20c8743028605bc08f82132dd6278200bc0170eb21d3c00b85cb01e5005e8c6801900024c6402b8a67002e4044b9c81692e6205041f1837302665af436080331dfd005e98c805b16fe00645338057015604bc04b80132e1e023400b803f019a4444063929c8033015c00c878f151e023200cc0570002))) (q (ReplayFast.packedGroup 3 0x17f409781351112221c01a880f21f60004abd8007017a5abc033801114ce005c0649051069609341a186ff0052030c0af861b0079004e00392eb0001004604d809e801f00340008007083e0122006c001000e23f40008007002e299c97580150106002400786c300160034020400f800e005c5338001002a020c029804b001b1cb42fe888b10de114400f80988013299c076400591fa001a000c00d000a000400d800d14ce001400080ad001200140218000801b0074002808c8013000403480058002002401b8009000a299c00680230002003c0558039008217f403d8bb0801f001c00b802c8013299c00e8009001e) (q (ReplayFast.packedGroup 1 0x3c004800f0002001c00b8011001a193400580410d9a486c36283ab00061ad2008c00f0026003400c8058801b003c0068007002e1b0c029804b014a) (ReplayFast.packedGroup 0 0x8ca800308620002001c0010006001c002804c800f03ac001c001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37741 : (runProg 6 (evenMask 217) (s37741,get4 s37741 0) p37741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h44 h46 h54 h64 h78 h84 h90 h91 h96 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37741 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R (R (R Z7484 u44 44) u108 108) u116 116),(R u1 Z4 1)⟩,⟨Z758,Z4529,Z758,Z758⟩,⟨Z1728,Z5576,Z1728,Z1728⟩,⟨Z2435,(R Z6702 u116 116),Z2435,Z2435⟩⟩,⟨⟨(R Z166 u20 20),Z3754,(R Z7743 u28 28),(R Z166 u20 20)⟩,⟨(R u91 Z961 91),Z4688,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1857,Z5673,Z1857,Z1857⟩,⟨Z2623,Z6895,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z4868,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z5782,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z7112,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4424 u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5278,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2212 u44 44),Z6138,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3261 u125 125),(R (R Z7316 u44 44) u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3608,(R (R Z7563 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z802,Z4565,Z802,Z802⟩,⟨Z1756,(R Z5602 u96 96),Z1756,Z1756⟩,⟨Z2463,Z6766,Z2463,Z2463⟩⟩,⟨⟨Z247,Z3799,(R (R Z7768 u28 28) u116 116),Z247⟩,⟨(R (R u84 Z1022 84) u116 116),Z4772,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,Z5700,Z1902,Z1902⟩,⟨(R Z2664 u116 116),Z6940,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4215,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z4893,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u120 Z2059 120),Z5817,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7163 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4443 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1497 u125 125),Z5312,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6314,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3333,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7646 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4601,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5624 u96 96),Z1788,Z1788⟩,⟨Z2504,(R (R Z6814 u44 44) u108 108),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z308 7),Z3862,(R (R Z7812 u44 44) u108 108),(R u7 Z308 7)⟩,⟨Z1079,Z4820,Z1079,Z1079⟩,⟨Z1951,Z5725,Z1951,Z1951⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6998 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z481,(R Z4370 u96 96),Z481,Z481⟩,⟨(R u26 Z1296 26),(R Z5237 u96 96),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7209,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z651,(R Z4468 u96 96),Z651,Z651⟩,⟨(R u91 Z1590 91),Z5526,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2377 126),Z6446,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R (R Z7394 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R Z7694 u28 28),Z88⟩,⟨(R u84 Z902 84),Z4645,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R u54 Z2567 54),Z6857,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z331 71),Z3967,(R (R (R Z7838 u44 44) u108 108) u116 116),(R u71 Z331 71)⟩,⟨Z1119,Z4841,Z1119,Z1119⟩,⟨(R u7 Z1984 7),Z5755,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2862 117),Z7047,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u91 Z522 91),Z4398,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1385 91),Z5257,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6006,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R (R Z7274 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4493,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2412,Z6602,Z2412,Z2412⟩,⟨Z3451,(R Z7450 u28 28),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R (R Z7518 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z768,Z4536,Z768,Z768⟩,⟨Z1740,(R Z5588 u96 96),Z1740,Z1740⟩,⟨Z2440,Z6725,Z2440,Z2440⟩⟩,⟨⟨(R u84 Z186 84),Z3759,(R Z7749 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z1001 84),Z4702,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5679,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2635,Z6910,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z367 71),Z4197,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z4874,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,Z5791,Z2024,Z2024⟩,⟨(R u121 Z2951 121),(R Z7131 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z575,(R Z4429 u96 96),Z575,Z575⟩,⟨Z1474,Z5284,Z1474,Z1474⟩,⟨Z2233,Z6174,Z2233,Z2233⟩,⟨(R u126 Z3293 126),(R (R Z7328 u44 44) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3612,(R (R Z7595 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R (R Z808 u78 78) u96 96),Z4571,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1760,(R Z5608 u96 96),Z1760,Z1760⟩,⟨(R (R Z2479 u44 44) u64 64),Z6773,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z286,Z3825,(R (R Z7778 u44 44) u108 108),Z286⟩,⟨(R Z1049 u53 53),Z4776,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),Z5709,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,(R Z6949 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z430 65),Z4226,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5222 u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2067,Z5823,Z2067,Z2067⟩,⟨(R u57 Z3021 57),Z7175,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4447 u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5512 u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2321 u61 61),Z6346,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,(R (R Z7379 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,Z7667,(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z4614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1796,(R Z5630 u96 96),Z1796,Z1796⟩,⟨(R u57 Z2509 57),(R (R Z6835 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3868,(R (R Z7819 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u54 Z1089 54),(R Z4826 u96 96),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨Z2843,Z7009,Z2843,Z2843⟩⟩,⟨⟨(R Z490 u90 90),Z4376,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5241 u96 96),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2102 57),Z5954,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7234 u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4477,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1595,Z5532,Z1595,Z1595⟩,⟨(R u126 Z2388 126),Z6522,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z7405,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R (R Z7708 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u90 90),Z4651,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1825,Z5657,Z1825,Z1825⟩,⟨(R u54 Z2579 54),Z6869,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3997 u96 96),(R (R (R Z7849 u44 44) u108 108) u116 116),(R u7 Z335 7)⟩,⟨(R Z1127 u118 118),Z4847,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1992 7),Z5762,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2912 120),Z7062,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u91 Z529 91),Z4404,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1389 91),Z5261,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2171,(R Z6022 u116 116),Z2171,Z2171⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7279 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4506,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5553,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2418,(R Z6622 u116 116),Z2418,Z2418⟩,⟨Z3458,Z7462,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,Z7533,(R u1 Z15 1)⟩,⟨(R u14 Z772 14),Z4551,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1746,(R Z5592 u96 96),Z1746,Z1746⟩,⟨Z2446,(R (R Z6744 u44 44) u108 108),Z2446,Z2446⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3764,(R Z7754 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),Z4706,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1873,Z5685,Z1873,Z1873⟩,⟨Z2655,Z6920,Z2655,Z2655⟩⟩,⟨⟨Z386,(R Z4203 u96 96),Z386,Z386⟩,⟨(R u71 Z1172 71),Z4881,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z5797,Z2041,Z2041⟩,⟨(R u121 Z2956 121),Z7146,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z583,(R Z4434 u96 96),Z583,Z583⟩,⟨Z1479,Z5291,Z1479,Z1479⟩,⟨(R Z2237 u108 108),Z6214,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3317,Z7337,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R (R Z7614 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4586,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z5612 u96 96),Z1764,Z1764⟩,⟨Z2488,(R Z6783 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R Z295 u78 78),Z3837,(R Z7785 u116 116),(R Z295 u78 78)⟩,⟨(R u117 Z1056 117),Z4783,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u54 Z1927 54),Z5715,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u117 Z2761 117),(R (R Z6967 u44 44) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u14 Z441 14),Z4234,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5226,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u120 Z2072 120),Z5831,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3045 121),Z7181,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z637,(R Z4451 u96 96),Z637,Z637⟩,⟨Z1557,(R Z5516 u96 96),Z1557,Z1557⟩,⟨Z2332,(R (R Z6386 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3359,(R (R Z7384 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R Z7676 u116 116),(R u65 Z65 65)⟩,⟨(R u26 Z873 26),Z4622,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1805,(R Z5636 u96 96),Z1805,Z1805⟩,⟨(R u121 Z2542 121),(R Z6843 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3882,(R (R Z7827 u44 44) u108 108),(R u71 Z322 71)⟩,⟨Z1104,(R Z4830 u96 96),Z1104,Z1104⟩,⟨Z1968,Z5738,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7020 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z497,Z4381,Z497,Z497⟩,⟨(R u91 Z1372 91),Z5247,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2119 121),Z5974,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u108 108),(R Z7254 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4482,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1614,Z5536,Z1614,Z1614⟩,⟨Z2402,(R Z6550 u28 28),Z2402,Z2402⟩,⟨Z3434,(R Z7421 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R (R Z7723 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z941 u20 20) u27 27),Z4667,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1834,Z5663,Z1834,Z1834⟩,⟨(R (R Z2608 u116 116) u118 118),Z6873,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z339 7),Z4010,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z4854,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7073,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u91 Z538 91),Z4416,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1393 91),Z5267,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2186 u108 108),Z6070,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3242,(R (R Z7289 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u71 Z740 71),Z4511,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5564,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2426,(R Z6646 u116 116),Z2426,Z2426⟩,⟨Z3500,Z7469,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R (R Z7553 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z776,Z4561,Z776,Z776⟩,⟨Z1752,(R Z5598 u96 96),Z1752,Z1752⟩,⟨Z2451,Z6758,Z2451,Z2451⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3784,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4731,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1894 u53 53),Z5691,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2660 u116 116),(R (R Z6928 u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4210,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),Z4887,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2053 u56 56),Z5806,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z593,(R Z4438 u96 96),Z593,Z593⟩,⟨Z1487,Z5298,Z1487,Z1487⟩,⟨Z2241,Z6230,Z2241,Z2241⟩,⟨Z3322,Z7347,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R (R Z7628 u44 44) u108 108) u116 116),Z35⟩,⟨(R u65 Z840 65),Z4594,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R Z5618 u96 96),Z1770,Z1770⟩,⟨Z2500,(R (R Z6789 u44 44) u108 108),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z302 7),Z3858,Z7797,(R u7 Z302 7)⟩,⟨(R u117 Z1067 117),Z4816,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5719,Z1937,Z1937⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6985,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u26 Z456 26),Z4246,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5233,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u120 Z2076 120),Z5842,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3055 121),Z7187,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4463 u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1569,Z5522,Z1569,Z1569⟩,⟨(R Z2342 u125 125),Z6426,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,(R (R Z7388 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R (R Z7684 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z4631,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1815,(R Z5642 u96 96),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6848,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3923 u96 96),(R Z7832 u116 116),(R u71 Z327 71)⟩,⟨Z1110,(R Z4837 u96 96),Z1110,Z1110⟩,⟨(R Z1975 u118 118),Z5746,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2857 120),(R (R Z7031 u44 44) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z517 u27 27),Z4391,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1376 91),Z5251,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 Z2126 121),(R Z5990 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),(R (R Z7261 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4489,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5543,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2406,Z6574,Z2406,Z2406⟩,⟨Z3443,(R Z7442 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3738,(R Z7735 u28 28),(R Z162 u20 20)⟩,⟨(R u91 (R u84 Z948 84) 91),Z4675,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1844 u44 44),Z5667,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2616,(R (R Z6880 u44 44) u108 108),Z2616,Z2616⟩⟩,⟨⟨(R u7 Z343 7),Z4024,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z4862,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z5774,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7080 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z548,Z4420,Z548,Z548⟩,⟨(R u84 Z1440 84),Z5271,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2200,(R Z6094 u116 116),Z2200,Z2200⟩,⟨Z3257,Z7300,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z748 71),Z4518,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,Z5570,Z1715,Z1715⟩,⟨Z2431,(R Z6682 u116 116),Z2431,Z2431⟩,⟨Z3517,(R (R Z7475 u44 44) u108 108),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R (R Z7485 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u14 Z759 14),Z4531,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1729,Z5579,Z1729,Z1729⟩,⟨Z2437,(R Z6710 u116 116),Z2437,Z2437⟩⟩,⟨⟨(R u84 Z181 84),Z3756,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z4689,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5674,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2632,Z6896,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z364 71),Z4044,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z4869,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z5788,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R (R Z7114 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4426 u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5279,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2226,Z6146,Z2226,Z2226⟩,⟨(R Z3263 u125 125),Z7320,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3609,(R (R Z7584 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4567,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1757,(R Z5603 u96 96),Z1757,Z1757⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6767,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z267 14),Z3800,Z7770,(R u14 Z267 14)⟩,⟨Z1023,Z4773,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z5701,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,(R (R Z6942 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z424 65),Z4218,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),Z4896,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2061,Z5818,Z2061,Z2061⟩,⟨Z3018,(R (R Z7167 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z598 u108 108),(R Z4444 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1498 u125 125),(R Z5509 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6334 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3337,Z7364,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z4602,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z5625 u96 96),Z1790,Z1790⟩,⟨(R Z2505 u108 108),Z6820,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3863,(R (R (R Z7813 u44 44) u108 108) u116 116),(R u7 Z315 7)⟩,⟨(R u54 Z1080 54),Z4821,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1952,Z5726,Z1952,Z1952⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6999 u28 28) u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4371 u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5238 u96 96),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z5856,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R (R Z7211 u44 44) u108 108),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4470,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u91 Z1591 91),Z5527,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2380 126),Z6470,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z7396,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z4646,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1821,Z5654,Z1821,Z1821⟩,⟨(R u54 Z2572 54),(R (R Z6859 u44 44) u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z332 71),Z3993,(R (R Z7839 u44 44) u108 108),(R u71 Z332 71)⟩,⟨(R Z1124 u118 118),Z4842,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1986 7),Z5756,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2863 117),(R (R Z7049 u44 44) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z523,Z4399,Z523,Z523⟩,⟨(R u91 Z1386 91),Z5258,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6010,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7275,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4494,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5550,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,Z6610,Z2413,Z2413⟩,⟨Z3452,(R (R Z7451 u28 28) u116 116),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3551,(R Z7525 u28 28),(R u1 Z12 1)⟩,⟨(R u14 Z769 14),Z4546,(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1741,(R Z5589 u96 96),Z1741,Z1741⟩,⟨Z2441,(R (R Z6727 u44 44) u108 108),Z2441,Z2441⟩⟩,⟨⟨(R u84 Z187 84),Z3760,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z1002 84),Z4703,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5680,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2637,Z6911,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z368 71),Z4199,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z4875,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z577,(R Z4430 u96 96),Z577,Z577⟩,⟨Z1475,Z5285,Z1475,Z1475⟩,⟨Z2234,Z6178,Z2234,Z2234⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7329,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7596 u28 28),(R u65 Z28 65)⟩,⟨(R Z809 u96 96),Z4582,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1761,(R Z5609 u96 96),Z1761,Z1761⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6775 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z289,Z3830,(R Z7780 u116 116),Z289⟩,⟨Z1051,Z4777,Z1051,Z1051⟩,⟨Z1919,Z5710,Z1919,Z1919⟩,⟨(R (R Z2692 u20 20) u56 56),Z6951,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4227,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),Z5223,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2068 120),Z5826,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3029 57),Z7176,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4448 u96 96),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1553,(R Z5513 u96 96),Z1553,Z1553⟩,⟨Z2323,Z6350,Z2323,Z2323⟩,⟨Z3353,Z7380,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R (R Z7669 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z859,Z4615,Z859,Z859⟩,⟨Z1797,(R Z5631 u96 96),Z1797,Z1797⟩,⟨(R u121 Z2535 121),(R Z6840 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3875,Z7820,(R u71 Z319 71)⟩,⟨(R u54 Z1092 54),(R Z4827 u96 96),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1961,Z5733,Z1961,Z1961⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7012 u44 44) u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4377,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u91 Z1368 91),(R Z5242 u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2112 121),Z5962,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7244 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4478,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u91 Z1597 91),Z5533,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u126 Z2391 126),(R Z6538 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,(R (R Z7407 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R (R Z7714 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z4654,Z917,Z917⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R Z2584 u58 58),(R (R Z6870 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R Z3998 u96 96),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u7 Z336 7)⟩,⟨(R Z1128 u118 118),Z4848,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1993 7),Z5763,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2913 120),(R (R Z7064 u44 44) u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u91 Z531 91),Z4413,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1390 91),Z5262,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2180,Z6026,Z2180,Z2180⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7283 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4508,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5554,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2420,Z6634,Z2420,Z2420⟩,⟨Z3489,(R (R Z7464 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R (R Z7535 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u14 Z773 14),Z4554,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1749,(R Z5593 u96 96),Z1749,Z1749⟩,⟨Z2448,Z6749,Z2448,Z2448⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3775,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z4707,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,Z5686,Z1876,Z1876⟩,⟨Z2656,(R Z6922 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z387,Z4205,Z387,Z387⟩,⟨(R u71 Z1174 71),Z4882,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2045,Z5800,Z2045,Z2045⟩,⟨(R u121 Z2957 121),Z7147,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z584,(R Z4435 u96 96),Z584,Z584⟩,⟨Z1481,Z5292,Z1481,Z1481⟩,⟨(R Z2238 u108 108),(R (R Z6218 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,(R (R Z7339 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R (R Z7619 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4587,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5615 u96 96),Z1765,Z1765⟩,⟨Z2489,Z6786,Z2489,Z2489⟩⟩,⟨⟨Z296,Z3840,(R (R Z7787 u44 44) u108 108),Z296⟩,⟨(R u117 Z1058 117),(R Z4813 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,Z5716,Z1928,Z1928⟩,⟨(R u117 Z2764 117),Z6976,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4235,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5227,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u120 Z2073 120),Z5837,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3046 121),Z7182,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,(R Z4452 u96 96),Z638,Z638⟩,⟨Z1562,(R Z5519 u96 96),Z1562,Z1562⟩,⟨Z2334,(R Z6394 u116 116),Z2334,Z2334⟩,⟨Z3372,Z7385,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R (R Z7678 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u26 Z881 26),Z4624,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1808,(R Z5637 u96 96),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3883,(R (R (R Z7828 u44 44) u108 108) u116 116),(R u71 Z324 71)⟩,⟨Z1105,(R Z4832 u96 96),Z1105,Z1105⟩,⟨(R Z1971 u118 118),Z5741,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7021,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z500,Z4383,Z500,Z500⟩,⟨(R u91 Z1373 91),Z5248,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7255 u28 28) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4485,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5537,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2403,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2403,Z2403⟩,⟨Z3437,Z7428,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R (R Z7727 u44 44) u108 108),Z141⟩,⟨(R (R Z942 u20 20) u27 27),Z4668,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1837,Z5664,Z1837,Z1837⟩,⟨(R Z2611 u118 118),(R (R Z6874 u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4012,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z4857,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1998,Z5769,Z1998,Z1998⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7076,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z541,Z4417,Z541,Z541⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5268,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2187,Z6074,Z2187,Z2187⟩,⟨Z3246,Z7294,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z742 71),Z4512,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5565,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2428,Z6650,Z2428,Z2428⟩,⟨Z3501,(R (R Z7470 u44 44) u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R (R Z7557 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z777,Z4562,Z777,Z777⟩,⟨Z1753,(R Z5599 u96 96),Z1753,Z1753⟩,⟨Z2452,(R (R Z6760 u44 44) u108 108),Z2452,Z2452⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3786,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4732,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1897 u53 53),Z5692,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2661 u116 116),Z6931,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4211,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4888,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2054 u56 56),Z5809,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7158,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4439 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1490,Z5301,Z1490,Z1490⟩,⟨Z2295,(R (R Z6278 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3323,(R (R Z7349 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R (R Z7629 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z4597,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5619 u96 96),Z1773,Z1773⟩,⟨(R Z2501 u108 108),(R Z6791 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R (R Z7799 u44 44) u108 108),(R u7 Z304 7)⟩,⟨Z1070,Z4817,Z1070,Z1070⟩,⟨(R u54 Z1940 54),Z5720,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6988 u44 44) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4247,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5234,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2078,Z5845,Z2078,Z2078⟩,⟨(R u121 Z3056 121),(R Z7192 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4464 u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1574 u27 27),Z5523,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2344 u125 125),Z6430,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z7391,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R Z7690 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),Z4642,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1816,(R Z5645 u96 96),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6850,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3939,(R (R Z7833 u44 44) u108 108),(R u71 Z328 71)⟩,⟨Z1113,Z4838,Z1113,Z1113⟩,⟨(R Z1976 u118 118),Z5752,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2858 120),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z518 u27 27),Z4394,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1377 91),Z5252,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 Z2128 121),Z5994,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z7262,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4490,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5544,Z1659,Z1659⟩,⟨Z2407,(R (R Z6586 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3445,(R Z7446 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z163,Z3739,(R (R (R Z7737 u28 28) u44 44) u108 108),Z163⟩,⟨(R u91 (R u84 Z952 84) 91),Z4676,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1845,Z5670,Z1845,Z1845⟩,⟨Z2619,Z6886,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z344 7),Z4026,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z4863,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z5777,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z7089,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R Z4421 u96 96),Z551,Z551⟩,⟨Z1447,Z5275,Z1447,Z1447⟩,⟨Z2204,Z6102,Z2204,Z2204⟩,⟨(R Z3258 u125 125),Z7301,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z749 71),Z4519,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5571,Z1723,Z1723⟩,⟨Z2432,(R (R Z6690 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3519,(R Z7477 u116 116),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z7506,(R u1 Z6 1)⟩,⟨(R u14 Z761 14),Z4532,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨Z2438,Z6716,Z2438,Z2438⟩⟩,⟨⟨(R u84 Z183 84),Z3757,(R (R Z7746 u28 28) u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z998 84),Z4691,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1866 u108 108),Z5675,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2633,(R (R Z6897 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z365 71),Z4046,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z4870,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z5789,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7124 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z573,(R Z4427 u96 96),Z573,Z573⟩,⟨(R (R Z1471 u30 30) u61 61),Z5280,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2230,(R (R Z6154 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u126 Z3291 126),Z7324,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,(R Z7590 u28 28),(R u65 Z25 65)⟩,⟨(R Z806 u78 78),Z4568,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1758,(R Z5606 u96 96),Z1758,Z1758⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6770,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3823,(R (R Z7772 u44 44) u108 108),Z270⟩,⟨Z1044,Z4774,Z1044,Z1044⟩,⟨(R u117 Z1905 117),Z5707,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2669,Z6943,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z427 65),Z4221,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4897,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2062 120),Z5821,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3019 57),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z599,(R Z4445 u96 96),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5510 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6338,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,(R (R Z7366 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7654,(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z4603,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z5626 u96 96),Z1791,Z1791⟩,⟨(R Z2506 u108 108),Z6823,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),Z3864,(R (R Z7814 u44 44) u108 108),(R u7 Z316 7)⟩,⟨Z1082,Z4824,Z1082,Z1082⟩,⟨Z1954,Z5730,Z1954,Z1954⟩,⟨Z2825,Z7003,Z2825,Z2825⟩⟩,⟨⟨(R Z488 u78 78),(R Z4372 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5239 u96 96),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z5862,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,(R (R Z7223 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z654 14),Z4474,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u91 Z1592 91),Z5530,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2382 126),(R (R Z6478 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R Z7401 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,Z7699,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),Z4649,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1822,Z5655,Z1822,Z1822⟩,⟨(R u54 Z2573 54),Z6863,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z333 71),Z3995,(R (R (R Z7844 u44 44) u108 108) u116 116),(R u71 Z333 71)⟩,⟨(R Z1125 u118 118),Z4843,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1987 7),Z5759,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2864 117),Z7053,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u91 Z525 91),Z4400,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1387 91),Z5259,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6014 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3211,(R Z7276 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),Z4495,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5551,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,(R (R Z6614 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3454,Z7455,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,(R Z7526 u28 28),(R u1 Z13 1)⟩,⟨(R u14 Z770 14),Z4547,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1743,(R Z5590 u96 96),Z1743,Z1743⟩,⟨Z2443,(R Z6738 u28 28),Z2443,Z2443⟩⟩,⟨⟨Z189,Z3762,(R (R Z7752 u28 28) u116 116),Z189⟩,⟨(R u84 Z1004 84),Z4704,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5681,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2651,(R (R Z6913 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z369 71),Z4200,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z4876,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2032,Z5795,Z2032,Z2032⟩,⟨(R u121 Z2953 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z578,(R Z4431 u96 96),Z578,Z578⟩,⟨Z1476,Z5286,Z1476,Z1476⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨(R u126 Z3302 126),Z7332,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R (R Z7601 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4583,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1762,(R Z5610 u96 96),Z1762,Z1762⟩,⟨Z2482,Z6778,Z2482,Z2482⟩⟩,⟨⟨Z292,Z3833,Z7782,Z292⟩,⟨(R u117 Z1053 117),Z4778,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z5711,Z1924,Z1924⟩,⟨(R u117 Z2757 117),Z6953,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z436,Z4231,Z436,Z436⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5224,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u120 Z2070 120),Z5827,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3030 57),(R Z7178 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4449 u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1555,(R Z5514 u96 96),Z1555,Z1555⟩,⟨Z2325,Z6374,Z2325,Z2325⟩,⟨Z3355,Z7382,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,Z7673,(R u65 Z63 65)⟩,⟨Z864,Z4618,Z864,Z864⟩,⟨Z1799,(R Z5632 u96 96),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6841 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3880,(R Z7821 u116 116),(R u71 Z320 71)⟩,⟨(R u54 Z1095 54),(R Z4828 u96 96),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1963,Z5736,Z1963,Z1963⟩,⟨(R (R Z2849 u53 53) u56 56),Z7016,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4379,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u91 Z1369 91),(R Z5245 u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2115 121),Z5966,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7251 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4479,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u91 Z1598 91),Z5534,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2396 u78 78),(R Z6542 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,(R Z7716 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z938 u20 20) u27 27),Z4655,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1830,Z5661,Z1830,Z1830⟩,⟨Z2596,Z6871,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z337 7),Z4002,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z4849,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5766,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2914 120),Z7070,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z532,Z4414,Z532,Z532⟩,⟨(R u91 Z1391 91),Z5263,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2183 u108 108),Z6058,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7287 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4509,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,(R (R Z6638 u44 44) u108 108),Z2423,Z2423⟩,⟨Z3491,(R Z7466 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R (R Z7548 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u14 Z774 14),Z4559,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1750,(R Z5596 u96 96),Z1750,Z1750⟩,⟨Z2449,(R Z6754 u28 28),Z2449,Z2449⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),Z4708,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1882,Z5687,Z1882,Z1882⟩,⟨Z2658,Z6925,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),Z4206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z4883,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z5802,Z2048,Z2048⟩,⟨(R u121 Z2961 121),(R (R Z7148 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z586,(R Z4436 u96 96),Z586,Z586⟩,⟨Z1484,Z5296,Z1484,Z1484⟩,⟨(R Z2239 u108 108),Z6222,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,(R Z7343 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,(R (R Z7623 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),Z4590,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,(R Z5616 u96 96),Z1767,Z1767⟩,⟨Z2490,Z6787,Z2490,Z2490⟩⟩,⟨⟨(R Z297 u78 78),Z3841,(R (R Z7791 u44 44) u108 108),(R Z297 u78 78)⟩,⟨(R u117 Z1062 117),Z4814,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z5717,Z1931,Z1931⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6978 u44 44) u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4236,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5228,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2074,Z5838,Z2074,Z2074⟩,⟨(R u121 Z3047 121),(R (R Z7184 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z641,(R Z4461 u96 96),Z641,Z641⟩,⟨Z1563,(R Z5520 u96 96),Z1563,Z1563⟩,⟨Z2336,Z6398,Z2336,Z2336⟩,⟨Z3373,(R Z7386 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R (R Z7682 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u26 Z882 26),Z4627,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1813,(R Z5638 u96 96),Z1813,Z1813⟩,⟨(R u121 Z2547 121),(R Z6845 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3885,(R (R Z7829 u44 44) u108 108),(R u71 Z325 71)⟩,⟨Z1107,(R Z4833 u96 96),Z1107,Z1107⟩,⟨(R Z1973 u118 118),Z5742,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z7023 u44 44) u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z514 u27 27),Z4386,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1374 91),Z5249,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7258,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z705,Z4486,Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5540,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R Z6558 u28 28),Z2404,Z2404⟩,⟨Z3439,(R (R Z7430 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z156,Z3735,(R (R (R Z7728 u44 44) u108 108) u116 116),Z156⟩,⟨(R u91 (R u84 Z945 84) 91),Z4670,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1839 u44 44),Z5665,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6878 u44 44) u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z341 7),Z4014,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z4858,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7078 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z546,Z4418,Z546,Z546⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5269,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R Z2188 u108 108),Z6082,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3247,Z7295,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z745 71),Z4515,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z5566,Z1706,Z1706⟩,⟨Z2429,(R (R Z6658 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3503,(R Z7472 u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R (R Z7561 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z778,Z4563,Z778,Z778⟩,⟨Z1754,(R Z5600 u96 96),Z1754,Z1754⟩,⟨Z2453,Z6764,Z2453,Z2453⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3787,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4770,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1899,Z5696,Z1899,Z1899⟩,⟨(R Z2662 u116 116),(R Z6936 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4212,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u56 56),Z4889,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2055 u56 56),Z5810,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7159 u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4440 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1495 u125 125),Z5302,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,Z6294,Z2310,Z2310⟩,⟨Z3325,(R Z7353 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7637,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z4598,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,(R Z5620 u96 96),Z1779,Z1779⟩,⟨(R Z2502 u108 108),Z6800,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z305 7),Z3860,Z7802,(R u7 Z305 7)⟩,⟨Z1076,Z4818,Z1076,Z1076⟩,⟨(R u54 Z1943 54),Z5723,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6995 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4248,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u121 Z1279 121),(R Z5235 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7196,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4466 u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1578 u27 27),Z5524,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2345 u125 125),(R (R Z6434 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,(R (R Z7392 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R Z7691 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z4643,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1817,(R Z5646 u96 96),Z1817,Z1817⟩,⟨Z2560,(R (R Z6852 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z329 71),Z3947,Z7834,(R u71 Z329 71)⟩,⟨Z1114,Z4839,Z1114,Z1114⟩,⟨Z1977,Z5753,Z1977,Z1977⟩,⟨(R u120 Z2859 120),(R (R Z7033 u44 44) u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z519 u27 27),Z4396,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1379 91),Z5253,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z7265,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4491,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5545,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2409,Z6590,Z2409,Z2409⟩,⟨Z3446,(R Z7447 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3741,(R (R Z7739 u28 28) u116 116),(R Z164 u20 20)⟩,⟨(R u91 Z954 91),Z4686,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1848,Z5671,Z1848,Z1848⟩,⟨Z2620,(R Z6891 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z361 71),Z4030,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z4866,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5778,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R (R Z7091 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z557,(R Z4422 u96 96),Z557,Z557⟩,⟨Z1461,Z5276,Z1461,Z1461⟩,⟨Z2207,Z6114,Z2207,Z2207⟩,⟨(R Z3259 u125 125),(R (R Z7303 u44 44) u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z751 71),Z4523,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z5572,Z1724,Z1724⟩,⟨Z2433,(R (R (R Z6694 u44 44) u108 108) u116 116),Z2433,Z2433⟩,⟨Z3521,(R (R Z7479 u44 44) u108 108),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R (R Z7508 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u14 Z762 14),Z4535,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1739,(R Z5587 u96 96),Z1739,Z1739⟩,⟨Z2439,Z6717,Z2439,Z2439⟩⟩,⟨⟨(R u84 Z184 84),Z3758,(R Z7748 u28 28),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),Z4692,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1867 u116 116),Z5678,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2634,Z6901,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z366 71),Z4047,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z4871,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z5790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),(R Z7130 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z574,(R Z4428 u96 96),Z574,Z574⟩,⟨(R (R Z1472 u30 30) u61 61),Z5283,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2232,(R Z6162 u116 116),Z2232,Z2232⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7327,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,(R Z7594 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z807 u78 78) u96 96),Z4570,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1759,(R Z5607 u96 96),Z1759,Z1759⟩,⟨(R (R Z2478 u46 46) u64 64),Z6772,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z285,Z3824,Z7776,Z285⟩,⟨(R Z1046 u53 53),Z4775,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),Z5708,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2674,Z6947,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z428 65),Z4223,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),Z4903,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u120 Z2064 120),Z5822,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3020 57),(R (R Z7169 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4446 u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u126 Z1535 126),(R Z5511 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6342 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7367,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R (R Z7656 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z4604,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,(R Z5627 u96 96),Z1793,Z1793⟩,⟨Z2507,(R (R Z6825 u44 44) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z317 7),Z3866,Z7818,(R u7 Z317 7)⟩,⟨Z1088,Z4825,Z1088,Z1088⟩,⟨Z1955,Z5731,Z1955,Z1955⟩,⟨Z2842,(R (R Z7005 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4375,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5240 u96 96),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2100 57),Z5868,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7232,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4476,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1594,Z5531,Z1594,Z1594⟩,⟨(R u126 Z2386 126),(R (R Z6518 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z7404,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R (R Z7701 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z4650,Z909,Z909⟩,⟨Z1824,Z5656,Z1824,Z1824⟩,⟨Z2576,(R (R Z6865 u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨Z334,Z3996,(R (R Z7845 u44 44) u108 108),Z334⟩,⟨(R Z1126 u118 118),Z4844,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1990 7),Z5761,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2865 117),(R Z7058 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z526,Z4403,Z526,Z526⟩,⟨(R u91 Z1388 91),Z5260,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6018,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z7278,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),Z4496,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5552,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2417,Z6618,Z2417,Z2417⟩,⟨Z3456,(R (R Z7457 u44 44) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u1 Z14 1)⟩,⟨(R u14 Z771 14),Z4548,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1744,(R Z5591 u96 96),Z1744,Z1744⟩,⟨Z2444,Z6742,Z2444,Z2444⟩⟩,⟨⟨Z194,Z3763,(R Z7753 u28 28),Z194⟩,⟨(R u84 Z1007 84),Z4705,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,Z5682,Z1871,Z1871⟩,⟨Z2652,Z6919,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z370 71),(R Z4201 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z4877,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,Z5796,Z2035,Z2035⟩,⟨(R u121 Z2955 121),(R (R Z7141 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z580,(R Z4432 u96 96),Z580,Z580⟩,⟨Z1478,Z5290,Z1478,Z1478⟩,⟨(R Z2236 u108 108),Z6206,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7333 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7602,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4584,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z5611 u96 96),Z1763,Z1763⟩,⟨Z2484,Z6779,Z2484,Z2484⟩⟩,⟨⟨(R Z294 u78 78),Z3835,(R (R Z7783 u44 44) u108 108),(R Z294 u78 78)⟩,⟨Z1054,Z4782,Z1054,Z1054⟩,⟨Z1925,Z5712,Z1925,Z1925⟩,⟨(R u117 Z2758 117),(R (R Z6955 u44 44) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z440,Z4232,Z440,Z440⟩,⟨Z1235,Z5225,Z1235,Z1235⟩,⟨Z2071,Z5830,Z2071,Z2071⟩,⟨(R u57 Z3032 57),Z7179,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,(R Z4450 u96 96),Z625,Z625⟩,⟨Z1556,(R Z5515 u96 96),Z1556,Z1556⟩,⟨Z2330,Z6378,Z2330,Z2330⟩,⟨Z3357,Z7383,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R (R Z7674 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u26 Z869 26),Z4619,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1802,(R Z5633 u96 96),Z1802,Z1802⟩,⟨(R u121 Z2541 121),(R Z6842 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3881,(R (R Z7823 u44 44) u108 108),(R u71 Z321 71)⟩,⟨Z1103,(R Z4829 u96 96),Z1103,Z1103⟩,⟨Z1965,Z5737,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z7018 u44 44) u108 108),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z493,Z4380,Z493,Z493⟩,⟨(R u91 Z1370 91),(R Z5246 u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2117 121),Z5970,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4480,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R Z1603 u96 96),Z5535,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2401,(R Z6546 u28 28),Z2401,Z2401⟩,⟨Z3433,(R (R Z7419 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R (R Z7719 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),Z4666,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z5662,Z1831,Z1831⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6872 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z338 7),Z4006,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z4853,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5767,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2924 120),(R Z7072 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u91 Z535 91),Z4415,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1392 91),Z5266,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2185 u108 108),(R Z6062 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7288 u44 44) u108 108) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4510,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5560,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2424,Z6642,Z2424,Z2424⟩,⟨Z3498,Z7468,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7550 u116 116),(R u1 Z18 1)⟩,⟨Z775,Z4560,Z775,Z775⟩,⟨Z1751,(R Z5597 u96 96),Z1751,Z1751⟩,⟨Z2450,Z6757,Z2450,Z2450⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3782,(R (R Z7761 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),Z4730,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,Z5688,Z1893,Z1893⟩,⟨Z2659,Z6926,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z4208,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z4884,Z1182,Z1182⟩,⟨Z2052,Z5805,Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R Z7150 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z589,(R Z4437 u96 96),Z589,Z589⟩,⟨Z1485,Z5297,Z1485,Z1485⟩,⟨(R Z2240 u108 108),(R Z6226 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3321,Z7346,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7627 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u1 Z827 1),Z4592,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,(R Z5617 u96 96),Z1768,Z1768⟩,⟨Z2495,Z6788,Z2495,Z2495⟩⟩,⟨⟨(R Z298 u78 78),Z3854,(R (R (R Z7792 u44 44) u108 108) u116 116),(R Z298 u78 78)⟩,⟨(R u117 Z1064 117),Z4815,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u54 Z1934 54),Z5718,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6980 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u14 Z453 14),Z4245,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5229,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2075 120),Z5841,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7185,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z644,(R Z4462 u96 96),Z644,Z644⟩,⟨Z1568,Z5521,Z1568,Z1568⟩,⟨Z2339,Z6422,Z2339,Z2339⟩,⟨Z3375,Z7387,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R (R (R Z7683 u44 44) u108 108) u116 116),(R u65 Z68 65)⟩,⟨(R u26 Z884 26),Z4628,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1814,(R Z5641 u96 96),Z1814,Z1814⟩,⟨(R u121 Z2548 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3886,(R Z7830 u116 116),(R u71 Z326 71)⟩,⟨Z1108,(R Z4836 u96 96),Z1108,Z1108⟩,⟨(R Z1974 u118 118),Z5745,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2856 120),(R (R Z7027 u44 44) u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z515,Z4387,Z515,Z515⟩,⟨(R u91 Z1375 91),Z5250,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2125 121),Z5986,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),Z7259,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4487,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5541,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2405,(R (R Z6562 u28 28) u116 116),Z2405,Z2405⟩,⟨Z3441,(R (R Z7440 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z159,Z3737,(R (R Z7729 u44 44) u108 108),Z159⟩,⟨(R u84 Z947 84),Z4674,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1842 u44 44),Z5666,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2613,(R (R (R Z6879 u44 44) u108 108) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z4022,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z4860,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5773,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7079,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z547,Z4419,Z547,Z547⟩,⟨(R u91 Z1430 91),Z5270,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2189,(R (R Z6086 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3256,(R Z7297 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z746 71),Z4516,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨Z2430,(R (R Z6674 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3505,Z7474,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R (R (R Z7562 u44 44) u108 108) u116 116),(R u65 Z22 65)⟩,⟨Z791,Z4564,Z791,Z791⟩,⟨Z1755,(R Z5601 u96 96),Z1755,Z1755⟩,⟨Z2454,Z6765,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3789,(R (R Z7766 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4771 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u117 Z1900 117),Z5697,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2663 u116 116),Z6939,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4213,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4892,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2058,Z5816,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7161 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4442 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1496 u125 125),Z5305,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2313,Z6298,Z2313,Z2313⟩,⟨Z3326,(R Z7356 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R (R Z7639 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z4599,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R Z5623 u96 96),Z1787,Z1787⟩,⟨(R Z2503 u108 108),(R (R Z6802 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z306 7),Z3861,(R (R Z7808 u44 44) u108 108),(R u7 Z306 7)⟩,⟨Z1077,Z4819,Z1077,Z1077⟩,⟨(R Z1946 u46 46),Z5724,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z470,Z4249,Z470,Z470⟩,⟨(R u121 Z1280 121),(R Z5236 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5852,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R (R Z7198 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4467 u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1579 u27 27),Z5525,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2346 u125 125),(R Z6442 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,(R (R (R Z7393 u44 44) u108 108) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z87,Z3691,(R (R (R Z7693 u28 28) u44 44) u108 108),Z87⟩,⟨Z897,Z4644,Z897,Z897⟩,⟨Z1818,(R Z5652 u96 96),Z1818,Z1818⟩,⟨(R u54 Z2561 54),Z6853,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z330 71),Z3955,(R (R Z7837 u44 44) u108 108),(R u71 Z330 71)⟩,⟨Z1116,Z4840,Z1116,Z1116⟩,⟨(R u7 Z1981 7),Z5754,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2860 120),(R Z7043 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z520,Z4397,Z520,Z520⟩,⟨(R u91 Z1381 91),Z5256,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6002,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z7272,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4492,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5546,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2411,(R Z6594 u116 116),Z2411,Z2411⟩,⟨Z3447,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3753,(R Z7741 u28 28),(R Z165 u20 20)⟩,⟨(R u91 Z958 91),Z4687,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1851,Z5672,Z1851,Z1851⟩,⟨Z2621,Z6893,Z2621,Z2621⟩⟩,⟨⟨(R u71 Z362 71),Z4031,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z4867,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z5781,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R (R Z7103 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4423 u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1464,Z5277,Z1464,Z1464⟩,⟨(R Z2210 u44 44),Z6126,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3260 u125 125),Z7304,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z754,Z4527,Z754,Z754⟩,⟨Z1726,Z5575,Z1726,Z1726⟩,⟨Z2434,(R (R Z6698 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3524,(R (R Z7483 u44 44) u108 108),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37741 ok37741)
