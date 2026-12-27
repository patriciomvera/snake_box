import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s24395 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080989264223535204) (lf 155653) (lf 155653)) (node (lf 10994466657705893576714) (lf 900818887292551220) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716465226540187664) (lf 7231790286609372577804) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3244301)) (node (node (lf 1695889) (lf 981894675969933336) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 9150566945342316298294) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008928926708908190) (lf 828753601236353050) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211591)) (node (node (lf 120407060603027) (lf 85770363158556) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523358255) (lf 1026926274868330560) (lf 8523358255) (lf 8523358255)) (node (lf 9076870068535266164902) (lf 127555698294832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 98965375057944)) (node (node (lf 1008911880453079184) (lf 7379562415175108132908) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 126457663258823) (lf 9150612001129799385178) (lf 126457663258823) (lf 126457663258823)) (lf 2023651) (lf 1026920777309929483))) (node (node (node (lf 872488965) (lf 85765799510040) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 8855419039062914973748) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839151171) (lf 7305631306099873546252) (lf 5839151171) (lf 5839151171)) (lf 3195163)) (node (node (lf 3288604689) (lf 1080987063388209176) (lf 3288604689) (lf 3288604689)) (node (lf 819754100241744018) (lf 981890277923356730) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1859683) (lf 828759099197227040) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 88521223397517) (lf 1008892084881113116) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620096835744) (lf 1026926276613275712) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16712081641) (lf 130857454469230) (lf 16712081641) (lf 16712081641)) (lf 1026906486276390940)) (node (node (lf 55528894275619) (lf 1026915279752052780) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077641) (lf 1117024657439916144) (lf 15638077641) (lf 15638077641)) (lf 7986798647) (lf 125353654517818))) (node (node (node (lf 319495) (lf 900818886352863256) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 864791188308705334) (lf 3288719399) (lf 3288719399)) (node (lf 2040009) (lf 127555697999884) (lf 2040009) (lf 2040009)) (lf 3260715)) (node (node (lf 1269907) (lf 8855211860285916020764) (lf 1269907) (lf 1269907)) (node (lf 828761849185206420) (lf 123151745466426) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1603336999258325028) (lf 1044931881579446308) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079)) (node (node (lf 270367) (lf 1026906485403975708) (lf 270367) (lf 270367)) (node (lf 8338874188302428700867) (lf 8412724213885960978504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826438291535) (lf 1008900880973791243)) (node (node (lf 99517413499013) (lf 1035922480751755308) (lf 99517413499013) (lf 99517413499013)) (node (lf 13960298692) (lf 127554086502408) (lf 13960298692) (lf 13960298692)) (lf 1153058410315186360) (lf 1035933474257108999))) (node (node (node (lf 80999653353768227677749252) (lf 105557411708952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446959) (lf 8855301946572114755638) (lf 62126769446959) (lf 62126769446959)) (node (lf 191321466421276) (lf 828753600833699860) (lf 191321466421276) (lf 191321466421276)) (lf 3440955)) (node (node (lf 810733704834072708) (lf 8043600157037493141532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711688377) (lf 1117018059967332410) (lf 16711688377) (lf 16711688377)) (node (lf 131407277777123) (lf 1071957877524906022) (lf 131407277777123) (lf 131407277777123)) (lf 3375481)) (node (node (lf 53330676293657) (lf 8264961094718503436332) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571875973) (lf 1035951066443415638) (lf 125907571875973) (lf 125907571875973)) (lf 141303419363537) (lf 1008905279020367879)) (node (node (lf 15637733541) (lf 981883680853540916) (lf 15637733541) (lf 15637733541)) (node (lf 14027448523) (lf 122058139484168) (lf 14027448523) (lf 14027448523)) (lf 3227907) (lf 131948912230411)))) (node (node (node (node (lf 286739) (lf 125352782102539) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 8855337974269622157364) (lf 11745452195) (lf 11745452195)) (node (lf 16174948559) (lf 8191020978444014092300) (lf 16174948559) (lf 16174948559)) (lf 3211535)) (node (node (lf 1433759) (lf 109959619084312) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 9150593966940080570422) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338129) (lf 8191147086930162090010) (lf 6510338129) (lf 6510338129)) (lf 3457353)) (node (node (lf 981870491076804746) (lf 8265006121918684200988) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8523309087) (lf 8265123235300205346880) (lf 8523309087) (lf 8523309087)) (node (lf 15638257893) (lf 1071964475802632260) (lf 15638257893) (lf 15638257893)) (lf 109955994812427)) (node (node (lf 2886000675) (lf 8412580083304722071596) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 1080983765792981082) (lf 40136939708425) (lf 40136939708425)) (lf 1859763) (lf 100064014286859))) (node (node (node (lf 1409392645) (lf 1035913683047514136) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 8486511179185817124916) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569923) (lf 8191102043237306908684) (lf 14698569923) (lf 14698569923)) (lf 3326235)) (node (node (lf 11879456909) (lf 1117018059967332376) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856916) (lf 1080969471201902650) (lf 169328347856916) (lf 169328347856916)) (node (lf 15504023779) (lf 936849888300892192) (lf 15504023779) (lf 15504023779)) (lf 3490139)) (node (node (lf 103914386186381) (lf 8412697168098940895260) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294659) (lf 1116998269160849472) (lf 4765294659) (lf 4765294659)) (node (lf 16040878251) (lf 1044946177512521798) (lf 16040878251) (lf 16040878251)) (lf 85770362912779)) (node (node (lf 55528894275589) (lf 8412697176895033917484) (lf 55528894275589) (lf 55528894275589)) (node (lf 1486230763019452426) (lf 738667307118723080) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 16577781943) (lf 136347495383051))) (node (node (node (lf 9740205138888510980100) (lf 1026919677798285336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 385067) (lf 1008906378532044854) (lf 385067) (lf 385067)) (node (lf 6107586587) (lf 8191291194421656813580) (lf 6107586587) (lf 6107586587)) (lf 3457325)) (node (node (lf 1220629) (lf 7084360458003596869660) (lf 1220629) (lf 1220629)) (node (lf 12416639143) (lf 1008926169741606970) (lf 12416639143) (lf 12416639143)) (node (lf 128108474425509) (lf 7674737337554715590692) (lf 128108474425509) (lf 128108474425509)) (lf 3285391)) (node (node (lf 778271) (lf 810742494819418156) (lf 778271) (lf 778271)) (node (lf 1459221259681832964) (lf 8855464086054305038408) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16175194319) (lf 1116987273641295883)) (node (node (lf 10846928735012479320070) (lf 7084369478396991160372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13960249484) (lf 127554354970632) (lf 13960249484) (lf 13960249484)) (lf 1720444884563640414) (lf 1116998270033264704))) (node (node (node (lf 10537279629) (lf 123151745237016) (lf 10537279629) (lf 10537279629)) (node (lf 11215908654132681342992) (lf 8043681236124437119030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701911) (lf 936849887495585812) (lf 69825498701911) (lf 69825498701911)) (lf 3244351)) (node (node (lf 1491102) (lf 8855256896282189807644) (lf 1491102) (lf 1491102)) (node (lf 12953559221) (lf 1117024657037197370) (lf 12953559221) (lf 12953559221)) (node (lf 131407277777095) (lf 1044946175365038118) (lf 131407277777095) (lf 131407277777095)) (lf 3473785)) (node (node (lf 87046201075363972919787536) (lf 9150404810258172526636) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369543813) (lf 1080989262411497558) (lf 15369543813) (lf 15369543813)) (lf 141303419117745) (lf 1035926877187244043)) (node (node (lf 12416589989) (lf 1080962874132086836) (lf 12416589989) (lf 12416589989)) (node (lf 13893198023) (lf 127556636950536) (lf 13893198023) (lf 13893198023)) (lf 3318163) (lf 1035947767908483083)))) (node (node (node (node (lf 1335429) (lf 126452293746699) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 1008905279020646452) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399313) (lf 828747003226963980) (lf 14027399313) (lf 14027399313)) (lf 3326223)) (node (node (lf 1187857) (lf 136347495612440) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 1026920779055136822) (lf 3557187619) (lf 3557187619)) (node (lf 17248821471) (lf 999900282681540634) (lf 17248821471) (lf 17248821471)) (lf 3244363)) (node (node (lf 18143888236557) (lf 9150449837458353291292) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 9150566950839874437184) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 127556637884486) (lf 136904835915977) (lf 136904835915977)) (lf 85765799510023)) (node (node (lf 12013838499) (lf 864785694911365164) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 1026943868799320160) (lf 114912455614661) (lf 114912455614661)) (lf 8523817079) (lf 109960491499578))) (node (node (node (lf 10000375941) (lf 94561892663320) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 8855464075059188760628) (lf 103915460010125) (lf 103915460010125)) (node (lf 1613973) (lf 1044928581433901068) (lf 1613973) (lf 1613973)) (lf 3277089)) (node (node (lf 14027202705) (lf 774704901707366428) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995749) (lf 981894675969933370) (lf 103915996995749) (lf 103915996995749)) (node (lf 1892579) (lf 1044942876427452448) (lf 1892579) (lf 1892579)) (lf 3318163)) (node (node (lf 103914386137229) (lf 981870489130188828) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 1035937872303800392) (lf 13624713411) (lf 13624713411)) (node (lf 15973761194) (lf 1071984267951456326) (lf 15973761194) (lf 15973761194)) (lf 94561892663303)) (node (node (lf 99517413499043) (lf 981879285223211052) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698504387) (lf 693635708220506120) (lf 14698504387) (lf 14698504387)) (lf 25233924214) (lf 900825487919087680))) (node (node (node (lf 221195) (lf 98964502642712) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1116992771199549494) (lf 11879702699) (lf 11879702699)) (node (lf 120410684874907) (lf 828747003763834900) (lf 120410684874907) (lf 120410684874907)) (lf 3244337)) (node (node (lf 10182728842672787832836) (lf 8264952078723155656732) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288719541) (lf 119855223881786) (lf 106115288719541) (lf 106115288719541)) (node (lf 127558718603428) (lf 1044928583178731558) (lf 127558718603428) (lf 127558718603428)) (lf 3441009)) (node (node (lf 1302683) (lf 8264952087519248678956) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 1080973870188331080) (lf 1614019) (lf 1614019)) (lf 1080995317645164718) (lf 819754091852234763)) (node (node (lf 15503515811) (lf 8412535051706494795828) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 936839987327189000) (lf 6376005711) (lf 6376005711)) (lf 17248952545) (lf 109960491614280))) (node (node (node (lf 11611119757) (lf 136347495383064) (lf 11611119757) (lf 11611119757)) (node (lf 132503030849709) (lf 9150485880549023481910) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451415) (lf 1044943975133790228) (lf 69825364451415) (lf 69825364451415)) (lf 3408193)) (node (node (lf 153933775577096) (lf 900805692213379100) (lf 153933775577096) (lf 153933775577096)) (node (lf 12685058205) (lf 8265042170506912530496) (lf 12685058205) (lf 12685058205)) (node (lf 131407143526599) (lf 891813892698193962) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 123708011454623) (lf 94563771826220) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630151028807) (lf 136347898544214) (lf 56630151028807) (lf 56630151028807)) (lf 1153054011731607728) (lf 98964502642695)) (node (node (lf 101166882275492) (lf 864790090273521716) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040714439) (lf 130857453862920) (lf 16040714439) (lf 16040714439)) (lf 3383707) (lf 1117012563684425818)))) (node (node (node (node (lf 1597587) (lf 136348771008632) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458380) (lf 98964502921268) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132506252353681) (lf 8191048000041778364428) (lf 132506252353681) (lf 132506252353681)) (lf 3277077)) (node (node (lf 5435957261) (lf 1035947767908483096) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1080963974583681078) (lf 12148170915) (lf 12148170915)) (node (lf 15101206689) (lf 1044949473094664218) (lf 15101206689) (lf 15101206689)) (lf 3211601)) (node (node (lf 18143888187405) (lf 8855337961075482624028) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197630113) (lf 1008911878103760960) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175145189) (lf 127557308973136) (lf 16175145189) (lf 16175145189)) (lf 981870486713761803)) (node (node (lf 15235113123) (lf 9150485875051465343020) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035271) (lf 1035953267077333092) (lf 128107132035271) (lf 128107132035271)) (lf 8523800679) (lf 123151745236999))) (node (node (node (lf 13221666949) (lf 1116987273641295896) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 1035926878798266420) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1540295949585891398) (lf 891813890684928012) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3309863)) (node (node (lf 1220755) (lf 8043555121041219354652) (lf 1220755) (lf 1220755)) (node (lf 101716973625493) (lf 1080973869248479290) (lf 101716973625493) (lf 101716973625493)) (node (lf 1859747) (lf 1071984265401319456) (lf 1859747) (lf 1859747)) (lf 3424613)) (node (node (lf 846763051944411276) (lf 9150593952646429409308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161600707) (lf 8265123239698251857992) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 1071984269562069086) (lf 1957999) (lf 1957999)) (lf 864785695783780396)) (node (node (lf 15369347237) (lf 1008900882987483180) (lf 15369347237) (lf 15369347237)) (node (lf 14027415749) (lf 720660604922314760) (lf 14027415749) (lf 14027415749)) (lf 16712130793) (lf 981890281211904064))) (node (node (node (lf 1269899) (lf 981884780365135896) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 8043645207327418089526) (lf 16040452267) (lf 16040452267)) (node (lf 120410617757850) (lf 828750302298767380) (lf 120410617757850) (lf 120410617757850)) (lf 3473717)) (node (node (lf 99516339626117) (lf 819740897981153308) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184567) (lf 1117015860944044090) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808136231) (lf 909828290939273254) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 35736342732825) (lf 810742499382820908) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369576645) (lf 1080983764853276758) (lf 15369576645) (lf 15369576645)) (lf 202317723713584) (lf 864790088797028363)) (node (node (lf 127005875298467) (lf 819754096684089396) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 107764488110088) (lf 7449731147) (lf 7449731147)) (lf 3162371) (lf 109960491941960))) (node (node (node (lf 81605370723245044590002182) (lf 981890277923356696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 8265123229802647207990) (lf 11879686289) (lf 11879686289)) (node (lf 123710025195727) (lf 828750302701420570) (lf 123710025195727) (lf 123710025195727)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 1026906483658801180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362559535) (lf 9150485886046581620800) (lf 4362559535) (lf 4362559535)) (node (lf 9076870068535266394310) (lf 127555698245674) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408255)) (node (node (lf 123708011454609) (lf 1035922479140782124) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007083520195) (lf 9150593986731289870426) (lf 127007083520195) (lf 127007083520195)) (lf 811091) (lf 864791188308672523)) (node (node (lf 127555698294950) (lf 8486367063997741006900) (lf 127555698294950) (lf 127555698294950)) (node (lf 62128917192777) (lf 6124985642184786214924) (lf 62128917192777) (lf 62128917192777)) (lf 3260681) (lf 1117015860944044043))))) (node (node (node (node (node (lf 286725) (lf 1117018059967332363) (lf 286725) (lf 286725)) (node (lf 10994520702000933650442) (lf 8043681235024925491252) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716473473078771728) (lf 7305577262904345001996) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3260685)) (node (node (lf 1302667) (lf 1008916274136809496) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 981884782781349942) (lf 12953460881) (lf 12953460881)) (node (lf 123160269275294) (lf 828755800259641370) (lf 123160269275294) (lf 123160269275294)) (lf 3227975)) (node (node (lf 120407194820755) (lf 7379562406379015110684) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523358239) (lf 1080969471202082880) (lf 8523358239) (lf 8523358239)) (node (lf 9076870067985174806694) (lf 891820490707484740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3892510731)) (node (node (lf 1008911880453062800) (lf 864785692227010604) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 126457663250626) (lf 1026940570264436826) (lf 126457663250626) (lf 126457663250626)) (lf 2023635) (lf 1035927976698888203))) (node (node (node (lf 1409359877) (lf 900805692213133336) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 9150566944242804670516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 7674566187574735667212) (lf 1794259) (lf 1794259)) (lf 3244315)) (node (node (lf 5436088337) (lf 1117015860944044056) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 1008911876090232890) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 1044931881311010848) (lf 6913040483) (lf 6913040483)) (lf 3408215)) (node (node (lf 103914654638235) (lf 1026906483659030556) (lf 103914654638235) (lf 103914654638235)) (node (lf 1153027619828400288) (lf 9150620994035402981440) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16175145161) (lf 1044943978355015748) (lf 16175145161) (lf 16175145161)) (lf 1035913683047514123)) (node (node (lf 29140078338053) (lf 1080958476085805100) (lf 29140078338053) (lf 29140078338053)) (node (lf 1044949476249747652) (lf 666609712007053320) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7986667575) (lf 126450682773515))) (node (node (node (lf 581639) (lf 98961818288152) (lf 581639) (lf 581639)) (node (lf 401455) (lf 900819985864540214) (lf 401455) (lf 401455)) (node (lf 16644833480) (lf 1071957875780075532) (lf 16644833480) (lf 16644833480)) (lf 3309867)) (node (node (lf 1466515) (lf 774704906270769180) (lf 1466515) (lf 1466515)) (node (lf 846776247694688404) (lf 125351037157434) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1603336999258325028) (lf 936849888569327652) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424615)) (node (node (lf 6375612447) (lf 1035913684658733084) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8855446071655795523656) (lf 1613893) (lf 1613893)) (lf 13503584177088541343790) (lf 1026915279751708683)) (node (node (lf 125905692565637) (lf 1080958477025542188) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362766885004) (lf 765702099425329160) (lf 114362766885004) (lf 114362766885004)) (lf 2105533) (lf 1035933474257109003))) (node (node (node (lf 9887580933094851559428) (lf 109955995090968) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62126769446957) (lf 9150449851752004452406) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826911) (lf 828755799856988180) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 12282224787) (lf 8264961085922410414108) (lf 12282224787) (lf 12282224787)) (node (lf 1116998273120780468) (lf 125352782102586) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 128108608643271) (lf 7305793449980110340134) (lf 128108608643271) (lf 128108608643271)) (lf 3408249)) (node (node (lf 87045020344130017658339344) (lf 8412535047308448284716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1876165) (lf 1080987063388209238) (lf 1876165) (lf 1876165)) (lf 132507191877809) (lf 1008905279020367883)) (node (node (lf 12416589991) (lf 1008905279020417076) (lf 12416589991) (lf 12416589991)) (node (lf 14027448519) (lf 15570763784) (lf 14027448519) (lf 14027448519)) (lf 3260675) (lf 8456421387)))) (node (node (node (node (lf 548899) (lf 1080990361923141643) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 9150485879449511854132) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353743) (lf 1044916486805815308) (lf 132506252353743) (lf 132506252353743)) (lf 3244303)) (node (node (lf 1695903) (lf 119852807929880) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1008906380545622070) (lf 1466419) (lf 1466419)) (node (lf 53332689952801) (lf 891813891624452122) (lf 53332689952801) (lf 53332689952801)) (lf 3490121)) (node (node (lf 981871590588432522) (lf 8412580074508629049372) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8523276335) (lf 8412697187890150195264) (lf 8523276335) (lf 8523276335)) (node (lf 136905372803303) (lf 909835988728627270) (lf 136905372803303) (lf 136905372803303)) (lf 109960491499544)) (node (node (lf 3422871587) (lf 8486367059599694495788) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 1117012562812010586) (lf 44535120453641) (lf 44535120453641)) (lf 1728691) (lf 105557411708939))) (node (node (node (lf 2483134469) (lf 1080949679992307736) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 8855446060660679245876) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 1044926382410612748) (lf 14698569875) (lf 14698569875)) (lf 3178785)) (node (node (lf 14026940557) (lf 125352782102552) (lf 14026940557) (lf 14026940557)) (node (lf 1387137825643986964) (lf 1116998268757737530) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1876195) (lf 999900283084193824) (lf 1876195) (lf 1876195)) (lf 3178845)) (node (node (lf 88521223348365) (lf 8486484144393913319452) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 981894675970048072) (lf 5033730115) (lf 5033730115)) (node (lf 16040681643) (lf 8191291226307494019142) (lf 16040681643) (lf 16040681643)) (lf 85771236130844)) (node (node (lf 11611185315) (lf 8486484153190006341676) (lf 11611185315) (lf 11611185315)) (node (lf 12175256455500754599946) (lf 765688905285599240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 136356019617974) (lf 136348770959418))) (node (node (node (lf 9740205143287027277830) (lf 1035926877187244056) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 385063) (lf 1026920777309962294) (lf 385063) (lf 385063)) (node (lf 52232909840411) (lf 1044957168736649228) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 29138736029715) (lf 7379508363183486566428) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802102669479) (lf 1026940568519524410) (lf 135802102669479) (lf 135802102669479)) (node (lf 125909316706469) (lf 8781541981979301953572) (lf 125909316706469) (lf 125909316706469)) (lf 3309935)) (node (node (lf 10805829787) (lf 7084360466799689891884) (lf 10805829787) (lf 10805829787)) (node (lf 13490495683) (lf 1026930674659786824) (lf 13490495683) (lf 13490495683)) (lf 16175194287) (lf 94566456066055)) (node (node (lf 10847144907794593103878) (lf 7379517383576880857140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 101166210138120) (lf 1695823) (lf 1695823)) (lf 17249018097) (lf 105561572507659))) (node (node (node (lf 11611021453) (lf 125351036928024) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914795126800) (lf 8265042165009354391606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 69825498701903) (lf 999900282278887444) (lf 69825498701903) (lf 69825498701903)) (lf 3277119)) (node (node (lf 12215107730) (lf 9150404801462079504412) (lf 12215107730) (lf 12215107730)) (node (lf 12953559213) (lf 136347898544186) (lf 12953559213) (lf 12953559213)) (node (lf 131407277777063) (lf 1044957170481479718) (lf 131407277777063) (lf 131407277777063)) (lf 3506553)) (node (node (lf 87046201075363972785569808) (lf 819749698637578284) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1630279) (lf 125352782102614) (lf 1630279) (lf 1630279)) (lf 1153054011731804368) (lf 1080962875944468532)) (node (node (lf 15637815461) (lf 1116991671687921716) (lf 15637815461) (lf 15637815461)) (node (lf 14966972619) (lf 127556905418760) (lf 14966972619) (lf 14966972619)) (lf 3350935) (lf 1035947770391609434)))) (node (node (node (node (lf 1597573) (lf 1117024657037197323) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1026919677798563892) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 7305604284502109274124) (lf 16175079633) (lf 16175079633)) (lf 3178773)) (node (node (lf 1140957193) (lf 8456421400) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 9150620988537844842550) (lf 3557187603) (lf 3557187603)) (node (lf 15101321377) (lf 127555698114586) (lf 15101321377) (lf 15101321377)) (lf 3260747)) (node (node (lf 2214830107) (lf 864776898818342940) (lf 2214830107) (lf 2214830107)) (node (lf 4362477601) (lf 981890280339488832) (lf 4362477601) (lf 4362477601)) (node (lf 16712016103) (lf 1071965575314260038) (lf 16712016103) (lf 16712016103)) (lf 85765799510027)) (node (node (lf 15235063971) (lf 900814489246040108) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1035951068054077536) (lf 13490512069) (lf 13490512069)) (lf 8121147495) (lf 5771837451))) (node (node (node (lf 11074117765) (lf 900814488306286616) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123812) (lf 9150611980239078457396) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14094467220) (lf 828759097855049740) (lf 14094467220) (lf 14094467220)) (lf 3162407)) (node (node (lf 1204243) (lf 7084324429206577840156) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 1008916274136809530) (lf 103915996995733) (lf 103915996995733)) (node (lf 15504007363) (lf 1044943975939096608) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 720662262378037388) (lf 8412724189696705167388) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 1080973869248593992) (lf 14161584323) (lf 14161584323)) (node (lf 15973564586) (lf 1044949476315889738) (lf 15973564586) (lf 15973564586)) (lf 94561892663307)) (node (node (lf 125905692565667) (lf 8412724198492798189612) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663171) (lf 720657306387382280) (lf 1663171) (lf 1663171)) (lf 25233924214) (lf 105558888153099))) (node (node (node (lf 352267) (lf 100059450884120) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 100064014319670) (lf 11879702695) (lf 11879702695)) (node (lf 122060489244874) (lf 7305604288900155785236) (lf 122060489244874) (lf 122060489244874)) (lf 3375413)) (node (node (lf 99516339626131) (lf 8486313007608072929308) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 1026943867054456890) (lf 12416639157) (lf 12416639157)) (node (lf 125909249589412) (lf 828759099599880230) (lf 125909249589412) (lf 125909249589412)) (lf 3457393)) (node (node (lf 14966579355) (lf 8412526040109193527340) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 1117002667207360584) (lf 15369543875) (lf 15369543875)) (lf 1974385) (lf 98959939239943)) (node (node (lf 12282355879) (lf 8486322028001467220020) (lf 12282355879) (lf 12282355879)) (node (lf 7449747535) (lf 127554489204744) (lf 7449747535) (lf 7449747535)) (lf 17248952513) (lf 1026930675532202056))) (node (node (node (lf 6346382602072256233604) (lf 8456192024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 900819989488533558) (lf 12953460911) (lf 12953460911)) (node (lf 69825364418639) (lf 1044946174157078548) (lf 69825364418639) (lf 69825364418639)) (lf 3440961)) (node (node (lf 1261025489527668744) (lf 85767678803996) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12684992669) (lf 8412616123096857378880) (lf 12684992669) (lf 12684992669)) (node (lf 131407143526567) (lf 909828291207708714) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 106113677893777) (lf 981879282807029804) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 8412724223781565628506) (lf 56630687899719) (lf 56630687899719)) (lf 1153054011328954544) (lf 98964502642699)) (node (node (lf 1044936280432230564) (lf 8043645206227906461748) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (lf 3178761) (lf 119855223881739)))) (node (node (node (node (lf 1597603) (lf 774704900767711256) (lf 1597603) (lf 1597603)) (node (lf 1351104630041640972) (lf 8265123228703135580212) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8855446076609906933904) (lf 1044919785340747788) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3408153)) (node (node (lf 2214731785) (lf 1117012562409111576) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 1116992771602710582) (lf 12148170899) (lf 12148170899)) (node (lf 17248821409) (lf 8781650062872800903194) (lf 17248821409) (lf 17248821409)) (lf 3244369)) (node (node (lf 2214830101) (lf 9150485866255372320796) (lf 2214830101) (lf 2214830101)) (node (lf 869298094524989600) (lf 8486529200181396406336) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16712016101) (lf 1071971072872398928) (lf 16712016101) (lf 16712016101)) (lf 1008892084880637959)) (node (node (lf 8338730055520019054755) (lf 900814491930394668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 1080989263351119972) (lf 15638012103) (lf 15638012103)) (lf 8523800663) (lf 123151745237003))) (node (node (node (lf 13221798021) (lf 94566456066072) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 9150666023434607001652) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1540295950055694406) (lf 909828289194442764) (lf 1540295950055694406) (lf 1540295950055694406)) (lf 3162411)) (node (node (lf 10403094675) (lf 8264916049926136627228) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1117002666804314170) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876069) (lf 828753601907441700) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 846764701413179532) (lf 1008892086894460956) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235342531) (lf 8855419050058031251528) (lf 15235342531) (lf 15235342531)) (lf 69826572574823) (lf 981879282806915083)) (node (node (lf 12148056197) (lf 8486529189186280128556) (lf 12148056197) (lf 12148056197)) (node (lf 14027415693) (lf 101165404733448) (lf 14027415693) (lf 14027415693)) (lf 16712130745) (lf 1008911876090232843))) (node (node (node (lf 1400971) (lf 1008906378532012056) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 8265006136212335362102) (lf 16040452263) (lf 16040452263)) (node (lf 794715) (lf 7305631310497920057364) (lf 794715) (lf 794715)) (lf 3522869)) (node (node (lf 10537312389) (lf 7084369465202851627036) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 123153758814266) (lf 16711622839) (lf 16711622839)) (node (lf 13208400242012121219142) (lf 936849888703545382) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391859)) (node (node (lf 53328528777241) (lf 819749694074175532) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495621) (lf 1117012562409111638) (lf 13490495621) (lf 13490495621)) (lf 1657386792661942320) (lf 864790093830291508)) (node (node (lf 1035927981531652258) (lf 864790088797077556) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989319) (lf 108863999754248) (lf 6375989319) (lf 6375989319)) (lf 3187075) (lf 123151745466379))) (node (node (node (lf 1187979) (lf 1026926274868150296) (lf 1187979) (lf 1187979)) (node (lf 16174686381) (lf 8412697182392592056374) (lf 16174686381) (lf 16174686381)) (node (lf 123710025195679) (lf 7305631313796454940698) (lf 123710025195679) (lf 123710025195679)) (lf 3195205)) (node (node (lf 85232590957989897477251082) (lf 1035913683047759900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362559519) (lf 900825487046672448) (lf 4362559519) (lf 4362559519)) (node (lf 9076870068535266394278) (lf 909828291610361904) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441023)) (node (node (lf 864779649745649808) (lf 1080958476085575724) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263121064130) (lf 1008926171754922074) (lf 113263121064130) (lf 113263121064130)) (lf 811059) (lf 900819985864507399)) (node (node (lf 127555698294948) (lf 8855301945472603127860) (lf 127555698294948) (lf 127555698294948)) (node (lf 62127843385361) (lf 6272559594774731063308) (lf 62127843385361) (lf 62127843385361)) (lf 3326217) (lf 123153758814219))))) (node (node (node (node (node (lf 548869) (lf 1117018061242564708) (lf 548869) (lf 548869)) (node (lf 11745468587) (lf 8265042163909842763828) (lf 11745468587) (lf 11745468587)) (node (lf 101553901350691461298454544) (lf 7453151215494289850380) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293453)) (node (node (lf 1433739) (lf 1035937872303685656) (lf 1433739) (lf 1433739)) (node (lf 16174817457) (lf 8412724203990356328502) (lf 16174817457) (lf 16174817457)) (node (lf 122610177917086) (lf 7674611231267590848538) (lf 122610177917086) (lf 122610177917086)) (lf 3293511)) (node (node (lf 711654513434574986) (lf 864776896133988380) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8523309111) (lf 1116998268757917760) (lf 8523309111) (lf 8523309111)) (node (lf 136904835916005) (lf 936856486981271620) (lf 136904835916005) (lf 136904835916005)) (lf 9328607256)) (node (node (lf 2617548835) (lf 8043645201829859950636) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1035947769519194202) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 1116992771199516683))) (node (node (node (lf 2483101701) (lf 85767678558232) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 981883683269722164) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 1044925282898968588) (lf 1728707) (lf 1728707)) (lf 3277083)) (node (node (lf 5436219409) (lf 123153758814232) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 1026926274868150330) (lf 29140480991253) (lf 29140480991253)) (node (lf 6778806339) (lf 891813892027105312) (lf 6778806339) (lf 6778806339)) (lf 3490135)) (node (node (lf 86322065875085) (lf 1116978477548617756) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602263833815416992) (lf 1035933475868033088) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712016073) (lf 1044949475913236548) (lf 16712016073) (lf 16712016073)) (lf 1035913685531148316)) (node (node (lf 55528894341157) (lf 94566456410156) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 693631310173929480) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 131948912001035))) (node (node (node (lf 9739988966106397196292) (lf 981883680853491736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 100061329965110) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 8191246158425383026700) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 1728659) (lf 6715425576528734748700) (lf 1728659) (lf 1728659)) (node (lf 846777897163456660) (lf 136347495612474) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 195719848296484) (lf 999900283352629284) (lf 195719848296484) (lf 195719848296484)) (lf 3457383)) (node (node (lf 253979) (lf 9150666010240467468316) (lf 253979) (lf 253979)) (node (lf 55530236715075) (lf 9150593976835685220424) (lf 55530236715075) (lf 55530236715075)) (lf 13503584176538181550126) (lf 1026915282369413164)) (node (node (lf 8412526040113556504708) (lf 1116987274044571692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13960298636) (lf 792723697592205320) (lf 13960298636) (lf 13960298636)) (lf 2097340) (lf 1080969471201902603))) (node (node (node (lf 9887652990688889487364) (lf 5771837464) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 864791192469504054) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690034775) (lf 828759098391920660) (lf 53332690034775) (lf 53332690034775)) (lf 3506491)) (node (node (lf 1294482) (lf 8412535038512355262492) (lf 1294482) (lf 1294482)) (node (lf 3959775259) (lf 1117019159478976570) (lf 3959775259) (lf 3959775259)) (node (lf 128108608643239) (lf 7674728331454972461094) (lf 128108608643239) (lf 128108608643239)) (lf 3424633)) (node (node (lf 87046200935750735069642768) (lf 8486322023603420708908) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613957) (lf 1117015860944044118) (lf 1613957) (lf 1613957)) (lf 141303419314385) (lf 1008905281906409524)) (node (node (lf 15637815463) (lf 1026919677798334516) (lf 15637815463) (lf 15637815463)) (node (lf 14966989007) (lf 130854232637448) (lf 14966989007) (lf 14966989007)) (lf 3285391) (lf 1008926169741606923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159478976523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 900818889976905780) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 8781316788803793485836) (lf 15101206729) (lf 15101206729)) (lf 3260687)) (node (node (lf 1695919) (lf 123151745466392) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 8855464076158700388406) (lf 3691421747) (lf 3691421747)) (node (lf 6510223393) (lf 909828290133966874) (lf 6510223393) (lf 6510223393)) (lf 3162443)) (node (node (lf 1286173) (lf 8486367050803601473564) (lf 1286173) (lf 1286173)) (node (lf 11732417493144888000542) (lf 8486484164185122619456) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 132506789404873) (lf 936857586492899398) (lf 132506789404873) (lf 132506789404873)) (lf 8455913483)) (node (node (lf 11208532131) (lf 8855301941074556616748) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 8486529217773582450784) (lf 44535120437257) (lf 44535120437257)) (lf 135255098540210) (lf 109955995090951))) (node (node (node (lf 4630618117) (lf 1116978477548142616) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 9150593965840568942644) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728709) (lf 828755799320117260) (lf 1728709) (lf 1728709)) (lf 3211553)) (node (node (lf 11879587985) (lf 136347898544152) (lf 11879587985) (lf 11879587985)) (node (lf 169328347742228) (lf 105561572507706) (lf 169328347742228) (lf 169328347742228)) (node (lf 15369789635) (lf 127555698163744) (lf 15369789635) (lf 15369789635)) (lf 3195229)) (node (node (lf 103914654638229) (lf 8855419025868775440412) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033746499) (lf 1008916274136924232) (lf 5033746499) (lf 5033746499)) (node (lf 15235375275) (lf 1044949476047454278) (lf 15235375275) (lf 15235375275)) (lf 810742494416699403)) (node (node (lf 12148056227) (lf 8855419034664868462636) (lf 12148056227) (lf 12148056227)) (node (lf 14698537163) (lf 792710503452475400) (lf 14698537163) (lf 14698537163)) (lf 2039929) (lf 8456192011))) (node (node (node (lf 1138699) (lf 1080962874132037656) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 1035927976698921014) (lf 7449468967) (lf 7449468967)) (node (lf 12765570287405265141786) (lf 8781650055176219508748) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178801)) (node (node (lf 29139004497941) (lf 810733700605444124) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577405111) (lf 1080983764853276730) (lf 16577405111) (lf 16577405111)) (node (lf 128108474179749) (lf 8781587017975575740452) (lf 128108474179749) (lf 128108474179749)) (lf 3375473)) (node (node (lf 1319071) (lf 7379508371979579588652) (lf 1319071) (lf 1319071)) (node (lf 13490495683) (lf 1035937873914544200) (lf 13490495683) (lf 13490495683)) (lf 16040911055) (lf 94566456066059)) (node (node (lf 10847144912193109417990) (lf 8043600170231632674868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 882796790993436680) (lf 5436465227) (lf 5436465227)) (lf 17249018081) (lf 109956934729735))) (node (node (node (lf 10537246853) (lf 126450682773528) (lf 10537246853) (lf 10537246853)) (node (lf 11879702701) (lf 8412616117599299239990) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701855) (lf 127555698065428) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 18143619751945) (lf 819740902544556060) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 900825484362317888) (lf 12953559197) (lf 12953559197)) (node (lf 135805324288199) (lf 828759099868315690) (lf 135805324288199) (lf 135805324288199)) (lf 3539321)) (node (node (lf 106113677910173) (lf 864785690750566444) (lf 106113677910173) (lf 106113677910173)) (node (lf 47833655337027) (lf 126452293746774) (lf 47833655337027) (lf 47833655337027)) (lf 1153054011731804336) (lf 1116991671687872523)) (node (node (lf 15637880997) (lf 98964502691892) (lf 15637880997) (lf 15637880997)) (node (lf 16040714443) (lf 127557308121096) (lf 16040714443) (lf 16040714443)) (lf 3482023) (lf 1080983764853276683)))) (node (node (node (node (lf 1204363) (lf 131949851967499) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1080962874132316212) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 7453178237092054122508) (lf 15101206673) (lf 15101206673)) (lf 3195157)) (node (node (lf 2214731789) (lf 1008926169741606936) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 1035927978309894198) (lf 3959873587) (lf 3959873587)) (node (lf 141302345490641) (lf 1044943975536443418) (lf 141302345490641) (lf 141302345490641)) (lf 3342667)) (node (node (lf 15944730714125) (lf 900805693153017884) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 8412724209487914467392) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638257865) (lf 936859785516154954) (lf 15638257865) (lf 15638257865)) (lf 864776894657298443)) (node (node (lf 11476983971) (lf 8265042159511796252716) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 1080987064327864416) (lf 128106595147973) (lf 128106595147973)) (lf 8121147479) (lf 119852807700491))) (node (node (node (lf 13221601413) (lf 1008900880973791256) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 1026919679543509044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672326) (lf 8191147079233580695564) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211559)) (node (node (lf 1812111379) (lf 7379472334386467536924) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 1026930672914726970) (lf 99517816152213) (lf 99517816152213)) (node (lf 15504007331) (lf 1044949473497317408) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 846764701413228692) (lf 8486511165991677591580) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235326147) (lf 1117002666804428872) (lf 15235326147) (lf 15235326147)) (node (lf 15168258218) (lf 1044957173300052048) (lf 15168258218) (lf 15168258218)) (lf 94567328596012)) (node (node (lf 12148121765) (lf 8486511174787770613804) (lf 12148121765) (lf 12148121765)) (node (lf 1794251) (lf 101165002031112) (lf 1794251) (lf 1794251)) (lf 3080313) (lf 105562445103168))) (node (node (node (lf 614411) (lf 864791188308672536) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 7379562420672666271798) (lf 16040468655) (lf 16040468655)) (node (lf 122060489244826) (lf 7674539170375017906196) (lf 122060489244826) (lf 122060489244826)) (lf 3391797)) (node (node (lf 10537312403) (lf 8855247889082935050268) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297269) (lf 1035951066443415610) (lf 136901614297269) (lf 136901614297269)) (node (lf 127558718357668) (lf 882806693175001126) (lf 127558718357668) (lf 127558718357668)) (lf 3482023)) (node (node (lf 1826975) (lf 8855247897879028072492) (lf 1826975) (lf 1826975)) (node (lf 15369543875) (lf 1008926169741606998) (lf 15369543875) (lf 15369543875)) (lf 62129856716849) (lf 98959939239947)) (node (node (lf 15503581351) (lf 8855256909476329340980) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 792726996127137800) (lf 5302214727) (lf 5302214727)) (lf 17248821441) (lf 1035937874786959432))) (node (node (node (lf 647185) (lf 900825483422728216) (lf 647185) (lf 647185)) (node (lf 16174686383) (lf 1116992771199778870) (lf 16174686383) (lf 16174686383)) (node (lf 105785658228184424664186910) (lf 1044949472692011028) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3473729)) (node (node (lf 1269787) (lf 981870486714007580) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 8486403099391829803072) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 135805726941383) (lf 936849888971980842) (lf 135805726941383) (lf 135805726941383)) (lf 3359103)) (node (node (lf 123705863938193) (lf 1008900880973905964) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 8486511200076538052698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974947) (lf 98965375664180)) (node (node (lf 127555161342116) (lf 8265006135112823734324) (lf 127555161342116) (lf 127555161342116)) (node (lf 1712209) (lf 5903624713299868942348) (lf 1712209) (lf 1712209)) (lf 3211529) (lf 119856096591962)))) (node (node (node (node (lf 873787397950750852) (lf 810733698323546136) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1351106279510409228) (lf 8412697181293080428596) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 8781343810401557757964) (lf 1728595) (lf 1728595)) (lf 3490073)) (node (node (lf 3288473609) (lf 119855223881752) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 900825483422728250) (lf 12282388643) (lf 12282388643)) (node (lf 141302345375905) (lf 828753601639006240) (lf 141302345375905) (lf 141302345375905)) (lf 3293521)) (node (node (lf 1946329101) (lf 900805695837372444) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620096901296) (lf 8855464081656258527296) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241481) (lf 127558248497246) (lf 15638241481) (lf 15638241481)) (lf 1008892084880637963)) (node (node (lf 1351717) (lf 981879282807259180) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1117018060370149476) (lf 14027399365) (lf 14027399365)) (lf 8523800631) (lf 123154631229498))) (node (node (node (lf 882795696851353733) (lf 98959939239960) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1433647) (lf 1080962875072053300) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 936849886958714892) (lf 1843401) (lf 1843401)) (lf 3195179)) (node (node (lf 12013707411) (lf 8412490002516081475612) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571364) (lf 109959619084346) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 195719848542276) (lf 828755800930730020) (lf 195719848542276) (lf 195719848542276)) (lf 3506533)) (node (node (lf 1302559) (lf 8486529180390187106332) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 9150566955237920948296) (lf 14161633475) (lf 14161633475)) (lf 62129856897071) (lf 981879286095626284)) (node (node (lf 15369412773) (lf 1026915281496997932) (lf 15369412773) (lf 15369412773)) (node (lf 13624713357) (lf 127553683800072) (lf 13624713357) (lf 13624713357)) (lf 17249018089) (lf 1026926274868150283))) (node (node (node (lf 1663115) (lf 1026920777309929496) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 8412580088802280210486) (lf 1450033) (lf 1450033)) (node (lf 745501) (lf 7674566191972782178324) (lf 745501) (lf 745501)) (lf 3359035)) (node (node (lf 12147990677) (lf 7379517370382741323804) (lf 12147990677) (lf 12147990677)) (node (lf 12953526453) (lf 1035953265466703930) (lf 12953526453) (lf 12953526453)) (node (lf 13208400242012121219110) (lf 999900283486847014) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506547)) (node (node (lf 53328528777233) (lf 7379517379178834346028) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369576645) (lf 119855223881814) (lf 15369576645) (lf 15369576645)) (lf 202317723467824) (lf 900818890849321012)) (node (node (lf 11879637157) (lf 900818886352912436) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 111063023042568) (lf 7449731143) (lf 7449731143)) (lf 3195139) (lf 125353654517846))) (node (node (node (lf 1302673) (lf 1116998268757737496) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 8486484158687564480566) (lf 106114751766673) (lf 106114751766673)) (node (lf 123160269373646) (lf 7674566195271317061658) (lf 123160269373646) (lf 123160269373646)) (lf 3342661)) (node (node (lf 87421711769747) (lf 1080949679992553500) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523358267) (lf 981890277923536960) (lf 8523358267) (lf 8523358267)) (node (lf 8781695141208057757862) (lf 936849889374634032) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473791)) (node (node (lf 1008894837821505680) (lf 1116987273641410604) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278210) (lf 8486529214475047567450) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 679987) (lf 900819985864507403)) (node (node (lf 1400875) (lf 9150449850652492824628) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 6493920523659648335884) (lf 62128917192721) (lf 62128917192721)) (lf 3178765) (lf 1035953265466703883))))) (node (node (node (node (node (lf 548871) (lf 125352782102535) (lf 548871) (lf 548871)) (node (lf 11611234467) (lf 8486403092794760036404) (lf 11611234467) (lf 11611234467)) (node (lf 15101206735) (lf 7674512144379207122956) (lf 15101206735) (lf 15101206735)) (lf 3162383)) (node (node (lf 1695883) (lf 1117002666804314136) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 8855446061760190873654) (lf 16174686353) (lf 16174686353)) (node (lf 1843297) (lf 8191120065332397817882) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 981871590655615114) (lf 8043645193033766928412) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523309103) (lf 105561572687936) (lf 8523309103) (lf 8523309103)) (node (lf 128108608659657) (lf 127556503666756) (lf 128108608659657) (lf 128108608659657)) (lf 109955994812423)) (node (node (lf 2885984291) (lf 8265006130714777223212) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 9150666044325327929434) (lf 44535120453701) (lf 44535120453701)) (lf 1859795) (lf 1116992772475125814))) (node (node (node (lf 4630585349) (lf 1026906483658555416) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 8412724202890844700724) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 828753600296828940) (lf 1728659) (lf 1728659)) (lf 3293467)) (node (node (lf 10805715085) (lf 1035953265466703896) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856932) (lf 1035933474257109050) (lf 169328347856932) (lf 169328347856932)) (node (lf 6778806307) (lf 909828290536620064) (lf 6778806307) (lf 6778806307)) (lf 3391835)) (node (node (lf 103914386186389) (lf 8265123215508996046876) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 9150666030031676768320) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063176) (lf 1044957172494745668) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 1116978477548142603)) (node (node (lf 55528357404677) (lf 8265123224305089069100) (lf 55528357404677) (lf 55528357404677)) (node (lf 12175256455500754599946) (lf 720652908340805640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130743) (lf 136347495383047))) (node (node (node (lf 79791760533807327459983364) (lf 1008905279020367896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 981884780365168694) (lf 3154468903) (lf 3154468903)) (node (lf 6376087579) (lf 1044943974596919308) (lf 6376087579) (lf 6376087579)) (lf 3440941)) (node (node (lf 14161240211) (lf 810733698726395932) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 8456421434) (lf 1499191) (lf 1499191)) (node (lf 128108474425541) (lf 127555698196516) (lf 128108474425541) (lf 128108474425541)) (lf 3260783)) (node (node (lf 6375596059) (lf 1116978477951549468) (lf 6375596059) (lf 6375596059)) (node (lf 1459205866317692932) (lf 1008916276150272072) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16175194343) (lf 1035922479140667403)) (node (node (lf 1368103) (lf 819754092120686644) (lf 1368103) (lf 1368103)) (node (lf 13557596300) (lf 101166075904008) (lf 13557596300) (lf 13557596300)) (lf 8523735135) (lf 1116998268757737483))) (node (node (node (lf 9731940485) (lf 119852807700504) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446929) (lf 900819986804178998) (lf 62126769446929) (lf 62126769446929)) (node (lf 69825498701915) (lf 891813891221798932) (lf 69825498701915) (lf 69825498701915)) (lf 3211583)) (node (node (lf 1491090) (lf 8486322014807327686684) (lf 1491090) (lf 1491090)) (node (lf 1414162721943142426) (lf 126452293746746) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135805726957799) (lf 7674737338654227218470) (lf 135805726957799) (lf 135805726957799)) (lf 3449251)) (node (node (lf 87046201075363972919820304) (lf 8855256905078282829868) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543813) (lf 1035953265466703958) (lf 15369543813) (lf 15369543813)) (lf 132506789224625) (lf 1026919677798285323)) (node (node (lf 15637880999) (lf 1035926877187293236) (lf 15637880999) (lf 15637880999)) (node (lf 16040730831) (lf 127556502716424) (lf 16040730831) (lf 16040730831)) (lf 3293443) (lf 1026940571136852058)))) (node (node (node (node (lf 1204357) (lf 1117019160754192486) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 981883680853770292) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948553) (lf 6272586616372495335436) (lf 16174948553) (lf 16174948553)) (lf 3293455)) (node (node (lf 927837191354318986) (lf 125351037157400) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959857203) (lf 9150611981338590085174) (lf 3959857203) (lf 3959857203)) (node (lf 15101321425) (lf 936849887898239002) (lf 15101321425) (lf 15101321425)) (lf 3195211)) (node (node (lf 18143888236565) (lf 8855301932278463594524) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696716321784971294) (lf 8855419045659984740416) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 16175145191) (lf 999907981276201030) (lf 16175145191) (lf 16175145191)) (lf 810733704162213916)) (node (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 1477224663142154308) (lf 8855464099248444571744) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 2023543) (lf 109955995090955))) (node (node (node (lf 4630683653) (lf 85770362912792) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 1008905281033994292) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728661) (lf 8191120057635816423436) (lf 1728661) (lf 1728661)) (lf 3244321)) (node (node (lf 14027071633) (lf 6715389547731715719196) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 109956934729786) (lf 101716973740197) (lf 101716973740197)) (node (lf 15369789603) (lf 1071957877122252832) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 103914654638221) (lf 9150566931048665137180) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 1026930672914841672) (lf 13356277955) (lf 13356277955)) (node (lf 15973761226) (lf 1044957172628963398) (lf 15973761226) (lf 15973761226)) (lf 819749693805658123)) (node (node (lf 15369281699) (lf 9150566939844758159404) (lf 15369281699) (lf 15369281699)) (node (lf 1695947) (lf 101164465094664) (lf 1695947) (lf 1695947)) (lf 25233924214) (lf 900825483422728203))) (node (node (node (lf 106507) (lf 1116991671687872536) (lf 106507) (lf 106507)) (node (lf 909359) (lf 1080963973643714614) (lf 909359) (lf 909359)) (node (lf 122610245001371) (lf 1071984264059142156) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 83417800140907063963435012) (lf 8043591149838238384156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675685277862) (lf 1117012562409111610) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 127558718603460) (lf 828755801064947750) (lf 127558718603460) (lf 127558718603460)) (lf 3408241)) (node (node (lf 14966595743) (lf 8043591158634331406380) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 9150666034429723279432) (lf 125907571876035) (lf 125907571876035)) (lf 16040911023) (lf 94567329153068)) (node (node (lf 12282290339) (lf 8264961099116549947444) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 891803990382395400) (lf 5436465223) (lf 5436465223)) (lf 17249018049) (lf 109956934729739))) (node (node (node (lf 11610988677) (lf 131948912001048) (lf 11610988677) (lf 11610988677)) (node (lf 106114751783085) (lf 8486403093894271664182) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909938767) (lf 1071957876316946452) (lf 52232909938767) (lf 52232909938767)) (lf 3375425)) (node (node (lf 153933775577108) (lf 864776894657544220) (lf 153933775577108) (lf 153933775577108)) (node (lf 12685058221) (lf 8043681241621995257920) (lf 12685058221) (lf 12685058221)) (node (lf 135805324288167) (lf 1044931881982099498) (lf 135805324288167) (lf 135805324288167)) (lf 3187075)) (node (node (lf 123705863954589) (lf 900814488306401324) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 131949851967574) (lf 47834058006599) (lf 47834058006599)) (lf 1085498367650955440) (lf 1116991672963498036)) (node (node (lf 15637881009) (lf 7379562419573154644020) (lf 15637881009) (lf 15637881009)) (node (lf 14966972615) (lf 127558247759880) (lf 14966972615) (lf 14966972615)) (lf 3514795) (lf 1117012562409111563)))) (node (node (node (node (lf 1335443) (lf 136347898544139) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458404) (lf 1116991671688151092) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948497) (lf 7674539165976971395084) (lf 16174948497) (lf 16174948497)) (lf 3227925)) (node (node (lf 3288473613) (lf 1026940568519524376) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 9150666024534118629430) (lf 12282405043) (lf 12282405043)) (node (lf 17248821457) (lf 8191291202118238208026) (lf 17248821457) (lf 17248821457)) (lf 3178833)) (node (node (lf 1946378261) (lf 8265042150715703230492) (lf 1946378261) (lf 1946378261)) (node (lf 106115557105825) (lf 9150593972437638709312) (lf 106115557105825) (lf 106115557105825)) (node (lf 136905372803301) (lf 999913478834339920) (lf 136905372803301) (lf 136905372803301)) (lf 981870486713761799)) (node (node (lf 12013887651) (lf 8855337969871575646252) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 1117015861346893920) (lf 14027399367) (lf 14027399367)) (lf 8121147447) (lf 119856096297018))) (node (node (node (lf 11074183301) (lf 1080958476085461016) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580123788) (lf 8855473082258443518004) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1540295950055694418) (lf 1044931879968833548) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3227943)) (node (node (lf 5570207763) (lf 774704903586414620) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 1035937872303685690) (lf 103916265447573) (lf 103916265447573)) (node (lf 1859779) (lf 1044957170078826528) (lf 1859779) (lf 1859779)) (lf 3391845)) (node (node (lf 846764701413228684) (lf 8855446047466539712540) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13624729795) (lf 109959619199048) (lf 13624729795) (lf 13624729795)) (node (lf 130857051963562) (lf 1071984268622544976) (lf 130857051963562) (lf 130857051963562)) (lf 864785690750451723)) (node (node (lf 11611185285) (lf 8855446056262632734764) (lf 11611185285) (lf 11611185285)) (node (lf 14698537163) (lf 127553281097736) (lf 14698537163) (lf 14698537163)) (lf 17249018103) (lf 981890277923356683))) (node (node (node (lf 1155211) (lf 900819985864507416) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 864791189785149494) (lf 11745452199) (lf 11745452199)) (node (lf 122060489179290) (lf 1044919785877618708) (lf 122060489179290) (lf 122060489179290)) (lf 3424565)) (node (node (lf 12147925139) (lf 810733703289798684) (lf 12147925139) (lf 12147925139)) (node (lf 12953526455) (lf 1080987063388209210) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 891813892429758502) (lf 1892455) (lf 1892455)) (lf 3539313)) (node (node (lf 1318945) (lf 9150395803058917769260) (lf 1318945) (lf 1318945)) (node (lf 1646789) (lf 1035947767908483158) (lf 1646789) (lf 1646789)) (lf 202317723713616) (lf 98965375107124)) (node (node (lf 15503646887) (lf 9150404814656219037748) (lf 15503646887) (lf 15503646887)) (node (lf 6375989323) (lf 101166478606344) (lf 6375989323) (lf 6375989323)) (lf 1157561459784024256) (lf 1117002668079775816))) (node (node (node (lf 647215) (lf 105558888153112) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 100064014549046) (lf 12953460909) (lf 12953460909)) (node (lf 105785658228184424664121374) (lf 1044957169273520148) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522881)) (node (node (lf 85231410240267290920763402) (lf 1008892084880883740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362559543) (lf 8855337980866691924032) (lf 4362559543) (lf 4362559543)) (node (lf 135805726941351) (lf 999900283755282474) (lf 135805726941351) (lf 135805726941351)) (lf 3383707)) (node (node (lf 123708011454621) (lf 1026915279751823404) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 8855446081551400173658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974899) (lf 100059450884107)) (node (node (lf 127555698213028) (lf 8412580087702768582708) (lf 127555698213028) (lf 127555698213028)) (node (lf 62127843434569) (lf 6051198665889813790732) (lf 62127843434569) (lf 62127843434569)) (lf 3227913) (lf 1035951066443415563)))) (node (node (node (node (lf 1089541) (lf 819740897712504856) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 8486484157588052852788) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 828750301761896460) (lf 6107619411) (lf 6107619411)) (lf 3162395)) (node (node (lf 5435957257) (lf 1026943867054456856) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 105558888153146) (lf 12282388627) (lf 12282388627)) (node (lf 1153045214564843680) (lf 8191120068630932701216) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342673)) (node (node (lf 88521223397525) (lf 981870486714236956) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620096901280) (lf 9150611986836148224064) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 136905372803273) (lf 1071978769453793374) (lf 136905372803273) (lf 136905372803273)) (lf 1008892087766876188)) (node (node (lf 29140078338083) (lf 1008900880974135340) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638012101) (lf 1117019159881777254) (lf 15638012101) (lf 15638012101)) (lf 7986798679) (lf 125351036928011))) (node (node (node (lf 73735) (lf 864790088797028376) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1116991672091082804) (lf 3288719403) (lf 3288719403)) (node (lf 2040033) (lf 999900281742016524) (lf 2040033) (lf 2040033)) (lf 3244331)) (node (node (lf 14161191059) (lf 8486276978811053899804) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 119852807929914) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 195719848542244) (lf 1044928583044513828) (lf 195719848542244) (lf 195719848542244)) (lf 3539301)) (node (node (lf 2214846491) (lf 8855464061865049227292) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 981894678385999944) (lf 15235375299) (lf 15235375299)) (lf 69826572574799) (lf 1008900880973791239)) (node (node (lf 15369281669) (lf 8855473077860397006892) (lf 15369281669) (lf 15369281669)) (node (lf 14027366541) (lf 101165807435784) (lf 14027366541) (lf 14027366541)) (lf 16712016057) (lf 1026926277485690944))) (node (node (node (lf 1155085) (lf 100064014286872) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 8486367065097252634678) (lf 62125695688749) (lf 62125695688749)) (node (lf 794653) (lf 828752501322055700) (lf 794653) (lf 794653)) (lf 3391803)) (node (node (lf 12147925125) (lf 819740899860201500) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 1080989262411497530) (lf 16711622837) (lf 16711622837)) (node (lf 13208400238163494748198) (lf 127555698212902) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3252619)) (node (node (lf 53330676293661) (lf 8043600165833586163756) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490495621) (lf 1026943867054456918) (lf 13490495621) (lf 13490495621)) (lf 132507192074449) (lf 981883684142137396)) (node (node (lf 12416508069) (lf 98961818337332) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 114361557975048) (lf 7449862223) (lf 7449862223)) (lf 3219847) (lf 126450683002891))) (node (node (node (lf 1433745) (lf 105561572507672) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 8855419040162426601526) (lf 132504104607917) (lf 132504104607917)) (node (lf 123160269373598) (lf 828752501724708890) (lf 123160269373598) (lf 123160269373598)) (lf 3162439)) (node (node (lf 120407194837147) (lf 1116978477548388380) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523358263) (lf 1008911876090413120) (lf 8523358263) (lf 8523358263)) (node (lf 9076843046387410583718) (lf 999900284157935664) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506559)) (node (node (lf 1008911880453079196) (lf 94566456180780) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457260597442) (lf 8855464095949909688410) (lf 126457260597442) (lf 126457260597442)) (lf 1666396739890462770) (lf 1008906378532012043)) (node (node (lf 90067113590792198824411146) (lf 864790092957876276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502259728) (lf 828743704692031500) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195149) (lf 1035953267949748324))))))
set_option maxRecDepth 524288 in
private def p24395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83c0c3863a86670cd4199858c8dbf051c34646dd8bea17fc03146d987360e02003c055000d18ee11f863a8dab01046cf41cd80820732365c0a51bd9176e02185da8c4b092431241ff80a607fa364c09f1be91b1602a8dfe8d87013c6f846c1848e36a2024c03f0091011601f8044808f00fc02340f780a203da0e4c0410391019602780648403014c10040f980a203e21bbc04306ed01860278060875301541d4437580860dd207dc05101f5018e02780628407014c10143ab80aa0eaa35cc6e70d851ace37386b88c8b1bcc32245e18dbe178230bc6df0c2d1a363778de88bb31bbc2ec46798dde1a3233bc6790ced196e33c865a8c9719e432546a98d661aa2352c6b30d491a2e359868a8d771b5436246898daa1a22358c6d50d751aae37b86aa8d3f1bdc360466d8cda1a7a33ec66d0cf91abe35886ca8d5b1b2435746318d9218c22f3c6f10bcd177637885dc8cf71bc433d457f8dba15fa355c6d90afd118635584608bcf1ab4230400d8bce00322f1c5e3001917862f0800c8bbb177400645d98bb200326dec09b007e36f26fec0411bf935b601b8d6c9adf016c6b7420b80b6082a0cac05b032901ce02b8072820b0164082410980b204226aec3371ab918ee31d82009b7b36f40224e15896e0072709c5d70b89384632c86498daa1922707c0b901cd378e0be8ddf02f5193e0a680e88c4b014c0a282e50c4a03da31ec64f0c79377e2ea8d629ba712640bf446f88e211bc6ef830e9b3b053c24246258c4a080a334c493029e120a31bc081090518966e986248647092c02081451bc6367431b86df0cd10c6e19185c306352676234899c8d2b19b434a4e0d881e0f0230fc6ef0c3d382602c81531c11370e0a6808e9acf370c10141cb8082072a03cc0791ace1aba705c49902f9183630680789c1302c41f2808e91b3236417f88ee9c0f09cc0474e0584ea023a30cc6c90c3137b61c58df28c0f01e46f686069c0717942f946d78dae19e433b83149c03015c02e83c49bff0cb41d541cd839a01e26fec2471b391a3e378868e9bf700fc03c86070dde17cc02480031b3d37e602b83c49bef1a5c1ff4df5871a0ffa6f9c555080137c601080649b47368c03c46118c2201e26f7c0790c0e1bbc2f980489bdb1bbc34b84009bd717dc34d4de98c0e01e26f3c38b07fd367e6cf81ca9bbf377c03c4de581ba10ca36dc6f30db615fa6f1c2e5061919462fb86508d27026c025c03f00951a1e01f8692839b1a1c0e64de185fa291a6efc60d0cd71b2433543a7801a01e41d385dc8c871ac43214ddd8172376e0aa80e49bb3063c11b46398c7201e2304c60900f1177e17280790bbe03da6decdbd02c5375e2fb860083ff0b940ff4dd580a607fa32fc6f30cbd374e36486408c0b190c35886049b67015c054822d1b65374637286728bd317a434f4d678d921832353c6f30d4d1b9637386e48c1f183c03c46ff8d4a1acc37f466f851e0aa231dc63b1ace09a232ec66f0cb9373e1f283eb0789371e0ce8dc69b9b36141534dcb882615c26e4c28f054d371e153865b0cf21bb46a34dc58b2236e26cac0a71b29185630a86f10be9370e03c83a70c793706377863a9b7f1b7c31b4dbd8c5e17de36f85f69b771bdc32e4db99b0a16c22ffc6f10bfd1936326826a9b6f352435a4db3806601ca6d4c053008206246d982010c6a369e378863c8d0f36a431b4685808236ca31cc6070dde17f2319c8bf11a6069449e45eb8d0e17a603c85eb0c21176e31986390bb617a42f986851b4d182e30580789b4f369c02446838dbe1a0a6dac3eb090936ce0c481ca9b6302bc24c81809b5f17fc327c6f10c9d36b602e8dab87c2023a6d4c6df0c15369e00283769b2f0d4c2674d9580ae04ac6ca4693808a01e46cb85f28cff1b2431246218de218822f2c6ef0cfd177e31083a78de21822003c0f90c4218942ef85e50c121a4c03c8007074d18ae31581649b47368c307410780b2041a6d2c163019e18b437886149b4707242f486389b4305dc24f4d9f8c7201e42f4860e821701640854d9d83120722085c0c10215366e28e84ce9b3309a4326c0790c9a365e37786069b2b00c403946d385b617022f6c5ed0da5364e1b184ce9b2306f46b54d8f80b2042a6bbc40d0ad51bd66bb865c8be317c437a4d8d80d20f226c5c5930b5d36261478d878b660aa46c2c6e30cab1bcc32a46a18d4217c62f886e10b65360e2cf83730869360614b82be9aff03241544d7d8b9614842e04d7b8b2216ca6bcc193003919be2f8866e8a3f147c2b54d778dee194a30ec28d055117be2f7861c9aeb1bdc35046578dce195a2d1c5a3086d35ce1b183c09ae30ed41e046cd8b92155c37a86f70d9935be0c78225041535b615a80bd01c135ae16e8d6985d20af26b3c6ef0c99359603e80810901358e17585c49ac30204045817c89c7138c276858c9abf021c00e41938322064c2c64d5d87d20dea0c1c3cd080505fe0c1807d02fd356e1f2841a9ab302b41444d5787fe19fc37786969aab09542a8449d893a171224ac4950b89354e2ea85c488ff0f8c1c8832f06f911f623f808b08f9354617985c49a9f0bb42e24195832a082a6a6c5b1097e352e37186b78de61ada6a4c6f70de9351e2cb85b29a8b1094213801c9a8716cc2bb82a69a83098c2ae4d3f832a095c0ed4d3d84c6085a69dc373071d) (q (ReplayFast.packedGroup 6 0x2546104f1b8b0e10ca78cc3c91e2f125c2e24127824e115278ac4a9099d3c4e37485b49e230b1c0e645e98d1e0ea2201c5e908053c3e0c281c89e1b14ec26d4f0b976a319c1c58c689e1306941568f079d7e1312342c2470d093c162cb8db99b721872682cca907163292280c4a909a113f6280858109f931ee1c48d048ad3385c2b481f89843046431d4c13982631ec08a8c20982704640878c129e0716442e44f01876a14ba77fc44f09013b0603883c8977307bc2b84bb38caa0a9a5d8c4a309792e9e76085b4974b2e945d98ba302222ec25d2cba5174e04545dc4ba58232043c5d24efd834a131231dc63b00c5392e6818bda8007002c0018e4a9a070e2c1c68d0285b3169c16c8ed29df70e2c5f747df8716343a328c7df0f8509ae328826a9df3166469cc53b0d9933ae6758d2f09b234e23fbc2f30fed185630a80448bb712a427f457f8b3e15fc6c141cb8bb6072a77bc5870b16066a77ac15101c93bce12681ca9b3f0ffc6cf869a9de30fc41be4dd58a9a12c427c4627816a045407c4009848a025c305400185ca084431380f7000200246ea46278c4e19fc321860303fe000c0304dd5847e3752777c33f0b193bb621883c89dd7039400a808e9dd31b8c35b84bc9dcf15ec1554ee585c23b4a771c3b5078d141e25485068fd31fa41544ee1875e0f1276fc49707913b7614d80d705850d861798071046d0d3e1a7836100393b6e02e805b1c49344e12e85589a1334245f283891a253b665e58cd50712335a76bc6b30da13b562d28ed38b9e17023efc7df0d7d3ace02b805b1d653b460da82c49d9f33e462082111a01141e28384ce9d9b08546164ecb85da1d1a764c05d00b2115a763c5a50b8131fe608821318fd3b1671385329d870a142b94c5998b231440888bfe9d831b8c32a866e9d7f1ac432c4ebd851a03341544ebb80ae016409c4eb585da015c02c8eb49d731b8c32a8dc89d6f017402b841307893ad60bb81369c7f017402c8e3e9d6709dc11a44e189c21632758c2eb00ae016c13b82369d5f06242ec471f88ba1c7a756c41b07891c7e22d871e9d57015c02c81369d53005404180ea982f04640878c16864b0bac19245eb8bd60dd2753c19703321632752c24b0292182a751c09701422e9a750c0ad029e023a74fc3f107013a76128821f1a87063c10546e58dca350a6a5c4c51a9616c274dc5591d3317b43744e9788960eaa6eac21100c218146ea4e958dba012231dc63b0c013a4601d801c8c7b12cc2d4858c84d308fc134863d1ba939d611f8187041e08026d7cdaf04d539660a880c101d520461f78380901b0fa4748480b852e0bc415f47fd8cae19ca3fbc07102751f0e25184be8f4713743c1c69f0d690c9613b83248ed306d415e47478b9e1712391c7470e461e0c406845f087e1fda3a3c783101a1d1c2e285cf0f861e8c17e88108e8f1e0c4068051009e014c17982f10e8e1da43d1828f05ce198c3248e590436202c0ce81a51cea1ff2749c3f30aa13a4619b837c9d1b172c2e24e758a2e395a3efc65b054d1e0e40887830dc635ea3c1c6a70cbe1adc3c187fd1cea014402987df08660d0c3d182e70fd315ec25e47df9022014402a841d08461f7c3f44e6f88e211323c1ce751cde1b8c32f8e8d0f061fda745c3431ae11e0e3c1872308ba3a2a747c42308651e0e3c187a29d1b39d47464e838b2212ac1da84531d0614ba746c45b1d171fa42118e8986c610ca743c5d3050a15b2742c5d10b893a0e29c8e8188c6172273fc2e90b8939ee14b82c09cef0ed422c4e759cee39d43f48423076a39ea73ec36309a539ee391845f0fee39d43f4845308b211ec73cc0bb020939de06e8769019239bc37186550cde1e8a73ac0c91022014402a845d0e4603743b48e6f0dc6195435382a90afa1f7e22684710fbd198633086570cdd1e0e408805100a60b9c182828f0f060bf43b487c305a20bc42ea8e7382ee0c7a738c3b508a539be6bd88109cdb19ec34c4e6b8ba61712734c3430979399e06d84329ccb12bc256801c9cc70ed4730c42308a5397e24f8e5d82ea05bc0474e5b81ba0b0a72cc04f00a60bb417987c30e8e086613182189caf12ac2684e55851e0b9a729c2770639394602b80a7011d393e22580069c9b0cbc1c9837a861f0b941874e4b86ee380c0244e49896214ba723c151018204126dec313028236f2722c105020e031c2294da380a2010412581451b45390e03881369c2b12e470a44f587ca120a278c4f109ea1632720c445090938fe21184589c7b08bc2e2433b86760ce42c645df80a609242ef4e3b85e20af26b3c05304920b946b34e399b2a04ac117849d02fe0c6618c83170b8938de1f1837c9c6b0a5c15e4e3387de0e0a0b1c11102c538c6010838d0dba011a717c15501d538b625584ce8ad315a42e24e2b812600840224e2985ca051407b4e278aa2389625885349c4715240474e2181ca00641bd462d82ca018c2ff862c9c3f12ac29a4e1d8172039270dc32f07de0dea70cc3e306f5385e2b285c49bff11642424df584621712315c68d0c5537c600b81c48a871abc2a14ded8a6a12ac25c81c49bd30cbc1c14da9832607126cfc5f700911bde19483768de7103c2b946f18066029c11886ef825e01ca352c01701860afc0e2457f8d4a15fa025c5f700951b9e2fb80448c77185c068433580a6) (ReplayFast.packedGroup 6 0x82a846c0d30039422e14c829b0039421e14e9086a11325d417e8986a10f0a7c00e50858b9216645728b2385fa2c8a841c25b03b54206555830514c541fe2348b5aa0fb3b741618299003941ee2e38d1aa0f3107c2388d82a0ef118c2f8507580e20f12839c58b059d291617e82ff1489225642284711085223617b88729117222c44a84711119224e44e84651125368e0c28da2a0e30bfc837c2fd14a141b607f8458a0d7169c83340bd817a02fc2c6459d8b221672834c08101160602833c29f059d41960c08132a0c73ae46bd4d678312359a830c42b08a9417e2c98b6c9e0f3c1c1534bb3834a2eca82ec5550805416e197837ea09b166c82650599f0615ec7895057a0860af282ac41f086d16762cd859d14e9414e3478698a0a31054203808e9e6f16545b544b389663cda706c3571c19413e2129044a09b35d4825c41f08e210da789cf13097d3f362078fcc9f83174c7e0504984c635042468314a06b1acc32b82ad054e03242bd90350865411e6a2904586a210ca821c1ad03760072820c5a903ae12cc1bc84fea07f1914338503d8cf217f2789c6b11e2540ee2d2850b1da540e6036813aa05f0694817503785c23b5281ac34309852d66233846916b11b5e1fc86d6933b119c4ce488b88ce11a44455033834a3bf410d864b8c961afa818c45b129d1b5e36b855c8c37195430d502f851a1942816c33b070519d62f68674a0570314073502988d23e022d1c41f08ca168a813c599166140961318558a047146c7725021a0023a646c5501f8dd21aec26e501d82c20c5280dc519203306fc26a501787ca0eb41e0501587d6120a756c05700ba01ec0438eaca02716442cb85931529404625781af09a5403e22d8a20a01b402c51284651431402e2348467141d3aae03d808303023aaa804c1350272029c0c0500786820072802c5a903ae12a428484fa9aff10742be8d7e9b8f0a346e34f4188e23d02801c4711e053a6e74d8d7aa00314ec2ab4fff89fe13ec7fec3f106f53fee22d89b09ff311a42f84d7f9afe10ca7fbc3631e293fd628985c09dab144c76a4ff387f2166429d84690d993fc60d28591176536166c282ac976735ec6a686e30af62eca7f7c03100e53fb622f88d6932b117c4ca4feb8b5212d42c64fe9806202a40394fe788e2119c5b24fe5944a116c5174fe380da0d941e44fe19fc2234422e8a1a9fc3116c22f88ce950b2a1422d8a7a9fbf261c22d89849fbb258422d895e920f241c22d89089fb712bc0d784d09fb30a4c1544fd7868603242194fd588463f4e01d8fd1806e10ca7e7c5cb1f593f362e98ec29f6f09747db4fcb814e01ca7e3c3731f8e16ca7e4c69f0dc13f1e37486bb09b53f1625185931a993f0e14685a10d553f06142831c9f7f14642b94fa98b523ea27dec08902f53eee0d28dcd9b9a351a7d9c5cb1f653cce1428f329f73104c24f4fb782ae0c527dac4130ad538161438e048a1b103c286856a8a3f103c28f4fb38b4e14843694fb187ea14e42b84faf834a3bbe14682a6867b0cf47774fad8a4215aa7d2c28d1f493eae0eb85029f53075c27f4fa78b2a2c1a7d2c19d054d3e8e28584f89f4306e41194dcd851a37327cfc3e108353e7633782a9051a292a7cdc15f02b2227a7bac2eb1ee93e6606a801c9b0b36142da4f4f80ba00740708f4e9ebf3d7c4854f9786ca399a7cac2eb0e8d3e4e05d80e09f23089c11181f09f1f03d472a4f8d802e363a7c5c5cd0b893e261a183f51d813df620985d11ef937166e2866e9f0f0cfc19884ce8a0f0d64283410782a2041a7c2c0af08353e0e6e685b49e2b141478a4f6184ee3d827c0c5990a76172210fc1f9043e07da27cc5a509f13dfe67e8ca1091633fa7bec27b0ae137466e883149ef711c45b047fd8ffa0c52303c0a50c0d1bd672a86f51b913de617e8ae09eef0bf45c84f7584ee08ea288c51109f53dce28484d09ee300ec1e44f6f88223db61ad83c89ed70d9c0e184d298df31bc2e38c6a9ed3052c0474f678a3213427b2c53b0be13d8e0dc84d09ec306e411d4f5f82b621ea7aec3a1072e13f27adc27904753d662c8859713b1367e04f8d9e8003090c00045df828a177a6b3c1451acd1a9605c86a49e1b16647864009809e0022752c0411d490c3e124830e8d970f4c3654f1f87ea3c7a7abc09900c539be20f8e6e9c63026471841ff849207fa7aac3d50d893cc61e68f309dff054c77f4095805202527a9c14d01c93bd60608ef49d47027475146c381261b0a0cac25703293d4601981c49e9f0cc42194f4d9e921e7a001c4d900053d2e29183a29e9301440298e549e8f0fcc12c808e9e8b0fbc7264f43834a086a7a0c59b0b911bbe05386ee9b7b157474c85b4839703b40118dbc8007000c0e54f3f8b3e16542cd8b9e9e7b16a41bf4f1f87163c7a79dc1850496072279cc42308a939e60a98e789e6f12d400e45f18b2217c279ac32f1c313cce2e985709e630cac1d54f2f89d23bc2228c0c708a2363a77fc3eb1dfd3cb625b83b30a5d3cae1798e849e5306340ed47a389461f0c29d87a29e4f00d40394e6d868e39b41ff4ee98b26128c77485b09de7136477945f18be21722792c635039137466e885b49e47111c07c4f2184c60c5278fcd23071a34b278ec12f0b891a862ca86a108691b9e373862e812b046404a80628c2f185c3114c218052))) (q (ReplayFast.packedGroup 6 0x4ea445c88b11262292894c4b10a6139e622c8e7908a544860d290589d431424666c4a91b25332e1f98ea08da7169c3694cc9999a332c1e98cc8999b0f3c1ee8ccca233108c73b50b3896242ca88ad121222a44626f9c3d31be502fe05d80bf08a9449e1698e34a24b104c1e051238a8e3922890c1192231447e2c1907294bf2c94553830514bd000e1ee8002a23b024c024511b87c60e0262dc2d703ae07ca629cc0318b604446295119983e043c6085115822a31e274cce990ab9444e00b80e0a22302f4070510f8a9e0824298510785da04da373cea7041505ae373816a98eb31d41c58c70a13b1334684439187223cd2804c021008d04160a981049f4b05540744c0f80a601446074269830e083c1344f8b85e63e2a7b9c935105205844864f23908e210c23488509daf4274804482587d20cdc1c1415f88d23b5c0b0815f10493b5e43b815b120920be4178b1910fe056c489482f905e24ec0ac88a4905f05840af882e9da70f7c2a2446b8a7e11ac2e4426b813a09ac0244d91879a1002684c03b03892ece06e880a9273155c76b84bc9213133c1dc908e91c7075c2d488d1896213ea239c4730c19071e0e382ce8e371aec37e465b85d2441a253c9090cb61b8c37486b70caa17b4253903705c2173c49a871b1266234447189370a761f0c2ac825d063a0bac88f48e3850a148488d48d18cb61b8c32a871b126640dc49a86b7033a1f0a38dc2e10a360b6476988e30b0a16046c884d11f4a2342253c4a711ed1afe2e982850a3215b2253c4a71266242432d86e30caa0c1447186bf11a237240ce9117126e1c6c29d89350e3b12ac7b9471b9212129c499865b0dc6195418288e30d7e23446e4819d222e24dc14789391b8a0c1c18486e11a921ba42f6871d0e363c0c5d98557220a3a6a5d9c65f0aae3a6c1e88265041e18241738621016a3c8a35fc2e9037a441a253c9091272164432d86e11a921ba42f686e30d6e1c7438d86bf126e342445d8bb311a20b74174910f0aae3c0c2ac83d10292097412f8265063618242ff88f7060a238c8839109033a365425f87c31a96129c49a86d51eae075c613510f9272164435f893711762ecc46882dd0a7214ec49a84b10a6223dc0ca830511c6443614b8d6b8b520b3a684c9090d7e24dc49c865b0dc6195410682771a1223dc484871d0e360c14183830911c60b5c6b5853b126a075c0f84d6b8dc2352437485ed0aae3c0c88285589a1306740da9118922f052418591048d7f1afc45d8285122e0b5c88a491785d6174c18e46bf9272174c2c88bb31cfe234232dd1111176444c32d910d05c23b4c2c285811ad613444688933034a331a32dd11d126e35ec49c903705c2146c29289351266245c251853b0cb609742ac86cf0da21adc35c84bd1e1a0d0c1b58389070e34245ef83e71aa9196e6bd8939206e24d428d89330946173c1709111223e443c25f82e90d7e23dc468865b1b91447e45d81a511a20ba418e511da23a1484886511da2260a146bd893922370b840fd51178a32395a889d113126e44347d99114a227444c49a819d0a7635ec49c82e10b9e445c49987c30d7e1adc32d86cf0ab2097418e82e9223323dc6e488d0a22f146c16c911591c60c1447b5113a06e4432888c27705d635ec49c910f85c2173c18e510d9af624e2885d03705c2146c16c8d3f03e5068e0d18dc8a2130b446c0510785a238d2882c0a507a23662881c03b2145440626c8d109b57052c02c80af1b5537ce0528df29bdf00fc6f750ff94d2116c53550fd804602d4087809b21f703e48608046a1f302d409f80f88333082c0cc852e9ec712ac7b150f7895614c287ac0c91d1d43ce1ab8432a1e30e2469250ef8ab23a6674c85b08d570a3c35550ed8caa0a3c6bf86aa97b72f2c26c8bdaa1d70e7c21950e9879e367a78dcf1b09a53d861758f608f4716643d1430f828a0c3a873c071078d410628a90409f9b148c7e64da18baa3682872c0b91ea51ff61c68027008d09f63fe866e84df09f4137808ea1c70334337476985de1da2870c4cf1fb60d3a86fc5390aad437617785c4a1b7067426250d9851e435e0668d869d43095475050d58a62065428150d386c638b21b4c3690a323f6c1b18d97099e161c21980d5003a434602b805d078d433e02c805d08b143364068e370781432e2e18572a193020c2418ec884eb09d42a5856ea18f174c6a750c58b52075c7ff4d97895a365a000c0970001406e17e89dc86d30da480d50c3839e066a860c6210be913de27b858c90a70bf442950bf8b5213fa85ec423084e363a85dc14b1b1d41fe14f8d8e9fcf3f9c83f8b78a137426c594505f9e7e417a069c2f1027604dc06990b0a1730b342c650b786e62dc285ac3f51a750d561aa8425086542ce2a38530a163016400e4ecd832a42aa676c5c3027532f66768ecd19793e367c6820aa147017485150af8b8615b2856c2ff05fa256a855cd5d09f941860809060a153094412a8530a14f094410550a58076133a7abc02d1ead428e198801c9c9f051472750a1811a082a0c6c4330b06162c6a2818d059d405680a8458a13f03f484ec14d0269426e57582f7153534166828bbea13338dc778856ea12f03fc22a50818b52421c2c65071a0e2420284ac2fd1485424e0118046a12303142c64efb9a5e3bec69a507ba0f6345a847c5350a96) (q (ReplayFast.packedGroup 6 0x85610a8211197d158e12a8563051113de174910889cf15441f68534872b0ebc7244269804e0e3436a425787161b520eac2450c15059e1e783870ded057625584d282270cbc8a7400b8016044c0724075889e1212005c00b00ea303412d8bf902ba09645fd825517fa302c6fe8bff058e03045f982e502ce07b45fb8235041e42b4134415d801601d4606825b17f203045f9825917f60b940c4916f0d5901d6005815d17fa09441298bfb17f2075431a807509ae1a1203ac1d50c6a002c0ae8bfd04a62fe41288bfb0312139c005815d17fa094c5fc804100ea03045f9805122de07548b9860922da301c046801906fa0e6460541d581822fcc005815d17fa09445fd82e504a62fe40c4916f09ed057612b8c0302ba2fe4005808d003207541c1425782ba2fe45d1803f01822fcc005825717f60b940b3807f0166044c1ee85df021a0e54188831302f62fd21cac16704d245720aec01902ba0f4c1ee8c07180642e4605415d82ce2e8c03a80c117e601448b7800b011a0064089815d180613640e682c701d105761c1837b09ae0e146fd4075818205145f9400b9de62fe402080c117e601448b7814500ea057400583cb07e20fcc1f6861118063024602869508961b12005c07502ba03045f981451de62fe402880c5018645bc089839509ae13c460186c717f637fc2958c09180a0f6c225800a8d8f45bc0c482e50d0a1ab631a84f79b4e080a1cac0150226023c03a815d01822fcc7798bf900320e5427b86ad180913de00c807509ee4594601815d01822fcc028916f028a3bcc5fc8041002a044c04783950c221a5419681131c820eaa27bc07502ba03045f9805122de05147798bf90082006400a8113011e0e54308869518121b1c602844b07560cb427b46c797e61ab6020852b1ace2fea27bd16518050e568b28c03079e301c20b855082bb0054089809122da023c1f38c0680eb03045f981451de62fe48b780b3002a044c6068395012245b40478c0707c60f946018c0909b2171c03a86c71da501d68b68c0707ca30241f08c05089601d433f86ad01f211dc086848702ba35845fa4395981a13dc0608bf300a245bc0a28ef317f201048b986110d2a183c35780191c66302478884d91806302c412837f217230141ca8c0708963cc46004f118b8e45bc7694e33a2e600647198c031f4a3bcc5fc84d901822fcc028916f028a3c428b9c3dd07b2300c4128c0489ef044c27b85a901d113de06280c309621632279c4f309ed45c62fd866d0d9142e61cc8e189bcf0f4c127860a83cf0a7c06290b882272e8c6f38113180e079c601808b071a39346004de78226301c6f383d102aa30226f3cba31bce01440a88bf29bcf044c603916d1bce3bcc5fc813d049637ea8b6c09f1745379e5d184d703ce300c09e808b22de45b41be880d065e301460080551bcd45be779824b17f145b60f38c030736302a6f3c0271bdd079e0898c07029a2fd405183cf02a22fcc028813d1de62fe4020824b0d1a1a5c0aa8c090916379c5d14113974605345fa809b02a22fcc028815518123bcc5fc824b1816010409e808b00fa079c60683a117fe157c20d848722da300c1ed860d0c6207bc5fe8313022545ae2b1841a8db312c429584fa82cf02745d141138226059a0f3c1e7029a2fd20f3cc0b17fe1b640f38bf88db3022c8b58c0b013604f401f824f02a22fcc028860f0d5e055460485c70db23b4a8b6c39b1c9a45341bd46d989ae136436c8c02a2d70f741e983d91806301c6029169872e3572779cef31815459e04f8deea2cb0fc41c15163815a370a8b0c3cd06560ea2303c5550c0d457e06190909bff14ac6ff515d97fe077c5fb51598282090c3464e9180a60924305433386663a4236ac09f0091002e02086110daa1a5400583aa9de7079c5ff44e79de6300a270c4e709c1453e1ca8f2ea22b0a1c0fd509b928211745c14f799b163f248a74c59a22a3162573cf79163d2a568ac915b14be3ba484d4a5f94be2b9c17b8a94a2b72a4459082f715c545668388a4d1dd229768ac8a5d060a2a928acc2ff05fa292a526ca5f05fe0bf452650ada15a25ac17b897e911b214c446887ea2af00cc1e451559e5207ea429c85310bd454e838909aa2a3351c5484a5b94b60c14551514f8946137a8a6c339086523462a388d090a7214c42a514b85fa0bfc524509585fe4252563cac714ee0bdc58350278b36409a8a4c38b070e2f9a3ecc52b07891e463ec82fd0f21451e0eb81f8a28b06f438e4c65833a1c7262fcc6918be319463180a504d1432617880dd1d753f0e3f3845d0e41380e04390c898a7170c7554c1380ae016c2e18238978b0084701911c975b107c7e14bab9826314a5d4cbab178a2ea41078bac978b08441098bc49ca7017402b83c297ab017402d853497870bac7294bab97562f0c10a8bd49c6f203471b83c48543006c00c82a0a287075c13d850f03e93c6e1b18f1a820b11640828452a2834504564845f11e9450622e845b11ed44fe498845f16f5241e483845f08ba2c2289ec35107620f1a89dc3ad08f2114a89cc05b00ba387a89bc4af036639f289ac1b91cf944ce17781b50465130e10e864b098544c66eb86c28317118c7384185830a062c153512f8af60a9a379c52304f61bca896c4a7127544ae04980628ffb027c3fe48a5909e069445448938152) (ReplayFast.packedGroup 6 0xc3c17286670c4203ea214c42b0852007268dc4ab1953463487e46d38a361b4a46ccaf710172d4436fc2fd1571189e29381fa848f0dcc5d542018312091c1004623a1224304022461f8972081c29846199a7e14c230ac2ef1da1184e02d8f468c1b014436f460780fa022c20d460391b2460c4804191945e11c450840f788ce119459b40eb9d7216ba067cd212202337a020c3d30c0d000663482a30322391c64780b50c460bbc17480eb1cf6185461e8029022a000406786130c32187c08a80b500a20514714862719ea111474e81951a86096467e8cdb0112023411e8d1b012e0104306848507be345a000ce47191e04540008ca901da2f7a000ce47191e0534779817b1a8602b467a800119f903ae31182e905de064463480eb01860b0430a8c3d1c8e323c08a8029016a03dc33f860322562f7a07bce47191e05148c180f681d706447238c8f18d203ac08791b681d7188c17485c3032203ac717814d093e32a446c882e8c4731a40c88e47191e360416282bf1d520a6c4058cfd1b663a740ee8c3d19ea336c01481150312010431183272085188e05a80510bc2188c714480b857e0a6c1628d8118d206447238c8f1da2185461e8115000233d46a1808901d518560c8803300e606440538ca918d22f7c0768023015233f404882a31c8e323c05a810f027e0c4c6d240458046026c076804483232f7c4058e5905e20afc14d880b18d246e44058ea918d2323c05a8051004600fc17882bf05360b140c8810d0546033c30986150126027461e8cfd0066077474e801d19b633d41938eae8c2b31a41518023021a323c05a8615019d46e607691b781d6053465451b580a608fc30551b38162106a8d8c2d3101546be2c58425084e410c5fe51ad8b0a162427d51ab878a3c9c1e050c3840e12e486151a9876a39227d8c33b0a051af61b181b902b91a7e17982eb122223fc17e89468aff107c232857e8d170dcc2cf85c30d6a1af434f868b22ba3ec469d51a78972066a8d2c45d1441468e22f884696eb24cc22e8b72926b24d422e8b74986330c42b851a1a12a2af28cfc8f7019a21a28cec8f1019a218a465c8cb08ba280a8cdc45d148d466602b8234a32f117441649db93b6235a8cacacf08ba23fa8c9cad108ba24028c8c8ef08ba2a828c7c91108ba2c428c6c54f1c9123668c188d8a31706ac0db801ca307460c489830511b5276e22e8a249393276c18289c8a31303345d3518785fa231a8c2c06f00793de62c98f789fdb3fb4517518385fa0bdc476518182c2056447b515b80de0382125c24b0492333a52eca5d22b510d620f8471086929de2cb859114ed45fe7f38b8a9f7b04fc7de4001828a0002893c0b1224d45f62e98d628ac702c42b1511d829a36c2887c4b5221d366e2558d9aa013024c80450f980424472848c10f21f13fae2d68fea981f013c60750859e06421282fc29f21213f1e2ca8fc6a097166c82546a5801e1a927f5c59120bd3dbe14e8fea8a3f172c28f406780ce3dba8a6c32f22992ce65958b3f08d22ce279acd5d1e6a0f128aad15503f135e601b8d78a0a70f5c2458f3120a61b226d7c0971b5e0182725ce4b1a19396e2c085891cb545ee130853d0ab145e612e83f50ab945de22c812907893e661b18d97099e161c25784331f2e3e628baccb50b7e32a2604c14f181145ce1798e8ca2df128425e434f8a3a0d3a8b6cd5d07810d6628e8358a2d7096c0fc5165884a30948224fb98ba23ee28aec4a309b53e8617582771f4109fe17585d304fd43b62c990ed1dd1453e7fd89b8a1db0d0c6c586e321da1b82897c1a50ca1449e1f3916aa213128c7c0871b1e1943f629a852f04b21542870c5d51cfd436e29d8938a1af02b40c042ab851e0aaa71ac51b05b10b5616a8e34932b22d421f8994a17316f42e250ad879e10026fdc1a51bf5425e0d286b70caa44bc25f507197e6161c73b40f1807e03c2823ce150a69406606d8431200d3ef607690fc9e0f0a3c7834f1188460ed473c8432974712ac5f9815d1dc600cc1138ba286b30d6426a433b86760dea779c07f1f793b9e28986d295f70bdc1828afa9d2f0f5c74b4ed3806e00cc09c461b819a03bc30d861c9ce70b546c04e5b86760dfa52bca4514ad39068388a9a9c673f9c5cb4e2388f6425a708c01b041609647964dff89722fca6fdc6b70caa3b9c25f4d67884a43121a7d0e11fb639941a790189a27152c7114cef86ca10ca660c5b501de17bc3754cbf84f615ce209857298cb16442ca8b5c986f0bbc0da912698631f6411a4c258032004c0704215842a30dc612820f18612dbe2328b6e96af2d5c2348b7496ef2ddc5ac8b889107220422d8882981b0d5c1e44c0b86be00f2604cd6109050c762ea82ed1ce5042e0a8810a84ff09fc18e4c0783ca0c7249cc4a3127130160588d5a98070a3486b4c019c220a9a5ffc53921ed2ff61788e5a97f70bc42c2858301ba10cc1618bf98686436a119d129046614e46894bf78dc6195463282a68cd30fac3344bf580e23dd25f9c3b50a692e8e03980ab1ae12236823801c90a70f041e386f7815601ca363c06d06ca0f1a362cfe70b911ab62c48581059d1a560dc871c8d0b0f440a4868c83ab02840ea462990a6223417f830510c10c861768320800b0f4404c844b01f218a433f86950c060eac0028062842b085467782131981)))) (q (q (ReplayFast.packedGroup 6 0x46968d288d4a45738142b85229889e054c6da52278a12133a7bdcf7b057d489678d8e7d1ccb036c06a8e64a4473c6c73e80db01aa44e473252219d82428c83a5179a2f23ae23f4c34301921fa290fc2432209405e80b8a2ea43b117c458521b87122f8a90cc25303b537965fd8de4a42f241422f8afea13f039c84f80e8a42b365c1bf52139b9a3c14901c19d1da13e6e28c90d2926f06f4256ce7d227212b478d490f921e058449b4f5f86e63442413c8271f363d7c58a4f7b8b163dea706d0c91c193d8e28c8f6284e30bcc13844358b3610d28dec413079129de0288a76a03310bc80c4041848a01020b5c09b02d5300e2cb8c02a2b302848ac4005828e0012001c24d00053e6689c8f98a2b7383c499c0e711cb109c2194345868a129425e48279216209c0b08932817f02fc8ad485d90ba0334472504381ba432416e92029f63160c7d84f5b80d63d6a693cd271a5e0e245f744258b16109c2129043058146be22f86029dbb01b401e4bfda19203745fe91af1dba0a648de521194fe116c543513f88ba2a0a49dd13f08b6117449d520f88b6117c4945203a35e480a906c2c1208b162c8228f7aa417239422e8a7aa41322c422e8972a40f477c82182c4a407411490151ed915e117c4b0505795a6116c5654f7b8532477c677908a9aaf0f3c0b380991aad297e16e82e90b16109c2129056913f227c22f88268db7108436d48a188be2282311c44b0c4529365268a5e96af2d5c2338f7a9c1b0b7490343a3881e0d5c706882507453ca614281fb03f23ca412d91eca40f03741788e2f057e48161af834d2115397e2318e5ea40703640dd81ad24013db60368f6c81b30bc471d82c501b2422a900c2f10502422c15f44cb8b5a0a52241c4cb090547fe356900ca3fb02041444fff8952176c1978ffea3f727a451e82fd13f547e62ea8d4ea3ef10a422944af837e06bc00e44ad895a12bc8ef51f585e23a1284cc08b07e605ec24f501793c60bf44fa4483885a163223fd01709050a1e406847f21320a1c13d91aa997f174465f51f39dee0c3a7a5c40f1c1a0d5c7a551f18c6e46aa7a5c8251e9547be0b6831ea3db174c2b64199833214ca31bc07d0c6d47ae2a3856aa3d3108c2c651e79a8a42028f2c0cd1241477e06f91de9ffb0cbc7fe44198906054c22c440b8832102c0474fb58ba23ed22b9c5d10ae543fe21190fea3c7117c48251e181760422135c24304d603ca168c2d11765399e2c5908706be399a8efc0d7003947760bc82d705060c6a8dfca3511564364571519d92161174585510183b242fa87fcfd51b5142ee06a830ea0fb0ecc4294e878a8e3a1a6a9cb3908ce11c45964bfba19246ba5fcc4631f710a5614a8abb0c2b2d4c1828a70852b2fe430a8bfb1aa60a541828597123a28346c380cd1111354e5fd8a73139623746e280cd10ad2fee52189dd0b2e0a348ce8d8697f3185457d8bf923be2fec1828a0d22424164880899a97f729cc4e58ff120b244044ae4bf9956a277455e8ff120b244044b7461597f218548ee8afb05d20c1448e845f1aa62d1a5fcc61515f643848e846158c2a477457d85970b5e1b8c35b830523be432406e82f121762d1c22d8b3f08463e5c822843317f241f230ad1dd23be43245398d7b15f61b8c35b8bfb0c2a42ec87f84231f2e46fa30ac61515f5477e5368305169547768ee91cf21c22bea8eecafb2176110a30ac0dd0c29476e13b81f086431754190461585ba18528ecc4b117e5468629c91a89bab15342a7808e95f7468452a91a115f62a721f4c54d1baa0fa472451a1a3420bdc84a8a72a293452472451d785ea1712876c4a321d9186e0ad861aa3ab117c48c51d3883e111c21b4af19206117c57851d191ba117c53551cf91e2117c5594a6991ba117453451cd91e21174558427984da09e404751cb9236117459e51c984b607d28e3c081011605ea0ffc1ff027147160ce8fb6a2f345e476051c38dda067406486771f6d47060d28f06a37f39dc1da81011c2a308a8decf9711193ede3fb8fb71d71407e179901ea377149c0fb4ed79dea3b5a8d8c0dd23610a86150833aa37309548b54a079f8a281a6b3c5871acd3ec62c3858b1f61381e1418e06a36f117c48d518383d615c28afcee7110945266ae8502a257391422b4dab80e21fdc76090e71b5604e2880c19d17e943c61768e8ca1ab3ecc4ae50c189624352377c0350ddd42ee16e831ca11b19243588d3d097e07f42508530a03f01c411c4c33806210ca5ffd0a901520a2233ac6cf204918167908675204910260fe8bfe84270bcc4b741ffa17604ea015c02b0426061c030860503fd0a0606c908c84e301c475c827105021fdc09c8c3308120ebc83a4d778ba235da806d15f01c933961c48ce49ed30ca41a3432182ee0c825dfcbbf17c2122c5ef4f478b1610ca78fce8508853b460648f1a9d730bcc038823a9d5f174486e4e2f81ba0bc4219858b057d38a62518373097a1e0c7864da58946407a67ec35d1b3531766aa8530924f249c5f690f11a59308e297853504b21b9a493cf1f22922fa2005c00b022a044462e400b8016043c6114921924e2484238893a986701647b44191a01a064450d4097812e30f40528c32812f025c04c8cfc982b310408c8cac94ef013c02a8c148ccf251c4978471124918862ca8a76861f35142194145828a) (q (ReplayFast.packedGroup 6 0x39221d1c45d07462c4c8c982f715050e8e1d182ff060a46421d1cde114b10b064a3845d17150af617886b3006a07fa159c1d105be110a158cd1324550a1e406837d00363f9a123c92306e624f20e8c3a306ae074415983a3056206c415e82f10b86413c1608521087e0a1c0bf8853158e36cc3018afb149a291472c824685830e8c0e882b305820d0c15881b115290b060de8f670b120b02563c2c1053235a2429c56d22d645523c1cd7d0b0610ca1d1c1f3056710c415883a3057a10fc0e880df01ae0acc2d58eb71c2a48da1d1c2bd05e2037c17781d105761e0c88a807301ae0ac41d181f71a7e07ec60f912707911e0e0e885230a42110a158c2bd0b860bbc0e8850f0562151c85991eb032a3d72158c2bd05de2dbc0e84253a206186484741d184a60d5c0e8425383a2110412981f383e60ac2129c2bd04a60acc06f80d7085e16ac2c686198972214a129cedb04a618640d681bb061d1866158825383620af417781d10576145417881fb03ee094c764458fa1520a2212dcb1923bd07ce0d681bb2089074612d82bd03e607440d882ef037a10fc76680e883e7096c21f81f289c32c6400e41f389c207440f983630a4d07ce0e881f308620b020f9c2bd05de06c42c48299057e01fc8548b570c3207ca270c2bd0562035c06f81d105de06c45e6852703ee34fc5638c1e884b39647d28f3885633d1c16041d1a28a096c15e8edb096206c43c181d1084a10cc1a184e1033a0ac42c74e0d896246346a1853489c3074476d920c83a30af417882ef05660aec06f84e1221e07440d8843109e73b240f844e189623b6c6a284e10a62065485381f089c313cc27081f684b70af4177825b035a3fd470681bb057606c41789082a14313d48f850838c062bec5268a4502fe0dcc72c80e9175601f40394ff58b863fd425881b1037a3ab415881bb035a0aec0ce830f1a8a0d0c2c7c58d0b1e29746a591529c1b0df425b8e0ca08b3bc4219425b84b60b0475690449f3f3e7c1e3425ba1060af40d882ef05e2037c06b8ead1c2a096c0f8843121523b2212dcd3f1a06307c12d84e6a1070af42e18ff508853b267f4828901620f22717c60315f629141238a4c90a73854429805b183d3846764842908a92d5e5ab908303e51e0e2e68ff489b7128c26d8783097d2dde2c58b7689f3144c27c4bcd837a05725cac4b7163338445e642bd857a2e5471782bc95172b6c58c82f71515423e87e808d057d404e03f80810aa1214e70a8529010a214a7f3c4b71fcd2d5e12a8288958f46e42a891fd22a9295e8098d4a948b2b1c52b8305148a2a7a32dcb570cb5422e92081fa9aef143c5b785471aed41f629a8ce50a5d410e8c1856a9de3161c5ea8d449d9b0224719852722a90af675482bc8ed320b422f88a2857b0af43b4829b01cd1ace8458e110d650df61be8ef1101a02340cc4b6f8a1e42cc89185471d990af615e81bb035a2dbc80ac35120f93f9e847852e9c67022403e828889d701fc040820b0aa214c2162c1fb03e213ac2a842bd857a0b1414c91df0b1216142c5923a9c1b0e0485085369ad348640fb46b38b122f3484544f78d6615ec25f42e988b62a0216ec4b717990afe10584e68363438416e81b10e8e0ba415f84f71d52162c902843283631d1c7e681b099c7439418d4853896e307c6af8550856b149416c41b181ae0b7415a910d036206ec0d68852979b0ecc29a4a5f832a074c2734853a1ca039418d808906f33a74671434d82560f1a1a0c39f03f10ad682182b4867f405422a42b586821d1c22085ab01ae0ba475481b1035a0b74903834d14be0ad40da81bb0b1a0cfc429434181ae0ba475481b1035a0b74903874706f2297c1a681bb09660d025abcb57170a11945b6465b96ae2e4a0e0cfe71c6645fc2328b7083631d1c16e8d690cb60a640d881fb03e214547068bcc83631d1c70681b105ba196c13992491ad20a6414d85890b163aa43a382e9240e48141bc834083630b746b4865b1d521d1c17482c5240a09dc7f483a10791036606c81b103824802681cead1c292fc66988d0317e10d061d98340a49335a40fb829903b5491e0a98dd4979b2f340ed5245822200aa5f5c44b17d5490e65a838b196543261e0880d124d2e5686480dd1729486690c81faa47f01a420d47478e8e48fa920c4eb03e148fe87084428e8f0ba43a345379aba14da673cce7179544360eb910ca47b224444d847111592f365e6831a96df422c5b7523b8766308a7bdc4cb110d354e6ae8bd88a6f3a7c29b4ce799ae0e2c66d44e789ce14c2672c2590415338e60f8d5509ce12dc6af4c1f8a6214cc02e8e1497a3024c04d8c1e979f3a7c1a04b3999c62ce2276c4ed06752f3603f808902f92ce65e68bd081ef354c59c80f7168d2f365e68387179d338e672838d0716338a672cce519cd392e04d81689a070e2c69b4c7b9a322f8c1c68d0697b3392c5ec8c7b17bd2e561a88f7a96c72f8c68c838b1a212d665ac8b6291cf117c4734b778b120d025b7d1df057d2d8e5b18b9508e22dda5accb5916de2dda5eccd03070e2f621e1c05d07851f7e3ef8d16a47335847c25237885e16327fac5a505be3fd27e4cfc90b613f0e71f8fc28c7b18f42599080a46b067410d50f5a1ea3612919cdc9148d48c60ce9058a26f3c6c1b1913703860c3a917c05b00ae08e2916c0a307fd) (ReplayFast.packedGroup 6 0x1dfe6bd86e11a921ba42f686bb0946400429d8f811e1a122474d814900861dfc90f48e791ce24d268dd1ed1fe23f825fecd7b0dc61adc5fc49d389622752457c0010ba6358c0c58d7b0dc62ff489091ed0caa274c4574bfd9af61b8c35b8fe117f3108c4b285611e2123161828972915f34fc457418b9bbe2fe46bd86e321c219540c584b1118a11745fe83051a36448475e88309a3727544f04bfd97fa44844ea895e97fb27344eac42312cb3c04738853920ed062e6bd86e321c2195468d845d0316259489089d39d7a0c14418496592ca274c18289e693a712ec5fe843d0995259618289e8831735ec3708d49031644844b290ed12b5062e4ea89cd13a63e04211818a9a374384462c8c51a36448469fc3051161346e18288c6918b22bc7f888c497f33adc2098f330a7205e45fc85f098eb11a448f417982e205e262dc0371be2038261bc4b121012ff66bd86e90bda1aec2518ee920020e1c7864bad89462eb25fdd12113712f362878e869533270c7dd8a9897730b5c0eb90671bb52ede28a8c5a886f10dc50a4bb385e636aa484c55f12112dd606a901896cf020484c425584aa47225abc0011b512b9e0468d1a958f10cc01e91f292a340c44a84a619d7e3bf2527c24520b9244e71f84232101239685191f6876f11e41db8e6090ff2ab44ff887f21c6244a41ac41f0d551c962c38e65086513d616b827e89e7003c06d81fe88b3239407242df82aa3ce2169ca4f15320bf453042c1868642d20bcc1791a250ade75390a70635094e1da8f0121fa0fcc045912a83a344c471541bd86e629320ddc3b51e0243f480981b587ce46aa0cdc19b0b1906c68688e148337066c6a240df8962452206bd20f16e900060da82d3052e1c940008441036200040da85a71f660a5c16f8ead0376035c06f82b6837700040da85a7052e0b7c6c08e7b0b8617040f082ce836310fc00041ada0a20f12078c42907621164229906d024a13d41e24001800246c40da4001836a30dc0de82d30002035c06f80f1035a20d2000c1b505a639ec0d681bb1de22a2c0d8800103a107ce85b8b5283a3463c16082fd232906f60de81b505a630dc06b80df0f46186407881ad095a13ca0dec1b505a639ec0dd81ad1de22a2c0da82d31cf606b40dd8c3703e6094c00a81bd06ae149c82d80010886074435681d301c641442938b6323952a56688921b1a0d24f61b384d2926f0dcc26d42b79c2a0b3c2c681cf1de1096e5738b9c83a3297c15f90a903f100060008c370369000649b82b704b6000428781d10b52075c4684561894239a2201c5610789000649e81bb035a096c0da85ad1e9603c400a80d70002110c7da85730a92038c70240f18f461382000c93d03c23fac2d781b1036a24f40ce81ad0376096c15b8bb31e9607cc1a18d810b8616b422184132086152c1058a95158e3adc2708ef50a92038c77584851f72029c6078157012214e424385530dc61b8435b8d49000213145908b0b20062c02000c6eb0bde1b8c35b8001049603c4262909b0be20c0c1e88402958f3fac2d786e30d6e1314455886b05fa21ea54ac6ad17e524f60da8297056e38ec73d825b01be035c3d184e1106b073c0fb81f11fd2159c77644e19c2a13823d1c08301c9071e0e387a28fd70ed4082425b836a0a5c15b825b0e4b16a40eb82ce84b706c40da82b70fd606b40dd8a95033a2ecc56380d71fd616bc37186b704b6467480a893d0039096e7f585af0dd217b437186b704b620d484d425b9e261f0c250872504b52b1e0ce8bb3208a0d0c7f585af0dc61ba435b85ed098a426c8ce8835958e20d458cc2fd15bd2b1e17e8adc952b108c0da82b717662a2e7238e7694b73b240fd493d8e4a43441a18bb08fd706d415b8e7b01ae037c2d6861917aa13ce73d8bb3052e06c458c91df039e066c8dd820906ae13ca392c72508ba1faa450c5950b262d9a41ac2fd0a7640944bb482b9baa14c240dc4a120f914361f990fc874714ec81242c388ba23f215bc2d303690abe2098bb91f6909d6450882a84db20d422f881a836b24dc13a826d1d5e06d213ac1b104da06d40e882df22a647d452e8d77149a3ba41a18e8507460adc74741b5836209b413a81b504f60abc1598071235d0ace545914b14b509d613682751e960aca13ac26d0a1e42cc2a38b6f0a1a065420785c3235a09d46a18e0f0585214e63a8bb68d67103c606426d926e09b229bc45f087a2a2214cd1ab00fe404c0cc426d853209b41ab893289e312c4298819509f512de058858e884b163c0fa429983a206c415b826d05be10f4709426d83a20b7c14c81b105de37940e882df053206c413682ef1d1e0e8a177c34315290a6e29390c884db074415b82df0532149c159826d03c634fc14d803122660a5403986f7202643241de8532857b396c29b426d83a20ae416f82990a4e07d415e80571fd2088c13684e7096e12e48ef42bd83a20adc14d82b2855f0bbc11d429b88623c6214cc299036a109417882bd058616141598ebb05360fa475c87f702de09e214cc1d1084a0acc5fd82f1057a3aec14d86b309620a640d681df055e13c427e854f0a9a397409d83bd20f90a6621282f1057a1acc14c82c2857b0374212429b884a0bc40e881ed17f90a6614d82990b120bc475d907d076a0af2359cde5084b06c421283a38746180a278cd5d09e2))) (q (q (ReplayFast.packedGroup 6 0x393410f9041072e421c8ab81f6843f075c25884fb0a9e0b3c2c590bf07e23574611821f1c4d2fee1d990e686bf14540eb85a906be0b3c0fb858b1fa121fe2d481d710fd2fe64cd81a514191136771844d247e35c237bc0330ded2f7e6ae8f35078d2f3e6db8bb0975b0ed46114b938356430a309ce711e022fcc73b863702a6184a54cc1f3173d299628a914694af108c19f4a5399de2d5a520c3651db927d673883b50a1927663b2845b0ebd273e1da8d711dc641f400886f6938f00dc0e2499d8b5212c40de907c91db1adc6fd8fd71df9234629c908c912716447d3487f8a1e23422d1c1f703f6074c1448d59112515be037830e8a6b0f241e383af2365148e0b8831a83b30764167447f86a23cb41d98bce844f0b741a883b3044e0f1a20ad0cf2276023a177c1ab220637e48c542b180b646620dec29d039e0b3a0bac11702ea01c4179820d037a154c137810d0b5a000413d82b11c2e0b8c5f18d011882090c0108dae856305d40de811704f63ae40ce83611d8241d41a1852b0ade143c52b4175837a05d4209840f086d05d60de8415000209bc2d684bb05c610f46bb82ef099505be0b7817505610bbe177837c88af0d441d983c0882b10dc00081bd04de16b442a85230b6a0b8c23e86e11a3a35d40c891210b463f7c4ce82ff12c10ac62e1812f078a01741d782b085a701b47b84209840e407a0dec117037a01c417982091aa23c5c24d89c6837b082413785ad022e14d425d84cb037a12c476d800105c60b4c4e789d907923cd40b781751baa163c47642d3822e09bc2d682090a6a12ec26581bd1db62e54258800105c60fd420384151c32123c2c7845705a614e447642d388fe16bc3708d750dd217b4371865504de155c16991fb1f5e21fc54c48ed8962000429890c1032a160c0f88f9711d927664e783c50792271c1d783b50862170c099849f02a612124e7c4b117fe0df41de8e0d211639221becd53078106f625d800105c6149c5ca837d1a2206f452249c988622a524e3c3c9135710c409d49a7838a063c6f64535887a0822034c3c50a5e14d4034861292d73e9424f48ed831e0712473c5871c2a040473b450d8a1a14ba104c001041123161d9801c8413045c13782090b5a175c6a844a7835606dc85d918a858b375c87c420984de16b41718117094e38fc21183b51f2e39dc73885d7031604042e284e11a0645dc6ff82091e020f946028d6f0589129e2d685b5118a110c13785ad05c6129c28a847d03223472462d121118a116c4768975060a2582462c9b1118a257a253c6e104de129c890895108b6239a4a8c9f5139e0bdc4f144a792a2129c22d89ab21da25ca0e8cbe303a2310206cd0d121ce0ecc06c426f800209ba2d1c9a5137225ac2d189b092cb140c1cd84fa889b02341d7819906170ebc1f383c084df045c18590c71bbe045c18580710b6a1b8c35b844d02da05cc137834306ae3ab418c83611d7208140ce808f09823b841d784a107ce14ba137c117089a05cc0b6830b21ce3b0486883e11b5a09bc1028360889b045c18580711cb2441a185c117061605b4074430b861617546a7811686170c2c1ab84378b5a110a185c30b1c1e16d437185ad08663a3c2c18443086e113429c90c1073613c2226c5f10322425c7ee899d060a25d221bc8ed1fca425c7fd430b822e0bb47078135027616d437186b71cd616b42d5830b06860ef48b78c2321fa022c85e430b822e0bb4707813501ea40e42da86e11aea1b8c353865f1cd60c44822896508663a3c25c80890116107427390fd03fa0e941858437212e129c72a845b12e510de3108191086e3d942268a1e8617197c7f290971caa0c2a4b2c13512b742f4219446b814a02745ef430b92ea25ec398895b0e6625fc185897888af0ed478084571baa43f222bc3b501fe115a1fecee31b1d0c2e6bd86e11a9216442358f650a7640840a490ef07fa0c2c6cc48ed97f628ba43fc9ad2096268a08bc001022d218661584d9188d215621e818a822f045c47688550b2e16c43718655134e3af443082f705fe21ca430c5970b621b8c32a8ebd10c20c1443f485591da215442fc6e30b69215642a885f134e466c17e913e90bf195442a89a712ca0bf433780cd10bd259635b8bf914a5236e2b0896490ab045c5328a4111b63714066885491db045c47649a7822e180a4cfc4a31f8d24d617f890185ee2b42476c8ed12020bfc17b89ec9203276417e89c691db27244ff48e7944a273417f89f291773adc20985d1076a17146b883c5006a01ac11782290ae241c482381031a2511fe2c8859708fe3d62457c5d123ad1dfe28791ea8e573bbc4a641178002045c3bf8ddf05d63fb42e2872b20b20674609893b08be108c1da8e771ce22b6c0a990ed1eb62e4c6ea8e488e571cac48088ed1b9a06748768f5b128624ec25884231cee39c49238f0090370bac742477f8efe045c890896b1186165c6dc80cd10751dfe08b8f590b621b8c4ed81058d6e108c1da8f11020a0d0c00b881b0979129e4da8961133e2eb44d3447fa24225aa08bc001022d062e1da842306ae398473b815308fd045e0c58bfd022e0c148a042338466116c22e88ba8467269c22f88b8822f2ff4457818b1af61ba42f686e30cbe19541888d1b041a0bac9088fe120b206743bf88e7046607f48a0866f1caa045c253845b11c1) (ReplayFast.packedGroup 6 0x169c0e7834306ca351400e9087016616342de83f10b8a3bd423e815f07ea0efc1dc8235031a316429481871ee6209c41790db121d057e23e8eb902fe072c114815f01ee33fc65583130669057e23e817f1a0a3c2c41781cd0322222c0af91e4839b1f7c5f041cb878a14b411a4135826a072a0c6c88b0319072e22181d3039e03c40e581cd138e10c40fd8289016236320e6c5a70b82170c27985a28397074c0e780f10396271c2188a5a8397169c0eb916501e205fc0e58a530b0e297a0e5c1d706fe074c0e781fb051202a4058863703122d8c1b2801d01660fc407b8be118d632ac076818d98d630fc6108caa826b063409a41c181b629020c6c1d70b0e07940e98c06830f32846528c791956329c6578ea304860f74727413d87ce154209ac0f1026a075c29381cf0b7a3e5c08681d3041607840f283f10b8a297c270847d094202cc77a813d01ee33dc6488cc5030e189209ec47d01aa10cc1a182bd021a04f402f83bf025e3c2c682818d0382405c0e590571eee2c520e5c1a50986072c5e341c1a112453a0c6cbbf03963dfa09ec0e308fa0354219834301660434099911d0302025c809813d0a0230fc67b8c910056331209ec18d20ae0a3c09e83cb197904f609e89b2831b025c25e818d175232f40d2803f18fe33242ef418d8d6a35d423e8fdf229e268c17e907b07f225d209ec9bb134215fc4d4413581e2075c17a90b90a4d03c600f8cfd05ae007c09e80f11bbe04d40c681f8826b0b5c09a801e827b007c09e82d70a3a0e1425d835d1cae2f8c68381dd004e340404e80490bea19ec1a4413d85ae007c0788ddf027a0636142818c827b007c09e80f103a60b5c29181c11d0a102c86541c185ae03c46ef818c831300f4187413d85ae04d60788ddf0a320632078ce350885007e001843d003d000e00f82d7000616a40eb8a650a2a06f413b81f706be0712001c189003e03c416b911f026a032416b828504ba0ad435690e51c3a0b7c04581551aaa000c0fb8e9d0a61000e1c2839b00060704445865b03222d647f58cc1174e36f4877848b0a762b6a001cbe11956337468f8d0f0136000a09ac27705ae0b7c09a814d21d6073209ac0e521d610cc00b8d0903ed03c609a818903ba07940e78277003e06540f580db01aa0074142838505ae3874045813d02da3554078847d195a2f8c67c8cc71a3a3484124809b00a600941ef8dee83d70a0c13b8fef21ca0b7c16b91e1195a2f8c67c8cc71882324c04d9244836b229441c41358312007c0da82ed063204d468990f2836b06240f281b505be073616b847d195a2f8c68e8c6d01da222a0dac2731ac2458a0c4c01f05ae0c6c0a680e5018a43948794077802e003c0e2401f88d6175416b8bc3063a0adc18881b5063609cc18b84d70b52075c5dc81bd20ce1ab424f8ef504160394045813d22ca13844ce837b218a007c1b283bb03d6303c18f8bd1039a01dc191818919ee0f6c6784189858e37f40c486c10c6a369c10183cb85ca31fa191ccd707b6337218fc2c717962eec1918bd6839b0b1c18f824b03990c7e76c8bcb049637ba18bc2d7063609cc14285d5063e2f0c2938cad07960b5c1398311058e0c5c0fb8cdf1dea35bc649832319f10f2e1e583810aa234441ee8d20862f065467c824900a62f8c0ee8cc7004a026c0a089211bde1a1c88d80ed139231b20dac46b05ae05c42498499036a16a40eb91fe836b11ac0b885d505ae2f0c15b81b5050a381c18b8527079634740a4892103ee1a94072492197c600fc68c809f032a077467c8cc700a6092474880250bee095c8b38d1120b631ea0dac46b0baa0b5c5e1831d056e0c440da85271a0207e40fd8d1d1a322f8c121809d032a354c0a483d1007e33e476780531b3111ae22182b7887e0ada19accff08d60cd215bcf951f6640dc2d382d7124213ec6118c470d5a022415b84e692433ecc0e982d7126e0b640f2831b1ac23e1460481e11f2a065418882df1dea370c872809118a20cd44458191019a248463a893a866b33fc67b8335198931466318c5105ca317a60bccb519721554651433d85e601c487380f1026e41fc19e400b801631f40058c1718a931d62338c748297052c86b4d77a31608d26afc5a91f552d065a08373171935662d385cd0b811bfe37f8f80857f209488d905b078106ee25581ba831b176c1b190110956057415f81bf011238740c649bfa00212247c049a3935a268c4df90791385354e0198fca921312ac4844d3f819233b25b0c5950b262d82241d08709050d9e5ca801d095e0d9c0ae45db8b5214240eb8fff1c5914162558f00898f131c392450188c641840c844a98b4e141478a85010952075c2ed905f065e12ba68dc5a7037a13ec0e28d091fa113ce2d390ff037a07147a884f286f342a41bc4d1382a242f2468c8d12049311e0a68c22985730948a641b5850a148c2ea91dd1a26372a0ccc081075e06d40cc4c0789ce297c6a181f0926f173c49b82ed05b2301c6114b93853a2e4a611d06b01c911e623c83ad2255301677a833e97fb413c6778d5e86130c1c1849104880f02041d784072355186630c861286b70d6c0368ee2926f0bb48f74193853a073c0c98ea7234d186673b81010c31153e0d2893689f7169c83942df9dea0b7c52b43f188463bd473b421f8b4e3ecc0eb8513096242fc16784fb07e2)) (q (ReplayFast.packedGroup 6 0x1d1c139880b15ee1d1c50482e9169e35ec3718655062e0674184431790162bdc3a38a0905d22d3c55c8ed11b890c266e48ab8856f0adc1848b4906c60ba45a7845d16763a3c0648ba715710c2622f8b4305d22d3c5a89121132e377c36f8af685d32ae421f8b4323aa2d4417e8ecb15ed0ade0008a0884e72d245a88a091fe2265c139819d20c62ae2139c0711eea236205fc2e906122bb415b8b2f017e174c13982850d7e14647df8fdb121109ce18b80bf86122bb405f8ecb017e2ccc59b8b3504e62cc46bd86e11a921ba42f6853b204e0c2457690ef137e09741908b2c817f2ccc59b830915da0adc59782a304e62cc418f8fa104ee06e47b0831d2216175459a8f651e36118c05f80f6863f245413982b7165e11740dd8b2a863b0c246b18aec862f0adc7b18b2e86130c5c59b42b7966e2abc17e8aaf04e612ec59b902716621f3c3e68aed056e2cd414a85b11fe21ba44c982d70bda0bac1698fc116650b4e7b2853b0aae0c2474d42b7955e0a3c1398b310ca206947ca899284ff0b8413f42b5a12e19d2139c273056a40dc57642b584e60ad43e882b714ce000416942e980022802139cb37063a2ccc174820d04e614e43e787cd166a164474d85f10b62090c0a486e90bda155c18b9104863b151c139431785fa2aba174c2b5166e2cbc1748a6705fe2bb4137903716690ba64c9800114020ad45978b370fa23fc459a82d38a260b6c6ac8134857b0cec27f42b58bb60ad459a903715da299c15bc2ff166d0ad653380010e3a371c500427384e62cd40008a01056a264c15b9121165d0ade80280011402299c1468bf704e62cd46bd8b36856b1a541398b3509960a0e2d481d701bd09ce25884f91aba3922124ca0d1b922af2120c5b11af6164c5a641c3a03627ba0d9c1c3036600720ffd243178107165a98af905fa2aea0c7c2411e1d062e43f817482ef3e5c61b417397ba2f842258bba82db05cc0c7836902da003c01d803700660b4c7718177006600dc00781fe82ef105c77182ed041602246c7906482e705dc20982d302e505de0c7800104163a74044854b215e0da40b68d091ea2003c1fe8ed282e714640b6c18f00020712082c2b5020a2a5c0b685d31c8105b66a78e40820b04144758177050604144758a8915360924531818b12d200044eb81731a9e09cc0b68d3e83170a0c1a18a9b056e0af45478553020a23ac1da907507ea24e45498e4907ce01c41248a630316353c7c2843119d90a0e2a9810511d60a0c1da90e703161132141c10505050af62a983b509560d8c5d184d321ce0b7a15ac10511d50a265e78f80820b043422f82b50a6e2a245408a71076a108c89d8e7114ea118c0828a9306e60af454b8e85082622ec8928d73078a46ac4b48343151e02a4144868b09890af65498a9b0aa6442487e84ab151d041622f8a89056a2a042118e7108f60ed43c38e49231a37540d6810500d63832082c10d09621e1c15a8a811cfa0ed42118f011ce22a3c8c68a9b0a7211ec15e8415035a1be4035810485bf387c5738d428513069414442bd88c616742e442b588b60ad454442a185420dea15bc5390a7646a454942b588ba0a0e0bb88ea84e70d0c1b1828282e7017c1a1835706c60ef45388a8f07f2436c8198a9303fa38920b6c17715120bb44b4878702e605b4139805f1b2a0ad41a1835706c629c454783f91536436c8198a9303fa12c441542b59d1e0ba2139c2731cb204e2139c11f02ee2a2422d9119150105de13981771c8109ce13982ed1c810a0e7848a8e84e709cc14183c904e626aa141c273050612642188e5902650a0e24b82831aa225a2141c93301ba275c52880c908262a5c1fa878705062a3c3928e7d033a0aac32c85ed1a8247e4531428388262a5c1fa84971266037421789d711da1b3c6a08d4f14c509ce1418272851300044eb427384e600048fc82e284e701c48fc8a630002275c21e827285070a0c0988f1685070efc499427394e2017c4b4837d06860d8c54781a504e63a1454b8263043a192c77e42738b861bbc4b54249a0de2a6a10fc4e91d3d07ae1e686c883bb0e1c85641d38cf23cc20e6c2050471052e09d814b0271072e8348f8480172e94005838b17550626615837e82bf30e45d7838b187904d6221821f01e204d422185a7037a3ecc0af81890396036c06a82cf0b1235442de81f906f207da0c4c18905e63b5a0c4cfb31a3606220afc0f1026a110c7d9815f086230940e581cd0172462a0e6c44303ee07c42de85c5045e14d20e5c5a7037a3ecc4e3818983e238cc611415f826a110c27d85a7037a4594677906b003904d609a8fb3088504d609a84430b4e073c078815f0b82062422185a70396036c06a8431003a48843038db10679072e03885c3031b3bd409c4189831a10c40e68188831b075c221815f22ca0dfc078817f0b4e17042e181cf07e211f4656882f03962d8c0f581dd036e462c6a2830f210e02cc1df858d046e063429481d283d7075c1bf8b6302fe073c1f88cad03f6449c8d981eb1a8a10b48c241eb86fe2d8c417847d02fe10cc5fe83bf016606340e9cc6f01da2f8a0e5c17f08fa32b407b8be118d603b4441415f82be072c0e6c6071c39072e0f281e11d72057c2188189879200c40c3c0b901c1057e0f081cf02be15bc0c4415f83ae07940f08eb922ca0dfc078817f0886) (ReplayFast.packedGroup 6 0xf3c00283f500563274004812b024231846408bcb19ce008c0a680830302051405640fb829a03ea0a2c02b193a05340a38cdd01f7376c0628c0508f902b65e580510632334c1219166810700140158c9d025631845e58487004601241fa8ce721d2335a024c3f5009245b4040c39b19bd01260158c9d029a02041c980e9223e416c2718cde800b020c5e5800507ea339c0158c9d184e05340728015009200240a24005805632748728c61184e3bd46408115029a039405980ad19aa0e4c70d8d5d19ba001466c4083815a33540fc8bcb01f6309c0158c9d00120d040a6808319ae0f3c0a2c0210daa17d42ff809900c6367c086848702f903ee1fa802b193a0e140fc8ce701070cbc2168081010502b61ec8c2706860fd405683c3179600b40158c9d009209a46cf85f50bfe117c7ab40ad9796334c61384ff0c021a4434d86c31be608440ea8ce08107138c1bf404987a60f446708ccb19b900ae5e5815701da318405c80ad19ba00ac02480e701ca3bd46b5808b190237a4412838119aa33641cb844b20a6336a024c0ed18c210c466a8ed919ae009c04d807b0bea012203dc67b1ed101861bc8cd88057055c0568cdd01da318404d858b0b0a162403d8c270042058c163829d052e10c466a821f0056335c19180830156008466e8143013604441bc806119b1020e044900c80c3008466e803f028a0184667824b01f50186027820b0a5608346708061049e18e2015c0b901ca3bd40418c8102220de466c8337104a35746bc8965197614ac0158cce843f10c466a8021070a3b641c68d5d19b6386477a8cd9184a3204086837882c703b47078c60828b148c1948bc506e901ee0ab80ad01da318404d803f00f6383c0a88c8100a20224018805719ba050c05c82c7053a0a5c84380e1064e0434708843102c6333c12582e501f62afc2258cd9066e335c1918ed90bd503ee172805108de0b9402880fb028a19fc23941639f22082a054c52b19c102060618f5280f7030c0724009801216242c2807d201901061e68cd880130104613808119ae2f2c0048cdb079e058c04890f9004217d42fd85ff0cda018c22f83fe808301040b180a71796327405686930be6010404080a7015a01ec66a8c9d0152334c0048cdb19ae0f3c021816319be0e7c189915906361eba03dc0a7193a02a46698bcb0012336c66b83cf0086058c0488027008e17cc2fd85f70cf219b403d855519c2050474881d5a2c2333c2958cd880f7002466d80a7193a02a466983cf0086058c0488d91080a33642438eff1902014409f81d5236a01ea056cc9d0a022f2a040c0810082337c1cd84ed1021010604084fb0082335c66f839b043e0e047d884e2808333741d48cd900fa01fc040800919b6122c64e8e51184e013c5e5803f015a334c1e88163058a0844667852b19c209142aa80410d9611b42a1869c858b01f403f80810012336c2458c9d1ca2309c5e58163058a1b0a1d4c00919b6122c64e807d00fe02047288c2717960f441968163075213fc34845238862335227dccdd09f6148a03dc07b19c113fe2fb90f889f7002466d83d100fa13fc34c85ff0486334c05480ad184e327404a84fa8a47002466d8cdd07a213fc5e5803f0012336c1e880910d2e183405544ff82c6002466d809107fd12e601f8bca82c7058c04084b91c9a335225cc00919b60f661c68bca82c7002467340b18c1202be09f80ab9dea320203dc52b199d00260558c27179601ec715800919c202bc64e80b10282058c1cb821f03f1058e66b85f90c6201ec5e5803f015e32740558c270162334c04883d907aa0c8c66c848f1dfe3204189816287b317cc027915880f72f2c0578c9d00fa0f62004cbcb0156309c01080af193a024425c800919ba13fc76c807b008e14060768ddd18c101ee27f8cd707ba002466e80b119a609145e5803f0156309c02780af193a02442f9807b0d1a04fc64044ff872e1402004c4b90162334c5e5803f0156309c0578c9d00fa0f7c0a180090bee337c1d084ff1db21406040807d1c4113fe5e58c9d20120f6607684fa80f717cc0588cd3179600fc0558c27009e02bc64e915900fa01fc03d83d919b2113c8288d6489730e4466b83dd0162334c5e5803f0156309c0578c9d00fa12e400485f7008a13ee70e8c60897302bc64e814319ba123c31b42df876a0b7a199c5890b0212e42948333203d0d4e0388ee308560ed4780861f0a66161c2c48581040a39dc1a98333047513ce09c81fd1f1d13a614785b5174e470c7c142e79b7a12346e8427d8cde194c6dd828f05e6407c75c81fd04ba0b9c13e80f502ae390a215c101085639da261d1c71de6370a235c6851bed0d4e83a8e0908a506ce22680d506a612ac7b591390366082400e435386a62fea226d139226d10be70a89f487fb2b941fe8b9e882f19bc9018dc88817108c3f543fd96462b941fe8a93060a2e7a1fec001101e03c21f8d15302ea29721edc5a10b322a6a1e5c3d107ae34ca1bcc32b1d2e40f4031435f858e16fc1aec38506ba0dfc00c80e686bb193c7078cb318e203b45f443498b2636946c5433d8022444a19dc9d1146a0c144f2433597ca13645f181e517950c86222847c863f000489c80f0863b00040788317802a1e8a184c52718d90ba606d8d4484e709cc5a842b7895639f2139c2b712320ba45a7880b15ee))))) (q (q (q (ReplayFast.packedGroup 6 0x336c24580a300961a6c020403f800e318401f8cd5005e009c0108cd9000a011c64080b5021e112c02280d0808f054401f800712b5011630b90908087093c670403f807e320402184450215010e1c88cd71796001c630802119b201142f986791ea900fe5e5800718c2008466c8623004f337401f802719ce3374030802119b200fc66b832d07aa010c02a800907ca123c20d80af19be159c2af8cd319c2028412285e90c11009e66e800718c2001403d8bcb0046026c02385f50bfe024c1df8026812733740418c2719b600fc66b8005000e31845e580230136011c2f985fb0cda05540a08057004233641ea832d0bca0ddc021805500121a3411e808f07e6338429e84008107001c6308119012501ee030802119b200fc66b832d07aa02641bb8083015201ec04d80a119a6449c19a407b81520f940108cd9007e335c1ea832d010601ec0218055001202bc304823d02aa3baa054c02119b200fc66b83d5065a020c03d869901320ddc021805519b6028c6c880b10aa6135c11e853d1d26338204cc02119b200fc66b832d07aa1a04341869b00f6121c247922d19b501ee347802119b20c841d5406180c201ec030808399aa008466c8005090e123c66d8025179501ee0568cd5004233640028cdb17961ff42f9867906423cc201fc081007d01d620c847c807f0fbc1bd8339000e3d142194021800e318401f8c9d0042309c08c809322d20084613803f193a001c630811902123354017800500f62f2a010c3bb19b600fc64e808300ea335c01f8c9d000e31846ae8021070a32045e58fbd088a0262010c153004101d60038c61007e327403a8c81021e04fc02883bb19b60014055824f0152092a055c3cf0086028c246862a80eb02e4055815300e902ae1dd8cdb007e3274041c0a3000e31840028cdd0106050c2458165021e02aa05cc3bb19b600fc64e80a3000e318400283eb075a3374041814309160594086810f020e3202041c10919aa001405c403f8106309c1dd8cdb007e335c0408d5c807f00140848cd517961ff42fd866d0be617942fb809f007e059c07d814d1902014408f81470cd2337208fc3cf0212335402e80090c1608f404783ed19c214f40ee411181663d4a03dced900f5020e0848083070a357476c4083800e042463080fb190204545e58cd5005e020a084c00718c20ef461383b90126046408a8c9d190203ee0608f5281330fbc04ac1550909024e0038c610126336c04c800718c200a4002863a812702d40554083800a01ea030c39f19bd00b62e5850f1d8d009e04a8c26804b1ff46f581ea80430fbc03a40078a46001c5e58025184e0084049800500c2336c24c848f193a33740138cd907ae0cac0418c81005a03ec348402d8176336401683ab088a042207dc5f71c55020e0888378804f009c07d8d5c80c303ec03040258012001c0168bcb000a3fbc0418cbb004a047c66d8499091e0eec78b8c9d19ba336411782290136050c1eb805519a6333c11f8686823f001c01383f5087a10c48b64083800e00240168fef179608c408f8f1719ba336c1e880830a45009e0038bcb090e335c0138cdb19ce0f3c04f83ff00961a6a08fc4911be9009e2918007093232742478cdd02862f2c04d832301f6335c0218487000a0e2401380470bf217dc3188e4b0e12182c180888881f710f40034083800e121c00291710ff900b6002843119aa020c66d802d184e04ac64e8125190204fc0038487021a028c0b280b98c5e17dc3fe8bca810700b461381311e2e001a020c3bd00820ffa016c523005a024c5e5402d805a001c0868487000a02e46ed8cdd179638c466d8499193a050c316407ba012024c36e404b979600140254007800e336c2188cd500f62f2c1ec8005004e1ff42fa867b1ed2020466b407b800e336c2188cd500c30f640028bcb004e1ff42fa867b1ed20d1c66b832b1aba3362015c00508fa222c66e4007800e00142188bcb19aa009c015806119ae3b647b4867d0bf640240238c27013a38e46694061872e0f8c2e2812d02fe1d1c024d16506f500ae66a8bcb0012327404d804900563b6466f83e30836110c285911a800f001c64e800908622f2c66a809b0056012476c8cdf07c6159420d4049813600ac0138005008e17d433d8f69068e335c1938e188057009c0028385072e011c66b807b0be9001e05684310b86001c2b48f84800f0f841a68d60800b001466d802b193a002424c8083021a00ac64e800519b612640038c27179600840498049023e04b4640843119aa15a403083851d2901860038c2717960084049800519b600246ad841b19ba0f840304049805632740028cdb093244741768049073a03ec7358f8481f700ac64e814d010e039600080f101d101260158c9d000a336c0038009009202b61d08cde809344741768499088601240608138809312643c181cb1ab6106c30382ed07c204e47308d8e800f2f2c0028cdb07763364056802b193a01240908c810256318405a810d223a051407d831919ba334c1eb844b0486027400340ad80563274024812f000a127466d4049800a336c0158c9d001202b47054005801201240158c9d015a00140bd40ad8056053464e4005815a0124002802b193a05c40b18fcb001e03920b1c0090056327402480ad02e2378a056c02b193a00240248083829a05f2024c04919ae) (q (ReplayFast.packedGroup 6 0x2d2c1828ab482872d2c17e8ab4827f173477340fb825a28b480b80c1145604247b180c5144d03060968a2d0aa604240608a290d2a03ea060d0170212135c2c980c0825b04247ca901682570c1405a411ba246151c2588fa30a3e357208cc4a30a761be437d86fd0d6e1ae42f68bb11e1a0e1c2ab4109a02e1d9408d80f1021228b4096851b140a04645148a1106e6289c0958a2b145e38a4884834301b20642096c11914522814508837306ba211a095c109145a14840848a2d02323ecc09582e11e5104ae0848a2d1f66254208cc119202d047e17e80b4823704242208a2c8233042481b8a2c822716c437186e90c8a17b4088cd3d08124092084c1091452164c51781111456044c2d886e90bda02ec8008a2707ea0d8c3b287251cfa06fc0d7830f01aa115c25741138226289c088810903763f82089c109022628a2088c109145204447cd8a2702273ba41a180d91fc1044651781091452164c3b285b10dc235d47a58a050082286c83c8a10821f035427041099d4203ee05d8a26818302d418885b10dc2352437485ed145608343b08763145228bc7c0853b02920c1c8779105200102ee2d68a2d0976030405d8a290962275451740bb944e030405d80f3868603662118e8f1dc63c440928e76818328b450d8a2f1af61b848268a1081773ba451640b58182011467e8ad3017602d2060c0c1008a3d2c05440c190fe02a60548ad90177110402240a995ae00044f1804501762a8c0548357158216542d886e30dd219542f682ad033a0d64569912112ea45e47889140815303040648ac10b2a16c437686770152036456940a98152011206cc00113c6448482c91c512e90306000919f13c502ee000879d01e102762df8c68808b01147508ad51582027456c85930b5e1b846ba86e30caa00044f1804515660dcc2558e7d033a0a9c2be8438813b0114559879d0a36027416d84a9242a2b547af8ac0813b011428d8ccd008a146c05d404590d20004569804515b2278c0608aa3224216d44ba86e30dd21bb435b86550bda19dc04e8ad720b2067406c80e1a2f21fa47db40d98b6a1bac2f788f72302034606680ee813b2b6c2a98ab315a600044f1804515b205d40608aa30b6a1bb433b86eb0bde1ba435d912112ea1e643cd859104f603440ce8eb9228623dc8c08ad5019a0c54079830306020274326854106e24572068c5b50dc61adc89089750f3a3e0c6c2857b01920334260904f11ee0d0c2538270818303040008ad3008a2b644f180d112ea3fc456d40d195a6011456c80c589ea05d2060c04515b20004569817513c644844ba82d704ee41640ce91db03ae189a022c001008a1e7416d8134808b011481b82b2808b00044f180bb0a4a2acc4348ad514922b04022837306bd02ee434844115822b54559837306b902e65d886b70d9e1ad46a4853b21b63e0417f89170ab102d60ba8ad8808b21a402288f7019a383c05a404585660bb402240b595823e9472c8c6b1e722b6c2388ac8816314ec74d40af90c2313a056c47708ea0dbc1ef8d30815732cc6588389178102a628e8f988143116c43382fd10f1027e1e88243014a11aa04cc001004d00ae21184551d1e3f547c94027804e2134428809f108200ac04c884707f2028442585a50a26210c791859b0d9a14e425883e909f23cb41bd40a190a2166404f8841004e213404c884707f23c8c69c4099887e00ae04f8841109e02644248ea106c6212c04d802a813f1104427809919fa2122015c843004e21344288845112a1bfc83c40278056009c42780991f362122015c81d0056468a013d0f1107e009c428402b9f36212401580998b5a0264428409b9dc6108c747802f1ced026625d884f004e20fc1378701003d024e7cc84c709a640440df830f01aa0d9a041d0a509a1020600082f480f716642cf8b7080c3071412086e30dc219546a4824920062bbc17e8ab0809725f44e282fd131d011e0a4830c808b383c84f403f8b02364a018c0310ed628f401f8a2b0082403a021c0bb216100fe01891f9007d0106211842b13aa3e5c70a403f93f60bf44f4403588463a0a018ca3d1af61b848d28d49084600c47418a3080631dac25d811713d20bf400f89fa805f00c405d812501c100ae21f884e804f0bf441e4025924a0dcc48d4023a1ce0ecc06c82b904120a02010c2f300e213cc80f40098b263f2426e40078b260f6a002c00501020022002c009000a0dec19c8023000e10ca002c02319aa2f2c004802119b200141f183ef19b633741c687fd004a02fc2f9846503a5008e0048cdf02260cbc82d839506f500260118027193a05340048f53002a03942614023804e32740a6802119b2001c6308005021a2f2c0118f53022203ec0628c810056124c24c8cdd19b6339c0a3844b013e43ea015c33f0055009e25c8027007e336c24580a3004233641eb814300aa001c6308005005e046c315402f808233540178035008a3ff40214045807e339c2fb803f19b6028c0038c61000a424c5e54035807e020c613804119aa00d402b802719b6122c051814308c6008466c800718c20014004862f0d3605940b48183021a043c13080731902334c111822d0182041c4728ef708a5010601f802106860f02017c027007e336c24580a3004233641eb800718c20e140208cd5005e0cac7364041870a00fc0418c27004e) (ReplayFast.packedGroup 6 0x88e3308f48843f117c7658718825b07e43fc80010fca1f6c0288055025a02d47a486650d5239bc3fd41f983f23e542118ecb076a102c7388e7702064282108c45f0e2507e6108880300021db40fc872705da013c02987a91e92198c3248f430e92013421180d908560d4c19986128423205c18f8785060a1ea2100c0010ed907e622f87f883ef013c0298f4306c6200a0eec00113e102ee0fb817503ba08041689121017607e40ba9121041a3ba451c845b144a108c7cb85b50dc61adc25e84a1172a244a100d12103ee000407d802713fe05842da86ed0cee3c8451e818b14723ba40fcc34308b6026c51241dd83ee0774890800111ad07de0008d7b0dc61adc0fb842311b603620fbcff11fc207e40fb826f1fe2083416880bb05da35ec3708d490dd217b422d89d9172a39ac01889bf143e16a40bb841d2016283c2f886a10a720dac86041f99c0601020fbc1f703f23fc400090170eb6116c02089f283f300047f881f701f6116c17e8757008227820fbc1dd1fe200048c388c883d7000489080fa83bb448422f81dc82f30a140f5831d08263aa42e9857102f20c6a0f5c1eb1f9a110a0f5d03b1f6614847944087804e19bc0a3408583d603ea02ec05b00ba02140438ec483970594505417f80e23e7c760414d9bb208ea0a4c05d118904f6113801c81bf0d0c78340bf94c23eba056c13d0a5d029e22e89228123146c5af407996d6019656182fd1601018617585c31aa243748e38049015a00162e18d5105d63bcc8e3817f000a018475b841300ca0f12030c00505d6170c6a88ef3238e052476282290789001635e800505d6170c6a8817f00c2072c14a849916c5018605383b500c2001402e85c31aa20bac77991c702fe458c2b9807903f60b240fa40798b8635441758ef3238e15446ce817f090e067411284e7094205348728dc320a210cc048834300f202fc0a181c51e7e352a03cc5c321ba2fc44298efb0b8e037c79f80790b5e1a7c91e80cd147d01e637186e10d6e1304403807902bf2b8c41a8a3481bf2db45b88fc516d5029e030800500ba161c17585c31aa23bcc8e3817f014e15cc2738207045235141b284990791029e110827b18b9018600282eb09620184115815f217e072c0fb4061800a0bac258815f217e072c0fc400585d601842958005014e037c0afc1d707e1037e2e18d5105d605fc7be8526814f0bac2e18d5102fe14ac11081f10396025c0b88526812f16a406f4061800a017417585c31aa23bcc8e38061046a01960538dc280c30bac2e18d511de6471c8b1400580ba0bac2e18d5102fe437410686f1045608940d581b71a8a3d3c0f6849903c2067404b8005017e0a5483386ad0b5214c429c83b500c100165ec815f08623c2c01480650c0217f42fb8dc103c200141008cf117ae095c67a420b924e07bc5ec41498b8635441758dd2815b0bac2e18d51087e05fa03cc14317e23bec0a483df049e171c056880900f10826000817c83d719bc05a41dd800203ea0eacdc90169051e04c80b50e0a116c22f88671042108c7cb814683a7425c33886cf2091028628d8f98813310fc01ac86510e6026443384710069026604c886f10e6028429d91a110d900d64388873006a026443780a10a7621b4258853910ca107c2d486a106d63eaa01ac871006a05d443541cb80020b8a050c871013221bc0e586e30d6e00d443588730dc23524432900310ce1ba42f6855707ea028425089d481433a2c25e4035806a072c3708d49013221bc43288730a0e21b4814843d016900d6062887103961b846a48873014200d443340a190ca072c3708d7510e641e4750886c81333e6c438886b013245f4435886510e221cc38281d3016a3fe422f8539104207541798353014221ca0eac8710133026441841d390d6072c3708d4910ca21cc4388099106222ec43390030a723df204cd1210131072e4398d7b10e1064616d8001088204d20a8c521197d03160a88273018a3e6c0a140c583960314419819110ea1d1c01381a502a209cc74682ed10c6208c783845d0686036444041cb818a20cc0c888750e8e009c4448ff1110d03160c8887502a209cc0e580c5110d072e0c8887502a209fc139419191120bf44314151813205444438191028622246bd86e90bda3fc44198f7b0e121c1c82c819d10c60bf443a82d305ae476c0eb8884832312ac0c881bb833a39f20c8c4bb02a2221c6e6816482a305442e7819110ae1b4c0a885cf1ac620cc0c8885710c61d1c013828f028644bc8af419191120c14431415190ea054417f888882a3215c00080270e16054416d843f0269060e28385da830312d4880407b8b2601ea0bec031147505ee2a6839482e31744157416987ce2d9a0b3c1fd1a7905960a18151013d058e6a282ad01923a220a8c1510107146c2d38d97095644e472b8e2d0106120a0a8c151227212ac73e819d037e06bc6c280c906c60c3a0a8c31f0389027e0a1809f028b3e6c139409f8286058c539809f14e23e640a2409f9f321df43bd88dd02a2027c0ce871d14dd058e539877d0ef6146428d850904e629c45378d7b1eca1ba42f6816311ba027e6bd86e90bda3d94058900108be027a0b1c4630a7606cc4ae9025200229541fa84891b4229aa0a8c36321ea29a20a2c43f23a1050e0a28a6d02862bcc3a387d3003d051e4738612828b))) (q (q (ReplayFast.packedGroup 6 0x2d741c287f50b7a06446cb84a9170a0dfc7af40df9626240454140d980022892028c001003d001e003805111520d8c5d1889b000e465a028c051000e20b4000802708ba226c04d80df028d014600384bb00a221f400081b51bbe1da2003c00700a221f48fc88a308b6226c05cc3b510aa10ac21186c71a06184a057c0110171001e028887d0ba6001c6a78768800f014443e84131f3622a400080271f9a2f3418e8f33018a0ff440d80070a7220e42a7889080ab0bf40a3405180a222b2029c0c9004100be76f8491005e3ce2028c2fd0069013e0f690d2809b125c21f804d0d7a0d8c808803722723c5c08786bd21a613247508037227244442d580f105e9013625682bb0b890046008885f009a02bc000875505fa1dca026c65f0c8a013c02982a31e9201343998f4301fe12ac0808e7c809b0a8c32f8121033a013415b80fe809b004435b804d02ea2e4c028834306ca0d446a28c3717621c8a028c65f1e921e4c353805100aa03643ca8e6f0f59048632f80110546195415682a7019215ec2bb844d1a9a03fa085c3af061614ba057c0af0b6a0042080c7330c8a013c0299234815f02bc080801104de042c3c08809060a1e7a08dc1bb1ddd042e08581211bbe046a090c0010ea21dcc182875482371b8c32f8f49016a06cc108410b802209bc08587430e5e12ac73e86e30caa067408d873b0242175422d8740824339fc777872c823712ac2828bf304b2350a085c11b0002042a08dc6e30c8a014c027821b033a197c7a4801104de0adc3cf410b802209bc3718645009e014c3b39235056d040618e80ae81ff3d343b340af815e00442d885950f6502be371865f000202ba06ec353076a100a057c7591e921e2a008c01101ba1ca406e80af08be10fc3fd40dd81fe117c06e40ff815e04b407f843f0f7503fe05782fd087e02d206ec011025a1c4c17e8714815f205c09687c705fa1ea2008c0110f5204b400887c700021db4057874900a2014c7a482230dea197c064819d0ce23eda057c011025a1f1c028804f00a600043b687a91e921bd4331819d034a19244018219222e204a008c12d087e02bc16d80dd015e00440288055009e30ec6468129024a39cc08540dd815e169c00880dd00aa013c02980ff05b630ec6798121032a329c1678313032e429c67d40ff80a2015416d8c8c815f03fc05781010f5902be07f80af05fa03fe3c5811b0f95004600880ff029e004407f82fd020103fe00880dd0002042c07f82fd0e65042e06e87370f161d64028805304461bd40d280c9033a3c6c3de40ff8462004407f86711f660bf43d28263203a1c0a07fc04f00a6191410c82fd1f661e92008c0dd0022013c02987cb0e9a1eb407f810b0ce2191432f82191e9208b43b9816d05e20b52085c7fb1f662054131901d0e1900460088eff02161f2c3d6821f015d042e0088eff00a2014c0a5810b029f046c3c5414b80223bfc17e821f02030bfc3bb40118462014c008810103ee013c6178121193e053c0a587ca829f014c008810103ee013c6178121193e053c3c581610e05053e080805300220bf408d82db19ed046e1828778820300440fb80dd044a053c0808129024a046a0a7c469046104063d687cb009e014c17b81010f11052e0b0870c8237013c02987cb0e9a1eb417b87891ce61dcc7a486630c920864746822c81ff1f2c3d680af85ee1e22008c1f701ba14ac0ca852d0296004405780ff047a1c8c4128cea81ff42ac391880d19d502be09490b880230374295814b015e3f3c0fb804f189a31241168555189630d485382511c66004428984510c323e32057c14b0a5a0374295819503ee013c1f083bb01fe172c08d8723015e07e42b68399101903fe0278c4d01ba065407f8c4b029e090c20d414f809e08f41cc81f90e45052e0a5823481ff08c407f8607040208f4391853b029d08f62d28510829714b42958f01029502be2958195214e159c00d840f1c6e02ba11ac52d01ba14ac0fb8231047e04a409083bb1f9e17145ff823d046a08b211fc52b047d090e03f8f011f1908fe0278c4f0b7e310a11ec48b0b7a34da11ac5bd182d07de11a852b046a0374028804f0a5a07dc60c8c9b0776325c7e78bff1912155411641f783ee08f41dd8051009e306a11ec3bb00a2013c2df8c1083ef01440fb8c9900a216fc64741f7846a14b406e823f046207dc7d6823c847f172c11881f7047b205423487e083ef122c11e81f70f96119c78087b6847b1d3478084670e7507de027805303ed08d60288053181e321c1dd8c85091208c63dd811f0ff5087e029805102170b6c641410185b630b206ec10100e203740858a7682030ebc0388101181e013480f836104f203f41d9918a829f116c3f9410181ba14ac085810101ba01c4028804f183230740a5c5c7044a1fec23287f2820301c4179810102a6053c09b410181ba01c46e7848081bb45cc03882f3009a110489e8423043e3e5c080801d029a09740a580c901ba08c411a80b50f161e940a3878f02c21b5a11ac22305fa1d62118c7ad04461dca116c7c5102a0bf43d242258f661f8c17e8792843f04dc79c814f14ad080622d87ec83f330a462684d9188907de10c903f1e4104b6096843f040207e43a4804f00a61ea47a486630c923d0c40181f7246a05720fccddf025b04b40fc821f08b61fba10fc45b043d) (ReplayFast.packedGroup 6 0x1601f8003013e0304068845b00090306001843f00062d1c22f891d22e602e204fcafb007e2af401f899b0002283414782c7225e0592023c91d08be001201fc047007e000c000894d1f2a070a023c047060a00fc4b78047007e000c04f843f239d027e04f82730f1a030406281b302850316179828d0ca202bc0ce83431eb605fa060cf8b0005027e001827f05fe2a72023c03f008e09cc04f80031f6609fc57d409fa1aa000a023c03f0006011c04f8981132a3b2c001409f807e011c17e896e808f011c6a8809f087e000a04fd1cf00063e5404f4047800617342e78047239e027e17e8af0808f000c2e681b3008e050c07b8ef91f120a22023c553017100fe04f804704e600fc0018165225e0694145828f1486169c16d81c6813f000401f89cb13ba0bf44f7875d01e1011e01f80031f6605e484a8a54807f00fc0a18001205e08d201fc03f058e2bea01fc0030a3600fc8114005887e2d1a001c003013e132c18e80010296000c04f8143000a44840608047028641640ce85b50dc6197c32a80c5153a04b6029866e818b09cc82c819d0b6a1b8c37686770dd217b432a86b701c10306001809f000a132c13980c501822472062c0010296117406291cd01a20bf457740c5828616d43718655018a00240b689d315e9031609680c482db002417e89d3156d05160eb85a909620af2002c09f0286000c0028174818323c417e8902800b000c04f80050885011e4cd816d008d00160a180050189027e0018001013e072c0a285b50dd217b4371864504820adc0ce81110181090625580291cf9072e04f82c70976059400084ab226a2532060c31f13dd027e7cd80010956000c13980c1013e165c0e5811b9cfa0674089409f8976027a060c00304e6000425591390976027c11e81cb041a09043718655023639f40ce81af1dde3514060845b1d4227d4501411b8976027c2558243023627ba121c4ab23f239f40ce82df1b9a232a120c003097600046a3809e8397000c25d8001013e165c2d884bb0002027c3718655056e06740dc872a838b39f41b181bf035e42ec2574003838a2aec3a38b53000612ec18281ca8007000c48d845d167a108c3a38a0b15760a3c120899902860a5489783fd0b5212c45d642418482377c5a24241a36e000e55d8747141647e40018241063e1852120c999051e2d143eb8143052a44bc1fe845b167a108c7cb8f6f08561382001d1f90e8e1f5c0d98003052908fe29c8dca847b06fc49e421b95c206944f5421388be03ea101ca4b1d7a23e20eac51721a5063e0ea80fa813f027c4e5417985c205e2004c53b09460b1c2da80091eca02c47e286e9031e1aec2f68dbf1e1a40041e780a5042504765c880bb1371011e4b780011576050c55e8ff113b900a60ce823d0c8e1b44088804703fa085c10d825f04ca08fc18f819d112616c43718655054e0ab42bd8291023a00a4101423f863e067411e86d10aae14e4802823d0da2224c2d886e30caa372455390011559080e18f88930b621ba435d805f058e0fd42aa80630c0217f46df81c909ba1f648028b250f8208942f84047833a08f432386d102220c7c89082c721ee387c29c85590aae097c13283f50406224c2d886e30caa0a9c1568291008e086c08e802900c618046df81c9047e133467c81df19a1011e0ce823d0c8e1b4408890f70a72156412f8046847f12ac6cd84cf02ca3cbc0f08b38840744e41638019066e3e1c198834f03da2f640b24047863e067416388930b621b8c37486550d763724153857b0522080c31f86411b7e19ac6fe84dd047e011c2f8423f83062c9211ec6570dc908d6506830513b908c61008f2480230044527422d802218aa112c0110d09088e0088de6843f00441d3421380223a92108c0110bc5080600885dc83f300442ec41f7802218420ddc0110c1106d6008860a832f0044307400d802200320a7c0110bc104b648e80cd0cde2af2002c14f025a1744000800517f2354455e918912390016742812d029e06a40d2887f04821bb433b86eb0bde1b846a4831d0ba2154c2d680010b22065c0c481b51efa001429c8e811f7106d64c088b5019a05641358314832f3544109816d85fa26020a7c31d0002052e4f7901b141904b682c80010296062c096414b800228344a68ddf038504b68908a06825344a41fe41258b3e153a090c45f123d043e51089ad22422dfa080ceef246503fe010865d1f6d037e6008d3c81a303645c580d108822cfa06cc0d901be034459f843d1275037e06f8b832446067407f40df81be44844d840df82022e0c0688b3f087a2dec0d980de8203034459f843d16f641640808b13033a24ec75c825d04f60b9c5c44101a0b206740688b3f04de09dc5db8ad1170a0a3c2c98d8b1b0e1b8c064865f087a008449d40df88be24c2068c001144a227406f8b8b01a224c406685b50dc619543378ad081a3034458980df171600045128101033a488c5c1912117ea26c2080c0df1716000451280ff8b6a1b8c32a810081a3000451280df1716227463285b30dd617bc07f893102b2034207fc0df1716000463285b30dc6195451280ff1706488c0ce81019b922b4207fc0df171631942d986e30002289484b89b109d22b4206fc0df087e2dec000889d144a1fd40788a830c363b2c49840df8fea10fc06f80ff0da6064207fc2db087e)) (q (ReplayFast.packedGroup 6 0x24d4011802900423fdc05e40238046027c06882ff05fa015406c81d314fd036625d82a3000e00841888023090e00a4063cee705b6110462981348053034417e802905fe2b3402ac0211f66291a014c023013e074c06882ff00aa00a40118161013e0344010814314fa14ec30240238046034406382ff14f20bf405440c781a2008405a8fb3060a29e205ec02914f5027e0118311000e02f41798eab013e00840c880c681a7110401040c781a20bf417f8a46817b034c068409f897600a406880bd05fe257a02ac05501a100a601180290fce0644010402980523e6400340298a360082011c43f0043034404f80c700520084011800701b226147f880bb23ea27ca06cc0c701a600a40118007013e3fc405d91f500a1027e04f802906d2001a063c0070052030603886b305e63c7a05ec1b3000d014e32f8655006f3724337819d00a500a60118001005200dc0878001006e28840108b0f0046001c2da86e3159a195414782a7033a011201bc0070042008c05e80c12242031c4c280d11af61b8c32f80371542014c6e240c7804602f4060912101a2031c069c2fd12e5031e05e802301a203046bd86ed0cee1ba42f686e30caa1adc01b80e1000d03060688021000201444f940bd81a200a404fc02116160bf45654037833a00dc011802920b216d437186551b922b2a01bc19d004600a40008021143a27cc3af8fc5143e12c401b85b50dd2027c0d581b7044e479a04fc5ed143a23444a7405185fa278201bc02302ea29ec6e68a1c805300040108023000e06cc01b8b0f13e62614028819d0052373452c4037800e488c01180370b6a1b8c32a8001144212ac11e9139017900de028819d004600dc06885910226008c00381b320c625ca028d223000d00de00381b30002253c2da86e30dd219142f6809f022100860688001006e014450e8acb0182008c0038d7b1b8a418c37180c9033a197c01040c181822e540288037000e0bb47358b7f16e62b2c3f3802301a235ec37486e10bda35244df8b7d060a29ec16b80c583ae447c0bb40c1a3f2001a028c0c1004609bc01b80508183008c00080d1000e3ad43af87970176418c39e819d1d6500de18f8001018200dc4e640c1863e034401180071af61b8c32a809f020102f60ce81af02c5027e0ce9222806f000404f402380462e1c00390c701fd008e0038023170200dc255810b0fe2489c2558553007743f41d981c4806f008c1b18b8080472b3c01b86550d6e008c4d78001212e288a011c023033a00ea011c00700e20bcc3f88023097e131451184a106860aac01f80c0807702f4003402380e20bcc25f84c509420d0c01f8023176500de36780d1000e00ec06290e722f23b041fa85570a72026430f8205176600dc06a8148818b2b3c37c86cf01a2001c4d78001144606940628dc90cb21ac404c84bf0aae40942ba8b110b9212248fc8b78818b288c4d781fd159e0694068800705fa372437a8b110cb203d417686491e86085c182805f04ba2a0409c82d719c500ee5678343007626bc8e080d8807703bc36780c5159e034400390750a5a081c069853b07fa00ec05eceb90002288c13b8045162100ee0039075076601c417980d10fe200ec88180bd060a2a0205ec5a9186e02f4063813881a703bc00380d1040a081c36780c520ea0ecc1d7807106862b3c37c87f10ab2097475c819d00763c1c5118b5b01a6166c72e86c481df0d0c077819d159e00047838a2281df001c80f89af159e1b3c0688099060a4094540831d162103660008a22818b0d0c06883f50772155c86d85391c920ff204cc5390a7604a2022c0c504f9001e077804502da10fc003404582da0114077887901b20262077c16d01de04820a1ca7b03aa29fa077c17f008a03bc07fcb1102ca2b3a077cc6501fe050c06680450b6a362437585ef01de0564550414380022784000804513e605fc51180d985fa036207fc16d0286121c0bf892f18ca00042d986e30d6e1c5c46780ff030624a482c8345034206a447a8d8908c2032c0fc414382fe247c497892b01fe0b1c1b9816d090e31942d986e30caa000446781431252267c7bc824d030a07242f38634828703fc00088cf1f3624b42558e7d037200a445c40ff8002233c0a180fe82ff10fc0b6c045120e05b422f816511e905b602280b51612059617e80d0829701bc8f34045863a0112090c43d0005011602280ff000204844678143a4262382090c0d10b22000409089cd148e436442c412181fe0004909809f813e034207fc1170002287453d89291e0a033444b4045808a2a040688305159d011621f80ff008a034207fc12116a901160008045139a027e18289e0808b011423e809f01fe0334470830511e903fe22084690006000481b82e111320dcc0c48d0e813f11a42cd84410006117c470861d0ca635d421d8373013d01162208a79060a011204fd0371255011e5c680bb136900fe10290a9046d001603883b106960f1a001c003087e0014023803f013e2bd43ea80f7800203c2023c09f008e00fc00180f705b21ec40c840f78a26000a04fc00501ee027c55b40f7800a027c17e8b4c813f00fc001809f0f220642062c0c901fd03060648bb2813f12ec00082c7000612a40b2875c807f000c01f903715f5011e7fb8002807f00145378b4d060a2ada002c03f000a000c2e78d4f008d) (ReplayFast.packedGroup 6 0x14fc0518112806b16b405b81750b6a1b8c32a86e11a92416417e81a112f61cc400489790b2206a435b826704c2043c2e483030a7214fc47181bb0a2a000c1a28035043e040c7ec411391c606ec11685150206000c15483450526087a087c0b70b5a03ac24385b50dc6195482c82fd12f6098413387310b2206840d486e90bda1adc18185c70aae08941e88697037600d408182a9052608041a283fe82071cc40d081a9054a032c10084a50db625c207fc595106903462118e3f1d1e413c6778343210e034425e40eb81d61cd405a897f08be116c4588041000d03ae0ba85b50dc6195435b800105fa26e43a7895908b6117c33790ed000e230c06489c10846413c7478f970ac2420205bc0b701ae03ac24380bb01fe02dc22f80d681d702dc06b84870176487205bc0b7017603ac4bf84bb016e02ec075811d08b6001c1da91231382000405d90ed12b103ae05b80bb020602d439a80ea820702dc05d82fd130e1ce4075c041005102de0ba85b50dc2352442f8655021a121c2e88e8523ea00cc001841301d6040c05b8591021e372433781a905fa05bc43f8fb9050e262c23185c90a7215ac2b881e502e234145ed80ed02d5043e17e894a816f05d408180eb0066000c8fa85b50dd21aec37082c710be19543a589591b9219bc0d481a110fe27042c984a30d5602dc4d2899f06e6108426f824d0461040e07584130066000c8fa85d110be425c0c58287020628e450c8ee9133e0d0c29c820b0ae1040e75b91f50b6a1b846ba8041000e0bf407ac9f920f2019a075c0330006217c075909723ea3adc4f685b50dc235d40c5804113ce001c077d07913bd03ae75b80030b6a1b846ba897f031601044bc800720f225c206bc0d701c3000417a81170b6a1b8c35b80e101de06940808e85076a03ac2038343097a128407a4101800e482422e80ff91660bf446140ef80020bd408b85b50dc61adc07784bd0942101c74280d9076a03d65f98253195216a421186e681df00041a182f501b203ae4e78d710b0e125473840e1800216d437186550d6e12fc26284a10af60d0c15389cf01b3001c22e88c711920bf446b40d7897602ec4c380ef0169031e0198054803f031c1518ae101ae2c7c5ce8805060a007c54740d78622096a068c4a123d1031e0008a328173000c5b18f1708850286019844280e71394277858c80db248c46f902f116d019e0ee8085160601b4580806700e6001c05081a5130645cc0a8921680e7019c22d8072814301b45808a9f01e63c1a042c08515fe154c22f845b120a02e40034085887e019a036c06700da01ce21f8afe80db478c0508067960a21dc0338b010b5a01b2033c5b50dc6195403387b5000227c4912819d055a0d8c064872506aa0712036c1dd160a019c89085b513061b8c4498a9f01d600044f8819d0cbe19540964067920a000458389f1019a371454f4033888233f4019843d10aa001c033845b016a2a241828b9680cf05d406886e11aea116c5af904b172100ce07085b50dc619541ab90d1000200cc206809b00ce001c5c9845b00020d5c042818f01920674187806f1815019e00083570136001c86880f101c200cc206840f082233f42da86e30caa031c0648433072e0e842c3842701b2163c22d80fb031e011c05a819d21da07d406b81cf03822232019c43d00020d5c868806d01e23b041e08c0d0766019c0198cfd01c216d437186550dc201cc07d8b61008e02d46bf86ab09462c54077c2fd023901ce1ab8d71005101b6036835721a235c400380e10b6a1b8c32a8001087a01cc5c9830f01a70324063407386ae10f46b88cfd00e60382036c357181a33f4070806d087a01bc6b88073800e116c06b81eb0465019e2c58c33210d00ce000835721a2145407885a903ae0f0436c80ef10fe12c41d98c0d0b1a109c019819b00ce01bc212403386ae462c019807300fa034a077c00106ae434428a85a903ae0f0436c843d096235c400383b301c216d437186551eda399c0cd819d08b6063a070c43d00020d5c86880f108820d5c04d800708b62c5c08f8b9681b314547d440d39c3a1162063c45b010901260018c7b152a0f8c024405581b2034c063800100aa45941b19139000612ac71681ed037e06e40d78ea1061e43345ec86f7009a13ac7cf40d980aa3e64063850900770d8c89c8725021600ea069c2b700a9031e7cd805582ea015205ecfd316ad015652e80c701a6015413791f90179031e06380d304de35ec06c80070dc235d4182904b158503662ea826f1a9e482a069c26f018e2a1413780c7000e116c0958b90818f09bc02a80d10dc61954063866f1e0a292a063c26f01a2031c37140d19af64542063c05504de034432a80c7218e02e2063c5ad018e217418280bc81a309bc02a80d10dc619547ce85ad04de015406886e30caa47e4063885d060a250406688aa81a318842d740c7840600d2046c08d033102f65488941180622aa04fc45d000d01563a3826f067500a622d8006804711ec0818e10800f03440148023000e29641828aa080432f640014007800e0082028c1191f0100a60108029000f3b2c003402980462bf401082db0b4e35f45878029161a034c001843f16123fcc068402980461ee4010802909522c2a014c023004200a409f8b088053008425d8001000e121c06340238002008c02880d08047)))) (q (q (ReplayFast.packedGroup 6 0x10400480a900f203fc060405b80660154023836506a2000401d81931a120054843858d0942029c215800700ba015e01d85b50dc20024742806501522b8c07f8b6a802b00ec2da86e90bda0104004805b002a015c3df87451c02307c1fa85631a8208542af8800814f064c270404780ba029c0588047082646f47428fe3026204bc1878fb9002e376a023c047018a00ec004804101662622062c03b001216d43708041000203144fb806716422a945d380c91d1e032e8268006818b00ec0198003001216d437686770dc235d437485ed0dc6195402080011a82409479083f707f601e412781410b2a030417e8807146a22ac6bf8dc9174e068c0cf80cb043e0db421c40c1806601542da86e90bda409429c803b00122b8c1d1828315b902de2118006816725dc17e89bc808f00ec02340b1807616d437485ed0082002472987bf0e8a3adc1fa8d41100102a601d8041000200244fb8a3505fa2792053c2f3013f3c5c760403b9d420da401d40658066015443f80030b8616d43708d750dd21a24054806501620dcc83c8007084638fc71183b7014e38141a1809f07ea0e3a053c5c3084638fc71183b71c0a029c04f40b18082002417e8b1a80cb010403240a98066015443f80030012170c2da86e11aea1ba434487a115862b7483c80070846388c1db8e05013e0fd469d8343014f3a3c2478126813f00cc02a887f0b6a1b846a480410b5a15c429c854b1cbe4212047c00900022b7c5d38030808f01040048b1d16322e6a020c0010012023c06385b505ae1b8c32a865f014e02cc04f82ed016e39ac068818f021202a45c789b3023a2e5402080c5000e011c7b280b1088e0302068c0c7013e0bb4735808f0166116c05d80068183083c72a40bb88462e542158f9702ee10ba05bc31f018d02ce0538e3f000e1c7c71f8007014e00042da86e30caa0bb40698eba814f031c00080f11d6a027e00080c701e2002489c8fc2811f031c0008eb101e102162e88dca80cb0024032407f80e2354417980dc80d712c45ea807f01120814415403f8062105c47e40398012029a01bc4ab0235002601f92310011003600e8e151a8a18f423f4009862e00fc151803722ca00340ba806b0066000c2da86e90bda1b8c35b82c70012003c0598427186e00e45458007058641641a2845d0352068447988ef0e2223ec8bd837304623de201cc03f054600dc8b281750012003c2138c3700722a2c0034039807e00dc006845d21da243417e8942801300fc151803722ca05d40048b930b6a1b8c32a840b003a01bc1b283c7074a00e433780c9007900e600380370b6a1b846ba86e30d4e117447985952326474c7374037801201ac0068033007e16d437686770dc6197c32a82f300e200dc80f922f17be081c01c8aa91f6e035406d82e9086206c40a4900680b309ec1588b9300b101ae004827b056205d45c9805d00b3104c7428f7d00b208a42a4854b00de01ac16e808f01c6007202ec033086d016611d85c3186100161ad8005040e10ac00e4043840e37fa01fc00d000205d40048b93007e0164021805d001e102a02ec4291515010e0068001000e010c02e85d108b6405a02ec00d0002001c0ba804310fe002413d85b50dc235d4379800300ba28e450c84a308b63f1c11f901680bb001c07a82fd01de279a02cc7750eae0bf43ad4043807e0004021805900b61c3c838809e80870004018800d007e05d40048b930b6a1b8c35b91650086003c06c83b5085239e461b80d10b02094a021c5b522ca1ba42f6801d00de03641da87eb078a161c1fa90df1e01008e00783b50852008c0d6806b082900fe004800d0b5a00e40608208807300240ba8b930b6a1ba42f686e30d6e154c0048d5100e20bcc2d6805d0bae00fc0ce8eb922f2073412e85590aba14e41fa8f2d1dc2397409d81370072010a01fc07105e612fc26284a1068600fc7609179078e042c72e9051036e052407e813680c7114c00340098012003618e826e80130004004800d0176038408680b702ea0b1c2da91210dc61ba437680310d6e191435d85ed0cee35048128f210a720f4c1278141014602141d182fd0ea6279c0dd9129211a17fc0fe81a700c60862042c24f07a6448405d84870ee206d40cb81f71b7e1abc33683ff0a8a164c2518ee90f860e1c79d84de806b3ce4003400980020214003803502ea16d43708d49016e00c44ff800913f246a41da85391e06118c7304085806a16d437080b7000200c44ff904d010900d6890800d801a16d405b86e1131a00d40038085209a264201ac00d0002252c4b681750b6a1b8c32a866f019202dc35b898d132200244c585a901a10036000800d12920bf44ac400d8b6a1bb433b86e90bda02dc01a89c3001a099c18a80a30ab9003605b81750b6a1b8c01a897f05f603ac32a866f02060b1c35b810f20b206a40d0874b13860be4118800d0c86053c37485ed043e044c06b855706920fdc1e689c1000616a40eb85151cea13c4668852b19d1035e24380d70b6a1b8c32a897f0cde040c3a590590352068435b810f001a190c108867f0cbe04341ef83dd1cea395407c84490d422692089c55904461572087c3450241040e065883a806b02dc0ba9059034206a42da86ed0cee1b8c32a86b701d6121c06b810d0b220bf44bd8731001225e401a83151d363a6418183010a72) (q (ReplayFast.packedGroup 6 0x2a60048ac4814f00245b240a38012285a04ac0091555023e0048b16810f0024593407980122512037c00913f901a600489ea80cb002453140618012263a02ec0091389016e0048b2880b300245d0405780122baa02ac00916e101360048b968093002454d4047801225f2020c00915d100fe0048a50807300243d5403780121e9a017c009147d00ae0048910802b002447f40138012251a007c00912ad002e475800980ba00040058009002a0104457400d809a2f62004c0150082002c00082f50b5a00241b1800d0b8a175c7478001005d003600380091d4200cc00185b50dc235d43718655002a000422e803f1fd600344ed88d320f22332006c00708ba195400580150082105c080803711dd002600a804100120034003919d08ba23e417e909a801b01040048001001e00344fb82fd1469003e02080090b6a1ba42f6800b12ee2a9456f8ae3204a0e8c29c91a915b90036004800d0b223cda006c0150082002402a82fd10f64364485400b80660054063800d037210dc0058491036e00048b280131c0206ac6a2800f03da00ac15f8d5d218a114c2508046805700cc00a80c7001a06e421b800b0922170c0db800122ca004c70081ab1a8a003c0f681e90006249c77d802b0092114c0038057218a128401c405780120104450805508e201e2024c3bd0a5608da015c1ed03be002427e8bf11142171c02a400b801a004c01981b9086e17146fa8bdf07920f142188061093e0fac04a80330006002400a8041089e002c48588f905fa2502009c00d0372003c0f68033002a031c0009165036e06ac0158d67002500f622a8006805700cc21b848f002a00048b28e19001207b4001819d0b6a1ba434486e30caa228402b8d4500aa00f4187802b1a4e032400382ad08e2284a01ec5b50dc2010400483b908a6032c03c400f80660054063800d037210dc1068041000216b4007803d092e374c2098f171bea32b4115804903a22f8c8a3843101da0c2201ec00f0066000c01e82bf16c500f6063800d000200548b28e01231616a40eb9066801f003c019800d037210dc00485ad1142149c7be8e850a720192007c0c7001a06dc000801522ca00f40dc81ab001e411417781e10b52419a01ec00d036e005406380330372078488f8437000245942d684130a4e004e02d8c36801f078401980c7086e000c00a85ad1ada10c46b582bf0a4e104c5ec400d8d7a16d43748689002a00cc0018041001216b400988a1057e015c006836500de110c1e491bd1ba6123c02a85ad0066149c1b2800f0b6a1b8c32a8003002a01040008009007a02ac69380c9010e102c0038471124605640334057a1a21f7470082c10ffd0036019800d0b5a110c02b8059011e01a42e28221045e2b1c05183c500c2127c1f5815504f1028e1dc853280d316b435e8013006601a4293805703e9023e2d686bd002600cc0348527002a110c006804104aa05a42a84069806616b422186bd00263df429c8009114200342e2806580aa17c423180611f71015600480150002015202cc001002a061a02bc5ad0066110c0098057018e1af401985ad00b2149a02bc057018e0b240fd40578066005400982bf001a1af40018041001216b413d81e503c62d8c6888a951c7a374c1238431182a0c22009c6bd018e0054000805b00ae004c8b290868027031c02b829f0b12162c2da86bd0066450c02d81d70b521ba42f6801306ca01bc6778bdf078e0f24064850307ea023c29c852b0ab609746bb4057818e1af4019805b03ae16a402b800f00260d9403782cf078e0f241f08097028a14ac0f78d7680b7002400a8fc280af031c000801522ca1af402080090b6a1b8402b84b31226001c01c857500f2413402a4057818e000400a9165084e30da02ad1bf1281011e0038039802a00e42da86e1000200242ca904d02bd00360638c13008e0d941a8800d085a30da006c033018e0afc609804706ca0d4484385c30d7a000c2d68431085a01542938443093602e478b849100ae0ef411c8b93001a14b40f340579df6214c0ff85b50dc235d416380150012114c1e5800700ae03b408382c917da2f245e98bbd0146368a02bc8a7111e41e445540558066170c2d68f1e808f170c0238e8500b9011e35e85c3008e00cc00185ad00ba3c5c14d4047818e2e4c60985c3008216b443f84b10bae031c00a80011e2e0f248b2814a807741840034015806616b4221803300aa011c1a880151e7a16a42c083650076000c02080010b5a015c2e28e850a4e126c2188f170fee04ec5b183bd17fe0b2c0324057802a00cc02a804706a23cf42d4803b000616b402b849902de149c1668b6280af0bcc2c1803300aa16a42c0805700b63ee452f82f30b860d9401d8033008200042d68fb9093e149c25b83b900cb269c0fa405b8b02123c03483b51b69015e2e1808900b6127c21881530b86022402d849f08c6388c003803b001200cc00185b50dc235d409983bd0a1a015c032857916d6360c5cc405b8772104c0564015808e10b402380330b5a005422180319aa210c424d87f6802b00cc02a8193008e0d441b2803b0b6a1b8400080091a12005405390870856163400384a100b600c44a9897701fe2682018c03b008200242da86e1000200c405489f7154a03fc0334031807616d43708001001200c456f80ff16d102a601d85b50dc2) (ReplayFast.packedGroup 6 0x262908005801200540024009800201d400480ad000a0d8c049800a8013002400283632272002c39281c5000a44e41b18725016e3a24019801b00863a8415f8b748013002402b800b000a01740178369244601640ce8dc90cb219242f681110009002603a804b0016001417e80a908e20da4019836324463e640ce800907ea0092004c0410152166c6a086cd0d9e02643228166800b002c03780a1001a002400e8005002201740408dc90cb21ac4007801f00460162008c00d05fa001600e82a30066015c054804701a6166c0088413000a0f046ae802102e214e4048401180ae003400480a700810016004801d008e02a402b859b0546034c002805f00223ee42168463206a191c37d821d00fe1722008c5d11e39001620985d10012007402b82a3008e034c01980a9001a00dc0028bdf0b8a004c0918157090e10b42499035006a19cc37d8471062a3d0469583030021004e20983c51f7210c49148132801b028400e8075012a0a3c02d8067015a00140048061034a0a9c32c86530d6235d4182843500ca02dc7cb800d068610cc06a800f1ede1382007c0130011003603a809523820182002c029000a00cc00682fd009a003c063400d806601d4033808f009e116c062400580160034179800500e20632002c00b001a00c4014807500b6001417b804901b6035405582f306d600cc0388045018e00e409e4031806200a4005800d05e600141b580750066014c03882fd0d46019c182859b009e0194065803920aa0bcc05b8d511e2e3e5c248803b244100c6014807500160dac231803300620bf47cb80ad00ce0c14238804f00ca00ec06584b3010d00c603a80b708e20bf40334029806200a405480cb0066013a018c075016500a6005802903ae06742d48075001a0dac80f91430962140c2958d5121ce00c42eb40398b52060414e81d903de0532014c009001600140068071007235440bd806b005239743fb80c9055a196435884c506863b7a014c0b5001f116c05d400d800a0dac004800f001a015c0548033009e032c0148587016e01a484b86f88053002c00680050012003c0d28057007e02a4019804f019600e41b58f97206a00a437d8069010d00fe03a809505fe00fa043c5a9210216341a8804316ed01a603a809501523d0417f85391abe00fa014c00d006602a402784b101950036019800d001e01a4060807500b6001400481a51b9219642f6864900b2098c0e9821d0aba00a47834069801a2dbc063400d85fa0032009c7c3019500360078033000a00240d28dc90cb217b403a8067009e032c78380030026021c2ab8539001a02ca009c0752166151c05c8195012d003e03a804a800b004c0008005001d004e000820d01a2028c03480330026013c00f80ca81a3028c07d845b0066013c062c0bb01950246019801f0121020602e8009034a0202037c075000200bc03782fd00d102ee0bd80068123002405d80ca80eb00cc0484007816e001c03a80c48123024422140c5800e018a05dc04f09b502e602d830500c90216042817300f2343c645844b1a1502c661e8c8f022a31a2009c01300de0bf40174013801647e4009402583da0092053c2b5004614ec0654085810a3452052cc7318ee112c62b403da05600f2048d1f90121027e5f78beb1779026e65a8cb300f22f02048c43f0015021668b844b191d018e05b806280ff14e412e808480070e1c001407b8712000a03cc38b000501561c6800280a30fe4001404f86e6000a003c3b5000d010e1d88006805702440534011814a0042014c3871aad00961be800280230f4c0084005800a05f4014802501f500a6014800502fa02c403f800a804b3cac0054005801600940588069005614e40178553002a002403883b51dc641d41a183f507ce436c06591d9000a155c36786b7098a067417e8eb900de377c8d9402b80160bcc01280b106a5009601480fb001600761798031013d00560d9800a802701a407d80b10016116c003802f0176010a006c1d711c6145404b400b800200340508013000e00940054013a2ca3b6c04d840b076a46a48ec8365002e463400e8ce4801711740058015060a004a012c00122ca003418e8025000e117400a802b05fa004a012c4b101360d944894023834a0ad429c912903fa34f406f84f70c8d007e2e884130efd003601980030046032c050807b001a00240278413004a007c742805100ba015403c8539024a0206000802e80a33adc2e880cb1cc6118c23d80510a7238146e540518b921be435b80f317610096050804f082600cc065800d001201ec011800708ba004c06880251d0a014429c80799e660202028d15d0e361722027c0330006032c006800900f20144003845d009e004a028c02300a2028203cc023014201e422e800700a3108c73883b5091e0a62011c0a10046001c22e80b900a23a1403c4051800e117400980330006032c0068009009f03440284043860a0312011c4231515007602180230039007e0458478801b028401983631d420afc00f815d06c640440198003227206fc0f6800d061d007e019800306c613540278a948013002400f409980120262069c0090435012e004804a804b002401240d18012199a065c00907f9031e0048a98818b002408240c1801207ca05cc0090d3d02ce0049152816300243b740ad80121f22055c0091031))) (q (q (ReplayFast.packedGroup 5 0x30c0ed8551205a00b2011c0e70032005c074808b0112008c01381db0aa20e0c016c0cf006100460088d24801b00347174005805a001201ec083000900ee0068e32807300341594037801a291201ac00d0c0500c60068a4c805f0034314402b8b760012014c5b70009009e2d28004804b16fc00240238b820012010c5bd0009007e00282db1cb23e9401e401d887e001200dc2db0009004e2928004801f146c002400d800a0b840028013001a110421f801d20b6006c1df800f1e4e0ef403e86371c8a0214031401b800a173c6b1801a803b3b54002401b800a006c220843f003a181c75680e4803b05e4002401b800a003422087470036007400f8fb3004a20dc4aa80cd1181007e00285cf003e20dc2908ec2803f001400684410e8e10fc0bc8967136e255430d88c0803b001400d8013206e00741b18005001a10fc1368005002610c400684410e8e10fc00f89b312a6258c30d88bc803f0d0c00f873f136a26e40578960803f00140288d19013a193c7d2917501da2efa00ec005003640dc0098343001a110421f83111c6a0094136801f019a44b446188bd117e014486d401b800a004c1a1800d08821d1c21f801b0b4e0b6471a81bd1f664274012801d0042009c0a391c1113d0076011801d04e900960028441002640dc82d843118d2319c03c8bb4804724fc46a91c111f900860028e3505b21104009903720b610c41a1800d0e8e10fc188801f0042008c028912c8047001471a82d9002610c4006809d198603dc06681a50e41007e0028013086200342208747087e03ec02880f71dea02c4387401b80260d8c002801b02f211043a38013206e416c1a1800d087e007c011802511aa28dc50a815b009e193c6524025804a2a3430d893e804b02fc78480cd11d1008e07d8a87017e2e3a00fc0050036007c2dc84410e8e004c81b905b086210b41a1800d087e0c44010912d00a2343405e8cc30c66013c03688cc8043084c0668c6918ce3c240288b410055007e002817908821d1c00984310686003421f831118da007c01180cd004203ea011d12d0043014468c401f803a24fc47480bf11a900760668212803700140098363001a11043a38027206e0d0c21f889f003620a4817881e8037117c05f885a802b005c03b8d688027004c00a8005087e00342208521247216fc00d91b30635006e0028441087e14842e785bf001a48e4192808c802b001400985130b7e0034220874703120082009c005001e3b942c08583206e0b8416c800d08821d1c21984cf067a316c6b4400f9f2a0012001c00f17ce000c5f440119a5a01ec5f6400f80aa01e4691400d9d960012005c5130009) (ReplayFast.packedGroup 3 0x4150808b01d1004600e8038800b007c002400f80560012006c0250009002e0068d348013006c0024003800a00940018010800b0074004803d00090026019800500020c5c09a4005801600147cd8001001203a40738015011209ec8aa400d813e01e46948d2f08963252005d02b01d2039c04480170186008c005807303b5002e074808b01ce0064011864f1c1e3964013802900260dec005800f007608bc006400f8016039c00c80e901160dec010864f1c1e396400781f11bea0032014c2f30076003e000800f00ee07c2013c02300421712011c0e7018640ac01180290b1a12c4073801701d2022401180290116)) (q (ReplayFast.packedGroup 1 0x27c01b80ed08ca32da001c011090e000419083e5000d00067d2800d0022000401b802f0136000c0ad8431006a001472c846502660ef40054001801e) (ReplayFast.packedGroup 0 0x90c9e00cc0018001001a00448ad8431005e001472c83b9014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24395 : (runProg 6 (evenMask 217) (s24395,get4 s24395 0) p24395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h68 h75 h76 h84 h93 h102 h106 h107 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24395 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u53 53),(R Z5354 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2053 u38 38),Z6893,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3375⟩,⟨⟨(R u71 Z322 71),(R Z4841 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,Z5486,Z1224,Z1224⟩,⟨(R Z2451 u127 127),(R Z7322 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3644⟩,⟨⟨Z632,(R (R Z4978 u93 93) u127 127),Z632,Z632⟩,⟨(R u31 Z1562 31),(R Z5619 u107 107),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2664,(R (R Z7695 u28 28) u52 52),Z2664,Z2664⟩,(R Z3988 u76 76)⟩,⟨⟨(R Z809 u76 76),Z5235,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5826,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u121 Z2955 121),Z4347⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4737 u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,Z5394,Z1104,Z1104⟩,⟨(R u57 Z2097 57),Z6939,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3443⟩,⟨⟨(R u7 Z342 7),(R Z4886 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u93 93),(R Z5513 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2507,(R Z7434 u28 28),Z2507,Z2507⟩,Z3716⟩,⟨⟨Z680,(R Z5022 u107 107),Z680,Z680⟩,⟨(R Z1656 u95 95),(R Z5642 u127 127),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u84 Z2710 84),(R (R Z7768 u28 28) u52 52),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z4100⟩,⟨⟨Z873,(R Z5279 u107 107),Z873,Z873⟩,⟨(R u108 Z1861 108),(R Z5872 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u57 Z3033 57),(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4787 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5418 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6999 u28 28) u52 52),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3522⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4934,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1338 u122 122),(R (R Z5552 u93 93) u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7520 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3784⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5046 u127 127),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1706,Z5687,Z1706,Z1706⟩,Z2842,Z4227⟩,⟨⟨Z907,(R Z5306 u127 127),Z907,Z907⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z6791 u52 52) u68 68),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R Z3119 u122 122),Z4449⟩⟩,⟨⟨⟨Z268,(R (R Z4813 u76 76) u93 93),Z268,Z268⟩,⟨Z1191,Z5440,Z1191,Z1191⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z7097 u28 28),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3593⟩,⟨⟨(R Z487 u76 76),Z4958,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1438 84),(R Z5575 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2640,(R Z7596 u28 28),Z2640,Z2640⟩,Z3858⟩,⟨⟨Z777,Z5215,Z777,Z777⟩,⟨Z1754,(R Z5797 u107 107),Z1754,Z1754⟩,Z2912,Z4285⟩,⟨⟨(R u84 Z1000 84),(R Z5332 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2007 71),(R (R Z6845 u28 28) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3321,(R Z4611 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4691 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),Z5360,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z2059 102),Z6898,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3384⟩,⟨⟨(R u71 Z330 71),(R (R Z4848 u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,Z5492,Z1232,Z1232⟩,⟨(R u46 Z2456 46),Z7350,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3656⟩,⟨⟨(R Z650 u93 93),Z4984,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u31 Z1569 31),Z5625,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u84 Z2696 84),(R Z7747 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4003 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5241,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R Z5836 u127 127),Z1822,Z1822⟩,(R u121 Z2962 121),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4746 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,Z5398,Z1110,Z1110⟩,⟨(R u121 Z2126 121),Z6968,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3449⟩,⟨⟨(R u71 Z363 71),(R Z4892 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5518 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2535 121),(R Z7448 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩,⟨⟨Z686,Z5030,Z686,Z686⟩,⟨(R u1 Z1663 1),(R Z5652 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2758 117),(R Z7821 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4119 u127 127)⟩,⟨⟨Z884,Z5286,Z884,Z884⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6717 u68 68),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z3059 121),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4793 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5424 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u46 Z2302 46),Z7028,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3531⟩,⟨⟨Z440,Z4939,Z440,Z440⟩,⟨(R u75 Z1375 75),(R Z5559 u93 93),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2590,Z7547,Z2590,Z2590⟩,Z3823⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5194 u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5695,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,(R u117 Z2854 117),Z4247⟩,⟨⟨(R Z938 u20 20),Z5314,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z6804 u52 52) u68 68),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,(R (R Z3232 u61 61) u64 64),Z4464⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z4819 u76 76) u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1203 u20 20),Z5446,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2407,(R Z7132 u28 28),Z2407,Z2407⟩,Z3609⟩,⟨⟨(R (R (R u75 (R Z544 u67 67) 75) u76 76) u107 107),Z4963,(R (R (R u75 (R Z544 u67 67) 75) u76 76) u107 107),(R (R (R u75 (R Z544 u67 67) 75) u76 76) u107 107)⟩,⟨(R u126 Z1539 126),(R Z5584 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2645,(R Z7621 u52 52),Z2645,Z2645⟩,Z3862⟩,⟨⟨Z783,Z5220,Z783,Z783⟩,⟨(R u106 Z1758 106),(R Z5804 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2924,Z4295⟩,⟨⟨(R u84 Z1007 84),(R Z5337 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2016 71),(R (R Z6867 u52 52) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4707 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z5383 u107 107),Z1079,Z1079⟩,⟨(R u102 Z2069 102),(R Z6922 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3390⟩,⟨⟨Z334,(R (R Z4874 u76 76) u107 107),Z334,Z334⟩,⟨(R u57 Z1244 57),(R Z5498 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2486 108),(R Z7359 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3665⟩,⟨⟨Z654,Z4989,Z654,Z654⟩,⟨Z1606,Z5630,Z1606,Z1606⟩,⟨Z2700,(R (R Z7752 u28 28) u52 52),Z2700,Z2700⟩,(R Z4065 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5246 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z5842 u127 127),Z1845,Z1845⟩,(R u57 Z3019 57),(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4770 u76 76) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5405,Z1119,Z1119⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6980 u52 52),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3472⟩,⟨⟨(R u71 Z370 71),(R Z4923 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1319,(R Z5524 u93 93),Z1319,Z1319⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7466 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3756⟩,⟨⟨Z695,(R Z5035 u127 127),Z695,Z695⟩,⟨(R u65 Z1692 65),(R Z5675 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7832 u52 52),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4197 u93 93)⟩,⟨⟨Z895,(R Z5291 u127 127),Z895,Z895⟩,⟨(R u102 Z1902 102),(R Z6732 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4424⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4798 u76 76) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5429 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2339,(R Z7058 u28 28),Z2339,Z2339⟩,Z3547⟩,⟨⟨(R Z462 u42 42),Z4945,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1421,(R (R Z5565 u93 93) u127 127),Z1421,Z1421⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7576 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3828⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5201,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5706 u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R Z2876 u127 127),Z4255⟩,⟨⟨(R u84 Z947 84),Z5321,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),(R Z6813 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3304 126),(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4824 u76 76) u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1212,Z5452,Z1212,Z1212⟩,⟨Z2413,(R Z7156 u52 52),Z2413,Z2413⟩,Z3615⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R Z4967 u93 93),(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨(R u126 Z1545 126),Z5591,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2651,(R Z7645 u28 28),Z2651,Z2651⟩,Z3868⟩,⟨⟨Z794,(R (R Z5226 u93 93) u107 107),Z794,Z794⟩,⟨Z1771,(R (R Z5816 u107 107) u127 127),Z1771,Z1771⟩,(R Z2928 u118 118),(R Z4309 u127 127)⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R Z5343 u107 107),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u71 Z2022 71),(R (R Z6883 u52 52) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3341,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4732 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5389 u107 107) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2076,Z6929,Z2076,Z2076⟩,Z3417⟩,⟨⟨(R u7 Z338 7),(R Z4878 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R Z5507 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2498 108),(R Z7390 u52 52),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3690⟩,⟨⟨Z663,Z4999,Z663,Z663⟩,⟨Z1652,(R Z5637 u127 127),Z1652,Z1652⟩,⟨(R u84 Z2705 84),(R (R Z7761 u28 28) u52 52),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4091⟩,⟨⟨(R u65 Z856 65),Z5256,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1850,(R Z5856 u127 127),Z1850,Z1850⟩,(R u57 Z3029 57),(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4782 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),(R Z5411 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2213 u11 11) u44 44),(R Z6994 u28 28),(R (R Z2213 u11 11) u44 44),(R (R Z2213 u11 11) u44 44)⟩,Z3505⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4929,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1328,(R Z5529 u93 93),Z1328,Z1328⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7488 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3778⟩,⟨⟨(R Z703 u110 110),Z5040,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1700 65),Z5680,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,(R Z7852 u52 52),Z2825,Z2825⟩,Z4204⟩,⟨⟨(R u84 Z903 84),(R Z5297 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1951 102),(R Z6764 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u108 Z3105 108),Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4805 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5435,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7072 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3568⟩,⟨⟨Z483,(R Z4952 u93 93),Z483,Z483⟩,⟨Z1427,(R Z5570 u93 93),Z1427,Z1427⟩,⟨Z2632,(R Z7591 u28 28),Z2632,Z2632⟩,Z3833⟩,⟨⟨Z770,(R Z5207 u127 127),Z770,Z770⟩,⟨(R u102 Z1750 102),(R Z5793 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4263⟩,⟨⟨Z958,(R Z5326 u127 127),Z958,Z958⟩,⟨(R u7 Z1993 7),(R (R Z6840 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3317,(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4830 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),Z5481,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2429,(R Z7297 u28 28),Z2429,Z2429⟩,Z3620⟩,⟨⟨Z621,(R Z4973 u93 93),Z621,Z621⟩,⟨(R u31 Z1555 31),Z5596,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2660,(R (R Z7650 u28 28) u52 52),Z2660,Z2660⟩,Z3882⟩,⟨⟨Z804,(R Z5230 u93 93),Z804,Z804⟩,⟨Z1794,Z5821,Z1794,Z1794⟩,(R u57 Z2945 57),Z4319⟩,⟨⟨(R u84 (R Z1021 u68 68) 84),Z5347,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z2047,Z6888,Z2047,Z2047⟩,Z3355,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4687,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1049 u53 53),Z5355,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2054 u38 38),Z6894,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3376⟩,⟨⟨(R u71 Z324 71),(R Z4842 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),(R Z5487 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7333 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3645⟩,⟨⟨Z638,Z4979,Z638,Z638⟩,⟨(R u31 Z1563 31),(R Z5622 u107 107),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2665,(R Z7741 u28 28),Z2665,Z2665⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R Z810 u76 76),(R Z5238 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5827 u127 127),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2956 121),Z4351⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4739 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5395,Z1105,Z1105⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6941,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3445⟩,⟨⟨(R u7 Z343 7),(R Z4887 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,(R Z5514 u93 93),Z1288,Z1288⟩,⟨(R u57 Z2509 57),(R Z7442 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩,⟨⟨Z681,(R Z5023 u107 107),Z681,Z681⟩,⟨(R Z1657 u95 95),Z5645,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u84 Z2711 84),(R Z7801 u52 52),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z4103⟩,⟨⟨Z881,(R Z5282 u107 107),Z881,Z881⟩,⟨(R Z1867 u68 68),(R Z6713 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u57 Z3034 57),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4790 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5419 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z7000 u28 28),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3524⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4936 u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1339 u122 122),(R (R Z5553 u93 93) u107 107),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7526 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3787⟩,⟨⟨(R u7 Z714 7),(R Z5050 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5690,Z1712,Z1712⟩,(R Z2849 u53 53),Z4231⟩,⟨⟨Z909,(R Z5311 u127 127),Z909,Z909⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6794 u68 68),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u126 Z3203 126),Z4451⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4814 u76 76) u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1197,Z5441,Z1197,Z1197⟩,⟨Z2401,(R Z7108 u28 28),Z2401,Z2401⟩,Z3594⟩,⟨⟨(R u75 Z531 75),Z4959,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R Z1443 u76 76),(R (R Z5576 u93 93) u127 127),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2642,Z7605,Z2642,Z2642⟩,Z3859⟩,⟨⟨Z779,Z5216,Z779,Z779⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5799 u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2914,Z4287⟩,⟨⟨(R u84 Z1001 84),(R Z5333 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2010 71),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3323,(R (R Z4619 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4699,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u93 93),Z5361,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2064,(R Z6899 u52 52),Z2064,Z2064⟩,Z3385⟩,⟨⟨(R u71 Z331 71),(R (R Z4868 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5493 u127 127),Z1235,Z1235⟩,⟨Z2463,(R Z7355 u28 28),Z2463,Z2463⟩,Z3658⟩,⟨⟨(R Z651 u93 93),Z4985,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u31 Z1571 31),Z5626,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2697,(R Z7748 u28 28),Z2697,Z2697⟩,(R Z4004 u76 76)⟩,⟨⟨(R u1 Z825 1),Z5242,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,(R Z5837 u127 127),Z1825,Z1825⟩,(R u121 Z2963 121),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4748 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,Z5400,Z1113,Z1113⟩,⟨(R u121 Z2128 121),(R Z6969 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469⟩,⟨⟨(R u71 Z364 71),(R (R Z4893 u76 76) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5519 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7450 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3742⟩,⟨⟨Z689,Z5031,Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z5672 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2761 117),Z7824,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u84 Z891 84),Z5287,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1897 u53 53),(R Z6719 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z3069 u107 107) u127 127),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4794 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5425 u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2310,(R Z7034 u52 52),Z2310,Z2310⟩,Z3534⟩,⟨⟨Z443,Z4940,Z443,Z443⟩,⟨Z1376,(R Z5560 u93 93),Z1376,Z1376⟩,⟨Z2596,Z7551,Z2596,Z2596⟩,Z3824⟩,⟨⟨(R u71 Z733 71),Z5195,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1739 102),(R Z5697 u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u117 Z2855 117),(R Z4249 u127 127)⟩,⟨⟨(R Z940 u20 20),Z5315,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,(R (R Z6808 u28 28) u68 68),Z1977,Z1977⟩,(R u126 Z3301 126),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4820 u76 76) u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1205 u20 20),Z5447,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2409,(R Z7134 u28 28),Z2409,Z2409⟩,Z3610⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u107 107),Z4964,(R (R u75 (R Z545 u67 67) 75) u107 107),(R (R u75 (R Z545 u67 67) 75) u107 107)⟩,⟨(R u126 Z1541 126),(R (R Z5586 u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2646,(R Z7630 u52 52),Z2646,Z2646⟩,Z3863⟩,⟨⟨Z784,(R Z5221 u127 127),Z784,Z784⟩,⟨Z1765,(R (R Z5806 u107 107) u127 127),Z1765,Z1765⟩,(R Z2925 u118 118),Z4304⟩,⟨⟨(R u84 Z1009 84),(R Z5338 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2018 71),(R (R Z6872 u52 52) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3328,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4723,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5384 u107 107),Z1082,Z1082⟩,⟨(R u102 Z2070 102),Z6925,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3412⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),Z5501,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2487 108),(R (R Z7360 u28 28) u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3666⟩,⟨⟨(R u46 Z656 46),(R Z4990 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u31 Z1614 31),(R Z5631 u127 127),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u84 Z2701 84),(R Z7753 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5249 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1846 108),(R Z5846 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z3020 57),(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4772 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u118 118),Z5406,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6982 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3498⟩,⟨⟨Z387,Z4924,Z387,Z387⟩,⟨Z1320,(R Z5525 u93 93),Z1320,Z1320⟩,⟨(R u121 Z2547 121),(R Z7472 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R Z700 u110 110),Z5036,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),(R Z5677 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7835 u52 52),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4199 u93 93)⟩,⟨⟨Z897,Z5292,Z897,Z897⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6733 u68 68),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4799 u76 76) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7061,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z472,Z4947,Z472,Z472⟩,⟨(R u84 Z1422 84),(R Z5566 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7578 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3829⟩,⟨⟨(R u71 Z746 71),Z5202,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1744 102),(R Z5707 u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2878,(R Z4257 u93 93)⟩,⟨⟨(R u84 Z948 84),Z5322,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1987 7),(R (R Z6816 u52 52) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3305 126),Z4492⟩⟩,⟨⟨⟨Z294,(R (R (R Z4825 u76 76) u93 93) u127 127),Z294,Z294⟩,⟨(R u84 Z1213 84),(R Z5453 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2418,(R Z7161 u52 52),Z2418,Z2418⟩,Z3616⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4970 u93 93) u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 Z1546 126),Z5592,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2652,(R Z7646 u28 28),Z2652,Z2652⟩,Z3875⟩,⟨⟨Z798,(R Z5227 u93 93),Z798,Z798⟩,⟨Z1773,Z5817,Z1773,Z1773⟩,(R Z2930 u118 118),(R Z4311 u127 127)⟩,⟨⟨(R u84 Z1018 84),Z5344,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2023 71),Z6885,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3351,(R Z4647 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4734 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5390,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2081,(R Z6930 u52 52),Z2081,Z2081⟩,Z3433⟩,⟨⟨(R u7 Z339 7),(R Z4881 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R Z5508 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2499 108),Z7396,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3691⟩,⟨⟨(R u46 Z665 46),Z5000,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1653 u95 95),Z5638,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u84 Z2707 84),(R Z7762 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4093⟩,⟨⟨Z859,(R Z5257 u127 127),Z859,Z859⟩,⟨(R u108 Z1852 108),(R Z5861 u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u57 Z3030 57),(R Z4395 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4783 u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u118 118),Z5415,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2214 u11 11) u44 44),(R Z6995 u28 28),(R (R Z2214 u11 11) u44 44),(R (R Z2214 u11 11) u44 44)⟩,Z3517⟩,⟨⟨(R u65 Z418 65),Z4930,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R Z5530 u93 93),Z1331,Z1331⟩,⟨Z2560,(R Z7491 u28 28),Z2560,Z2560⟩,Z3780⟩,⟨⟨(R Z704 u110 110),(R Z5041 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1701 65),Z5684,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2830,Z4223⟩,⟨⟨(R u84 Z904 84),Z5298,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1954 102),(R (R Z6769 u28 28) u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u108 Z3107 108),Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4806 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5436,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7075,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3570⟩,⟨⟨(R u106 Z484 106),Z4953,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1429 84),(R (R Z5571 u93 93) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2634 u52 52),(R Z7592 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3835⟩,⟨⟨Z771,(R Z5208 u93 93),Z771,Z771⟩,⟨(R u102 Z1751 102),(R Z5794 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R (R Z2903 u52 52) u64 64),Z4264⟩,⟨⟨(R Z969 u67 67),(R Z5327 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1995 7),(R (R Z6841 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3318,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4832 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1221 84),Z5482,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2431,Z7300,Z2431,Z2431⟩,Z3633⟩,⟨⟨Z623,(R Z4974 u93 93),Z623,Z623⟩,⟨(R u31 Z1556 31),(R Z5597 u127 127),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2661,(R Z7691 u28 28),Z2661,Z2661⟩,Z3883⟩,⟨⟨(R Z805 u76 76),(R Z5232 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5822 u127 127),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u57 Z2946 57),Z4321⟩,⟨⟨(R u84 (R Z1022 u68 68) 84),Z5349,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z2049,Z6889,Z2049,Z2049⟩,Z3359,(R Z4671 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4688,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1053 117),Z5356,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2055,Z6895,Z2055,Z2055⟩,Z3378⟩,⟨⟨(R u71 Z325 71),(R Z4844 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1226 84),Z5488,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7338,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3649⟩,⟨⟨(R Z646 u93 93),(R Z4982 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u31 Z1566 31),(R Z5623 u107 107),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2694,(R Z7743 u28 28),Z2694,Z2694⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u1 Z814 1),Z5239,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5831 u127 127),Z1818,Z1818⟩,(R u121 Z2957 121),Z4363⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4742 u76 76) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,(R Z5396 u127 127),Z1107,Z1107⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6957 u52 52),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3446⟩,⟨⟨(R u7 Z344 7),(R (R Z4888 u76 76) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,(R Z5515 u93 93),Z1296,Z1296⟩,⟨(R u57 Z2515 57),(R Z7446 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3722⟩,⟨⟨Z683,(R Z5027 u107 107),Z683,Z683⟩,⟨Z1658,(R Z5646 u127 127),Z1658,Z1658⟩,⟨(R u84 Z2712 84),(R Z7810 u52 52),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4104⟩,⟨⟨Z882,(R (R Z5284 u107 107) u127 127),Z882,Z882⟩,⟨Z1871,(R Z6715 u68 68),Z1871,Z1871⟩,(R u121 Z3046 121),(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4791 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5422 u93 93) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,Z7019,Z2295,Z2295⟩,Z3528⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4937,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1340 u122 122),(R (R Z5557 u93 93) u107 107),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7528 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5054,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1715,Z5691,Z1715,Z1715⟩,(R Z2851 u53 53),Z4232⟩,⟨⟨Z915,(R Z5312 u127 127),Z915,Z915⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z6795 u68 68),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z4459⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z4817 u76 76) u93 93) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1198,(R Z5442 u127 127),Z1198,Z1198⟩,⟨Z2402,(R Z7118 u28 28),Z2402,Z2402⟩,Z3595⟩,⟨⟨(R (R (R u75 (R Z541 u67 67) 75) u76 76) u107 107),Z4960,(R (R (R u75 (R Z541 u67 67) 75) u76 76) u107 107),(R (R (R u75 (R Z541 u67 67) 75) u76 76) u107 107)⟩,⟨(R u31 Z1461 31),(R Z5579 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2643,Z7607,Z2643,Z2643⟩,Z3860⟩,⟨⟨Z780,Z5217,Z780,Z780⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5800 u107 107),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2921,Z4288⟩,⟨⟨(R u84 Z1003 84),(R Z5334 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2012 71),(R (R Z6847 u28 28) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3324,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4703,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z5362 u127 127),Z1076,Z1076⟩,⟨(R u102 Z2067 102),Z6900,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3386⟩,⟨⟨(R u71 Z332 71),(R (R Z4869 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z5496,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2469 46),(R Z7356 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3661⟩,⟨⟨Z652,Z4986,Z652,Z652⟩,⟨(R u31 Z1574 31),Z5627,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2698,(R Z7749 u28 28),Z2698,Z2698⟩,(R (R Z4047 u76 76) u127 127)⟩,⟨⟨(R u65 Z840 65),Z5244,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z5838,Z1831,Z1831⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4373 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4749 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6972 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3470⟩,⟨⟨(R u71 Z368 71),(R (R Z4903 u76 76) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5520 u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2541 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3743⟩,⟨⟨Z690,Z5033,Z690,Z690⟩,⟨(R u1 Z1672 1),(R Z5673 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2764 117),(R Z7825 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4191⟩,⟨⟨(R u84 Z892 84),Z5289,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1899 102),(R Z6720 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3071,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4796 u76 76),Z194,Z194⟩,⟨(R u7 Z1148 7),(R Z5426 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2321 u61 61),Z7035,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3545⟩,⟨⟨Z452,(R Z4943 u107 107),Z452,Z452⟩,⟨(R u75 Z1377 75),(R Z5563 u93 93),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2602,Z7560,Z2602,Z2602⟩,Z3826⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5196,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u106 Z1740 106),(R Z5701 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u117 Z2863 117),(R Z4251 u127 127)⟩,⟨⟨(R Z942 u20 20),Z5319,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6810 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3302 126),(R Z4477 u107 107)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z4821 u76 76) u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1209 84),Z5448,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2411,(R (R Z7135 u28 28) u52 52),Z2411,Z2411⟩,Z3613⟩,⟨⟨Z557,(R Z4965 u127 127),Z557,Z557⟩,⟨(R u126 Z1542 126),(R Z5589 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2647,(R Z7633 u28 28),Z2647,Z2647⟩,Z3864⟩,⟨⟨Z787,(R Z5222 u93 93),Z787,Z787⟩,⟨Z1767,(R (R Z5810 u107 107) u127 127),Z1767,Z1767⟩,(R Z2926 u118 118),Z4307⟩,⟨⟨(R u84 Z1011 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2019 71),(R (R Z6876 u52 52) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3335,Z4639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4727 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5387 u107 107),Z1088,Z1088⟩,⟨(R u102 Z2071 102),Z6926,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3413⟩,⟨⟨(R u7 Z336 7),(R Z4876 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5502 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2488,(R Z7381 u52 52),Z2488,Z2488⟩,Z3670⟩,⟨⟨Z657,(R Z4993 u107 107),Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5632,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2702 84),(R Z7754 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4071⟩,⟨⟨(R u65 Z849 65),Z5251,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,(R Z5851 u127 127),Z1847,Z1847⟩,(R u57 Z3021 57),(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4777 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1125 u118 118),(R Z5407 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2210 u44 44),Z6989,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3500⟩,⟨⟨(R u1 Z392 1),Z4925,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R Z5526 u93 93),Z1322,Z1322⟩,⟨(R u121 Z2548 121),(R Z7481 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨(R Z701 u110 110),Z5037,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5678 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7846 u52 52),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u84 Z901 84),Z5293,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z6738 u28 28) u68 68),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4800 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z5431,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7063,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R u106 Z473 106),Z4949,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1424,(R Z5567 u93 93),Z1424,Z1424⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7589 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3830⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5205,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u106 Z1746 106),(R Z5789 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2888,(R Z4259 u93 93)⟩,⟨⟨(R u84 Z950 84),Z5324,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1990 7),(R Z6818 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3306 126),Z4496⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4826 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1215 84),(R Z5479 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2424,(R Z7165 u52 52),Z2424,Z2424⟩,Z3617⟩,⟨⟨Z599,(R Z4971 u93 93),Z599,Z599⟩,⟨(R Z1547 u93 93),Z5593,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2656,(R Z7647 u28 28),Z2656,Z2656⟩,Z3880⟩,⟨⟨Z799,(R Z5228 u93 93),Z799,Z799⟩,⟨Z1787,Z5818,Z1787,Z1787⟩,(R u57 Z2939 57),(R Z4312 u127 127)⟩,⟨⟨(R u84 (R Z1019 u68 68) 84),Z5345,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z2030,Z6886,Z2030,Z2030⟩,Z3352,(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4735 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5391,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,Z6931,Z2083,Z2083⟩,Z3437⟩,⟨⟨(R u7 Z340 7),(R (R Z4882 u76 76) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5509 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2500,(R Z7413 u28 28),Z2500,Z2500⟩,Z3694⟩,⟨⟨(R u46 Z670 46),(R Z5001 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1654 u95 95),Z5640,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u84 Z2708 84),(R (R Z7766 u28 28) u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z4095⟩,⟨⟨Z864,(R Z5277 u107 107),Z864,Z864⟩,⟨(R u108 Z1855 108),(R Z5862 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z3031 57),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4785 u76 76) u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1129,(R Z5416 u127 127),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6996 u28 28),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3519⟩,⟨⟨(R u65 Z421 65),Z4931,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u122 122),(R (R Z5531 u93 93) u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7502 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z705,Z5042,Z705,Z705⟩,⟨(R u65 Z1703 65),Z5685,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2832,Z4224⟩,⟨⟨(R u84 Z905 84),(R Z5302 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1957 102),(R (R Z6777 u52 52) u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u108 Z3114 108),Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4807 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5437,Z1182,Z1182⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7077,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3589⟩,⟨⟨(R u106 Z485 106),Z4954,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1431 84),(R Z5572 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2635 u52 52),(R Z7594 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3840⟩,⟨⟨Z773,Z5210,Z773,Z773⟩,⟨(R u106 Z1752 106),(R (R Z5795 u107 107) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4268⟩,⟨⟨(R u84 Z997 84),(R Z5328 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),(R (R Z6842 u28 28) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4836 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z5483,Z1222,Z1222⟩,⟨(R (R Z2448 u107 107) u127 127),Z7302,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3641⟩,⟨⟨Z626,(R Z4976 u93 93),Z626,Z626⟩,⟨(R u31 Z1557 31),(R Z5617 u107 107),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2662,(R Z7692 u28 28),Z2662,Z2662⟩,Z3884⟩,⟨⟨(R Z806 u76 76),(R Z5233 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1814 u67 67),Z5823,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 Z2947 57),Z4323⟩,⟨⟨Z1023,Z5350,Z1023,Z1023⟩,⟨Z2050,Z6890,Z2050,Z2050⟩,Z3372,Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4689 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1056 117),Z5358,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z2058 102),Z6896,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R Z4847 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1227 84),Z5491,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2454,Z7340,Z2454,Z2454⟩,Z3651⟩,⟨⟨(R Z649 u93 93),Z4983,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u31 Z1568 31),(R (R Z5624 u107 107) u127 127),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2695,(R (R Z7746 u28 28) u52 52),Z2695,Z2695⟩,(R Z4001 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5240,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z5835,Z1819,Z1819⟩,(R u121 Z2961 121),Z4364⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4745 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5397,Z1108,Z1108⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6961 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3447⟩,⟨⟨(R u71 Z362 71),(R Z4889 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5516 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2516 57),(R Z7447 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3735⟩,⟨⟨Z684,Z5029,Z684,Z684⟩,⟨Z1659,Z5650,Z1659,Z1659⟩,⟨Z2713,(R Z7815 u52 52),Z2713,Z2713⟩,Z4115⟩,⟨⟨Z883,Z5285,Z883,Z883⟩,⟨(R Z1893 u38 38),(R Z6716 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3048 121),(R Z4413 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4792 u76 76),Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z5423 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2299 46),(R Z7020 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3530⟩,⟨⟨(R u65 Z431 65),(R Z4938 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1341,Z1341⟩,⟨Z2589,(R (R Z7529 u28 28) u52 52),Z2589,Z2589⟩,Z3822⟩,⟨⟨(R u7 Z720 7),(R Z5056 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5692 u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u117 Z2852 117),Z4235⟩,⟨⟨Z917,(R Z5313 u93 93),Z917,Z917⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z6796 u28 28) u68 68),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u31 Z3231 31),Z4463⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z4818 u76 76) u93 93),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1202,(R Z5445 u107 107),Z1202,Z1202⟩,⟨Z2404,(R Z7130 u28 28),Z2404,Z2404⟩,Z3608⟩,⟨⟨(R (R (R u75 (R Z543 u67 67) 75) u76 76) u107 107),Z4961,(R (R (R u75 (R Z543 u67 67) 75) u76 76) u107 107),(R (R (R u75 (R Z543 u67 67) 75) u76 76) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5580 u93 93) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2644,Z7613,Z2644,Z2644⟩,Z3861⟩,⟨⟨Z782,Z5219,Z782,Z782⟩,⟨(R u102 Z1757 102),(R Z5802 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2923,Z4291⟩,⟨⟨(R u84 Z1005 84),(R Z5335 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2013 71),(R (R Z6861 u52 52) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3325,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5382 u107 107),Z1077,Z1077⟩,⟨(R u102 Z2068 102),Z6920,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3388⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4870 u76 76) u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1242 57),Z5497,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2485 108),(R Z7357 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3663⟩,⟨⟨Z653,Z4988,Z653,Z653⟩,⟨(R u31 Z1579 31),Z5629,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u84 Z2699 84),(R Z7751 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z4060⟩,⟨⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5840,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3018,(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4750 u76 76) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,(R Z5402 u127 127),Z1116,Z1116⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6979,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3471⟩,⟨⟨(R u71 Z369 71),Z4922,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1316,(R (R Z5523 u93 93) u107 107),Z1316,Z1316⟩,⟨(R u121 Z2542 121),(R Z7452 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨Z692,Z5034,Z692,Z692⟩,⟨(R u65 Z1689 65),(R Z5674 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7830 u52 52),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4195⟩,⟨⟨(R u84 Z894 84),Z5290,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z6721 u28 28) u68 68),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4423⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4797 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5428 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2336,(R Z7036 u52 52),Z2336,Z2336⟩,Z3546⟩,⟨⟨Z461,Z4944,Z461,Z461⟩,⟨(R Z1389 u95 95),(R Z5564 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7568 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3827⟩,⟨⟨(R u71 Z740 71),Z5200,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,Z5705,Z1741,Z1741⟩,(R u117 Z2864 117),(R Z4252 u127 127)⟩,⟨⟨(R u84 Z945 84),Z5320,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1984 7),(R Z6811 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3303 126),(R Z4479 u107 107)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4823 u76 76) u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1210,Z5449,Z1210,Z1210⟩,⟨Z2412,(R Z7136 u28 28),Z2412,Z2412⟩,Z3614⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R Z4966 u93 93),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨(R u126 Z1544 126),Z5590,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2648,(R Z7641 u52 52),Z2648,Z2648⟩,Z3866⟩,⟨⟨Z788,(R Z5223 u93 93),Z788,Z788⟩,⟨Z1770,(R (R Z5815 u107 107) u127 127),Z1770,Z1770⟩,(R Z2927 u118 118),Z4308⟩,⟨⟨(R u84 Z1014 84),Z5340,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2021 71),(R (R Z6881 u52 52) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3337,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4731 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5388 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2072 102),Z6927,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3415⟩,⟨⟨(R u7 Z337 7),(R Z4877 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),Z5506,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2497 108),Z7389,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3689⟩,⟨⟨(R u46 Z659 46),Z4995,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1646,Z5636,Z1646,Z1646⟩,⟨Z2703,(R Z7760 u28 28),Z2703,Z2703⟩,Z4089⟩,⟨⟨(R u65 Z854 65),Z5255,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1849 108),(R Z5852 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z3022 57),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4781 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u118 118),Z5409,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2212 u11 11) u44 44),(R Z6990 u52 52),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,Z3501⟩,⟨⟨(R u1 Z396 1),(R Z4928 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1326,(R Z5527 u93 93),Z1326,Z1326⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7486 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3776⟩,⟨⟨(R Z702 u110 110),Z5039,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z5679 u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7848 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4203⟩,⟨⟨(R u84 Z902 84),Z5295,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1911 117),(R (R Z6746 u52 52) u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u108 Z3103 108),Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4801 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5434 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7066 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R u106 Z476 106),(R Z4951 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1425 84),(R Z5569 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2613,(R Z7590 u28 28),Z2613,Z2613⟩,Z3832⟩,⟨⟨Z758,Z5206,Z758,Z758⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5791 u107 107),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4260 u93 93)⟩,⟨⟨(R u84 Z952 84),Z5325,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1992 7),(R (R Z6819 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3315 u127 127),Z4508⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4829 u76 76) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R (R Z5480 u107 107) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2425,(R Z7170 u52 52),Z2425,Z2425⟩,Z3619⟩,⟨⟨Z620,(R Z4972 u93 93),Z620,Z620⟩,⟨(R u31 Z1554 31),Z5595,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2657,(R Z7649 u28 28),Z2657,Z2657⟩,Z3881⟩,⟨⟨Z800,(R Z5229 u93 93),Z800,Z800⟩,⟨Z1788,Z5820,Z1788,Z1788⟩,(R u57 Z2941 57),(R Z4315 u93 93)⟩,⟨⟨(R u84 (R Z1020 u68 68) 84),Z5346,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z2036,Z6887,Z2036,Z2036⟩,Z3353,Z4655⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4736 u76 76),Z35,Z35⟩,⟨Z1103,Z5392,Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z6936 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441⟩,⟨⟨(R u7 Z341 7),(R Z4883 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5512 u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2504 u110 110),Z7431,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3696⟩,⟨⟨Z679,(R Z5021 u107 107),Z679,Z679⟩,⟨(R Z1655 u95 95),Z5641,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2709,(R Z7767 u28 28),Z2709,Z2709⟩,Z4096⟩,⟨⟨Z869,(R Z5278 u107 107),Z869,Z869⟩,⟨(R u108 Z1858 108),(R Z5868 u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u57 Z3032 57),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4786 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5417 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6998 u28 28),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3521⟩,⟨⟨(R u65 Z422 65),Z4932,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u122 122),(R (R Z5551 u93 93) u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7510 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u7 Z707 7),Z5044,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5686 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2833,Z4225⟩,⟨⟨(R u84 Z906 84),Z5304,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1963 102),(R (R Z6783 u28 28) u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u108 Z3117 108),Z4448⟩⟩,⟨⟨⟨Z247,(R (R Z4812 u76 76) u127 127),Z247,Z247⟩,⟨Z1186,Z5438,Z1186,Z1186⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7085 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3591⟩,⟨⟨(R u106 Z486 106),(R Z4957 u107 107),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1435 84),(R Z5574 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2637 u52 52),(R (R Z7595 u28 28) u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3854⟩,⟨⟨Z774,Z5214,Z774,Z774⟩,⟨(R u106 Z1753 106),(R Z5796 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2910,Z4284⟩,⟨⟨(R u84 Z998 84),(R (R Z5331 u93 93) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),(R (R Z6843 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3320,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4837 u76 76) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,Z5485,Z1223,Z1223⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7310 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3642⟩,⟨⟨Z629,(R Z4977 u93 93),Z629,Z629⟩,⟨(R u31 Z1560 31),(R Z5618 u107 107),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2663,(R Z7694 u28 28),Z2663,Z2663⟩,Z3885⟩,⟨⟨(R Z807 u76 76),(R (R Z5234 u93 93) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5825,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4343⟩,⟨⟨Z1044,(R Z5351 u127 127),Z1044,Z1044⟩,⟨(R Z2052 u38 38),(R Z6891 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3373,Z4676⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24395 ok24395)
