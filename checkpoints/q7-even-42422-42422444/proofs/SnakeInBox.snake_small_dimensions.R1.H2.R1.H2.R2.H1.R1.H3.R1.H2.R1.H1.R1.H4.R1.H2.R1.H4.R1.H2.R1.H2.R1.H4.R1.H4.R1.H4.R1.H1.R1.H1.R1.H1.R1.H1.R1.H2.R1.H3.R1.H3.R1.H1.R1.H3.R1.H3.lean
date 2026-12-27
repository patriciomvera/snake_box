import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342687) (lf 828759099465662500) (lf 57349)) (node (lf 53330676293649) (lf 864776894657495068) (lf 53330676293649) (lf 53330676293649)) (node (lf 40136939708425) (lf 8486340043499488362550) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 101164197068808) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79174032212100) (lf 10469212171) (lf 936859785516154954) (lf 79174032212100)) (node (lf 22542605918217) (lf 12482723880) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697804) (lf 8486484164185122619456) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811091) (lf 7305631306099873546252) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 15033171979) (lf 14026940553) (lf 14026940553)) (node (lf 30239992635415) (lf 13422362676) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672326) (lf 101164197568520) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 7674638249566820237332) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 1026930675263766600) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197630113) (lf 126459138850916) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024067) (lf 7453151213295266594824) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 1044943975268007958) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597573) (lf 3359083) (lf 828755801064947750) (lf 1597573)) (node (lf 2885984291) (lf 7084387479601361141788) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 981884780365398070) (lf 13490495625) (lf 13490495625)) (node (lf 130307900334283) (lf 1044942874816839688) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 9887580933094851559428) (lf 1008892087766876188) (lf 8191264204709729747014) (lf 9887580933094851559428)) (node (lf 1053944578863022218) (lf 5771788328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14966989007) (lf 8265123239698251857992) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 7674737324360576057356) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 112159246352436) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 126456051843126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 936831193717538838) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 8191264177221939052564) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 119855827861590) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235326147) (lf 981886979388424244) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426148) (lf 8191029983444245594120) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277119) (lf 765696603209416730) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1044949473899970598) (lf 1409392645)) (node (lf 55528088969251) (lf 8043681221830785957916) (lf 55528088969251) (lf 55528088969251)) (node (lf 129206375243971) (lf 9150639002936354357302) (lf 129206375243971) (lf 129206375243971)) (node (lf 893005) (lf 6051198665889813790732) (lf 893005) (lf 893005))) (node (node (lf 1187979) (lf 109955994943499) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 918836583665713192) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 8486484170782192386124) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130793) (lf 1044917586854330388) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237015) (lf 100064618528822) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 125357211287616) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909938767) (lf 114361558327376) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 7674566193072293806102) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413228692) (lf 1117018060974129252) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13758931139) (lf 1035937872303685684) (lf 13758931139) (lf 13758931139)) (node (lf 1062975421309026468) (lf 7231844327605877866504) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211591) (lf 8191102054232423186464) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3441021) (lf 7305793455477668479024) (lf 1105927)) (node (lf 56628540137507) (lf 1116978477548617756) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939109294114947140) (lf 8634103149472806371386) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 7305586270103599759372) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 12483354682) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 1053954470104891432) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 1117019159478976598) (lf 5839151171) (lf 5839151171)) (node (lf 17181802684) (lf 720657308400746516) (lf 17181802684) (lf 17181802684))) (node (node (lf 2214764553) (lf 1026922976333217803) (lf 2214764553) (lf 2214764553)) (node (lf 11732417495893935570974) (lf 128656551526476) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12986944728738600452128) (lf 7231754255613330292744) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211553) (lf 7305703369191469744150) (lf 3211553) (lf 3211553))) (node (node (lf 10805829783) (lf 1035913683047612444) (lf 10805829783) (lf 10805829783)) (node (lf 56630151028807) (lf 1035947767908483124) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 7305658325498614562824) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539277) (lf 7305793446681575456800) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548871) (lf 3473761) (lf 891813892295540772) (lf 548871)) (node (lf 123708011454623) (lf 981870486713958428) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477224663142154248) (lf 9150449851752004452406) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 136355080093896) (lf 936849886690279432) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 109960827576454) (lf 819740903148535836) (lf 127558248497246) (lf 109960827576454)) (node (lf 1333091880732508168) (lf 704552) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5436465227) (lf 8634085138372831739968) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1044926382410612748) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 15435874315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578646) (lf 15033172020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040033) (lf 666609718919331852) (lf 2040033) (lf 2040033)) (node (lf 3260675) (lf 127555698065428) (lf 3260675) (lf 3260675))) (node (node (lf 6862900449933387776138) (lf 1053952271081603083) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620096835744) (lf 136354877866086) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15772459235) (lf 5682272789415183171592) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 6125039693076896153626) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3506539) (lf 101166210334758) (lf 1204363)) (node (lf 6644097059) (lf 8264979100320919928860) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035209) (lf 1053942375477067830) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411765419) (lf 1044943974328483848) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112709673787525) (lf 327691) (lf 8191291228506517274698) (lf 112709673787525)) (node (lf 3288719399) (lf 136347495333928) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8486511190180933402696) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 5682272796012252938260) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 119856096297012) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 112162668904506) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489179290) (lf 936833393143447578) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260685) (lf 1044957169273520148) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875768844) (lf 126452897726550) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161633475) (lf 900825483422728244) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 828747002958528520) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 882806692369694746) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 127555698245674) (lf 4630814725)) (node (lf 55528894275589) (lf 8633977032190565351452) (lf 55528894275589) (lf 55528894275589)) (node (lf 8043708269824413548682) (lf 8412616119798322495546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 828743704692031500) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 119855827861544) (lf 1695889) (lf 1695889)) (node (lf 3288719401) (lf 918839882200645672) (lf 3288719401) (lf 3288719401)) (node (lf 123709085556937) (lf 8486511192379956658252) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712016057) (lf 6493947549655459119124) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838725143) (lf 1026920779659116598) (lf 5838725143) (lf 5838725143)) (node (lf 846779546229620890) (lf 112163608428616) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 936859781019861066) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 7305649325995941199894) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 1117021358502264843) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1008918473160097844) (lf 125907840344261) (lf 125907840344261)) (node (lf 56631493189671) (lf 8191075019440519381000) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 7453250305681208459296) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 3383707) (lf 1071984266475061296) (lf 581639)) (node (lf 88859811120682653817520134) (lf 8634058096983858167836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 8043681241621995257920) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317522370608) (lf 6125012663782550487052) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 2214731785) (lf 13422362631) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 125351037157416) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 9150593986731289870426) (lf 1728659) (lf 1728659)) (node (lf 140753999085790) (lf 8191075026037589147668) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 153933775536136) (lf 900825483422728203) (lf 153933775536136) (lf 153933775536136)) (node (lf 1581121) (lf 15435874390) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 8190984947447971807240) (lf 17248821471) (lf 17248821471)) (node (lf 3195173) (lf 891813891356016662) (lf 3195173) (lf 3195173))) (node (node (lf 14966579351) (lf 100066027552796) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1035951066443415604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 6494019600652427411464) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 7674737335355692335136) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3195235) (lf 1071957877390688292) (lf 286739)) (node (lf 123708011454609) (lf 1116978477548339228) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027399367) (lf 8412616117599299239990) (lf 14027399367) (lf 14027399367)) (node (lf 58830516477995) (lf 891787497708175368) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 352267) (lf 900805692213133319) (lf 7674737355146901635140) (lf 352267)) (node (lf 10994736874783047434250) (lf 15435874344) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5302214727) (lf 8265060189303468556360) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 828759097855049740) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 16644137080) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 16643981364) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 693635714730115092) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 127553281441812) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 981896874993221643) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 100061329932340) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 6272568599774962565128) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 7453205266386399789082) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3309935) (lf 936849888703545382) (lf 1597587)) (node (lf 15235063971) (lf 7379562406379015110684) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 9150566945342316298294) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458493610) (lf 1044946173351772168) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7526974222789667537028) (lf 100064618266664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 918834384642424872) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 8634103157169387765832) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 6272568606372032331796) (lf 2023655) (lf 2023655))) (node (node (lf 3556941843) (lf 126452897726516) (lf 3556941843) (lf 3556941843)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 127554355683364) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 7453178242589612261398) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 1008926172627337306) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 1008911876090232884) (lf 55530236715075) (lf 55530236715075)) (node (lf 125909316706469) (lf 7453178234893030866952) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 909811792090742810) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 101166881423408) (lf 13221568645)) (node (lf 15302172834) (lf 8265060165114212745244) (lf 15302172834) (lf 15302172834)) (node (lf 8634058124478159274122) (lf 981886979388653626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 7453151215494289850380) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302663) (lf 128652189450280) (lf 1302663) (lf 1302663)) (node (lf 105564995960976) (lf 918844280247222312) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322191048) (lf 8634112166567665778764) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007675) (lf 7453178241490100633620) (lf 1007675) (lf 1007675))) (node (node (lf 819742003734659206) (lf 1116992772206690358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 125357748158536) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 5682227753418909384712) (lf 15101321375) (lf 15101321375)) (node (lf 3293467) (lf 7231871356900223533078) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 837755296490520604) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 119852807929908) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219110) (lf 7305649318299359805448) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244363) (lf 101165807681568) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 100064618266635) (lf 909834889216999492) (lf 1630343)) (node (lf 127005875298467) (lf 8634085118581622439964) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 8633977051981774651456) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007733) (lf 7305604284502109274124) (lf 1007733) (lf 1007733))) (node (node (lf 5436088337) (lf 13691314252) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1053962166686400552) (lf 12550824083) (lf 12550824083)) (node (lf 1728661) (lf 8486529217773582450784) (lf 1728661) (lf 1728661)) (node (lf 16510730462) (lf 6494001592850987663380) (lf 16510730462) (lf 16510730462))) (node (node (lf 85231410240267290920763402) (lf 1035933476472012864) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047604256) (lf 125358956118106) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101206689) (lf 5903624711100845686792) (lf 15101206689) (lf 15101206689)) (node (lf 3211559) (lf 891795194289569814) (lf 3211559) (lf 3211559))) (node (node (lf 6509830175) (lf 112160655638556) (lf 6509830175) (lf 6509830175)) (node (lf 127007486189767) (lf 1117018059967332404) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 1044928581165465608) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 1044946174962384928) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 7674737337554715590692) (lf 1106053)) (node (lf 1008911880453079184) (lf 8264961085922410414108) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147913) (lf 8043699250522946633782) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288167125515646877738) (lf 7305793433487435923464) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1400971) (lf 85770967367708) (lf 8191291225207982391364) (lf 1400971)) (node (lf 129205167022243) (lf 102258474123304) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 9150503904843137646664) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 936849886958714892) (lf 958565) (lf 958565))) (node (node (lf 3422773267) (lf 102263909990452) (lf 3422773267) (lf 3422773267)) (node (lf 1107986675685277862) (lf 12214517814) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608357357895706) (lf 720658411603361814) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 7674737328758622568468) (lf 3547567) (lf 3547567))) (node (node (lf 51129505521691) (lf 1008918476045942860) (lf 51129505521691) (lf 51129505521691)) (node (lf 6644359235) (lf 1053942375476805684) (lf 6644359235) (lf 6644359235)) (node (lf 8634112179769926238370) (lf 7231799291609604079624) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 828753601236353050) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3457393) (lf 7305793449980110340134) (lf 872488965)) (node (lf 12013887651) (lf 8633941003393546321948) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 9150593966940080570422) (lf 113813212455107) (lf 113813212455107)) (node (lf 893035) (lf 1071984263790706696) (lf 893035) (lf 893035))) (node (node (lf 253969) (lf 102263909990440) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1026920777309929512) (lf 7449600047) (lf 7449600047)) (node (lf 5436448841) (lf 981896874993303628) (lf 5436448841) (lf 5436448841)) (node (lf 206716307161204) (lf 7231799298206673846292) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3556941829) (lf 864791193073483830) (lf 3556941829) (lf 3556941829)) (node (lf 11585104751532957909018) (lf 112163071557696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 101166881923120) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 828750302432985110) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638229) (lf 1117012563415990362) (lf 103914654638229) (lf 103914654638229)) (node (lf 97926681079912863791333380) (lf 109956934729780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 6051252706886319079432) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227973) (lf 7305649331493499338784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 936849889374634032) (lf 11074183301)) (node (lf 15302172804) (lf 9150503880653881835548) (lf 15302172804) (lf 15302172804)) (node (lf 44535388921869) (lf 8486484160886587736122) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 8781316788803793485836) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695903) (lf 1138740) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 112155958018088) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 1117015860944044118) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1711434936395595868) (lf 6051252713483388846100) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 819742003734659206) (lf 102263641784378) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244511) (lf 13690912844) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 6272523563778688778248) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 7305676347593705472022) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 85767678656540) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 128649974693940) (lf 15369543813) (lf 15369543813)) (node (lf 128108608643239) (lf 6272640657369000624136) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391821) (lf 936849888300892192) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2751602697) (lf 136348502523915) (lf 909835988728627270) (lf 2751602697)) (node (lf 1035927981061849222) (lf 9150611967044938924060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 1026926274868330560) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 6051252709085342334988) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 1138774) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 1117021358502264872) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 47834326425623) (lf 9150639028225121796196) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018049) (lf 6494019607249497178132) (lf 17249018049) (lf 17249018049))) (node (node (lf 87421711769747) (lf 109960223178824) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557105825) (lf 125359358771296) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040483) (lf 828743704423596040) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 8191237156723686408214) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293661) (lf 125354795368476) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177416278150) (lf 837769592020877366) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 7453277314084833198088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 7305658340891777351716) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 7305703376888051138596) (lf 90117)) (node (lf 87046201075363972919820304) (lf 900805692213329948) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453641) (lf 8633913996089433210934) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 882806691161735176) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900799099506311300) (lf 10470121500) (lf 127556906319946) (lf 900799099506311300)) (node (lf 26940786663433) (lf 12885426216) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062962225558880396) (lf 8634058116775067467840) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 1044923083875680268) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 15033524320) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 13690830900) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672278) (lf 127552476585992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 1044931880505704468) (lf 3219847) (lf 3219847))) (node (node (lf 120409073885339) (lf 1026930672914726923) (lf 120409073885339) (lf 120409073885339)) (node (lf 869298094524989600) (lf 128658162139236) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181459523) (lf 7674512142180183867400) (lf 7181459523) (lf 7181459523)) (node (lf 3178801) (lf 7674755344256643710998) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3391851) (lf 828759099599880230) (lf 1204359)) (node (lf 6644080675) (lf 7379535384781250838556) (lf 6644080675) (lf 6644080675)) (node (lf 128106595131529) (lf 1008906378532274230) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900137643) (lf 7453376393276635529224) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81000833945388945089052676) (lf 1053928081825431563) (lf 8191291226307494019142) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 119852807651368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 8412697192288196706376) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 1044943974596919308) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 9060401204) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 128655075131446) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 127553416159254) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 1044946174157078548) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875818004) (lf 123154362794070) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13624729795) (lf 1008908577555300404) (lf 13624729795) (lf 13624729795)) (node (lf 13134604253569890156580) (lf 1044917586049024008) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309887) (lf 7453250302382673575962) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 828759099868315690) (lf 2483134469)) (node (lf 55528894275619) (lf 8265042150715703230492) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314784459) (lf 7527136375461634375738) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693645) (lf 6124985642184786214924) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187975) (lf 109960491499560) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 102260353220648) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 8634058123372137234508) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130745) (lf 6051225691885624573972) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691175955) (lf 981884783385329718) (lf 3691175955) (lf 3691175955)) (node (lf 103366643826858) (lf 126456722931776) (lf 103366643826858) (lf 103366643826858)) (node (lf 105784551419033653416149022) (lf 122058139721822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408153) (lf 8191075027137100775446) (lf 3408153) (lf 3408153))) (node (node (lf 846764701413228684) (lf 1117018059967332363) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125907840311491) (lf 1117002666804314164) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070777794724) (lf 7305631303900850290696) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3227975) (lf 1044926383752790048) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 3473789) (lf 7674728336952530599984) (lf 73735)) (node (lf 56628540203047) (lf 8265123215508996046876) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947084) (lf 9150639005135377612858) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1076488969238724782) (lf 7453160222693544607756) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731789) (lf 12482723851) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 1117004865827602472) (lf 3557187619) (lf 3557187619)) (node (lf 5839151123) (lf 1117021358502264918) (lf 5839151123) (lf 5839151123)) (node (lf 17249001711) (lf 7231844334202947633172) (lf 17249001711) (lf 17249001711))) (node (node (lf 153933775552532) (lf 1053944576715079738) (lf 153933775552532) (lf 153933775552532)) (node (lf 11732417495893935505438) (lf 136353133035596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457250336) (lf 7305541231908302716936) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 7674638250666331865110) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 1053928081825529884) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 1053962166686400564) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 7674593206973476683784) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 7674728328156437577760) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 936849888569327652) (lf 155659)) (node (lf 106113677893777) (lf 1008892084880834588) (lf 106113677893777) (lf 106113677893777)) (node (lf 1477224663142137864) (lf 900819986804178998) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 136355080077512) (lf 999900281473581064) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1138699) (lf 819740903416971292) (lf 130857454469230) (lf 1138699)) (node (lf 1333091880732491784) (lf 14630469672) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 15704342539) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 15301640244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040009) (lf 693631316683603980) (lf 2040009) (lf 2040009)) (node (lf 3285391) (lf 891794094777942036) (lf 3285391) (lf 3285391))) (node (node (lf 8043492070650799079562) (lf 1117002667811340360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027619828400288) (lf 136355146301546) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789635) (lf 5903633718300100444168) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 6272613645666841002010) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3539307) (lf 882806693175001126) (lf 1335435)) (node (lf 11208532131) (lf 8412553052910864777244) (lf 11208532131) (lf 11208532131)) (node (lf 15638012041) (lf 1116992771199778870) (lf 15638012041) (lf 15638012041)) (node (lf 129207851638955) (lf 8781541966586139164680) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479126669) (lf 1138728) (lf 1044949476315889738) (lf 112710479126669)) (node (lf 4228259887) (lf 837769590141796392) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 8634085142770878251080) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 5903633724897170210836) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 123154362794036) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 119859250413626) (lf 16644513974) (lf 16644513974)) (node (lf 120410617757850) (lf 101165808132128) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293453) (lf 828747003898052630) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 128651921014870) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 918839882200645684) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425509) (lf 693629113566707720) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 891813891624452122) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 7674737340853250474026) (lf 9463472261)) (node (lf 10773132748219717271556) (lf 9150485866255372320796) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8634004080183119200394) (lf 8486403096093294919738) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307833233612) (lf 666609714825691148) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1302667) (lf 119852807553035) (lf 1302667) (lf 1302667)) (node (lf 4362477609) (lf 105558888153128) (lf 4362477609) (lf 4362477609)) (node (lf 114912724066449) (lf 8634085144969901506636) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315186360) (lf 828747003763834900) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838921751) (lf 1026920777309929483) (lf 5838921751) (lf 5838921751)) (node (lf 102816283967642) (lf 13422477384) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321435) (lf 127557308473424) (lf 15101321435) (lf 15101321435)) (node (lf 3195163) (lf 7674584207470803320854) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 10469310492) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 1026932871938015284) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 1044923083607244808) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 828759099197227040) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122439) (lf 9060024331) (lf 111063023042622) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 9150566931048665137180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323595) (lf 8265042170506912530496) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385143260282928) (lf 6272586616372495335436) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3288473609) (lf 13422878792) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 136347495612456) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 8634103167064992415834) (lf 14698569923) (lf 14698569923)) (node (lf 17181884654) (lf 1044923084412551188) (lf 17181884654) (lf 17181884654))) (node (node (lf 1269787) (lf 900825487919087680) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 15704342614) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 1044912088490803208) (lf 15101321377) (lf 15101321377)) (node (lf 3227941) (lf 936849887629803542) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 1053965465221333044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 828755799051681800) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 8191246169420499304480) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 7305793448880598712356) (lf 548883)) (node (lf 864779649745649808) (lf 7379517370382741323804) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128107132035271) (lf 8486403093894271664182) (lf 128107132035271) (lf 128107132035271)) (node (lf 109412288176133265261609034) (lf 909801896486092808) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 614411) (lf 900805696709787676) (lf 8191246189211708604484) (lf 614411)) (node (lf 90068884532267569981440010) (lf 15704342568) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 8412634141893413404744) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 882806691430170636) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 100064618266676) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 101165002874900) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 981896878281670732) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 981884780365135924) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 6493929528659879837704) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 7674566195271317061658) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3375473) (lf 999900283486847014) (lf 1597603)) (node (lf 11476983971) (lf 864776896133988380) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 8412724203990356328502) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062978719843958954) (lf 8191291192222633558024) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 918813498284261508) (lf 100059182333963) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468971) (lf 100061329932328) (lf 7449468971) (lf 7449468971)) (node (lf 5436465225) (lf 9150611991234194735176) (lf 5436465225) (lf 5436465225)) (node (lf 2023607) (lf 6493929535256949604372) (lf 2023607) (lf 2023607))) (node (node (lf 29139004465171) (lf 136348502523956) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576115755) (lf 128655343566906) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 127554489901094) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 6051252714582900473878) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186389) (lf 1026940568519524363) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530505150531) (lf 1035933474257109044) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307766132933) (lf 7674539163777948139528) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 1044942876024799258) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 882806693846089776) (lf 10000375941)) (node (lf 125355399856260) (lf 8412634117704157593628) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1026922976333447226) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 7674512144379207122956) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 136348502523944) (lf 1433735) (lf 1433735)) (node (lf 12886352046) (lf 1008916274136809512) (lf 12886352046) (lf 12886352046)) (node (lf 8265082710607389065360) (lf 9150639015030982262860) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007725) (lf 7674539170375017906196) (lf 1007725) (lf 1007725))) (node (node (lf 86871553228934) (lf 864793392096739386) (lf 86871553228934) (lf 86871553228934)) (node (lf 105565801365660) (lf 126457259802696) (lf 105565801365660) (lf 105565801365660)) (node (lf 14967070927) (lf 5903588682303826657288) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 7305658333195195957270) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 864776894657396764) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 123151745466420) (lf 15369609413) (lf 15369609413)) (node (lf 13208400242012120989734) (lf 7674584199774221926408) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3260747) (lf 882806692772347936) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 102263641554955) (lf 936856486981271620) (lf 1122313)) (node (lf 127005875364007) (lf 9150593952646429409308) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871693) (lf 9150485886046581620800) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007735) (lf 7453178237092054122508) (lf 1007735) (lf 1007735))) (node (node (lf 5436219409) (lf 13690830859) (lf 5436219409) (lf 5436219409)) (node (lf 837769598262853778) (lf 1117012562409111592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1613973) (lf 8634103170363527299168) (lf 1613973) (lf 1613973)) (node (lf 2105593) (lf 828753600833699860) (lf 2105593) (lf 2105593))) (node (node (lf 85232590831888008332066826) (lf 1116998269764829248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 126458467762266) (lf 175926222913568) (lf 175926222913568)) (node (lf 17248821409) (lf 6051198663690790535176) (lf 17248821409) (lf 17248821409)) (node (lf 3227943) (lf 7305793441184017317910) (lf 3227943) (lf 3227943))) (node (node (lf 4362346525) (lf 10469687324) (lf 4362346525) (lf 4362346525)) (node (lf 927851487757353094) (lf 1117021358502264884) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266394310) (lf 828759097586614280) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 8191291205416773091360) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 1044943976207532068) (lf 1138821)) (node (lf 1008911880453062800) (lf 8412535038512355262492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027399365) (lf 8265060179407863906358) (lf 14027399365) (lf 14027399365)) (node (lf 131407546245347) (lf 7453367386077380771848) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1663115) (lf 85771235803164) (lf 1044949475913236548) (lf 1663115)) (node (lf 837765199679471754) (lf 105557411659816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 1026930672914841672) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 127555697999884) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 105562176487476) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 119858981978166) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584816600607743361050) (lf 747680009770287126) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 8191246162823429537812) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 1026932871938015243) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1116992771199516724) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7453232287984164061210) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7674728331454972461094) (lf 1409359877)) (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 8486529194683838267446) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 5534689831825006821388) (lf 7315742821) (lf 7315742821))) (node (node (lf 647185) (lf 105562176487464) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 1116992771199516712) (lf 11879702699) (lf 11879702699)) (node (lf 6510223437) (lf 1053954470104973388) (lf 6510223437) (lf 6510223437)) (node (lf 206716307161204) (lf 7305586274501646270484) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312403) (lf 900819990092513334) (lf 10537312403) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 12885606464) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 127555160940592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 720658407912374294) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638221) (lf 1035951068658057312) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940559313576148996) (lf 981894675969933364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062977070778040516) (lf 6125039683181291503624) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293509) (lf 1044925284241145888) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 127555698294832) (lf 13221666949)) (node (lf 1368103) (lf 981870486714236956) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 8634058113476532584506) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 5682272791614206427148) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (node (lf 12886352016) (lf 981896874993221672) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229187940496) (lf 1053967664244621398) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105581) (lf 6125039689778361270292) (lf 2105581) (lf 2105581))) (node (node (lf 2214780949) (lf 102263910219834) (lf 2214780949) (lf 2214780949)) (node (lf 35738356211759) (lf 119860458373196) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332689952801) (lf 6493884492663606050824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 7453250300183650320406) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 981870486713860124) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 136347495612468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726957799) (lf 6494001586253917896712) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440973) (lf 999900283084193824) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899086345) (lf 85764591550475) (lf 936857586492899398) (lf 4899086345)) (node (lf 1035927981531652230) (lf 9150638988642703196188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886822541) (lf 1116998268757917760) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007715) (lf 6125039685380314759180) (lf 1007715) (lf 1007715))) (node (node (lf 14026940557) (lf 14630469643) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 12214255668) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65427317907527) (lf 666607519493423112) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248821441) (lf 828755799856988180) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008792731) (lf 1008916276754251848) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288670369) (lf 126458870415456) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 666607515802435592) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 1044942875756363798) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 126454307012636) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177349128326) (lf 8043618185729653817398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 7674638242969750470664) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162463) (lf 7674593222366639472676) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 1044931881579446308) (lf 286725)) (node (lf 106113677910173) (lf 918820090991247388) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 9150422830154240180278) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093924) (lf 891813890416492552) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 900799099506311300) (lf 85770967089180) (lf 999913478834339920) (lf 900799099506311300)) (node (lf 26940786647049) (lf 13422362664) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027648652) (lf 8412724209487914467392) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 6272631652368769122316) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 15301927012) (lf 14027071633) (lf 14027071633)) (node (lf 65424633159703) (lf 704564) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 127552476635144) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 891813891221798932) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 1035937874518523976) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620096901296) (lf 136354743648356) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 106993846205060452603936802) (lf 8191020976244990836744) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3211569) (lf 1044949472826228758) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3441003) (lf 7305703377987562766374) (lf 1335431)) (node (lf 2886000675) (lf 7527109337371195686940) (lf 2886000675) (lf 2886000675)) (node (lf 15638077641) (lf 1026920777310191670) (lf 15638077641) (lf 15638077641)) (node (lf 131407411962059) (lf 7674737322161552801800) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9887797105876965343236) (lf 1116978478555529244) (lf 1044949476047454278) (lf 9887797105876965343236)) (node (lf 1433647) (lf 123151745187880) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8634058121173113978952) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 1044946173620207628) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 9328836660) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 136351656640566) (lf 12886417590) (lf 12886417590)) (node (lf 122060489244874) (lf 765696607303057434) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195149) (lf 8191291198819703324692) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875817996) (lf 123154631229526) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161600707) (lf 1026922976333217844) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382180388) (lf 5903651732698609958920) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3350935) (lf 828759098794573850) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3473779) (lf 891813892698193962) (lf 4630618117)) (node (lf 29139809902597) (lf 8412616103305648078876) (lf 29139809902597) (lf 29139809902597)) (node (lf 129207314800843) (lf 8043645209526441345082) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 6272559594774731063308) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302673) (lf 112155286634507) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1053944574500093992) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 9150566957436944203852) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018089) (lf 6125012668180596998164) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838659603) (lf 1008906381149601846) (lf 5838659603) (lf 5838659603)) (node (lf 103366643826842) (lf 128655746220096) (lf 103366643826842) (lf 103366643826842)) (node (lf 12913153249393756454942) (lf 15570763899) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490073) (lf 1044923084546768918) (lf 3490073) (lf 3490073))) (node (node (lf 846763051944411276) (lf 1117019160485757030) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369543875) (lf 112155958018100) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 7453205256490795139080) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 828755800662294560) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 3506557) (lf 7674737344151785357360) (lf 188423)) (node (lf 88858040197222780681601030) (lf 8412697168098940895260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939107644646129676) (lf 7527172407557188288576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449747505) (lf 7674521151578461880332) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288473613) (lf 12483387450) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 119852807929896) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 8486511200076538052698) (lf 1794259) (lf 1794259)) (node (lf 17249001695) (lf 7305631310497920057364) (lf 17249001695) (lf 17249001695))) (node (node (lf 153933104447496) (lf 1116994971229945914) (lf 153933104447496) (lf 153933104447496)) (node (lf 11732417495893667069982) (lf 14630469718) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401323032608) (lf 7453115184498247565320) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293473) (lf 101165136592918) (lf 3293473) (lf 3293473))) (node (node (lf 10671579287) (lf 1116978477548240924) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 1117012562409111604) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 8191102041038283653128) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 8191237162221244547104) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 999900283352629284) (lf 286731)) (node (lf 123705863938193) (lf 1026906483658752028) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512069) (lf 8043681236124437119030) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 127555697967112) (lf 1925227) (lf 1925227))) (node (node (lf 106507) (lf 837755301658050588) (lf 127556636950590) (lf 106507)) (node (lf 1400875) (lf 15033172008) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 9150639008433912496192) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 16644104312) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 15435874356) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950537) (lf 909804098797781004) (lf 16711950537) (lf 16711950537)) (node (lf 3293443) (lf 909808493555859476) (lf 3293443) (lf 3293443))) (node (node (lf 8043618172539944263818) (lf 112159246434380) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445602263833815416992) (lf 900819985864507444) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789603) (lf 6051207670890045292552) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 828750302701420570) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3260783) (lf 891813892429758502) (lf 1597579)) (node (lf 11476967587) (lf 8486340029205837201436) (lf 11476967587) (lf 11476967587)) (node (lf 8560226109437932765320) (lf 8265123229802647207990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071986469458690250) (lf 7674755336560062316552) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 112710479093893) (lf 9060122664) (lf 1044957173300052048) (lf 112710479093893)) (node (lf 7449485359) (lf 864791188308672552) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 6051207677487115059220) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 123154631229492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 123157785346106) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 101165808181280) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 7231817313704694988822) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 136348502523990) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 105558888153140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497681093) (lf 7231817306008113594376) (lf 130307497681093) (lf 130307497681093)) (node (lf 3473729) (lf 909828290133966874) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 1044943976610185258) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 918820091662532636) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478226456714) (lf 8043699252721969889338) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 123154362794024) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 1008911876090232872) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 9150593979034708475980) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007723) (lf 693635710636474388) (lf 1007723) (lf 1007723))) (node (node (lf 84023517546408279781031942) (lf 1035927978913873974) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 119860189937736) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 5460866824533992112136) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 1044925283570057238) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 85765396955164) (lf 2214846487) (lf 2214846487)) (node (lf 15369576645) (lf 1035940071326974004) (lf 15369576645) (lf 15369576645)) (node (lf 65427854647335) (lf 828752500516749320) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 7305703374689027883040) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 1105931) (lf 15570763838) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 8412616123096857378880) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522141232) (lf 828747003226963980) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 5435957257) (lf 13422362635) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 1008926169741606952) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 9150621008329054142554) (lf 14698569875) (lf 14698569875)) (node (lf 17181884638) (lf 7305649324896429572116) (lf 17181884638) (lf 17181884638))) (node (node (lf 50031738724379) (lf 105562176667712) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 16643981398) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 5534689829625983565832) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309861) (lf 999900282413105174) (lf 3309861) (lf 3309861))) (node (node (lf 2214846493) (lf 105563585773596) (lf 2214846493) (lf 2214846493)) (node (lf 98531217821735768159698950) (lf 1117015860944044084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 7231889363602151653384) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 1044943975939096608) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 7674728330355460833316) (lf 548899)) (node (lf 1008894837821505680) (lf 7527091322972686172188) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638012103) (lf 8633977046484216512566) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133265261609002) (lf 936823494652968968) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155211) (lf 918820094950866972) (lf 1044943978355015748) (lf 1155211)) (node (lf 102816082649251) (lf 16643981352) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 8486421118188385828936) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 891813890684928012) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3422740499) (lf 100064886702132) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961290) (lf 936830094205911060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 1008918475777507404) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1008906378532012084) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 828744803935240200) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 1044923084815204378) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 127555698212902) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 8412580074508629049372) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 8486511180285328752694) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 1044949471886704648) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 918820095555379338) (lf 100064886702120) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228243495) (lf 981884780365135912) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 8634112164368642523208) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 828744804740546580) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946329093) (lf 837769595309211702) (lf 1946329093) (lf 1946329093)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 101166479269930) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 6125039690877872898070) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186381) (lf 1035947770123173978) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530505183301) (lf 1116998268757737524) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 8191047997842755108872) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178821) (lf 1044949473094664218) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 891813893100847152) (lf 11074117765)) (node (lf 125355399856260) (lf 8486421093999130017820) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 1116994970223034426) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 8191020978444014092300) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695879) (lf 1105972) (lf 1695879) (lf 1695879)) (node (lf 11879694480) (lf 1026930672914726952) (lf 11879694480) (lf 11879694480)) (node (lf 941365585509941392) (lf 1008926169741606998) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007709) (lf 8191048004439824875540) (lf 1007709) (lf 1007709))) (node (node (lf 100065692762246) (lf 918836587625283642) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356244535) (lf 128656283091016) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 6051162634893771505672) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 7674593214670058078230) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 900805692213231644) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 125351037157428) (lf 13758931077) (lf 13758931077)) (node (lf 131407277777123) (lf 8191093033839028895752) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293515) (lf 891813892027105312) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751537157) (lf 112159246352395) (lf 999906881764573252) (lf 2751537157)) (node (lf 819750800901554310) (lf 8486529180390187106332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323589) (lf 8043699256020504772672) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 1044919785340747788) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 1106006) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 1026943867054456872) (lf 29140480991253) (lf 29140480991253)) (node (lf 14094467220) (lf 9150612004428334268512) (lf 14094467220) (lf 14094467220)) (node (lf 2105569) (lf 7305658332095684329492) (lf 2105569) (lf 2105569))) (node (node (lf 85232590957989897477251082) (lf 1116998270033264704) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557171377) (lf 128657491050586) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564843680) (lf 6124985639985762959368) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260711) (lf 7453367393773962166294) (lf 3260711) (lf 3260711))) (node (node (lf 6509830173) (lf 119857237147676) (lf 6509830173) (lf 6509830173)) (node (lf 8486430125394151096454) (lf 7379535399074901999670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 7231916385199915925512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 1044949473497317408) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1044949473765752868) (lf 1204357)) (node (lf 1335331) (lf 8486322014807327686684) (lf 1335331) (lf 1335331)) (node (lf 128107132035269) (lf 8412634131997808754742) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407546245323) (lf 7674728314962298044424) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1155085) (lf 981870489734168604) (lf 1044957172494745668) (lf 1155085)) (node (lf 1053937981793255562) (lf 109955995041832) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448523) (lf 1053952271081717832) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7305793435686459179020) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 109960223064116) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 101165137092630) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 1044943975133790228) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 1117004866834595916) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 900822184887795764) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 7453160220494521352200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211583) (lf 6494019610548032061466) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 7674737338654227218470) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 7527172387765978988572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 9150611981338590085174) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742797) (lf 5682263784414951669772) (lf 7315742797) (lf 7315742797))) (node (node (lf 647199) (lf 105557411561483) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 864793387331960872) (lf 11879702695) (lf 11879702695)) (node (lf 6510223433) (lf 8265123241897275113548) (lf 6510223433) (lf 6510223433)) (node (lf 206716307161204) (lf 7674521155976508391444) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312389) (lf 900819990360948790) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 119859653066816) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690001999) (lf 12349038654) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 7231844335302459260950) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 1053965465221333003) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713432342723) (lf 1008916274136809524) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062977070778040484) (lf 6493974564656153624584) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342661) (lf 828753601639006240) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 1071957878195994672) (lf 13221798021)) (node (lf 56627600613411) (lf 1026906483659030556) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 9150566947541339553850) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 5903633720499123699724) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842271574581133446) (lf 12214255627) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 1008918473160097832) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1117018059967332438) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 6493974571253223391252) (lf 2105533) (lf 2105533))) (node (node (lf 1543675913) (lf 981886982408585274) (lf 1543675913) (lf 1543675913)) (node (lf 35738356211743) (lf 123158993305676) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348688) (lf 828739306377019400) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522845) (lf 828759098526138390) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 1008892084880736284) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1008926169741606964) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 828753600028393480) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 127555698163744) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899282953) (lf 85771235426332) (lf 999907981276201030) (lf 4899282953)) (node (lf 8486322024707295297670) (lf 426024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062963875027697860) (lf 8265123235300205346880) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1007699) (lf 828750301761896460) (lf 1007699) (lf 1007699))) (node (node (lf 10805715081) (lf 14630871130) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461588500) (lf 12482723892) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232641372183) (lf 666607519896076296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7453250299084138692628) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 1008916277022687304) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197695665) (lf 128657893703776) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806339) (lf 7231790284410349322248) (lf 6778806339) (lf 6778806339)) (node (lf 3195179) (lf 7674737329858134196246) (lf 3195179) (lf 3195179))) (node (node (lf 6509830161) (lf 128653330300956) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 8264979114614571089974) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 8191147077034557440008) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277151) (lf 1044926384021225508) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 882806693040783396) (lf 548869)) (node (lf 123705863954589) (lf 85767678754844) (lf 123705863954589) (lf 123705863954589)) (node (lf 1477224663142154308) (lf 7379562420672666271798) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 128108541542600) (lf 909828288926007304) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 109960357789828) (lf 85771235524636) (lf 127557308973136) (lf 109960357789828)) (node (lf 1333088032240467976) (lf 13690830888) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695823) (lf 8486511185782886891584) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 828753600296828940) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 15301640203) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 14630469684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843401) (lf 666609718516678668) (lf 1843401) (lf 1843401)) (node (lf 3252619) (lf 936849887495585812) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 1053952273028038728) (lf 120409073868947) (lf 120409073868947)) (node (lf 1153027620096901280) (lf 128658296356966) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15504023779) (lf 1044916486537379848) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 6051252716781923729434) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3457387) (lf 1044931881713664038) (lf 1597575)) (node (lf 3422871587) (lf 8043618171436002656284) (lf 3422871587) (lf 3422871587)) (node (lf 14027399305) (lf 1035927976699150390) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962027) (lf 8191246156226359771144) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9887797112474236461066) (lf 1105960) (lf 8781587036667273412678) (lf 9887797112474236461066)) (node (lf 3288719403) (lf 125351036878888) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 8412724213885960978504) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 1071984264059142156) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 119855827861556) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 109963645616186) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244826) (lf 909811795379175450) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244301) (lf 1044949472692011028) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 125351037157387) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235342531) (lf 1116994970222805044) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132963) (lf 6125012661583527231496) (lf 130307766132963) (lf 130307766132963)) (node (lf 3375425) (lf 7453277323980437848090) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 936849888971980842) (lf 2483200005)) (node (lf 55528894308389) (lf 8486403079600620503068) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314768067) (lf 900822185827434554) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726093) (lf 6493920523659648335884) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433745) (lf 9060401192) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 900825483422728232) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 8412724216084984234060) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018041) (lf 6272586620770541846548) (lf 17249018041) (lf 17249018041))) (node (node (lf 3691241495) (lf 1008906381418037302) (lf 3691241495) (lf 3691241495)) (node (lf 103366643761306) (lf 136352327729216) (lf 103366643761306) (lf 103366643761306)) (node (lf 12913153249393488019486) (lf 15570264126) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522841) (lf 828752501456273430) (lf 3522841) (lf 3522841))) (node (node (lf 846764701413179532) (lf 1117021359509012586) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13758963909) (lf 981896874993221684) (lf 13758963909) (lf 13758963909)) (node (lf 61029808365607) (lf 7674566185375712411656) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293511) (lf 7305676353091263610912) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 3539325) (lf 1044949474571059248) (lf 319495)) (node (lf 88859811084653856798556166) (lf 8486484144393913319452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114897932) (lf 900825484362317888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 202317522370640) (lf 6051225687487578062860) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 5435957261) (lf 12885426187) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 123151745466408) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 8634085152666482901082) (lf 1728707) (lf 1728707)) (node (lf 16577847519) (lf 7674566191972782178324) (lf 16577847519) (lf 16577847519))) (node (node (lf 153933775552520) (lf 900825487650652224) (lf 153933775552520) (lf 153933775552520)) (node (lf 11732412989545260630046) (lf 15033172054) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321425) (lf 7674476113383164837896) (lf 15101321425) (lf 15101321425)) (node (lf 3326241) (lf 882806692101259286) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 10469408796) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 1026943867054456884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 1044926382142177288) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 1044942876427452448) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 127555698196516) (lf 548875)) (node (lf 123708011454621) (lf 1035913683047710748) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595147973) (lf 8265042165009354391606) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030076604459) (lf 1071957875511640072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 837755301926486044) (lf 127557308121150) (lf 221195)) (node (lf 10994520702000933650442) (lf 15301640232) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 8043699260418551283784) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 1044928581433901068) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 16643981323) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 15704342580) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644833480) (lf 675621316220600340) (lf 16644833480) (lf 16644833480)) (node (lf 3318163) (lf 999880487445446676) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 981896878013235276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 918834384642424884) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 6124994647185017716744) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 720660606935629850) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3285391) (lf 909828290939273254) (lf 1335443)) (node (lf 12013838499) (lf 9150422815860589019164) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8412697182392592056374) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 8191264170624869285896) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 702640716170477700) (lf 9328558120) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468903) (lf 900819985864507432) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8486529204579442917448) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 6124994653782087483412) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 125351036878859) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 125356808634426) (lf 16644571321) (lf 16644571321)) (node (lf 6241869901) (lf 936836691678330912) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 7305604289999667413014) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638235) (lf 1008926169741606923) (lf 103914654638235) (lf 103914654638235)) (node (lf 1613893) (lf 981890277923356724) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 7305604282303086018568) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506497) (lf 936849887898239002) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 8781541985277836836906) (lf 11074084997)) (node (lf 11074289796) (lf 8043699236229295472668) (lf 11074289796) (lf 11074289796)) (node (lf 8634058123378647646346) (lf 8412634134196832010298) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960551) (lf 7305577262904345001996) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695883) (lf 126452897726504) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 1026926274868150312) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085524113) (lf 8634103159368411021388) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007707) (lf 7305604288900155785236) (lf 1007707) (lf 1007707))) (node (node (lf 100615985488019) (lf 1053942377423388726) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107357) (lf 123158724870216) (lf 12685107357) (lf 12685107357)) (node (lf 15101321423) (lf 5534653800828964536328) (lf 15101321423) (lf 15101321423)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 819740897712603164) (lf 4228128799) (lf 4228128799)) (node (lf 13490495621) (lf 1117004865827602484) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012121219142) (lf 7231862342004387381256) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195211) (lf 1044931881311010848) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 9060122635) (lf 891820490707484740) (lf 1368199)) (node (lf 127005338427555) (lf 8486511165991677591580) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886871749) (lf 8486403099391829803072) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317387923504) (lf 693631312589963276) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 3288604689) (lf 13422911560) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1026940568519524392) (lf 12550824099) (lf 12550824099)) (node (lf 1728709) (lf 9150639022727563657306) (lf 1728709) (lf 1728709)) (node (lf 17181819102) (lf 7674584206371291693076) (lf 17181819102) (lf 17181819102))) (node (node (lf 50031738740763) (lf 981890280943468608) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028256) (lf 123159932829786) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821457) (lf 5682263782215928414216) (lf 17248821457) (lf 17248821457)) (node (lf 3162407) (lf 127555698081814) (lf 3162407) (lf 3162407))) (node (node (lf 4362346527) (lf 109961632350236) (lf 4362346527) (lf 4362346527)) (node (lf 127007083520195) (lf 1053967664244621364) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 7305676339897124077576) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 7674755349754201849888) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 1044942876695887908) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 8043600157037493141532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512009) (lf 9150485880549023481910) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261412394) (lf 127552476135432) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269899) (lf 918820095219302428) (lf 1044946177378304068) (lf 1269899)) (node (lf 129205167055019) (lf 100059182432296) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 8633995070778330677320) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 909828289194442764) (lf 991349) (lf 991349))) (node (node (lf 5570224147) (lf 102263641554996) (lf 5570224147) (lf 5570224147)) (node (lf 828762948696850582) (lf 112162400469046) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357961242) (lf 936830094608564244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 7453376399873705295892) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 1008918473160097803) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 1026920777309929524) (lf 5570617411) (lf 5570617411)) (node (lf 15772442787) (lf 675614715057192968) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 7453223280784909303834) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1071957877524906022) (lf 1089541)) (node (lf 15235080355) (lf 8486367050803601473564) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8634085132875273601078) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1044957168468213768) (lf 1941613) (lf 1941613))) (node (node (lf 918820095354028164) (lf 102263641554984) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7449468967) (lf 1008906378532012072) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 9150639012831959007304) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 675621312126959636) (lf 2039929) (lf 2039929))) (node (node (lf 3557007381) (lf 837769595577647158) (lf 3557007381) (lf 3557007381)) (node (lf 11585104751532957909034) (lf 109964048269376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241755165) (lf 101166881873968) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 6493974572352735019030) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 1053962166686400523) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953832472922519257092) (lf 918844280247222324) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108474179749) (lf 1044919785072312328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 828752502127362080) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 909828291610361904) (lf 13221601413)) (node (lf 125355399856260) (lf 8633995046589074866204) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140427) (lf 8265123232001670463546) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407411994831) (lf 1044916486805815308) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433759) (lf 425995) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 1117002666804314152) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322190992) (lf 1026943867054456918) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 893021) (lf 1044919785877618708) (lf 893021) (lf 893021))) (node (node (lf 100066162565254) (lf 918836587893719098) (lf 100066162565254) (lf 100066162565254)) (node (lf 35738356244527) (lf 136352864600136) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 6124949611188743929864) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391773) (lf 1044926383081701398) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 918820090991149084) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 126450683002932) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643271) (lf 1044925282630533128) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342667) (lf 909828290536620064) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899020805) (lf 9060401163) (lf 127556503666756) (lf 4899020805)) (node (lf 1035923583015338118) (lf 8634103132980131954716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 8265060184905422045248) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 8781343810401557757964) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 704523) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703204) (lf 1117015860944044072) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232641470535) (lf 9150621011627589025888) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105537) (lf 7674593213570546450452) (lf 2105537) (lf 2105537))) (node (node (lf 85232590957989897410068490) (lf 918844284475113544) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557171361) (lf 136354072559706) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 6493920521460625080328) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 7674728322658879438870) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777233) (lf 123155772080156) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035937878814244998) (lf 7527109351664846848054) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076843046387410583718) (lf 7305703361494888349704) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473755) (lf 828753601907441700) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1071984265669754916) (lf 1335429)) (node (lf 2617548835) (lf 9150404801462079504412) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 9150503894947532996662) (lf 15638012101) (lf 15638012101)) (node (lf 131407546245291) (lf 8191237149027105013768) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 42333143965709) (lf 981870490002604060) (lf 7674755370644922777670) (lf 42333143965709)) (node (lf 1053944579064422538) (lf 112155286732840) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027448519) (lf 1117002666804428872) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 7674728317161321299980) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 109960491499572) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685179542) (lf 125356540198966) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245066955) (lf 82471626981398) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 7674755343157132083220) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521677) (lf 1117004867103031372) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161584323) (lf 102260353220660) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426180) (lf 7674521149379438624776) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244351) (lf 828755800259641370) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 1044943976341749798) (lf 4630585349)) (node (lf 1351717) (lf 900805693153017884) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 9150620988537844842550) (lf 120410282221763) (lf 120410282221763)) (node (lf 893029) (lf 5903624713299868942348) (lf 893029) (lf 893029))) (node (node (lf 81605370723245044590002182) (lf 109960223064104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 900822184887795752) (lf 16040468655) (lf 16040468655)) (node (lf 53331750363153) (lf 8412697194487219961932) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924212) (lf 8191029990041315360788) (lf 25233924212) (lf 25233924212))) (node (node (lf 85771907383428) (lf 918834388602028086) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399583387) (lf 123158187999296) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001951) (lf 108864000188486) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 7305631311597431685142) (lf 3293463) (lf 3293463))) (node (node (lf 720662262378037388) (lf 1053967664244621323) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571876035) (lf 1026930672914726964) (lf 125907571876035) (lf 125907571876035)) (node (lf 1044961022799544484) (lf 828750301493461000) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162439) (lf 7305658338692754096160) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 891809487940730928) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 1035913683047989276) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 9150593969139103825978) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 7231799293808627335180) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 12214951990) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1035940071326973992) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1053968763756265558) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 828750302298767380) (lf 1941693) (lf 1941693))) (node (node (lf 2214780937) (lf 1026922978682372154) (lf 2214780937) (lf 2214780937)) (node (lf 96111964126363120197550110) (lf 125358016593996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348640) (lf 630578718783406088) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178785) (lf 7231916392896497319958) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 1026906483658653724) (lf 10805829787) (lf 10805829787)) (node (lf 47833655337027) (lf 1026940568519524404) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777063) (lf 7231871349203642138632) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 127554086748192) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605864921497911300) (lf 10470088732) (lf 127556637884486) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 12214255656) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 8412697187890150195264) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007667) (lf 720652910354235404) (lf 1007667) (lf 1007667))) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 12885426228) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 675614719150833672) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 828759098391920660) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 1026930672914726919) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197695649) (lf 136354475212896) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 7305577260705321746440) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 8191246163922941165590) (lf 3260715) (lf 3260715))) (node (node (lf 6510092321) (lf 136349911810076) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453701) (lf 8412553067204515938358) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 1044931879700398088) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 7453250307880231714852) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215c3a45151855203948d19150a41f023407280430141483604b81e72409482e12390baa413078406e5187a30e0a4a860c0992181481e035804f01091cd6072914e817f1cd405f50e9809e43a2902c1072407128406e515da2ba02928a1c151003a450a900c2bf05b147fe07d81c6a3fb02448b051fb8f7e1c6a8fcc06301261c3c8eb51f7907e1ecc3d88372a3eb064c10951f3a21217e28f8c06f0826178c1fc51cb872a472a8afd15f017d47be1579150a3db1f043e7c8590f9d47ae04c82bb01b9113604d844c8e5f018c05f872f10ae1c6c03f8005238947a6081821488a3026c22851e780de0af406e51e5880a13028efc1d5011e477a8f1c0c923c3036c16a51df82260c0c8b045c78b8e43128eec6a92189474e8e98450a3b700e405251d78912018c1ca91d6a3b3018c8ebc40307d11cce39980bea3ab457405051d3804e0372399c7330e3e01fa8e8c57109b11ce639c80bea39f03148e6c0d705a9472e30784368e0f018c38351c9878617028e3c72f017d471612c8266a383470405f484390be210c34351a381421dde8d18776a387016409f515fa2be09aa8e0c7350f4320bc3d04703802e02fc3818700a37f1ffc3c051bd823646e20aac06d02a946ee06d84d8a37301b40f48152a36f01b408d91b68f73211c3dc51b783c2054a3e4c7a50f9145768ae80bea36b01548d9c22d049d1cc639880be8e170cd405f870b02e146c638f8726851f0cd414751af8a5a137c29d8516a35b024414751ab8ef221428d4c11d038d1e6642f8798a34f1b24197472d8fd21e9439643f380e2127c1cd83f2a34b1e048d1c7ff0e55468607c82d0a33f0af416c517d812a03e48be519d909a1eaa8cdc2bd04e91aee35d91998db2212c42f885ca32f0f4c2e0477990761de28a6d14d04054656036811b02a9464e26d855e8fe7217c3f951918bf616f2426c84f10991cde39b80bea31f1a6c0ad82f8a2071a6c17082f88ef71dec88182cea31b083c1c4518b85c20bda8a5c0f72295462625180dc8edf03d43b75187817e1c0c3be518590ae1dea886c04f2219460e11285cb04d9460642387728e3f211c38f516180ca02fc8b0814c8f2f21a43cb517f820a15c410c472590b21c92862c6870db24314420517d80aa02ba8b6c09100ce08948b682910ee245ee42c877ca2bf457c3b95179841e0e328bbc06722d945d60e58197017e028c8aec72f10ae1c8a3b7c095009602ba388c04b009a0712387c7c9017e1c4439c46ff8ede1ddc37f870f0e361f1c8ae47c38e6602fa383c0bf0e5e1ccc37f87070e361f0c8aed15d00fd45ce05f83e90e6645c642387c2a2df1ddc3ff87c6a2db0894133516b872a13f41f65169809e438a8b3c0a1059e1c9442c87848103013404051658136458e24e80dc8e77211c39d51618e76457e4238732a2bb001c1f4514b812a06dc8a5474f905e1d3a8aad1550edd456e42b876e8e9721643a547bf90ae1efa385c74b0e072164398400982e61d2c3a787030e161cc43e980bf001210ca8acc74f105e1f4a8a6c0bf229a1d7a0c6c0970319455e08d81508e7b1cf44178774a2ab215c38d50ef813643ba8a9c70f0eed208e42f882284b31ddc05f870f0e6d0946128801f04b145461128264a29f0b3c05f8783229b215c397514b80a602ba043c06b010d20e633487158e2a20e28a4c07107360fda8a3c021228b00cc127485b90b61b628a1c0fd01011e56258847c8323025c0c847198e321e5211bc235046e1a52890c3512241450629a81f50abd44fe0558484a27b05b40d1513b90961e2642f87888e27213438987ab06d944e635283e30a0144de1188034a26b08b402a8252a26707fc1b747a78f4e1e4e4348792a26307e41b750f385f21e2e36c90f30f1544be0a58308a25b1aac3754745820a0e3238bc7170e891fc643487f08fd721a43f5512b868a0d1c177829ca2531d64893c84f0f15449601780310b31448e11d82c30539448610580ab03850b36354814b0a0507ee16681fb06e5447e160829ca23b19241e9847ca2370edc00b87b510ae1bf288cc647088611f288bc6b90aba136e426884f100d134626880c909b5445637986caa22708bc1168348a22308b414d510f80d603fc040510d80d610ac043510b823e04fa867c3a3219d442604d84a507461142883c11b027d441609f802f04a9440e42b8782a20303140648556a1ff032406c8214a1fb01c41f9408380d603f404150fb8f8a20bc39e50f98bae178434a50f7819e035401a50f58db2205c879c84f10c108c611782310d2943c603884a507e543be2538450a1db01ac0828427010543ae0f18556a1d303f4873c06b0101439607e87fb80d61084041421b90ae1fea10bc21b018a085a871c06b08520212870c56d21bf128426c50dd80d603fc04250db80d6108c04250d986f2435e08182d6a1ab040c869c37b05b1434635586b10c05433e04d84a50891433604d839d08d2127422450cb86a21b82864c52f0d9e10c431e90c78a2a1b643f890c590d2216a861c61f21830b0c14f50bf84660a6a85ec6cf0c7a10c430b50bb8d2e1aec2d090b99096205642f8814898f131c26780dc8d7b1a5c35086bca16f04ac0c550b58d2e42ce35186bca163139c2748034866f1b441738355066d42be29686cf0a76137c28a44618c8214cc23046b98d2e1ae2203c3e3080d) (ReplayFast.packedGroup 6 0x4afe03387c722e2454c3e1800d04cd4af604a80f701b94aee17992b9803a093a95bd12106a2037404a81c2a56b1b7c23e52b38736103487e46878ba2207c34352b1866a0d9a957c44d08a20e7424251fb87d247ec03f520383c6041490150fb80ca13f442390fb02994ab62c7862ca5570aac1b587370ee60d7a954c04510d14a9e15f84a30cc54a960f2812303114a8e29090b6a54303fc86dc05121b54a7e2db841f07b54a7608e81df035606228edc2af044a476a94dc0e7008a117c052524b8c8a492a94cc189031a04ac2925297809e10ac042529585aa036c26a52938e3601fa948c5730dc14a3e2138088a51b041c16a52178b2e485a854c5110aad4286850848d092e427a850d0a909164282945c5e50bd61a52944c4e50a554a1e2cc8694a50b1acc3745283861e0c548c3c3a7074a1a52385c09105621c2a8aac09105620cd48c34381a2aa099a1bcc38106f21b82940c49f07e949fe8c08264a4fb07840a9527ba2aa099293cc10705b149de20783f4a4eb12343e6527380b249c6413926f805e04fa936c37b02060b6a935c3750dc149a617f8156a4cf191c31952658f4e0db2931c65b0dd1498600e90e6a4bf16242dd525d8a5a204292dc2bf05a948260369208a4b3035c1095257820e135292ac33503aa05c2929c39107cd49461c88700a49f12ac1fd524d89560fe2925c5890c6549261cd9247895643f2922c15f1b61490e22f80a2a483108404350e38202438a91fc49f21f948f617b87890f520db291dc5b724731b2430552378b8a182291ac39b21f948ce01983da8f6f1f3439c871b0f9201fc00383e687771edc1dd523189fa0532917c56709b1444e889824ea45b1d7c101522b87360fea395c0eb054e024401c872aa453014c05752278462095a912c71f00fd488e02790e6a4430e441f4521f8fc613028fcc6470dc147962db8250a3bf03ec23b80b2a3b702848d282908ef70244110877a873f0e841cf8694a3b3075c3e651cb81fa471e02690e6a38b2174405855ca3830aa413f915181ca010c8a851838fbe21728bac11b02a545b639280a0a2d710541fc516787fa143a18fc6c90c110c5e18b868d063d457e8b783e8a2bb47043a84009812600223bdc2a70ef545460469166a20b02348a84735811a1cd2434c08d22b9219e03391c490cb019c8af486381c645d2430c49123f11bfe03486fe851f0244147485f81da479242cc0932395215e15a91de909f01a48c14847892645aa422c059220920ee24591d8906302348ed482f855e45b2413c059049d01fe031807e8c2f1b3430b46198d9a186230ac6cd0c29184e36686128a3b1b3c28e45198d9e146228ac6cf0a29168e34c85a282e3023c0b8426580ce0992052c08d01490a46048829082e7023c0b94177811e05da1f4c06907d1028604680a0886b024c21a43e780d20f9a1f6c06907d90fae03483ea82eb023c0ba426980ce09a2136c06704d9099e033826684d7019c135414d80ca0532219c0930865028e04680a2814f023405344618976118217dc69b05f50be634d82f885fb1a6c17e42f78d360bda149c091052510de04984368a371b3c28d45178d9e145a19dc6d106750ce636883388d7f1a5c35f45a58d3216922cfc6990b3d168634c85a0810301b4040481d909e20723f7c84f0fdd205e4278816901b217c42247d990be1f623abc85f0ead1c1642387048ed7211c3b547cd90ae471a37ec8570df91ece42b87cc8f631ecc3d8479b8f661e6a3c8c7b30f211d763d9875c8e8f1ecc3a3480b901a202a3fcc80d0ff11f7e40687de8eb720343ad48219076209a40fc83b103d1f7641d87dc8f9720ec3e5481990762062386c8690e19206e4348820900321a440d47a58f4a20023f4c7a50fd11ef63d287bc8fff1ffc418476d8ffe1db23fec82f0ff91d8e41787628b0b21642c2470190b21c023dbc8590f6d1da642c87688db3219c36c485d90ca1b62422c85d0db1210643186d89023218436c4687908a1a1a386c8410d0d16164088584802f1c3400b47098e12005a382c705002d1c0638080168dfb1bf400b521d866a0754158835ea3df019c8f751f1893e47c28cdc06f2335462e34d918aa35f1b3c8d751238132448a88fc099223d442e02c910aa223026488850e1820a4382224c09b089102de04a80b681670254059427580de09d2225c09b0895113e04d844e84fb01bc13e427980de09e213bc06f04ed09ee037827a85470264151429b81320a6a14ec09905390a7e04c829ea17f026485f42a181320a82861c09921850fd603883f482b301b40ac408980d60222058c095016102d604a80b482a701b40a9408580d6021285bc097216d062e04b818a8313025c0c4418f812e063a1fbc07107ed0fe603883f8a1e30e8c87850dd809e43728b4c10122d1439602890e4a4371bd4370477b8ef60a4290cc6490dc1455e0369156a42f165401a521588ee13528fac37f0dc2450e32482528f0b07840abc06d02ad1e0607b80af812a02ba0a8c06d03c20542167c2ab01de0dac167477d80da07848a1472b85221df43c088590ffe1e1439582cf01420da48fa5213809603d487351c18ee60d9a2a0c54123820d9a908c1e30ad608528d1c56b042d0fee03883fa8f471b2428747738ffe1e8a1c5c773108e1e7a1c1c38b0dba0e0a3ebc7a50fad443e027910e8e93)) (q (ReplayFast.packedGroup 6 0x4fa611b8274a7cf02bc9f2c34f0dc14f8e289817686cf077415c8366a7c3074c089814ca7bf01940ed8736a7bb03dc0d680aea7b70eac34a53d9803e04fa9ebc2af04d94f5607a8084a7a70f6402c85c0a7a307fc96d86bea79f070c0e3811d03214f3625486250756112a9e5c20d0ae94f2642088210c254f1e1a69320a78b01bc13b802b01b94f0e42588150b3d4f0635886e8a773190c9dc53bf809a021a9dec57b0b3d4eee3599394a7730ed42cf518d8dbe1b6c8c653b78dbe070c0e0805301654c4e989862ca76b110c24148fd8b0e23f2233c8410fba119a9d9c533230611829d8c64f0afe184a1e8c3bf07a200d29d7c057016d4eb616386688f171a6c3c553ab9bba40ac200902ca753142c30353a7a04240bc3079036a7471ab49d0c6f90d95414609782fa9e571aac3654381870201fa472cf5d20460c0c82845a78b4e2392441c7eb0a05169e2d38509110624422d3c8830b4e244247ec5fd0b7523e6353857f2189169e2d388f891bf12e433348a18af21a64862489f8136025c294461b8c36399422a8e5e8c37116422e8f768b4f227c1a883090df2033c06586ab0d964e742ab86e901360254014802b012e142c0e286e1274213c4279847f05e61a5430d85a70c95227e06780cb273a155c46f8309272e025c9d1814b1e5623f4450853b113d23f60b688fca74b0e5438153a382963db29d0c0cf018213629cfc02b04e942ce17986949dc34cfc2af4eb18d4639be34b86d10d75396e37b9218934b155c37748d99dbe3b2c0cb8e489107237c1849397273a23f404b88d9110605b4795814b11f1236634b8095012e0d440e2812f216623644adc84b128f1e24881493da70a0be249bc6370dc124a631c888e924b20643c6491f85be04dc17c491985be0be248ac095012e0712443c351012a025c44349039db2065c72048b99cb639a41818e6e8f171e2c8c548b58c8e1bdc37048af90961e248c5489b8d46223e34b86ba86130c24195488b8136025c2a58528910f083c0e14309861223641a8939b041e1be404a80970d364e7437081c50c6e04bc47288fd12061b44881852d0f1521f62bd85a086134e5c184887d110e04dc48a488780360304873939d026e2464457892902da221c0a58924910f025c6c4807d0a16247a43ec01b0182439c44588b910f90c26014801b027e4e5c04c8097116a222c447888705ce0be43c3879311360b9c18448b9a73a227c06780cb0a161424449889b0aae228403e814b0a76368245ac8b50052006c09f80cd005609d406090e7272e025404b89371172256c0a58eaf1ada4e7c141837b1d6524de45a8029003604fc066802b04ea03049cb80cb0132025c758814b0a12085477081f5134922d649b8915116a0b8417c878f0e2e24f40fa8509128d24f60b4807d0a1624f2758ceb11d6d0c26354814b1d620c22770cedb1d560c0c770539f9d5238ec0cb8eaa9d633ac419a8ea8a25f1aa4897539d8136025c944539b812a025c0e15399803600ac1275397819600a40ac53958dee1bb29c9c5390a2d17562ea8694a72321049c7c7150ccd20e641c8840a707210440c859e9f1f1b444064e7f9cfe3e3a9c0c6a3271d39fe9c08ee1033639fa7c7d3831f1d4e163c89384a71f0c249c6c6b90e3221529c5c4d909014e2617090f28cd70b1c3355387819a030416a538590aa1ae29c1cecd033a39ba9c0c195032e392a387c70f07cd4dfe160823304ed4df602b80b2847719d43408500847308e411d8694a6f71b74177869504760d229bcc7f3100a157a9bbc091054e1cda9bac22b04ed4dce08384d68dfb019c10f86fca4ef0e6c93b5371892a0e542e583eca6df024c24987cca6db0ad40ee87c2a6d703940778d52a6d30a0410f824aa6cf014c16d536588de1b829b1c52721994d86081935f83c603729aec4ad07f14d6e15d82d4a6b3127c26a53578576444282fc37b20bd4d5608981d300ca1cc43e191610e0246041f2826ca6a718fc98f5351a1721ae29a7c45908aa39329a6d19921694d2e9658614a69319a49a3c71510a14d1631a864708914d0e08280f71ca54d062898432a67f202c42e533da212433c99dc6470c5d4ce608681131c794cde0948190a66b1c0438e533380ba4cc62db8254a65f017401a532d8dea1ba2995c59126531ad434a5327854e0884148532583ca048c0ac5311894a4c4216dc0f901650b4e16d80c705a54c8e89387aaa6430ba41a1531f8af2168298ec80110254c6e37c86e0a63304740c453178eae201298ac63f10b54c4e1619110a6230e8c1fa530f902e2092986c69b10814c2e42087150cdd4c2607d80b2a60f14b42af53058c764b32981c4e509e94c060c181c4a5ff139497ec3d309e94bee29c8526a5f3162431652f7841e0e1a97ac4430a494bce402855ca5e3060c29352ef83fe1592976d2e705f14bae09e84f4a5d316342c58034a58f14d496352e78cf21ae2972c4e50a494b8e0c192e189ca149a96fc68b0a494b7604980910c72185a96dd19d06dd0836106820701b94b6641088408eab1e5c3aa52d78eb21d7442692d58db219cc35c433b90b60b843cb833aa5a70d3437052d185c20cea967c22d05394b26049808d25914b36049809125814b2e4268824a5874b0c3ac52c98976118a963c08f011a06960fc81a4a58b46bc3fa92c3909a1ae2960c57b0c31) (q (ReplayFast.packedGroup 6 0x13524e0c013138251f26bad385220535c626a8cfb8c92182a4e0c4f300e201b44e0840321263dcc2b594629383270484c8f770ad6057c7f149c18ace15c47bc815f1fc923361fe860a8b9b19e417c430590961e2448c40138b9a004c038806b1afe522c18245cd802601c40358d7f1e3601b475d856b0453057c772422787fa5042009c3fd01aa030c0098403044e3c9c9178f28844f004ca4583fd044e5044200840304523c52182c07d119908a611494651ddd08a60378ef705022332113c013080601b411385670ad65084773422780da3c9475f85712879045e2db8d72802701ac6c283fd28f601ac0378d7500da35b46bc80d500c215ac6b881cd0ace360c4d1904109160ffc07886c900260f8c27c84ff044e08a408b808d0126023c6a68d811ade148c9f9422980d601bc6ba82b51af5045e0e6873722a6045a113c06b1af21b2467e806f1aea33ec10f8229022a35cc40988490b6e168c35c89c0822f052c13641158452089c386401380d633f40378d7500da35b467d806110ee26b418282b506061f0c8b091710026045408b83ed0b9a0e5e2e4948e860b01ac6bd43018b960adc3e1917107da004c1cc839722c20c14180948f8d721c34424548d89b2360aa45c55928f952263708351027d521ea4086e0a90b15ec31d85a0a907161c2de5437a86e379a81dc60b0c12161c2e041438552018439b91530286099274fc0d1018601bc7f1903b28e208541bd81b706d2064c83191c11d3d520609f947f86a20cbaa3ec3fd28f70b4428754798f9e1dc2a3bc5790b3d51d626c8f26a8e71e2417e547181a2030c10c546fa82251aaa36cf6702be3f4aa35d07b28d310048395467837a02baa32c5b72829518e0af8fe0a8c316cc370545f80e201b479f815d1dc95176221862ca8b70d441945459909651363c482f6a873091c8c5495b92b61afa4bcc9791ae235340cb8d6e92f325e46a9819b1b4925e60ce81951aa122ee06880c304322512168c0d1018601ac16888bf11761b244bc82192872100c1ff8e0309e62512a1cc6c9284950ce8338e04a08301ac6c348bb917625e24ddc015000a47ea45dc0d1117e030c10c82d100e201bc03686ab137625c48209423029650cc45d94358bee1a44190542380da01ac6d149bb80e201b42018f81119f057c7f648bb81a2030c10c8071117626ec46388cf28720f8c7f649bb81a2030c10c807d12e207fc820896d137525c60358dca92db01c40359422917701c403588bb12da25c403e942387c638a288ac6ab2229507e1a79434a81f10147b949a380e2268c20184051e25268e038806b1afe0ffc6be494580da01aca2648bf917e1b24a0788bf0d920b444a2897908061014038806d1ed241bc0ae84f31e0925e628588ea928b142c45f89451276268c4bc4945917e1b2416884bd1289268e0a586c900da01ac6ca4945928a268c036806b029636520a1c14702861c0a833c403080a41ba812c63f1dc122fe795850b117d3cae3578323274122fe37c82d100da01ac45f8f2b130a100c6d1941f00da2614201806b1b460ffc710806f1bce1b0c00c8025204a506c12a8dd709e609fc6c38dff02b60dec6e5502580d626140378403204a379a4c2c07100d638a4038806d00fa508c7c04981880638da45fc93b00da419c0378f57123a01b400c8025117e097c4c286ad2836260412a82471e9922c618188b0a47b0b7c91e545385960dca812c4bd28a53fe6038806f00d637847fc82852049515e9a99455924a0bda1dbc391076d514e4a2825f137551463238662935326a44a0825f118d5136a25944d1af201b4035944f82b63652a26c06d289601ac6df544ba896057c0b08eb4a8973b7c0ae8f38a89309b439e814ca88f367c0ad8d82a88b1914225544382ba3daaa20c0d1018650fe10c8351042950f60ae815f1dd150ee036806b1b4237240ad8d84a87323340ff88baa287450c370543784fe37fa8a1c019004a450aa1ac183038150ce4a281ff127125ee3c482f892cf25ec0ff8966a8630c0c7ef542182be058475e5041934607fc4b642d1a8421b24036850b05a20c8c8209431283e3e12a18c50b2821508e191941ea0835084364850b05a20c8c35580d5018613648205067829625e2820c06b00320094a118255283638d4037807d1276261412f904085a30354061943109b2034c061806f2866410414182d120cd50ce0358e34a86303440618219119a22ec0ff94111fe950be06980c305b150b61a68388a857202c2b15429848e2412a13c06f00da0ba4190542380de01ac71a904105024072a10c6ab01a6030c037806d00d64454a11842528415096038806d00d63da4702815f1fa9508e06a80d3018601bc036806b09b250867b590311c12503ca0f828305aa4162a0fc8c7029622c2a0ec28305024002a0dc07100de50662c385f6a82f0a0c82a54158032009412a54138aba1fac401541181aa030c26c540f80de01b418b540d81a6030c16a540b88560222a04c01f04e9501e15488668dff1bfc13347a78f4e0dbaa02c1e502a5500e15b8266a803130491287e6a7ab012c9ea524180a249029ffc48908aa10cc1db87d18f721f421fac4ad07e94ff62c78634a7f7178c9ba53f981b2032410c53f78cae163c2f953f585820b529f9c47127e30e7422453ef821e066c0b953ed8d661baa9f5c5210321) (ReplayFast.packedGroup 6 0x8a403685711a2a3ae40af8ee29a2b345c2b785711a2a01dc20082290026428c229849707fa01b47bd8f3d0d9233ec036806f1ea2018401180190dc204fc6ef940d0366397c7af8f2d011a0aa44314d179a2a100c200822907fa01b47568d171d3e057c3d18f7a9d3f034406194111d3e3f8c80a81b904320dfc8a14ead87fa01c4a374d17a8223c5268ac3fd0452100420180d5018601b468a84d51eed345603e9099002509860af85711fa508a61fe80d5018601b4114826109e6345468b84031d823c9c75684d29a2f01ac2798d869a2b3ad436483fd04c213cc0098229092e0354061806f00da018476e840309aa3af477b8d171a2a076c27e898d10ee26b435f807b0c822144180938e9dbb098403584f30452004c0368d6d09fa26341fe80d5018601ac26a84b91b0509862798260938f01b403581d103b6362a130c01304523ad47768ef5138e09848208f271d5b15c40af8eea84c3004c1148eb51dda3bd44e384fd075e1b24130840b0f96214423bc6bf1359098675a801304523bb477a89c709fa076c24b806f281a3ab476e847708e23bdc7808f1f01260e541304edd9ca615c4757c15f1c7d3ab622989c703b61b24a068ead0ae2038401c81db07fa01bc030860b0b6e3abc03e815f1db60f8476c4eaf82be3b72756ceef1e01271e22983fd01a601b475e823b08ee15c42b78e3b1d561b840e88ead138e3aca756c06d00d635b407080391d8201bc75780610032009414183e126623ab277aceed04520ff4009806d1dea13f4a088ebc9deb3bb40098229092e3ad41fe806f00da3bd478594111d7a3bdc0ed91a71ca611c423d8f1f072a45dc780809304c30aa414180eb00c21f0c03b917102860fb4008826122c1469e1fe941108a63bbca068f00a2ef50bc1bec37d24d53bbe070803900de3bdc0308019004a0a0c1f093311ddd3c2e06a80c328e93bd603580d501865232776c3d30452100c75a806b1b0e1e9636488cc84533ad4009807122ee13cc78c84bd00e201ac6bf8f1d245e1b240368ebb03b61234076806f1dea0ff40308229234e1f0c8c0860b0b6e3bb4140821f04ca0c0c785422980e201ac6bf806d1d7608a4288807100d635fc78e922f0d9201b475d81db091a03b41fe853901a2030c03092a90f861ce48c087a50a86143c27785730a4a149c9c29365284f0ddc9f9c1af04254e16038806b1afe3c740368ebb00de3bd40138019253e01f40a58eed043e0992954c0c300e200640468093011e393c78b8ecf035a11c4058522f80de01c477a82b51e15469e06a8071011a024c72793f31e2d45de11384f300e201ac2b8806d1afe08a475d4f0581a2008c0c88edf869e062a75acf0507fa035406184f31d6a474476f4eb580da3ad4035815f1af13c16038806b09e635e478284031e0d44ee3d28546a27344ec17c50a389fa23d284cc4fd118d424e06980c321a53de649285a49e4b0abc8bb423b81aa030c11d4e2f858e0a0c7fc4ded90d2052447a41b9804600640dc813e87c30aa410f83e09bbf030c00c946687c321a405283e10e4e35a68c08266938f0dd493c49c58046006409f49c1804a209a4cec06f00d60aa41538dd892434e1448c423b88ea1352009d47d00260ff403589c10476159c2b8856f1c16372471b806b124250346fe492180da01ac6d081cd01aa030c011801901de469c26a84f31c3e5224229806b00de379415480711c4e01846bd84791c5e35a424892a884772704009806b0476248471983ff09e6387a490c01328fa270411d83fd0ad615a449083ff00d627144ce84f31c052716037806b09e6377a4cec99d138a13cc03580230032388437086c929012716061806b003213cc71086c90c1619242da80b31b9e010c6b0499d80da01ac4ce84f31c4236646e081cd01e21b244dcc48b00d601844e28ded01220abc3e687231372182c06a80c300d6009c00c86490166112c6b08e1b08b202924e2c0d3004a0a744dcc6450c1526764dc86e10d922674069806b00460064012813f09e60d3c14d8dec937301ac2798e20933b26e4a06899c9373122c0798225055e0244036806b0046006409f84f30dc236640d9945b1b5a0bfc9aa499d80d613cc6fa4921a8fa15a400989c100d6008c00c8e091c6a1b24a4389c100d6382471a86c907fa33eca3e854b12412556716845d1acd251e0c1892785d20d12490c9c100d6004c7048e3509e63874364806d1b3e249c4c6892102961acc49f492780d6035401384491c5a030c00c845d0166359a490c99d131a24840a586a1127e1ae4a13884b128e255211dc9c100e201ac7128f791e4a270403580711c0a38a4364947d1c4e15a40368d9b01a2008c49389b91266052c26f89510d66509c0c889651b5e440c3c6878710421fac11d9139138a271c32686ea938f01c40358e2b0caa38444e383350c721852493c6a10d72212c42487890fd6140426f89270296440c4a1895d1fd31acca134f799e4a2704035807128fa389c0378de100da366c7bc83031c213de603580711c2201ac038856b1b8603c42b4806f1bc201b46cd80d301a2008c012894127da1acca138959032236bc42b8335091237bc711862905453c964e0806b00e251f42a58e26938351f4038806d138210142008f2521463df42b5815f1fd13c96038806d0ace15c47bf815f1fd535ee06a80c308d6)))) (q (q (ReplayFast.packedGroup 6 0x940c981ad1e5e075492a81711eb20cc414d4e1188f60f6a6f7c15d00e201b47c04de18452004c6b88de102ba01c4036940f1ef937861fe8e9c9bbf425420290a49ba303440619471042615cc6e7c1bb0dc135c600982291ae204bca2f4d71802605841144d63818600640da80ae930b0adc157904e86cf38bc0388ff90502400a114c07100d6004c0368e051b3608a41b3898490ef067443b49c181860064057496d81220894380487781c6028a1b3c07100d601b46cd810d07fa21dc1b394111c490d9ea38806b00e201b46cd8e1103b201bc6f0837b1bee0aa4181836701e612cc8b08857011a36bc0d68d6290ef01c4035806d1b3614240868367041e0cba1b3c06f00e201ac6f0806d1b360344061921104260854713837b0ae2076c6fb8e111c4a0aa40798303091a21dc8b0422980d601c44e08e250452004c0368d9b1c0a052c0ad81491b8615cc2b58e270a1235c4370848d00de01c40358de101a6030c6e7836705520ad46fb905f05ad0d9e6e8806f00e201ac6f080d300c2009405f87c30f4246044b68def05360a74198861f1c560d9c7084dd181a601c403580250122024c6f78e230c460a726e7c0d3018601c403580f321a637da4b6c225055e0ff413685c50c1225b26bec6e11ae30ddc1974d5d875e4c0a4e0c01300d601c40368d9b045215c44c2c15b1b851cae2dd82618d1e13d2114c06b00e2004c702806b00e201b46cd83fd01a2030c28786c902b6370c4c2821880270ff406a80c300261364130822900e201ac3958e051c060ffc704472b8452098439589a2937301c40358dc11b8e0ffc6e149a380e201ac71488cf9c420ffc71a472b80263a7a0dccd6707fe3582009c2610452004c069807100da01ac030872b119e27040dc8e191b86366c6bf857103b638948a5848d1ac60114073845f21aa37dc154886883730ff4036806b134635f46cc8dc103b615c40dc8e1d229614247108d6101ce26e40218dcf0b6a182a4d1c06b00da268c2b890a31b15345e29c8d7093470ffc24b855901a601ac03089a31dba371c0ed84fd2296359c86a8dfb138b44ec04682a901ca1ce24e0c8cf04c208a4038806b1c0a380c6df83ff0ae23822467c72b0ab20984114801307fa01c403581d1119e35e47028e03092e0ffc70489c1138a35746ef8eac938b01ac030808d01c61ce415a8e00938301ac0388e0500da365427e84972275233e39582610452004c1fe80d300e201ac03080251a2e38646bf8e290d923ae46b18045119e27044e2940d1ba2064c1a7945b1bee0a6c17f827f220a37ba467c07100d6386475c8d63008a038c0e881eb0a723bb42b788cf0dc13bb603580711ac638642ba8e250db6117c24288f09d731b240f585391bbe3ab42ba86db138240ea756c56f1dde1b82467c0d501a6030c038806b00c2009426a84530c8e11ac14e8e231bde124c4674d1787fa09840098eb90a7207ac36d85751dde345c0e8806d00d63bb46d18d6b01c63ab2777c0d5018611e426a4eed8a12004c29c81eb1d720ff46b84e8185523a0276ec06d00d636641ff8d9e9d7309840098d172435268e03589a31b0535c636d8d710ae93ab6046822904c2004c27e8509092e1cac03580611a06341471083ff1c6a15bc3708637135a0c0474ac6bf268e199a740c2af1bd135ee1fe806d00d636641ff8d9f1b4615bc3648d7a9a2f01b403590a31ada368c4e286c928fd1cae130801300e201bc036806b1bc2428c6c7426187fa01c4037806d04c2345c202872b205a3d4c81e903f0f4615c40af8fbe9af735c4370472b9a2e00fc130872b1af63a542b8856f1d023ab4036807102be3da2756c56f00e2008c00c8ead1e3a1b8409f850928fd3ab62b7807100da3ab475ac15f1d753ab636480230032521a740c0d300e201840118019004a3b947ea8fed0d9227043708fb9050204fc6ef940d03260d3ca2d8e811f9a0a6c17f91051f8d3a561138d7b8e56345c202826104520ff4038907b1e3242944e08d7a837306e49484d7b8d9240ea395cd17080a09841fe8071004a35ec756872b044a087c75a8e95104e406275ac0d300e20064012904d20360a7432282569d5b01c478c8f1d1d2b1b246b84d7b9a2e00fc20282610452004c1fe80d501a6030c038806d00c20094a358f691af63a740ed84d520f23f54229864708f2124c074829d1d2a4114467c2af10d11cae68b840504c20ff4038806d0e563e048528e9d119d1cae68b840504c2004c29c83fd01aa01c403680270d9250346b88f7d20ca3ab40ed80eb05061cac435860b0b8a501c32486450926112c8504d7181aa030c6b84ead8db614e42ba850e9d3b15c4a08472b81aa034c06880c300e2009c00c80250c06192432284d50896198c14e80b3213e429c825872b1d41345e130822900260ff4038806d20de3c4c7b981db1a2e4244076848d212a1b247568eb51fc23ae4038806f20725034830828305523a7491b82669d7301c40379039004a087c41390129d3b01c40379039055201848c087c3011a452c74e472b8c1e1caa75ac53903d61bd42ba4ead80e2425474fc6c922cd345e1fe80d50186345c26c4e5f8b0e16ea68bc22904c201c40368f730ae2518a68ac8510d7d0986114807100da10042018d171a2a51ac1308f669a2b01f42018401002608a40368d1521323dda68acd170802) (q (ReplayFast.packedGroup 6 0x674035806d00de363c030940d1b260aa48ea423b87fa1b7c11d8d7a849b1c9c3b5824c8373034c036806b004a02440478d911c4e3622088c0b1037201b403594230452050c08894651b19044603680b100d606e46cf88bf0452508c3648013281a364c079848b00de363c0308047043e09fc469886b118e0aa41f183df0d42501c13386b90ee2212442987010fd61c5c088816703a2140a0dcc3fd045202c40a1806d117e004c097803b08063e140dc8301a8423d020dcc6c900da01bc7aa8027003251942b98f4b0502087c8498f6301d60aa40dc85b307b6180c229847b0b8a39941338777014906e6075806d00de3d5414080d101861b841bb82131ba2064c7118e64828701b476e840108063dda058c01302ba050c00988bf045204bc0ad8477060201ac27a84e507c226e42b5886d07fe387c27e87a313420ffc06a80c300d6009c00c898d0892386c22c8513037236b40d680b090db15ac06a80d100d6009c0118e331c3a13f44d087a3131a1124716851308ba36cc0dc81ad03151e8e4d183fd19f615cc370848506ee37421f0c30107fa03540358027096215c42b785671b92503427e8dbd13420f8468b86e11e0a36942898dc5089211b43d18d5288ef459c180c3fd00d61b2446784b107c1050e009815b002608a40a1886d002605741fe88bf06023a743648143075e08a4035840b0f962144466856b1c6613f423b48cd9d3a51940358dd300de378c06880c3004e00641bf944128e20854370940d06d2064c2d98dfb23820f6c23d8d6690db0ff409780d5018601bc035806102ba36ec6e38de1281a354c6de804126d61e8c269845307a63ae23d1c06b00de36ec03085590ace50ec0ed849709fa2712180c14307fa004c180815d07c11b1e293845087c301ac71a8e9d1b950c060ad8012828f18fc33341438026056c114848b08060ff445f814702860c043d189708603030c0358027003251c4a20837f06020f6c37085b3016635aa180c37b00de01ac00c80250dc211ec23786491aae35ac6ad8d5f1aca47d4364860301e60aa40ec8303012635542e2827f10c9050e0a3822908060ff445f801300d60c042b9814307c235ac4e0847b041e37421f0c6c928ca0f842b4c5b30c150f86364848b01a2030c037806b0dc20f841bb82131ba206bc6ab8d551ab60ca46a88047043e03cc15482ff10da4d520a1c56b0ae608a4201801300d614246b88d6b28ca050c0238d5482870ff4013801909de0f6c45f82290916100c037806b28ca16cc77686e10a4a0f841bb8f051ba235446b28d571aaa356c04781d3072a087c13f80f302850c0620180c300d600646a980b300d6100c6a9847107fa25c436484b11199051e114840309620ff4009810d117e01ac02080e7060215a428486c712e2371422c8147119b4474305414780d601bc6dd83fd00c2009c00c83db0b6616dc6dc814722ee36f2363c50907fa009c00c85730ad61b1c1ed88cd0b6635f2466c40300d638c44c0845909fa2632363c56b01ce027424584030962034c01284530902191c14e808d01a601bc035806121aa1b1c6ed8dfd1bf237a474081db072a25b2363c061133a37b22b4c3fd004e0064012856928e251041bf837b0dc21b1c1ed845323ea48e4073840300de01ac0308de71bfe051c6eb46c781ce100c037806b00c216cc2dc8de71c6237fc6eb8459028d15a620189710d922654258911d11990c0611488bf08060ff418085691a060f4c363944112e21b2446646c78dc21b1c1bf88cd880623344b84d03860226521bfc37f28e115a606a8027003211bca2283da8603004c11488bf01ce0104046848b0806043406a806f00d6018401385590a1215a44b88de71a0634142b5898103b613f44d683011c723ab4224844b0a2218a42a18df10ffa0abc05f4569802608a445f850909de039c020840307fa0434037806b00c215a4a3285730ad63bb4229846f1d5a0f8427e8dfd1bca051c6ea4eed804e035406880c300320f6c22485b30a4e509c3704569802608a445f802701aa100c0358eed08923bd42b490a31b913bd62588eef8a9615d2776c40300d601bc6dd850901ce0104030845308de0f4c1f08dbd1d7350540a38db887c30df41974147843e0aa413f80a507c21c9c0a3927e9d5b114c06880c300d615cc2b5936506ee084c0c981af01460ca439382ff0e764f840a681db1b693a7e99f85649c5f159c8544995897212f44ca4e2b8a46062a6d8c56f0dc13566047808d0122034c03580251b6235446ac8e27867e0a6a6d8c08f012601ac00c8d63261211b46d8496d92da1cc2712d1ad237e4dda70cc80b0f5d37be3458693064122fe009812f128a01ac11483fd00da22fc6ca84031d3a510a45fc013025e251411483fd01a2030c035815d11ea13f4705856b043222fc2874de181aa030c90a4d7181860064059476d8eda09321b3c46909a908a6114801300da01c41b3815d1ed10d9e1fe8de1002608a46b8909300e201b474e8def0d9251941b3815d00f63df47b08f491ee2389473089c11c3206b40878f2e9c4b01b4038806f02ba3d4c01d80c300c202347118193026e48449b48f7f0ed612349b64e23843e0aa48a880a106d21c9c8c0826505fe0ca270cc06d00e201bc7a982a907fa3a747be8061138206b470c8f2f0e9e023c0ea84b3017d3866036807101a6) (ReplayFast.packedGroup 6 0x3c2e3648dbe9e0b15ec6af4f018d5a17ca77bd47310953bd699183729ddb0dcc8ce86b890071fc44014edd83be0e2275cc02501a60a8a6f6c6f71bd93ab606b821889b7136c35f4e9d87c6173a740c22d0b81399606980349cbb0f242e04e3380ba12121e5c3cb09090c1618290b49c5b44e485a4e2ba5b642d2713d12705f1388e0ef80dc9c3f0f5c242491d80262472708c1f9034537f60fc8565262e068a6fcc23305820a8a6f6c6ef0dda1ac44dd4de98d561bb219dc6d1067537968cc86be9bc703b4a004de18d2e4b5a6efc05d253d1c2e0ea870a9bb707548aa4dd581fa02226e9c39327fd37460ed90fa9b8b0ac4958486181da21826afc63f1abd35563488d54933b12c44ce4dbd808602926ddc1d727c536e607392429b23041c9ac428f85620a3a42cc49110b1213e159884e908f01a4423496d80ba25b2431c48910c536360f38e2a9afb03e41254877808221da6b3c2bf21a934a609194049a4f18e49d8483181c220c2692c34d0689343637b93ec9a17191497c498183ce26021bfc5d906fd27260f392a2936f189c89149918de644b2476c2c1217d2026296853313211f7e31184730a3314643ef80b28fef113422584e50fc30e7427a47df803e008414e80db08951f762e586fe8c2f023c04892d08a33031c064829d0066112a231c4af058603720dcc4ab2565069e46b846303721fdc3ee87e10eba185c04780930a721f7c28c89b7034e228c6be88090a72359c229869b0c6e023c04684bb0ac221040f588ed1a164edc07d8d28834f023c0468137034d269e25d855c8fef185c04780930a721f7c28c89b71ace18dc6c647df9ace18dc69287f6837306e436788fb11ae118c0dc89a70fbe359c22986df0db6024c046852311da343405a80f701f20e22476cd670c6e060c2a588ed259224020dcc8d70d3618dc8c188d70c6e06e46b347df9ace1a6c31b89c90fbe21724e4c6371ace239c4e48d2712021b3c6c84dad825e13d26c7c18b023a13d2693d2c90fc21d7496388809393185c4858d670d3618dc4e488411a4b1f740dc49c98d9e1b444d388fb0306238a4d3c08f0126024469386231a4923b63ee89a683734b240dc890088c7235c23189010c6e359c96487dd11d9270e34d86d11081269e34d863710821b4447148ed8c2e1a6c36f86db0c6e2104368890b11c61bbc376861f0fb71a341a1466b8dde0e24326866a88c7235c0dcc6171ace18dc049808d0a0e14244e48645134e23b425c83b508c61f6c4268817037219d46c749a7812602344c189c3134e12e435084631b5a1ae24e4c093011a26244e484b908c61afc6d6c84d0fb5369609782fc8fbf14e404780930fbe1fe49648519120236462a588fa9b1f1ae44874d71841e15d230bc6371ace1a6c04980911ae2185c9d886190c9a242434086db278214e43668637108243243ee88fb1b1b4b246bec54b120135ee11582749ae318dc366869b25b1359e6b3864911e5359e483863711e6191c48592cd0af6209440b8d5f1151358e17483189abf091c2d04d5b83d60b1c1c64d59857a09ea6abc02f003a09526aad1230695354e11582789aa311249254d17a5961ae2682c5890c8a16f2681d3450c5d33ee33789c7a68e1afa4ddc4a9058618a433146ff93761bfa4e2c22527ad270637a86ec9373420c845860f2091268e31c86410c7e333a4cec4031bbd265635a85870be5260609593ea92e3087c15a826492db16dc467c22d04a523360f39318918f14c489e48bf8d2a0e7c436c5930069218e1c9845508651e8e2ee83f48eef08cc88f476b80ba094a3b4c0fd2815134e3238595088218b223bc9cb13ce091c4fc43e1845609f21bfc6890d1e08dc1b0c2bd04ed0c0636883608497015c057423b8722122c22f8045253621a4393814922e20f9a114c0ff2815089e04480870192008487e41b98c86167a0a1c69f0af24f0c35c41118b96500a058c0d501a65142009c06d00d602c445f822907fa0344061806f004e006408881b90026089c6c78d8b1d3a0dfca38821502860da41bd81932846364ca328d8d0dc247042d98e111a9d089e03683fd01aa030c01380190806089c26981431e823e141ed837f28c1089e1fe80d501861364201822700da050c7a0847b06fe1b82113c3fd01aa030c26c840300da0344061806f02863d547a08f851cca5194a388215281a3d2c1b4819323823d8a009c01302c201ac058806d0222089c1258d9e83730444058822907fa035406181b9075e100426c8edc83730444a20806d00d602c4114801307fa035406980c300de0184012823b1b1e362c0dc8d990496367c2698de108a611a46a78d9d00820674248839510ee1c8c3a487b3086610d4288860d1e0a362408781cb10c605c4157833105463642125c4bd11fd08eea20806d025e100c1138300822302c41148013022208ec2b38571049605840368f4303ba3cea125c4010076159c2b8806d07fa01bc03081611e7a3cd47a28f431bc2503424b8e5d1e6e0234070828305521cc4392876928ca3ccc10f80a1026e092a11dc1110ace15c4036806b016222fc114801307fa362c6d089c7047636c423b8d5907c2353a23bc49700da01ac00c8de12612358c6cc845308da36241c88d9d021e0654289843322b205ca1f0c06d00d602c408882290ae2159c6d089c7092e362c009804101c6))) (q (ReplayFast.packedGroup 6 0x325e324936d27ce465c8a28450880f192435b868f0b76101c853911c880f1a4c1a786490d1e465c1a28097047e13a4273842f22123f1c64b840708a218e424e84a9270a00d41158f5f0d7e212c4118f2d0d060b7c309864f1869517e25d85332389516e1e99459873a112aa28c2ef0b1a1a52a22c53b202a42baa21c63916e9510631c8b8aa84f2e2c31e8b62a84718e4a134f7784160e22650c4dd0d0a334222dcc2d19aa32f427a850b09d2134465081550972052c7c1845b1eed4b0e17492c2a13f1a3c2c6858b213e13d28e0d1c10b75454614a90b0a12317dc2fa9003895a43f279dc0d72255389e3248f3a9bfb19249f24cdf825e24f2668d00309e9333e616852f183532ee118824e8fc30ea43f04c9785d23d8489d84a921220ea42284b618d4644e253dc64d0cd1261e3bb92c2880f337c5be840728461394971852714f60e741d7941522a2026c217898716c219ec33986b9109620543ec859f08c2333a4c3c3af282a0f541e38987006a0bbc45f8b83170f050c5c348bf8d6222fa53dd41502d613d409789fd0a6a4c7c3acc5351c4d101e66f8b7d09ca45442178759075e0f4c1ce83cd07b2410422590f705de163434a869d0d622e2c35c884b10a21f643e58461192e32ec66884bd080d1d666f692e309ca149c0b584f5025e5104a13943d208229ec3ac8c8d19a612ec6fe4a7ba82229eaa20c4e509ea04bc6f692e30a4e05ac8a88649208227f43ac8c8d1bfa12c425e8485196e014c81c475989ea04bc3ac8b4496c3505434d93b316c150f629a853314ad337e66f94228fdb1e243f654278c822d82a11d04117151fd63f787f4a80f12a48d6c6f32359337e5be8cdf280d37b61a68ded0dee1f6aa0ac63f1705504627a940f825e31f29f3c4f50136036c064849d090a014c9f380af0dba06c4895540796ea5016367852d0d36404c5c153eb8d4244e29b6c3d309ea19247e386910b1a0eac1a28451023a036424e936d0315337e5be8cdf089e4fac1d483ab073a13d409793230c6e31f663e86730cfe24f2991d3230b81337e32483d319be11441d483ab09ea17040979323847e3bda66fc3d30c921274242843901923f1c04d8cdf09ea04bc029932327ce02bc09d81b126f600d266fc3d30c92127424284a91f8e442404d868b0d1e170411f8055216208ac7b085f919be1ae4425878905ee0b7c5915403a176212c341944ca80319e4a2a53ff825e3bde77b86bea7d714cc2968cc29e33247c5914e2783ea068a3acc5351c223c647138758a63f1a6c3ac875d224e1b6433f82f8924b249498f4e118a6a38426fec5351bf933a626f8514999b091c5464cc5998a14bc2968ccc998b33a42998cc4a7c706c41a353db86560e1a9ebc6b50b261a529e4c24715294f0e9e18ce90a6229ca9e1c52d0a6a29aa9dbcbc90a5e2f729d8c07d02d14e3e3bb8342a6ab1a3c3459354a70b02b41ea8484a6db026c82f8035073a12149b5c1b109e94da65ef852d17cd3c5678a8a0b0a622f7278ac52d0a6a282263ec6971e2931de619852d185d31d663a8c770a5e31f263ac52d0a6631d29acc7891b494d5613885f8a6a31ae427a884b12f704bc4bd45cd8d2e204489384f5025e173489c5345875e4ac299fc12f12314cc62998a6e9c4f19e471353238d121a748cb86b9047e3bda98bc57f246d36b61d78daca5f32fb429a8a10a5e74bcc52c853314e54bce29b85351999331e66385330a6a294a96dc53713b9331e663853714d94b6696c8bc90a6e282a96cc5330a6a281296bc4e5259b0174965c05909e94b2617486af0d294a8e951829ca587054c19050c58a5a4312389c7130d714b06174834aa56318ec9a893bc99bf1a7c3508cdea553091c54150fba1f61ae2951c58d1d014a7e16f948ea523449c6d2527f805e0a7291bc3e3246d49ae0c285270d161bb291bd2370d71490e4008848a46f214440f85cea45f15e434f90baa42b0b7c353870ca3eb249417e51d583fe3a7a8e0c6910689447e88f90b4a35b1aac37451a78d3e1ae205bc055016d467616f82f6a3070ea49ed5177869a4c6a8acc63b22b1459e1a68926a2b318f45af515585be08fc17b515189da061c29351438d1a349289ec49d089544ee35986eca2731a6c35d512d85d24caa891c3a3094a112a3edc7db0dd9431616f84df218943d687a85a0a23f0b7ca2c51058d9a15ec31d93c88eab1d5430b50fb90961fcc85750d3893a136285fd10305f20b7c5ff50a7884a143a851c53b0d9e3b82850cef70d71427e09d8034a133114424e8484a12707d451a509189521b8c9ed8450a0df18fc0a1505f87aa4baa827c825102e4ef2826c11d027d412e34b869917e141260fc84bd0ac941161aa8e2aa0831bcc6f4498b8026262a4c3c013130d40e61e39038a07f40ec2e1503d8d2e1a6c4995039827e13d280cc6a10d75386670c8372a02b1fcc97950138c7e3792801c12f05f13fe625e86669fc7132c06e4fc7804e3f1a7e6c63b25813f1e06a84509f730eac2284f7f8dea4f027b8c4b10ccd3d8e37b86e89ec31acc3784f5f8d62161c2fc4f518da21a6c9c44f4b8d6217e27a4c64d27d9345e34f8d171a4d3cee1e488fc9e6f0794091818a9e67041426c4f2f90161592796d4590d7d3c669618e109e2b2034408884b224e4bb2780c5fb0b0e3c02789c5790c7e4e0a72fc5fb1cbd) (q (ReplayFast.packedGroup 6 0x4772a51c6f30c961b82a50c991293f0b0c14e549d858a4fa2a4dc5bb00ba093a496c6a112594b1635092c4a933036c16189a4a92f0b2c67d549582f6524e2578556934b1bdc4d25491824e0552a47c6b10dd552363268990a9130b2c59b47f58fea42ba3cac42f0f29521e9a3866e8a2f1fc428b54758d9e1b346615445901620f2a03c53920814f9e1658a8aa717387c9bdc057038920ce26f853b05990f461e885ba90032004419534b967e0b2c5465329894e112a96ac2c504e948de16f8cc4a3ab08b4a3550f38b0e16fa6a4c34f1a91429e29c86eca02b07fc1b94f3b962e18f45914d49924e05ec0bf8d489c3f07040e280f7016535269e387770d664b0a690c587265133be9a586b8992f19240568e1e97db192401080ad07ae261a5f5c2df0d460c1a5f1c0cb1e752f6604a809b0182033c9c5492d8afe193c91b492ba13e0d0a403d48728cd1fbe04b834488b7041489f440782a60c5a0a8c34f17b2116c1e283d328ea113c1ec83cd080e1bcc35588070dc216b427792c909e6514434a892b21e60bc40a887ee925724b4495946697b351c422d4b99897612f45db445b88b61bcc6fe834f0d562e64272939d25c6060c2aa8cef0a552e6622d94110de6142c6fe834f080e325c5f588070fde35249bd48078d564e544c884af0aae032c9f347efa8362f8c26894231a4212ec5ec8b9917c62fb429d94450aba10c440387ef29113526203845b0de637f41a7850b2822325c5f5941b17c61344a11869309d2429c0aa948102d6348425d8b99202a2f665e88bd9175a10c46a491d4a02b40545f6cbed175d40568d7853b20292e665cc8b9325aa2e42690cbc5176e2e3c5d584bd17db052c69091d497d713445ee8bd317922fac5ca8bbd0862052c25c8f8317da4dee0aa8fc7827613d264bc44d17e7129ca034bed89ce13a422781551f05116e1a78c971f8e116c2038bed28362fcc22d8407228a4deaa44cbd917325224a45c4df05994deea0d8be32846223a5f6cbe328462fb25f9cbf317ca2f3c9bd8bdaa54715fc327861497db4edc5f68e65111d2f8e36786cd17c5451635186a11721429e34592a327293f1e2878fc7069e429c8a2548997c614ec5ec548781a60a72a40c34f068951fe34b8de4a83714cc2968bc6880f101ca0d947589ca4b8c0c1855328b614aaa0dc40707b20f141e9834f28ea1bcc35586e10b6616b4277869509e65144178891521e643dca3390eb283646b2a3ec09701320d1aa0dc0d32836198aa3dc4af21d551d62039471879a143aa37c0c1019608649cd5467869e518e84f803528c305fc1a25411869e249c0bf834f124e518c0bd8152a1e70d3c48a81c703824df40bf80c30069427e17782f10069101e1a78407192f13949ce92e30306155427a852b027604f464b83450d1a33bea308518934f14cc4d345cd8a66331228cc34f22560d1c06385190432070a203c5cd069e101c35582d121e65144a3384f5027a04ec06784a7095643dc84f83ac880f43cc6778406a2870d1c1a280990d1a5182879d4110b9933be2e6834f1bfa1bcc95194708b9b41042e64cc58d3643ca2e6d47528de101e22d84072846173260fd1432729173627a812f0b9a1a6c17c8cef0f22449c33988551022331485a8e808b9b1a6c33f868505be3a042e68c1e99df1a6c17c893d224e33146778810a8eb51bc6fe86f328e3143c7e3c64909ea04f41a78fc6a8df0d3c8a254658382071407b8218a6f712ec96a51458d261a2c8a24cef8d9e1b346774c1f986230ac60f8c410a76432296ac4312889470642a92d4a1331afc4268f2d0cfe2042740c5330a5a30624c3d099090523e624180fb09b1116e1a782e90d66249c1a1817b08b60a7411c89871d01116e174834301b60b0c2ab8f60880f0d3c203845b273a060c1a2868d16fe1bcc9bd445b869e23e422d84f5025e04ec8dc946328ca4702a35c2bb0539519e875855727364f9e0f38f3a88b723e485384e7089e261c22d48f9869e23e4a3284f5025e4f9c8e0d4230d362df43668b1d05be0be43c886d928ce2dba8a2d1450de123e62739465089e0d3c8e0845b8d1e1374278840728462dfc5be8b1d08b60b7c366869b0db223e43c882f7047e16fc2fd8b7a88b7116ca33c52f16b951962038dfd0de62dfa203c34f080e13940c184f5124e04bc1a282dd1cca24f2a30c6f726f744ac1a3932385861baa732c6a10d46308a64bc183069e37f421f86e526f639948954c37875a00d2203c34f080e518427a813b2372518c64b9423186d325ea3084f5069e04f40978649192e4c8c241869103620d12a31c2e90d664e3c1905461880e50461a792a38d261a2c1a1834503ce155c06d84af25464d3636d86eaa14f1a4c1a78649068a0d0c0f392a31c5b036c2ab498789d21a4c345834f124e0d0c0f38986880f0d3c2039423269a4f9c61bcc370d9a13d40979411214e38b466753e785d23d84359936d868626dc34a534d869e470434784dd080e508c35b869b186e1b3458e90a70d461ae435d884b0a1e1e2442182f70afe08fc2df85fd19ca14bc66451c18d263d848a2c3430586451261bc69b1996339c61b86cf0a5e4d32740c6930d1e44ec36d8e8106854516349868b0dda0d0c36d92a2a14f1a6c33c82df199e1aea203c6b7069e192420384f520be143c7e3cc97223a120c21281b12381) (ReplayFast.packedGroup 6 0xd3c86248078af64ee214ac151069e4b14a088be3282a20a49918cdb02a2141c7e694dd28c20d3c3f783450686456414a84f5075e22fc5c3429582a21bd434584e709de1bb4403829517dd4c8e991857b0d9a20a45f194150d321afc68a884b048e20549de83af09ea137494f8a7ea64750445878be302a220a48a286b910962054a0a93bd075e13d43458823069e1bd41a186eb051a1934a6052c58c96486a5f1d411069e0544a6288290d6e0ca4278813d0a0e2f8c8688f6f290206ac7ee815f010e38325f1c1510dea0d3c5f151d3830614aa8acc01f00420f54056829d038e036c8bf94a8a2a31a4c9ce94bf0a553f3600988ea93170eb484f482982a21424283898b069e1bd437086370c9620a416e868d0b9a04bc27986ed0dd6159c3268b8b1f9a431682794c1085e0a349f1847ea09f15ec3094fcd904a449c614c2f916211736349834f122a1732482c4a923a520a666d834f0fde054437a86e10c96141c284898b0c6e20a41a28343051a30a40e380ad08f611cc27a9151120930a628486f50ad62704377868b0c9a13d45c583af209d20a60a88507277e13cc12894dd069e1fbc37a86e10c961424a088329131653141a2834302d606ac0d8828d17164064a6d8c290a72159c23f842f1f9a209441491270ff2147426f8ca117b530a666d86f5069e30a428c8574a03337347a3815f1f6d3a7635a85f49ccb152c9784cf98c9e3a7228bc51710b533ae3e787e499b70d3c0bd834498530d0c16186ee97df24142a7845097c74db43754b95a6460d0a482c6f50a3211fc0d680ab0aea153c06e4519899a131406e41518a3205445bc86bb8a32054435d8b950a5a24146754b9582a2146435d8cdb02a2528428c86bb19f21a845f789052962505489c490582a2528428c86bb19f22fbc61494dc8d7750440a8941502a214645ca89050d761b345b88b1f0a5a2d825eec697203125260f5809d038d241635d86cd0a3205441a784e503065374978939d124e14ac16e8553258a04bc5ca82f90f2221544828cc50a662524a6790b51839252685a8948920b4e7428c815122b22414a674b958a32054458546bb82a21464a508b848b9b52f427a45198b9a2df45ca8519218a15ec2e686bb05d21a6458e8b6f29de2d9a5cac6bb0b9a146486282e905ba2e543518bdd0af61b3434c86b91096210c26f8bd28a3343142e686bb05d20b74349834f03064bc429585531cca4b14097893d0d760d3c0c191430d2614ac5f18518a18b52845bf85cd8b9a1aec86293eb185250042968b74a8031aec2e690c527d630a41748151282a52e4a754c2985d20b74349834f03064bc429584a7258a04bc49e86a10d4630a29f5c5cd29422e2a862cb0f0b9b1aec34685cd29461bdc86245cda802173431d86bb05d2538ca6c852d27d5538ea0085cd0d760ba4a728b06a8031aec16e8693069e060c978852b0aa610bc962812f28020be43c688211f9a0a341a3549585ba3312a00c6bb0d26060c978852b0aaa14669ce8519273a2354a6750c5869e450c9ca94950dd51736a5094e30af618ec36686bb05d21a645928b6d0d5217348628b768b9b5284488890d05ba1a4c1a792e3030614ac2a994cf258a2d8c09785cca58b13d40e284710fed482e31d94548d771aec9058b7c8b4350042d0520ba9da4b1435d863b0af62d9c350920b151953be26f86cd253d21b62c8886ca9db1aeca508b7ea887060c1a254058a721bba962c6bb161147761e084f48d774b1435d944323ba0544a0254eb96c22c8a962c6bb2886477431d852d069e4fac2968699124e05ac9628a89048e42629f5c6cf27d62d8458c54c7a98e46baa74c1eb27b51aee587941128861aec8ee54e5960a2bec29d84df216a537e42487eb05991aee8a2863b0a5a1b3c35d4d159a2a1682a21d4112885220e4418848a887537c8ee94dd28865366a7286d529b21a645ba8b1b0af6539e16f929f127a13740979345a68a13d2a72d4d9297244e2a6fd4dd160d4776a0894a129be538c29686cf29ae1a645c5857b164a47745b654e3a9422c42a70c1ff02963ce2a6fd4a12902060c5bb54dd83065202a6dd4c917c9536635086a31841535e31d8b8aa9ab1cb426054d38f661c8a68ac8191a29413e82794c090fb21f435f54d18a7219343784e25854e389294fc6a3253d1856146864d0c2942e634c901290fb42e443e46bb8d321aeaa67c18309ca5204295905f297d528e1a7818322851fb617c87ed0a05150e05f87fd0a8551861a79460a9435284a51817b1bd1533656e852f15d937a63798de92956155aa65c0ad038d52861a794a0a3a7026c8e954c9848e2a2aa63c16b03815316992815505e20d129bcc52d26f242baa61c4bb1d3d374e0248dd2a98315ec30a54158c725052a5fc43f213d52f682f83c1213d52ee6508842a9731b3c3668b74a9435204a508346a8ab515443e48179022449c40b82f70d0616828fbd1f70cdd52de3a3880ea8271aa40a5853b09be504c28154b5901a20d4a59ca7b132152c636786cd19d53cbe0ff8f2ea95f03f40e354a185de52825c0c57f1701528ea51818309ca4e74295905f087e0b4484f94808e871e243a154ad8afe1a9c327825f0ba152ae3798991095e37a2a54c45108fd529e2538556a94b12a48c184509fc7130c7f1528983064a22a51c151069e528a8eec2df09be))))) (q (q (q (ReplayFast.packedGroup 6 0x2c41a880af0c4625044a18935111205b48d746238d3a1ae4429880b0c46157c0688023032221243f582df127a1f1444e948b11311f16037806d032a067445c46238a5a14d444e40b18dee1ac437786230a5a14cc37080b1131d188e37b869d0d72214c405838b8abe07aca06838886031bdc358834d0fb61bbc06a80d325a6187c33140278ba623fca9880270d6614e434e83010716188c0a5888911925452311c9411132161616f951487171acc34e868d01a2008c0c58d2507160b842c295151131161629d814b12850c0635986f70a720d441808585128214ec4a145858a721bdc34e86b10d72212c1a883011046052c4d0852d0b0a256460f87db2a5e1bbc146861f0c9a02c44d590bd1319161634e86d1126e223a1c5c9590a762572180c6b10d1614943708263915a1bba013c5d32a621a7435886b3004e250416f89a9271a0c2a013c6f70d661ac429c85d311fe54c434b869d0a7e14ec29e8263129a26d416f86bd2702212c42487890f261bbc185830109ee009a180c36906020ad43f5801301aa034c28281150e1a0e641f487c10f8a1f1c3d0915306c6099c8c582470b0a18343314301856a01b403586d119fe0bdc1b18281043e35a43cf426391fe14ec29f95310a72174c34b83690d3a01b403586230d72212442987930fd6202c28283e306020b7c18593810b92097c131929f0da21b5467f893d06c600ec3cf871f00fe0584076856486031a7435986b910921fac28283e310961e2434b8369128624ec464838b0d3a0c021c5c06f00da346c386857f1eae253c212841f22323d5425d893e860301b403585c90e1a347c67f82f706020a041c5897091931bdc359868b0cfe0b8449a834d25e2222429a893717b922b606a80d30c3a198a311c8ff0a7a14ec29f853909ee009c038806d00de3d4c359894304be2322013c07100da01ac6cd806f1ea61bdc358868b01aa034c0688061004e008c29285272a5e37b40c481930c46198c2258eb908a611bc2358473130a3dcc7be8e61007e03b4434462380e201b40358d9b00de3d4c06a80c300321834221862309ae3d640598f7d1cc203b401c91da8ba7248ca6f95310a721bdc34e86b910a2212440f87930ba654d435989130d6224c434e830b0d061bbc32685d08ba71a7435889310d66244c29c84fd115a1ae4428881f0dee1bbc32685d2a9bf1acc489892300e201bc036953529be052c7a954dfaa6254d4359891312461a7435c88490f26537c34284f90615537e491869d2a621acc48994df0d7154d635989130d6224c4456c25f1159220e44186bcaa67100484d55318d562432755c6b30655229647f80d1018601b40118019114a04fc10a81f5026e3aaaa97c0d100464b4c3708351031154b61958944aa5705740ad8dcaaa531b44170870caa4f1e2436882e119421c32949cddd0b96381237ec03d0dfa4a4a99ad33500fd0c1e1738355060d50d635a9434aa4b09842e05523879a23f2a85c5ef218937160ea8dc4a9831bdca85504f8c76413a9dec63b298135c637d8d70a76b18ec9de51978c92465a6dec0e51b794dc632393b49b23104c6c8504b8d36412a11dc0650475409634c9024a557073c955516f8b964dc48b7826a9deb3bd488155218a5e2042777c6f51ddd547e0268084aa3b1ac433086eaa90f521c35c551ba54e1bba894c1052311231e46391292205546637582c3172a0d1c094818aaa2f0b84a8ac1371279544e21d8524aa230e14a87c2bf26c1543637a86eb057e4632a85c34d070d54260fc85350abd541e0288086aa0b18bc47685f8aa0752f416a5501812a026c24154ff812e026c29554fda6224a0423e54fb8d161a34096541b81ea02ca9dbd41b276d53e62c583c50b75364e0b0815b1b2553de3488689063517b62f68694a9eb0d4410781c6a9e71ad42fb541d8d6a42c4a0e54f18a662f72a77c4e509d20642756c0c71d5953b60ef8190a9d70a0455454e585da0642a71c533153d513ea258dbf289e35e2a6dc3d3090953668c58b26a99f0f1427384f4a98b1b740e3506581364192a5fc2bb053d52f615d82bf0c5d50062c485bd280252a602e85ba9b7301146dc54a3845a0a82a4dc691045e526a95cc02f257141961ce803487530ea4224506389ea1a2c34990b104560c624c5c6930d22262a0bcc179038207840964dfb9bf6418c2009064a1ef13b40c090f729434ca429550f78a4a149c225818121ed05f60be8526a8c31ad4a0ed3eb0d294abe9578dcd283a3fdaa08c1270d2950062c48633236616f29f5c2eb2801477e02b91dea55f4fac957540185da00d2862c2c504ed3f6e86294649edb382c7b6815f1fb54fae142827f1bb94f8e706905b27730a0c81a53238d260c6219dc69b06754b160b08df2a55f408ca0e8df2a47b0bcc1cf51598d5e454208fc11f02421a528a8c2ed063143160f181c09bb70b8416f8bfc99ef08946ed4af795ee097c67b4fcd865e101a7bcc3552479301e165883897df2ed41658aa897c70afc375443989024abc21c90ee970f11ac370497b9ef20bda14ac2951a9205442848151117f1bec107834f27b520a6633814b180d1736349905f0306454214ad41502a2141c14a82dd10520d3c37a86e10c9622fc7e685cd12f6212c35f48bf82a21bd417485070d1a24748a285cd0d721bb437584f31096159c3268823161e) (ReplayFast.packedGroup 6 0x1bec0c6818b005e0bc41a1892328d60e22491c031003a191c32283da923b3b3c76984031add0ce61738338923723d46948eca922f079c0c4491383d2055a030c0611b2635da486cea902be35ba47ac1eb289d23c60288507010d2386048808f1cd5236e24784991d411dee7238e410ef6391246ac03107b5234e0198031247923260ad8e4891770244153914e8ff701443fd48b982024a3a45bc04f049d22c653781ff146d22b62c39190914f08cc1608274914b51940f081c0913b03f410c489982ae0554062801d0109225625283a307f5219e007801510cd223620f831e91130e7499440278c8a009a442c49b0ca521fe0328067061521e6221852a90eb152c2934873858a09ea2d0c8730cea1682439d4030d7121c629d930690df1a6c94f479f8db6397a399c5351dc10eae34785270a560eac99446fd894e112235dc6472635188e298880c8ba70174832453da80e3b8227cc5cb20fd0e5e1a7834701324f94323912a86c70a5c0a8435983be025c082916286af077c0c442d180c61cca166c23704f1098e2f1927684ab0e8c884933d0b1e0fea100c099058203720fec491072a0f9a06ac10f039605ca068c1231b1902c60ed923080c305840af8eb2804f1624317401991ea0b44287806105fe009c06a80d1029602c400c93950aae1394100841f03f9080649988ff02961af401388531016080436f87170dee0bfc27a812f29d2058a100c6f70dc20d4444290a7228107c6075807e8033018405886f702960bfc0f8801900de01b4035832b11a636541408f4e8033052c45283510dc20bfc0fe806d003200941958f470b6a09520fec06d06563dba0f8c06105be02c437b814b0a1e1aa417f8013004e23fc35e884b1092214c3c487930fd61c5c40586ed061614e416684e309c2328427983c703fa059c2af856301da14cc88f887503e107f60f5952c83e30a0437e40b182960bfc00988ff01a2030c037806d00d60864194894504c63ce46ca8f4f025e13cc16f81ff03e207f47b38973007e1af49c084ff10960ad43c4836305f61e7c140922480c3004c47f80d1018601bc036806b00c214e416880b104320d5c4898871065224e44a88945284a07fc35e86a1025e13cc79c8dbf1f7a080477690a11fa6051443f435785a202c4068806f00463f32058c8d501a2035403085570a720b44272850f0dee009c47f80b106ae24d44a892d30d7a1bac429880b2282222435d861d23a50d5e37b806f00da3fa44b28321116e1af435082dd1096545440a8789111a0d44370863719a20ebc1e6895f048e1692058c0d101aa01842ab82d10a1e243435e86a109f2212c1e687890162462a030c027272a0d6447f853b0026009c06880c300da01ac10c806106ae156c0ff896712de24e47f489530a1625cc35084ff09f205840ad841b1b3d0d5e1ac80c301a20864038835709fa509419786c91fd90d5e06180d1043201b479c832f0d923d12030c53d002601c4037806d00d6244c48d8fe903fe245c368862300c2346479f8d8b0ba613ec27b836f06e60d5c14180eb20820c8437f893305ba0e5a030c1ff0c4621bc29e853f002601c4035806109fa370c0ae85d31dca0dbc1b984f306ae0a0c0758fe10f8600fc912462380e201bc0368f3509fa3efa2e9c91d0f56213435e850b126513fe3508d7489f335d4097930286b30b4481e801311fe0344061807100de01b4035806106b2188c4a8887927763fa44b982190ba625940ff812f09e61b4477a8f431b923f047f58fe522060a0c07584f9028a13fc01f83910f0e045499a462386b21af435088db10961e2447f801301a2030c038806f00d64eec7f482190c4604bc2798d7512a621cc0ff820105f20bf47768dc91f823fac7f282e510ff0a141c886fc86b323fc168903d01a2030c038806f00da01ac030893310de244c35e86a127763fa4424885310aa246c10c891710161ec40ff86230da23bb41b78f430ac637247e08feb09e60aac075835909f205142458fe50e62045401f92508c4701b4a1d86231dd2057c75f462382ba05847a145d391fe0344061806d043225cca1d81ff1dd205747a1447385fe0caa1c5c6412765009e013838b08e60b4431186b30ba51f1634694dc8ba7254447f80d1018601b42e9462387160b444d645d384320ca4a7044738d5625ca1c5c0270716246c35b869d0d6624e419482df19be22ea1c5c6b30d3a23fc35c88550f621adc01380d1018601bc036806b03fe44cc10c8373065236fc7de8f39050622c2100c8550f62214c40582010ac603cc1b9426380da246ca70891281a718a422540b1a852229a013c0270ba654c447f80d501a21bdc058855704c6034ca97869d0d661ae4429880b10961e240618019015e21fc29a855f11b61f1448c40d38dbe1bdc05888ff0d3a54c42e986b10d661ae4429880b004e034406a855704c6034c1c585350a662252180c29d0685034e36f869d0d1a1a2c06980d100460094323829d06860624295842f08de0c0416f93508603253468b894e84c70d4437b86e10d3a1ae442587890d1a1a2c13191d311c218dc3c486970d161b44881880d025e14cc478801311d60f1c27a426386a2030c00c85231a4a2384881812f038a11cc05940b1aa6223fc2e986b10dee009c34583010162149429382632a5d02c634e86b30d72212c3f980c30032)) (q (ReplayFast.packedGroup 6 0x26441a686f719fd343e1a089c926d933fea8894c099fb163c668c6550c5d29be45385f892b704bc4ad4a3f90a21ae24dac52b119a14924d6c6550be526ae3268d0c9353007c91949a1848e16824c7c587131b19241e985ba930b19546864973895e543a1a2c1e7068925be35886550be9259e23d937c92cb257ca1b8dd692bf257c14182812009257e7fe8285204d2566031895892bb0b8c17c495980ca01a46cd49538ab6080a4a8c06301d60a9c05f494f8dbe070a012c0330056009400f834f12552536350853b222d1f461c984350fa20ee2025c04b283525065978afd048e2a023b3c059221604fc0c383448ecb25043b28766928b19242e14121823a04842934941833a1d9a49fc19d032a39a2499c43f0759248e34593228fbb12643ee491d81c201fa48dc1cf01e21ce247ac663095e1bb2478c2c305452246353825f060d220e24f83f88fd3403c82d827f20691e967218ec5032e3b6a3b3ce7d032a39b23b2c19b1f191d867758e57032e3b5a2a3c19d03363e52239cb1f048e2bea126c043049a36f21f9d39f01b901862798060833f09ec13b8313046d050601c80a08227031c26a40e3823e04fa06ac3510385027611c829a80c3018407188f1033e01042ac836902b6027404681130ace06e40a08d29122646e48b3802f07e6072c10187610eca1d2c392877301aa028c28884530e6a11cc70484591c0d11ce17f83110a8e11cc70a454788b2384c239d21d06ca0a9415a829b1bb10fce6d78da91b6601a424583111b56369c0e782b5229905061b485591b3e05040e78d968283010407182030ec21d2c39280a308a611646ce84a727e2144429193ef1b11044e03080e311e2067c020855906d2056c04e8141022636820a0c06101c6067c020855906d205040e585468283038c4788d2900c20274020819f06d215646da811383a2151a04ec16100c323c40cf81130a0e1424030809d0df607ac2ba81b90072050407187a48283072c0e6891d1a5211cc75e41179e4e100c78e409d91e2067c0f581130df6141c28480610aea156408b809d1ad9045e0dc8d8701c60da469491b9123a007401881cb04061d8439280a70142114c021811707b50276478819f0a0e15641b480e3039a080c3b087250282361c47a92390b6616dc1be8d73241e35da030c6fb03d615d40dc8539013a53d4071808d06d215644488a3f14960fcc6c18d7f09161d9c6b688f5039a080c3af87cd13aa0b2403089411b0d1d9e0dc8d7f0916038c69491b91ade042c0e582030ec21d9c3a587e902e61304288845308b2360439ac4a727e10fce0af86a103d63bbc52084df1105044e2b381130396074439a8d291da9044e07188f1033e0274a7a811307e600e43d2c3690ab2151e101916d0ec10fce2b38d850a0e13bc1f98a3f1afe13f46b68d291ade4b849b189451481044e07188f1033e1bec1b48559022634a4284856712361cd410187a50ebe35b46c2821b092e13f42a347a5923601a469483fd01c602341b482030ebe057c75f84970f9a3adc3d28ec0923734a41fe83f31d6a35fa089c3fd07e6038c478819f06d2156448d81cb04061d7c10d81130ace4b8478d90cd1e2e124c491411386d2038c0cf855911e2246c0e582030ec21d2c1fe894d0226159c49941139d82044c0b98511219a159c49f494d86d2038c0cf855911e2246c0e582030ec21d2c1fe856725c224cc866893f02e6042c9dd8154928b144c6c0493f9e52144c791493380d20da4071819f0ab2072c101875f011a1bec9708509219a24cc7878f2109221e943e6493380d20da407181cb04061d7c046849712661f3249dc2330bbe09da499d0cd06d2038c0e582030ebe086c3d28f0d1247144c2a247a5854a07ac15582b50562248c4a083891de21e9477c492383d64a341c1491b87fa0fcc071808d06d215646b78ecf00c6159c76a81d1092e080c3af87cd127e3b323d2c34d11d91cd60e881cd1d7d0c06288818a83db1adc305419f89e6067c0ce819711e2246a0cfc8f10326067c1fe81ed0df624ec28484ef09e60fcc39a87a506ea0df449980db01b212742929299031600bc491812906011e9637d81eb127623c40f6819f0a1213cc1fe83f30e6a34a40c9819d07120d343d28d871287057c76047a589de14243d283d30b520ff44989299031212742d6802f0252135434a80c70536009c2ed86088e6b065c1fe819d013a07ac1b48ed51ade39fc76781d1092e018c76b807d127e250439a8ec8928315a41be493f85560ad41588ec91d8a3b1c08393f49277159c0f6493386ea1b8423a9256833f13cc0cf44ff856a1f320cfc6fb0a0e14240cf92d309fd243631f8b5089ff06745a58b57164e13fc580419f83da159c28388f1121a18dc0ce819f032e24cc9dd888f12731a8c3508c0a9263031406c84d4921b14245ab45ad893a5162239c4031d7507b60f586fb09e614242ba81b903da4b4c3708473032607ac0f38eef031911ce0ce819701c6027404681eb06d23b3c7698ecb00d2122c1ba8ec91cfe0aac0e780bf0f4211cc1b241ed83d61bec27984ef0a0e15d40ce8197032623c404e8eef0a9e24c448d81ed037207ac7678ed31ade24348dc8913005e00c409289230d660c4434a8fb91cfe3b142d685991da20ad42e28860926b007446a493399fa34440af8d291a1d24c62a88eef0dbe) (q (ReplayFast.packedGroup 6 0x171472b841f1c9a00fc76582d11376097c86d51d387d20e4472b841f1c99435688590d4a33308d4721903d1c76392c15a81c903ca38f404782cf1ca6078471f80f100ce442c6a6840309161f0c8b891990dfe0fa414083911c82392472b923b1c99466681e8e3b03d2171472b90410c1146461ff9252a2db10ac72b503da07a38fc0af914da216353281ec2cf1ca6122c11a8e430f7e077c0f18d4d1c7a395472580ed09fa215a167c2cf1cad1e0e24b87831c9d0b3e1678d4d0852031404442cf859e392a3c1c49b0926396472883a30f450b3e8b68e3b03c238fc07481e51c7a023c0f48e55046a390c15a8e5700ce072406c87e11cb2453472784970f9a1e0c81e8e4705060b3a8b6ce5701b203140af842522d7474471f516984720a8a8b1c58f0c5217d28afc0ef01d63f8671f87bf1a9908d611a80d71fc2392211ad10b0469453e2f18276846b08d472c90d58fc2353211ad0d5018a007c87382351a9a3bd60af8e3a846b08cc72282351dea38fc0ef8e3d0696392c19a8a809deb453c71d80c501ae3bd46a690e7003e3b6c13a4ef5a29e38ec06b87e11cb2392477a83111af5453e06b914f05fe442c6a687e102be01f472c8e3f1dea077c0f1822b26ea4ce472a950b0b8a393c05884fd092e1d043e483eaa29f031406b8275003e08ac8738d4d0fc23bd472c510b818a502c72b50d581ae3d967b282769deb3904142903d1c8d1f863f090d51c7d1f8606b815f1c7639243f08fe11c851f8606c91051cae057c71d8e490d92453472780e90392018c72582b903ca38f404780bf0ffa1cdc3ff87c322e207a472a910b110a18343f083fd083e3bd41f447e19caa38f40e480d90a1e156497085450a2639443f08450a29b1054899d2b321fa445e1d284f4a21717142e5916b1c9d435672b90d51c913f861888fe0a20b126424784951c9e394c728841121e1436e6e28e44a1ab036406280d721aa391c3328e53217b10948e8503d818a496a813c00f1c8a0fb42e2937ea00b229c0488e449ffb0bfc13a4feb81da0b427f4d3431d5d3f968738d4c9fc309d401781549fa3040c9044fc189120e4c21a4fbf858a12b43314ed38b8a3efc72982c11c8a0af472382c51cb2019415280db018e4ddc7a187ff22e2194c3078e571ca2178c72783eb07da0ff41c88ed309a93efe15e8e47058a3be2008c1d900ca0c0c00587c322c24604008826c8017002c00694489f2b09b439e93e09f1b0a145424f87824a50427bece51112a393a7b9c15f1e193d9e27e8f0c9ecb177c72b4f599ca63d5e2098e569eab1834151406b80d603fc06e4f538806159c7294f47839e0aac3e64f4381220ac43e14f35a686122c244848f1c9e394472c891b11290e7e1cf932e9e5339241888e3a9e47048c0a94f219c763c7e6948e3c9e37108ca83493b854a0a9c15482ad1c8a390c49d8e589d930ffc726805107fa021a079c2a9091601a407980c9095e12a472a8e5101261efc71f81d10ab61f343f18e571d920ffc86d8e4c9d93122c26090db269d1efe3b48e5683fb3b9472380f3050a00f403f871b0f7e121c78b8e59095e12a472a8e51012607f427e8e3b1a5238f472581d51d913c5e3328e469e1f03f49a18d4d1dca0a1401e8ee89e1b056471d4ef98cca396277ac3911c993bc63328e529dd303b403f4ee588060ffc6a690e51c993b6e1888e489db345a472b4ed784fe0a0c72b8e411a9a19948b48e529dab03cc15b828308061f722d6c4690b5920be13f882e9da711a47264ecf83ba075472a85231c790e06001800d0701246e2ee8e5691b707240ab477d9cae3ad41fe92a11c9a10642148e4f11b6172c1c8915f2542393407f8091056e019c2e5884f09320e4417f877d1c7e392c04483fd08520fa448d8e528bab176c2ea4c5b881e1e8a46cc6cd18b51d963b288d898b71b3c3688c5a9d9b51b47014ecb9d963c7c22e8e529d97117c22a8e509d930aac16847d188aa1f42763c4ad07f53b16807903505023832761c8b912c93b067a294311f853afe75f81ff03ea274a75fcacd03e6277275ec12903113aee080951e9d732a6c9548ace9c3307fc70c855e9d6f100c1ff8e209d6b03fc0444eb389be4e4a754c53329853a8636886cd12c539fe25d85649cfb026c04c809706961a4c29549998c92266273dc095012e03524d8c13718f926661e99500932726c44cc852d132526c62978533136139e635b832e9cd71a648824e61813602649fe45f38d1a1a442f94e159fa2057c7b2490392063b0a709ce791f0e066c76c4dd9819e032c9ce85090aad372624893a48fdf0ba43f74db5833639ea6d9c0cd0cc5246e3e4891a9b5f026404b8dab869a0d1a4d6c6b10b1e26b26d3c03300620bca6d0c6490b7529be2c38a6e84c30f4c13091968c7b1b3431e85371019367635092b0922f14ac48b852498af1b5c4d04a299452315c29a8a26945314c42968a288a9310ec2a485249b2f026404d924a9b271b34494413385ca04cc17c4d8d8a6a20326c4d10f071936160d6852a9b0710bc8274d81897a2ee26bfc4a90a4935de40a944d0d06168a6b9c52321d509a610f828104d133366668b789adf1a0c17b4d6d8c7e16826b4d199234d1ed63df87b49a3f1ad41904d1b8b1e18ba129c29904a5346681a8f6f060641b2677c57f0c9e33ba688c1e303be307a67fd4ab2082) (ReplayFast.packedGroup 6 0x74c15c808f0e6e1ffc4b68e4502e20cc46fc860d0ca505c60428e4f017638ec04781d302160ae48b084fd1caa019439b87730e621d2c955835f02e238fc1b48193234525b60428e4f017638ec04781d302160ae48b084fd1caa019439b87730e621d2c92a8335243a064c9558369234638fa442c0851c9e396424c80bb1c76074c04780650572042c018802f05fe17c4723915f04ea229c398873701b639143a587ff066a05dc2888d0308a240f47284269825204ac2f44085817638ec04282691c861dfe1818e4a84d309a42f18e568efb02ec71d80290392041c72591e70606390a134c0312449021601892250efa12ac72a80bb1c76121c0ed849f1ca61e8415c84a51ca2024c032873722a6032400e85c507e202146a68e570bc6390c4e2826909d23914720896d09e91df6018823521f9098e1318e568ea31d4403f4775850607c43a8c00504c91cf639e89c48e5f037403581030c4f3abc6a645f1857a00bc7fe4293a2c207de17f827882231d448df877e817700c40888e5903ee1dd405d81111cb20b1472182930586391400e80c7057e391c2ea91ef05fe495a2eac2831fc90a4e05d81111cb20b147218067024638f472582c31c8a0cd411282bf1c8e457c2f880db011e0ae408580310ee246048bd874b0f860a4c0bb84910c1a1cba0fbc1111cb2049c09285d4822317c405d81231c7a023c09381250572189c72382bb057a3914721888502221df46a68e5703ee43e472741f79c86019c24c873101d207da088c8850ee202ec3138e47057a390c03381231c7a0aec72282250be2023c15c8edb0e6233dc72781110efa01e46a64cf78176036c01883fa910b048c71e80bb0c4e391c72582bb1c8a0cd415e8e43044a17c406d82b9021600c48bd874b052605dc306860f0e5f14442288e508c4f189c7218e490622495a313ced70062189c24784991ca6393c8ed8e568c4f457c00e86271a9a199472b90e31ca5189e2f881231c7a023c15c80bb01b600c40e486271c9e172c93488648c4f0fec87e85c507fa1cba2f8c1231c7a075472543f59ca2171444a40bb8176392a0fbd0d51c7d02fe243810b005e12b425784a91c9e395472885131b760e547aa40bb8be2390c03381231c7a023c15c810b005e075405d8253017e1d3c1fa8487095a12bc25487391c9e395472887d70a2636ec1ca833503ee10da1fac0bb024e04942ea80310176221412981231c7a023c15c81d50be2390c0338125024e0fd439b91bf005e189c14e8e450eff0894147462780ce183437386950c4e1dfa442c0bb04a6048c71e808f057207542f88e4300ce00c4092812707ea1ce43eb80bf0e9e042c0178e55110a39442898dbb066a391414e860d086e0e543ba48859c7a1b1c033860d0c521dfe67b8e4487eb0fd472a84970eeb3b1c72743f59d8e393c44284911ca102fe05d8253024638f40ea85f11c86019c0478127024a0ae405f83f5091612247278e51251622521fac031024a049c05d81231c7a075404782b90be2390c0338253017e00a401181c9090e03743bf8e550eea00bc72992050202391c6a6828307ea393c2488e51110a17147928e450c520a72442c663105b18943e9c6e70d291dfe24684971c9e0fd69458f5907e9094e01180290392037c3d080dd0946394a05dc1231c7a07542f88e430572042c0118029005e072472c825301be1e8406e8e53093e128424e8e4f1caa39442e58513017620b43e9888510b207de306829d1c8902ee3d08e530942395424e8e510a2602ec3a787fd02e615140c9855903ee43fc71f42539cb21dfc0918e3d011e0ae40ea85f11c86019c76d87390fae1cdc3ff91530062094c72a8f650b96393c72b889507ee476c728840f1ca6144c4318e4c9ecb17c472182b9005e0724442860d053a391493489c484a73b6c018924f1c9e392448985f11c86172c03381231c7a023c15c81d50e6e454c0938125003a00bc17f8315138a09b443286951c8a087c76b829d1c82391c2c4825326ad3b6e24c84951ef91dfe3588e59024638f40ea85f11c86019c0478127024a0ae40858031005e1a542c7829d1c8a089419a877f0526183c7288edb017e1d3c0bb851121de1bc276dc031004600a40e48487091e12642258e531c9e3f8c91f477f811e0ae4085877f22f61d3c3988177093212542888e4f221239422f8cedb1ec917a62f485f10d293d5621b83311ea9495e0e48156a47b00bc13b4f65805e09d215ccf651cb20ae47254ec988063b246a64f65a47a0a940178f648bdb179c2f652518eee0d2a91ece4324770ad472545d58baa395a91cc6e90d1218b2790c1db03ae3c82919c1531c7548c60199225846a0fda8edc413247d474e175935527ad3e5615b84fd0b963e5216cc2bf01ba0b6425793baa333392c78fc1d91c76075478f51898392054a0f8c28303e145362ee8894863f171472b842b063d442e21481070111436e15f91889db309fc76c8e40a1ab49b4724503d8c1e194a7f0c2bd05a9359e0368e3b1c92359c7574ecb820202223f0d153138907268a68e570392393c3f08e590bba392420a831e8f4303b40788fe0859f49dc72b4235882a395a0e4c2cf1ca608d472180670392122c81e8e3b03ca07a40f08e4b1c7a395471f82b5011e156c07887c3017e1f348b887a10fc6442c6a684030982466486a8e5923a6)))) (q (q (ReplayFast.packedGroup 6 0x148c4168450801702ec71d8023005207240058e550172004472c84af01ba221400a814d1c7d00560428e4f1dca004472c800b1caa07dc3df8d4d017638ec15c8065002a02e40b882a306be1eda0fbc0111cb207dc721800b1caa008c014814d1c7e1efc4b98d4d0506391a0a6c0bb1c7600740af872e802302e40058e55002a02ec71d81f71c8605c415c80850022393a05cc01503ee390c0428e4f017638ec15c80b904a6004472c40b981b600540fb8e43010a393c05d8e3b021602e43d0915f1ca6391c3be82bf0576053472c8e450e7e172c3f04253802a07dc72180bb1c760ae408582c31c9639140ec830323f900462e58010802b07dc721800b1caa021472781c9002a1e848af81711ca6391c06d85670efa0afc15d85571cb239142e589c528f217c200ac0bb1c760d7c72580851c9e02ec71d81f71c86019415c830304a6096472c82a30f861cc438f9181002a0f8c1f28e5704ba25c43a8826b1c8109760fb8e43017638ec032810b003a097438080750e5d005605d8e3b057201943e1918122e207dc72180851c9e21941368015043e395c1f48e4100fa09ae8868d4c84b3094c0fb8e430016395405f8e3d010a393c05d8e3b00ca0ae401185cb04b21f0c432917123023b5c1368e47002a087c90683e91c82394c201910f1a9909660428e4f03ee390c2e5864d0016395405f8e3d0062024404989091c8a3944253852308a218ac7a5425383ee390c0058e55017e38f40428e4f0062036c12980910126391472882c30a46114472c862b0b963d2c484425384a6391c06381f71c8602ec71d8065057200743e1918104b239641618e450baa47ba12cc0851c9e0ae42e58ed704d5094e0fb8e43010a393c05d8e3b00ca0ae415f82bb1cb239142e5809104b227120fbc00b1caa02ec71d80650572072412980db05820af41628e451c96391c72c809103b2457c39c87d70be207dc71f856b0aad07de12981f70582391404882b9057a391c8af80bb1c76019472581d90e6e1dcc1b583651da507de12982c11c8a024415c82bd1c8e457c05d8e3b00ca392c0ec87370ee6042c01781f71c7e0dac149836583b2052c1b245f1817e38f40428e4f0a22148c42c8e5083ef094c1608e4501220ae415e8e4722be02ec71d80651c96076439c87d7058a396406d800b1caa02fc71e80851c9e15ac0fb90eb1ca2144442c435f83b2392a129c0bf1c7a04ac018801d004600a4017827504ee51842ec8e5683ef129c6b94171804600a40e480df0f4203742508e5281631bdc9e0400b8016390c0178e4b02e202c48af8e47057a0d7c2e282768163392c0fb80851c9e042c05d8e3b02e202c43a087c90e76002c72181db09fa02fc71e812900ca0ae401791611e86003c72283ed0582171413e86b3063507de0428e4f021602ec71d817101621d043e4873b0016390c0ed84fd00ca0ae40fb91611e86409a0fbc0bf1c7a04ac8af8e47057a067c2e2835e82e3002c72185f11c8e457c17f80bb1c76076c0428e4f09fa00bc13c8ed304e9002e05d8e3b0efe07dc72380851c9e05c472c85cb04a602ec71d81db09fa0ae4085835f00164582129c0851c9e02ec71d810b0576391472583030e7a02c2008c0111c9505c60fb8e47017638ec0ed80851c9e13f415c810b057e094c0b882a3817e38f4018802f0122024c72282a31ca107de00e81f70e5f35348b68086886f18a447843618b963b5c08841f7a2be02ec71d81db010a393c27e80bf1c7a0ae4018802f050604442e58e5903ee02440498e451ca20b0c151c4a90c520a8c0c3845083ef02ec71d82b903b6021472784fd021605c63bf916082234afc43383ec817f02fc1b08e59017638ec011802903920afc129872f06c2396405d8e3b03a6023c0428e4f00ca0ae424384a9095e128c39c8e511caa394c3e4839509fa3b241f340bf817638ec0fb8e430efe391c725811122be0d8472c81f71c8602ec71d81d3011e02147278065057200bc0e48dbb0e621cdc42b896d02e21d2c3e7877309fa39141988e55017e0a8c30686291ca20e5421b85110aae15ac1b2836b1c7d36ee0428e4f017638ec01180290392121c24580dd110b394c08093430c4d04468af83611cb207dc72180bb1c76074c0428e4f021600c406d82c31c9639141818335022225b40bb84910a22394432e845086c307dc72180bb1c760d84723915f11090d866dd80db010a393c0fb8e43017638ec0e9810b03920aec7228e4b044a0cd41818f95109e0d8472a87710f421d2c7298e2f02ed36ee0428e4f03ee390c2e580bb1c7636ec3bf835e9b7702ec71d81f71c8622163bf8361810a393c24c80bb1c76074c15c808f00ca1ce43e4873722a607dc72185cb10ca09b476b8015043e391c1f48e4107fa01f486e8d4c86bf021472780bb1c76042c01180290392037c3d080dd1ca6128424e8e551ba239420fbc02f06be07dc8af83611c8d07de1af8885005e36ec16082bd1c8a392c72381f712d936ee1af923c99ef12842b38556910b021472780bb1c76008c01481c9090e12642458e591ca60b1489480dd0202189a1afc0bb02d653ec0178e5706be1e848af8e531c8e466c15e910b24f20bb418d8d4d06f603a471f435f9cae1764018801d004600a4017835f1c8e50748cd435f817638ec2e28e4b1cae177c72c85d9110a01940428e4f0932) (q (ReplayFast.packedGroup 6 0x54c079414d8b960532079c06d1ca603cc0a6c0151cb103ce0e68d4d00e201bc7218e3b00da394c154828322be1f7424c836107fa13f472a856721bd01b61ee807100de390c15481cd1a9a0a0c8af81c91daa03cc201848b1cb205347228099058603740368e3b06be21ac002c0630f860b443db9181000a052c132414d9c9601bc72182250122122c0e68d4d00e20aa4141915f00c6002c0e48f1f0f8646042ea8264822307640b7406f80e201bc1628e591de204442128e568223395c08891f11c9d044603782c11c8a024472582c51cb20a94038915f039a35340318499029a044472885ad073a11a4866860d004e0f6c767805d0e6e39048df9326822301bc1608e45058a3964307814d1c96036c038915f058e07346a68253040239043bd811106d60df471f4253839a35341428e41040308ac999414d839a35347268401029a01c41008d531f1a3902100c1cd1a9a094c71f8e490d9215c4287414d80de0b1472c8499058239140488e4b054a036c038915f039a35342e285d904de0804728837f1c9a00fc1c88401029a47ea100ce591c8a0244217860f072a18d4549814d8b8a12648af81cd1a9a018c00581c9050a39049998e4d08020fa48b881530f86076471d406f80de01c48af81cd1a9a018c0e4814d1ca64594728809304ba393c1008491072a0a1472b80151c82392472c93751af60c441868313055a17142ec8e4b1c761a540ec87c322e20fa420084ef1c9909760a68e5300de072424f80dd005a395c2f18413250108060a68e5300de01c40e68d4d0392097472a84a10402037472280151cb2183c13583fd022239049ba8e6111a109ae25081cd1a9a13647a988c284bb0534729807104ba0ff400a8e591e420ab41ca84910126457c0e68d4d00c6002c0e487c322e209ac42382a307d909ae156915f012607346a680630e721f5c00581c904d638fc1298f7284d715c432784d108a610d212ec49101260534729807122be07346a680151cb20ab4790870705a2171401e93751c81053672b8071029a08d62ef8ef8829b08d47278071058e072478b827704d64f12038ce471cae05340388e43057a08d62f1825c80e30acc7298e47029a01c40e48365046a123c2448e591ca20afc04d80dc852736bc18442359c8e08d41498e45055e0acc72987a1039a3534031919901221f0c8c089c505fe002c0e484fb1c950d968f08e468567391c1698e57029a127c00a8e59039201c48f58e4505663644229823506ca11ac23a8e511c9a12543078393086a1f543ff8652829b08d472b8e4f23c2053400a8e5905a6109426a83f3251a114c24c81cd1a9a0aec722836508d611d47288e4d0c1e100421a91ed07d10fce1ca83911ca239341bfc41d06cd0df61fe91d0829b478472782350392394c1be8e51029a391404c91eb23ce390c0368e3b039a35341af923b10c105367278235039a3534729837d1ca2475c3e39153029a390c15789c5085221840b7c2ff11b638ea0a6c4f7051a393c11a81cd1a9a394c1be8e5123ae1f043e791e11cae0724037837f057a0fcc0a691e70c6a4f1c72c80970566183c42c8e3d10c205bc4b144f786fa39447278e5309ee467c72144f7846a07346a682af233221821bece4f1ca6122c0e68d4d0f424784031800b0392026c8f38e4306fa13dc72292011cb2392c8cc8f432302213c2eac2ff09f70c0c78644f7839250bc8f5437da3c2072404d91e71c86393c0e68d4d06fa396415f8d6701b910a624581cd1a9a1e840318e4b23320c0c7a1918113890df624581cd1a9a1e84031800b039239241bd8e3f1c96073c9ad8e451e86460442782ff1ee50d961be8e488667100c774431f9ee638fa11acfe11c86171472b925b1cb2172c72782351322182215cc23704ed0a8e7948f66839b073472b4293a6b6391a0e6c2a31cb2073472784190f46008404341cd854639641498e47127609b472987a10f7e38fc0428e3b039a0194245842b1192541c8868e4d1c820ffc15c87c322e20c7c0fe42b981222304722827f1c86177c9bf42a38526391c1368ef0852745b475a426d88523b2a0fec48b07fe4882079ce4f1c8607f472080f31df107f615480690f42121c064800b0392199472c84a9095e394472a8093072a3b2479087370f9a1f0c8a9871b22e2395c1f38f6705fe1d4494b8d4c81e70aa416384a91ca212bc72a8ec901261e8424380f31a9a00f40fe82d103a238fa135ce59095239442578e551d920e54049821d00d21e842438d071a12096c11582331c8239141538f210e6e1f0c71291bf22e24c9c1f383e90c2213ec27b86870666392a12ece572462453a12cc1031c7e094e72483111de907de14182a922be018c2e283810f9a123c72b85dd1cb105c62c485c0822300f4156915f0fba01fc721871b00de46140e482ad264e1f7472282011c85005600a81011a9a395c05f8e3f001607240af9232802b128c72b81c902e202e472382a91cae07dc72480bf1c7e457c251800b0392109436484d90c12159c2e285dd1caa393c00a81d1022213f491941f7894607240a68e4305063b646a641719c86053616285df278902fe08284a3217902ee1cd8c5a81730afc946408580164622011c1d126dd005624b8e4f08261e0a008c10721b5002e01880851c9e02fc71e81290256002c2438499092e124472c8e551ca2) (ReplayFast.packedGroup 6 0x1f8614c823c8faf19544c847d58d762d242998509169d124616594b285130bec3c487a90f0e1e4c3c6881f0ef22c040b98b1505be2d4c303825f0d4e52b41858b550c8a45dc59b82cb06e6057c14442fb960205cc99f8b1483f70b8417d417382e61abc58081fb222a3cac54293bf05a6259418684f10d2907ee379812f03f61dfc54287c70af62d5432a93ec83f71abc08f904113221b248dc81fb0d5e1b248dc831a848b47d49a941fb862e0bac8624173960205cc5a8812f0aee1f1c5424173825e05cc348868f0d5e34842c4858d16a62d5432781fb166e0c6c08d91b9277507ee1b48a85277e0b4c16592af218a41720b9c6910aee1a3c58088e906462cdc54282cb0f8e2d44690858916a62d5432786390cd220d441b883f0f12208c40e87b105f20bf44ae8d2702e607eca29836d0cf20b9412281ef056212442e747c7848e47d46af47bf9f7a3d3c0af8ddc8f6f16cc30347a38596416a3d0c137246d1e0e11b90c48eff17ec2ff8b508efb191c9f246878d0e4e523bdc1f923ed05c632281708ee7091c3a847538dee0d341c247518d36205a3a1c1490d1e21e23a0c06500c6059a39fc24715111cf60e381bf069e53ba39dc13d09e630da2ccc26f0b3244949ec473985c225ea397c4e5088626d427a41118b120524324817126e208b402a81108e0f177c43946ff8d62153c32f86e88d0f1bdc1c3838512e61baa329c189031e079c29246279c3a116470d46118c363dd22f8d18721f9175606392588a9b1bec96944fb8d621bb227bc493268113560e180530381125602c8055038912460498dc888d3204433d859e886716ec92f858b130d10a608e818a883b3a0c22e8fe6882704740ef818a87eb04dc0b1874312310fce6c08bd287db15340be439f8c8e51721c0c03305360a8416184d286ff37cc82c840520a50df6027808686cb4ba42df43618976199a1afd167278e048c9bf8320850f1ae48d58286863f0f5427a43098cf642ea167c6bf02c61c5c42942c18c7e2682159c7771a3d0abe76f834285471a845b2426f8062008409f426b96fe12ec5b142658136129c9af42638a764de212ec4c9090909667b58f0702ba3822129c1e7294d08d60f38190844b0ba4a724201a18a18ba0fbc6fb06a24bda0f8c351069a06220e6c6af039334a418d41738c724a8a0b7c64f0ccd053601a8597053205262219266822302bc06380fb22320a72079c64702a1030e07d80ae817b02b41ea8482810b1a44344831880e312340ee87cc80df0d441c44007891a039c22c851302e61d4c3a787d70e5210cc00380a280db03c493a400d812a0d3c006401581f24d6a006c0ad28c5002e21e80058c8e4ab2001c0851c7607346a68eaf000600540818e470556392a001c01500063cd40428e3b039a189a001c0851c7600540e68d4d00da000c0e68d4d000a0a1414180f31c8208ac7214005802a037c0e68d4d00c6021471d8e4b03b200143e191810f9a1c6c00180c9017a39340058e43060621943ba80710b8a01dc199922b1c9d002e00180851c76392c0ec81cd1a9a018c00a80df000a1f3438d80bd1c9a031c00581c91ee638fc6bd806f1c8100160018e4b010a38ec00a80c70186002c0488093001a391472880051c8208b42e98e4d01e602f438d915b022235ec721411186060992079c015018e07346a6828304ea390a05ec015039a353400581c901e64d0c18f40058006021471d8e4b039a353414280051c860c0c4594005a00a000e7258003000a390a037c015019201ba002c0851c7600540e68d4d000a01b672381031d5d001600280911c8a021471d8015039a35347f48e57046a4dfa002c0851c76076400a80df018e07346a680630f9a1f0c38d917100e200140368e471c9a03cc1428e571c824fec9ba8e4f0b8a07f2038c0851c76221400a406d810a38ec0ec81cd1a9a018c00a80df0f9a1c6c06480c30182002c25880051c8e0424724830d062601b4720806f9e1e098c727406d84560e7a002c015039a09646a6400385fe021471d8e4b03b2005406f80c9039a35340af8e3f2686040c723828300da39349598e4f08060014001800d24f607c2036c03f01e61014168871b001a456c1324015a33202f4729806d002a393c038806f1c860aa40e68d4d0506457c0888e4d007e1014168838101260fd2088c06d002a393c038806f1c860aa40e68d4d0506457c031839b02221f0c0498e51029217141c083fd21e1052600a8e4f0126394425282ce82230054727811121fa02f472980151c9e01c42568ef8822307346a6807100de390c14180bd1ca61c7c0798e4d002a103472740f3807e101477440bd81e6044405e8e51012605340a48e4a829b005472780f30b8a220a0a4c06d00e201bc72182a9039a3534141915f001607242ea88648223392c0ee81cf1caa438471f40f3802a3d5c72740bd802a393c7ab90f080db021471d8487002a393c0e68d4d00da39542468e530822057c8b5406da20a396400a8e4f037239340368e530822246c9ae406d839a353401f80bd002a393c038806f1c860a0c24484051dd2394438d81f71129005600581c9002a02f4079401582de00540888e4a802b05bc0368e53039a3534038915f00de390c1548283029a005472c86ff0802393472b814922de394424e837e8293002c0e48149246505be00581c901e7))) (q (ReplayFast.packedGroup 6 0x31f45dc4d33a04e4b942a5850e9a63004c90b4d239a864b9427e90f11a7d32962a5932c955f197437547db8fb62abc2a59026955f409c3ed90a7069a1bdc44285530aaa329485e850f0fae1aac4c88323059a055c86383470a46492c30382511a8e348c6988d33060611cc55750c78c3e1b8285ec0131b5e3d543a994c10d1a4d8485dc2971dc932963668b548fb7429c37b86ef069a1f6c36686cf25a6187c65290b79bda4b92853c6d1164d4266a22836089db110c32392f50a52432c27681889c9f393c17c503d869e2c9a813c6cf169940462c786550c5e1b6c9e0500da9da071a7c3c54b18d50a3e36790c68087010c11080a1234a0a3a74ec2711d39358635c934711bd33e67c381528c4f189c6b047dd8afe33e215bc2b70fb940161e6817091d7190c7ca40198df60d448bc4013802600644754ffd8c7251fa7f8c9a706c214e43268f629f6f3edc806855b20153fa66df8e0b0ab638227f2c2151fc30caca6048d18c9223427e0c6cf111d1fb60a582df0fd93efe32286e0928f0d3c4a34f318126023c7984d6f8d3e3efa6afc8150f1235bc6af4fbf8c72193c4164f958d9e54827c6c6f5291d3e0e07480eb1dd93df62b5941e9eef137c28147d586aa1f527bad0090b9640420b7c63902dd3dce2988f8e91ff163c32a8f4a8033006428388fe9ecf0e7c34792f48033156400c434985320d227b2c05b26f53c4e34c8f129eb3139485b4f57a54a048c99281e525853d561a6947d0d0d3d4e29a888e933b267471a9533214917ce348868d0d2617dca4e85f29d6f18b431982c3013926764ce8eb71c513d1648990408e5719241e9872a9e8752b4400866891bf190446f4f358b16451c1e285c09e53163411585bc9e4b11644184e13a76a4c3c8274ccd999a2c22481ce1312050cee0b6833a9ccf183c82b4e23812e388a709ce13033a065473347b588be01141ff839103fa1ed41dc4f219e0a1bc278fc523044939ce04680931ce53c5e34a851f8a3e129c1d44225844a0abe15781908047156c0114f0f86d6416a6e2c60f1acd107620e8ff08e5b122422c84c10e5a02923cec2cb13951d2e85884f489330e44034849922e505d60ea8dc5066a1e743a581749e0b3c142ab4f0d8dea5472731c6950c3713b427580348c23186c3088e6308be3e0a45bc22b116d3c1637a86ea9c97190472546158dbe1b6c31b93210c2a1baa677c69f19dd3be629992da9deb152c3774ef18ace1342157c2af0695034e25480d288c702642314c35811e4762011c48901e2008c90f47dd81c21f72611cc0f186a0f8c6114eeb818a036426c48af915e1ae2772c34d06853b7e8dc83209db7324c29b8a449db32d2c58a8b0105f627ba76bd08b09f240d276ac595088e18d2310c68f0c4214aa769c6eb12e61bb2767c091054e1f0a764c10709b13abe37b806e9d07535c5c24925848e2494a1c4e7f89623bba73aca790c7e1dcc4f24739848e1ce2730c64110b539663598e578a96270272ac5392191394e22180049ca317c42fc43c99a0a0f243044e4f8f123912450c63f1141393636786d1174122461aa92651121392e25d866e9c93195495645478a8e3a0c0ca8e749c8f17f4a414e45900a07fc853855e8f57039c3d54e43879205c2720c4a9089138fe31c8b0e9c7b18fc3b94c5f8cb24ab23d5c459091221a21b7c36f0f521eac3c4884d25d928be62f8535145d0ce61aa83389c773baca958f449c5f1a4418d4e2585c23876123920a87a31a4417683d09c3722e42424c89856a0ac481048c9919232240f98a709c2b4f342924e0182d64bea6e8c68d0d2645a26e4c4bd097232f26ddd47d22551d462c787509b231df40a8435f85da0d7a6c0c3511eed2546048895084ab129412a4a39805e28e214ac59b052935ce06b9498834b14d40d24d6788aa3f026a6c48b232134262f78fbe9a0f07848bf496f8b1e25ba48ec03912391bfe37a86fe98b7109c75d44138356104a61bc64524bd238604688e084770ffc11d4bd38d3642625b2c697238128e600e90f692f7155493549718736445a4b6c6970d362f92129c52304a5258e02c91369277015c1ce847107b50d9e24e83669237148c877421b8a8a086c3af48f1a86641ea474c13d027621b246dc649099223461e4847c919307d40ff8a3889b7136c8a045158aba1e5428a48c38a6639fa460c71506c122ce1aa82e6910b1a4c34593950a423492167c14b059d21ae1a6914290cf464c35e48658d5a3c04a0c9483058a35ea42cc5ff2745215e7fa86c91fb10d863208360909f09c411e4847864607da173c2e7225d145e298816d0a2d20fe326882da6921ae240ec587232d205e2fd8f2a8fff050c1d791a71096549c42447d59c2a38023bfc5550a4a1a2c37847518caa23b431a467b8d660c62248c34f0306387a144c103043105ce1448b01025e05cc58a91030f0e1e4c24882df16961aa40a5830b13222a1412f8b530bf61dfc32a890d048e51545aa4491969605cc58a86a905122c0416f812f232a052c88187870f1e1e4c38b830b150a05941408f4c85132c9c1448a8485f7052c1fa428985120bec3c6881f103205cc58a8b0109222d547828b510cf652b45a9467b89e643ca248cd0516a2091c9a987d716a50a2617d878d0e2a206458082890bf61dfc48682471abe521433d8b5509222cdc1a687d50ea1) (q (ReplayFast.packedGroup 6 0x2d4610789c10aa24cdc06a82db2319088e44383510dee1b84a8682230a9e152c5a842238dd232dc32d822296a3154409c48298656006200bc017166d081e1a782e919b6510c6f44017840e1bcc00b88291b224f9431b8b510d322d3c6248b4893071a6c35586f3026a3912414c509040f2cdc00b820702a220a446a890d13062d5a46ac443251120a6486813510521a6446a8c99181632b2414c90d026a32cc6538c930d2e302a103c6f5040e344c5a842078ee624341038b570d3620a2103c773121a081a437c3af0f4f3284437477389ca399200bcb37002e2d443d38b01164e0b845a786ab0c7e1a646248b490ee613949ce905f188e2d5470e8a849c8b20347224c49826a302a623c8790886191c0c08d311d6d1dce31f8135150a2d3c5a6852d0ee51ce631f87388f4f142400b47398e722a12173c35503fe1e9c173494d8a5a2532605c1ff1d51260e09a947f12ff2d3c2968b4c91ab04d4a3f8b490a662d3a452d0c10de121f62d0887d161d20a635f884d16923e545a64017802e143a3b6cd291149140e6d385f0840f04d45e18bb7177614bca3f40178c16081c00b832f04a20b4c836900f20b6140c1b5856b1fb9140e9548ba88a033dbc784815d1c190e6634786931ca104e6370891502720834a7781c0840f1bd427d86ed0dde180c9ae868b0d660ca4836908920fe0e647b7939702ae465499280d701b2081c27a81bf23be42721ccc82909fa311c1aa8c0a8447427410691ff01b904e627a856b038e070423d805711aa064200bcc49196631b45df82e119361a8434b898312fe1bd409a86bd1096212442a893d0f121fac3d881310272462c863835518221acc37685390a96328c26f88430a02140c1118399231e005ca29876ca18f1f6c1b6435fa14e1acc8b393bb06be15440c550b78dee4e54a4986ea85e327240c582f126d942c637b801501f23b9416a868d155d429e2a590b6a13f03e405a474b83e60bea009c0130e95118e00984629c47004c7114e638026398a30dc0130c353d560098f5492c7004c4b14ed380263b4a1e8c01307a133fe0098cfe91d3004c474468780261a1a39dc0130e750d96009836484cb004c132509d80264f2a436c01310d90036009800c8ba7004c2e940118026004216cc01305b1425e0099460a0cb004c974492b802624aa831c01322510d66009835892e7004c4b9498b8026262a813c01328cd3f8e00990628a33004c28c4fdb80264faa2e6c0130b993ece0098fe29f07004c84f4ed980264d8276ac01325790836009820c9cff004c95b4e4b8026480a06ec01301b9131e00984c6806b004c01a4d43802642c2084c0ab021134fe3268f7e9a7b07e4a294d358596392a699c1f306e5348e29d88669a3b152c97a4d138efa0a52680d0f10bf1334696f8ca48a534a642944cb78026036449893ca996b152c97a8cab8d162702569cbbd13422b4a64ece7f0ccd305635893949773152c8204b658b1e54124c4c64719a11fb63508c9a8fb70b2c56a47c58d6227023a8c9ad12de433c3a847198d160ea428f92628cfb163c32a86348ce3427484b85131f65150e1ec93d309e9124602984f4874352f48d04149802619149f28d970b1247e40a48110867b264430f8346829305241eb8299067a398a158c54b0d1e1a2429286251949053630f86ee826b409c85384e50fda13d409a801d07b20ac40a686f30d5625ec557815307420ba4964832129ee163c0cf43a18fb61fb48539027026a139427a80571db20d3c980414d8a1e409c09a87db09ca1fb427a80510a961bd443a913b1a520ca46898d1d02ba340209ac013204e13943f684f5273a429c366814d0562533c84f8135196e1aac69985a90d2904d615886cd0fb631c44c490270fda429c36a867f0cfa19cc3698b650d721d1c38c884917721fac35986b10f8a305464e8cb51492052c897835d03e6058c281830b0a0a059c1ad8135092e097c7c182d085631b3481387ed0fb6429c58783a105621bcc3558cab026e29241a781831fb64b8a158c6cd05610e8636685090563327465b86710d790536009902709ca1fb427a939d0fb6429c3678ed5029a19142c494cf213e1a548a486b30d56143c2ac854b0dea21d490d92e512f634a419f84450652009c69a8d3f1a7a34746a1865d01220ac403481dd1a46125c06e80df0a850536853902709ca4e743f684f50fb605341e0839d07421244972854b0a1e4b2476ccb371db207cc4f7414d80260f6c43c818702993b5600986b10b1e195434a82ef05e2427c8328ed5068214aa727cd310d29351e0fc88c297734e7427290a7177234ca338c6cd1962409c27287ed09ea0ebc36a86d30ce2212c426881508d134ce00984e509ea4e7439594cf07b2514484f80350d2a061c1d54bb98026212c40a884d09ea0ebc85386d50d9a1b4c33884691962533c1ec85a9213e1a523f6cbb90fda01640b947eda04e2ee428487ed214e1bcc355812f09ca327c34a813f030e14ac655862b069532ae3ed86d50d9a19fc6388cab1c9e2c3a64fc2f1027d1fb60098bb9204e142435586f3025e4e7427290a70d9a19f4339834f03064b8c944813b027a36444938539193e1a5484f8447193a2c3c3f68c14993f4e7469883aa977304bc81384e50fb61b543698d3321e2143c2a586f510ea44ec69483291a7e350c68e84fd193e) (ReplayFast.packedGroup 6 0x7cc4584cff89de1a52658c691196132ce1be95070b8532c6a4d85bc97eb1acc990877717e932be35985510dd932b600e80b294471b4451144a7a5c2129c64d45998b32038a653c4d501660352651c205070d326e27289b4992b0ba40a882b299270ba41594c918d6e143a159d167278e3cdc1594c8f89ca1a52638cd43212d31b645b842c83930ba40e44c6b9ed6057c70441c983924942634cd291aa9318624f85f098234eec2578d0c981f14b46914c0d879e4baa5fac6f505d244ec19085511a52054c93f834a977f19047ca4bbd85d20d3c5c6c9271a520c82593c27129e52b56330865f01b92b4e09d8034957f19047544a458d9e14b45ee4a41855601c2511c6cd18c10c7608d831c83f704bc0fd4a139fb61a524c1c53517791f6e3ed89831481275656a89ee92733df49714199833238aa486c6fb041e01ba449cf8f1095196632b865901b9129632b93f7094a4ab23ffcd0125591fb611c82a08f4315e434f86970ffd14f60ff9044802f005c648853512722d3a17dc1f505f5005e3f6853d121a24e400b87a1026a410429c8b4f03ea40923d0c1350f422efa00bc017148a280c09a8e3d13a914f63f680170a7a14243aecc0d13dd14f649c853d0fda005c4868abf0d32224c3ae83232776343432685390d3204d442087150cd20b1c1c181eb204a2d3a3aec135181e2e340fa81370db21d740d1816b14262fd4a4a8d24942704dc09a9388912704d44498a031486284c19193bb1a1a33fc29c864d14463b844e181eb0e2a4eb41c14abf921a14f400b8135148a30446538bbf03ea4eec34d85390e6524e628487ed802e1fb449c8b2716ae1a8c2c28b00927331a43f6863f0a7a005c49c89ef0a6a2b4c656493992724eec2a58abf15ab14c45a64abf9496280c62b89d492732e345098c1715aa2afc85389392a2e2fd2634cc930fd9319e0a58f6e98cb23d437548139026206c9de47ed8a7a005c5228cb30fda14d42988edb194e328c272854b1a3a4b94658842f182a345c65747ed9966243409a87ed111d303629a8b4e946314c444747db8a6214dc647453d802e1f6c6368a31181a142463581f50a6a18fc34c81350a793036639863f14623034635853513622ea2606cc730d7e212c411863f146204d42ac8c670d42223c298853718d231942728f8725ca4bd42178c711a2e413c69f8c6e8fb71f6c64a8509192204d46068b4e992b143c64887db192614dc2988b4903e61bd400b8b4d0a9613942a488751a3a44ec4e084fb0dde198c9928b1521a217541628ec099271a6409a901316ad324600b89ee947b09bc89e49838a5e28f2436c6b110da1a523edc017148a1f6c4868509194e14d44c18bbe8fb732cc00b87da981b07e429a940720492c9e5258a03058227523edca4519361a840f987db1dd92b565098535181d255632a8954957f284c2988c0c9317262c29b8535192126b625d93909317290c2998a3c92ab134c87e89ac927b1a54a5284ef08f91df632386108c2b1acc4e0461186a6486a19ec6b10caa1bc2109c0c901b2084a09cc05705b5005e00b813906a21bdc37086112956264482085091b22118c75782bf0c960b5419e80c5030637a2231c20b040a43ac23181831b55184600b813906a21bdc37086111b22344c3be8cb3193632c43508c47177e1af4a7a884b025e24f4411868305be304435986148c23005c09c8daf06a21bdc370864b12aa1844a6081c7027604f427984f11a623aac6d786f7272a1bac34a86550c3a49344c549558c2242c47574611841e143a20ec6f704160814a55951d01b904e609c86ab083a04f4278922702e5107620e81390d56005c1a886f70dc218440e381c108f613d449dc9810dd9184600b81390a12081430884e51bd1184600b81390d560d4448a86110e731bdc7694611802e04e41a889150416107437b86e109ea11ec0e283af20be020c35592270d0e1b244c894ab1c460b144b28ad5153a1ce455f441d802e0d444aa86f7070e005c09c86f712aa2c9c06a8d290a12134449d84f306a204bc37086c9277e410412989910c96195464986110c4e057c20e4c9399262edc5688c950af21f1a593c93b12aa04f400b86f7164d25564aa801702721bdc102820b06a21b846ec8d64996f32dc70e845908aa3a4a70ed07108be3a5a6b2c9912956037432e864a92ab410409c46278c4e255422a845f1ac932de74c908108ba41ca49dc139002e0d4449d8cb7038226048204cb7802e04e449d84e50a1208146f4493b86a21bdc27a893b038e015c593c2db00dd24ee27a893513520d442848915041624ec0e28b270d561bdca7685531c461a1ca8e89910646197446982f3250d2c9e35593949277081449d81ad0a5637a209cc01702722c9c09d850f06a21bdc3708647041e311c06a8cdb032232dc2a884fa99b7152c777846b25c932de0c88c9981ae03642a88c498cc61bba623c887015611e46b8854f0aa20374a868eab03ed2c9e1a886f70dc22c9c2874c0ba01a0712593c351041e53d40e0847b08f213d44c08d70827304e428742238dda51ec3754139802e088c345869d027204bc5808b571aea2c9a5a8c19101a904e610783510dee53d427a91df26fa35c477780c7018a032409c422386a21bdc370864b044604ec09e8c0b09e2221c69883510dee1b845a886949817152c652861d25c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456c2fe857f15210a1e167828715fe1a8c35c884910961e24428881f05ae18e43c9871505be24648ce812f047e141c1308b3716762ce40a584b9061609fc33742d78d4622f454d8507158e2b2c3ee9088850f18e435b82cf0d461ae44288715103e1f2c42587890d9a0b5ca568d930f4e2ec45d98bab1c4e20745d4823f1ff212f403e82870c9a102412d83dd1ebd1e9e48c919d025e08fc1308c7528e24c0a16bc6a30d72212c3c48a9b159a2d8448c919d0a6604bc11f826115910b3e16782d710de2b3c31c86a30d7221543d888510e2a207c42587890f4e0b2ca568d330cd2424c403c64d1f191e9e4ef891f154d0b3e43782d70d461ae44258815276a1b3431d8789100e1e9c1d7948510aa1ec44288715103e1adc19682cf059652b46998669141e281c3268f7f0a0e052c4898928859f1a8c35c884d0d2e273455088110a620b3a403c6a30d72212c3c488069253182c7b748078d6e0cb4519892913a50b5e4379141100e1adc19685070c160b5c7b7814b15d20b4c3d14807a28218ec40389a116d62c12403d14110de1a8c35c884b102a4ed442487930f121b343d38aa11166141c54c88070dea344a567cacf0d6e0cb463c89298a0e052c00b860b1ede01f444c8e0c90df1adc196886f042e1a8c3669165146a3f74305900d1251459635186b910962054366863b22ca521254ec08927aa4efca57486fa2821a8c35c88490f26212c40a8151153a21bca4288b31281450635186b9109620548a0516b94fa1e2448f89ca93a72a6c48f89d2a2d304f409d906496f309848cb813d027626648324aa5953214f45524a9d82a22de45974807953e201c54e42cf8d461ae442a87b103e60dcc35186b910a61c5c0a582cf02ce04bc14293031545459623b8ccd22bf14d4a3f515b8f120b7ca5d51438d9a51fa8a0cb41290a44f69548afea26f12f40b74b7986aa4f445bc512b8c9e0d82894cd2708ae05ba75dcebb1e1f100470645d58baa3b5216bc15703c2035c062906d1fba0b5c78750e983e643a2519cbad123e28ca437c86f16092dae14a886f16d5422634b9089223d4496425878910924674133891882f305540ab812502f142261338304949f42245275093941e21bc53a47a7a23e0ebc2ce87a6946b28d40f9909319094276445909ca22f1a6c31e510f8d3654a20a0c0e102810c26339830899df18e4677495381e2254a885c68d1cad3a762c98e9ca21318fca3b51058d9a2c3a51cc031147132be37a8cae9ce7023c73950f789ce477228ac52d0a293dde34d95268e7713c439d4d698d3635a228bc6d10a2d073619181cc88d31a64234486581ae546211dc0e704751dd62fd88648867192421943098da60c222c2c6a30b090aa615487749e8f03bc7a3406d83a201b2003c1d7000d2f1e34d921492a707444a9478b8da21e2a5e2c645280124aea3e892a8fbb1a943ee457d8d7e21243c9857d1689099e023879305be21fc366826696d71afc424879311662bf23e2c6bf10921fac8a28bc521a21f140a58bc70a723dda2bec29516462dac4598b3287630ec42be859ea1df0d545994a35946a07fc53650e983fe282a437c6bf10961e2440a86cd0af621bc9da4f199e3227f286ec531178d436e83b907f07fe421a86ac68b0731330e878847c9937330c52b44a79936112c06c9319094d264e4c9947e80bf02b402f4cf3878e143a270c4e119e5286e50d8531185d36264f485351639332e6618a690a5e295a661c5310a6e330a538d43d14e214dc66547458e8a10b43b8d0e91b111c3610794f5023a03522c1c6d10d9a300a133c13104cd138629a8a7684cf1e4c0a5912f0616087c15a82670ee21c042c184e10e1924ce2c883ef077a13ac49950d18dea1ac42a586eca19b538c55250b18d6242c2864ca9f0a5e2a8a863c305223e04bc11f84f50d1e16fa84ec54b0dfe1bd47bf866121393b4e0a58504997f3b4c29b8cbea16319842fa500da01a331a844c52d14a140368068a0d0a6a2f9a806c3c7208a4034182813714d9411661985351435409660e85371435404ea8d8388898f30542a88f0d098d4036296853514ca283450d9303025e0c127e3c6a10d4630927c4c3c7090936d60f486ec98771a8c34f8c3a927f10441d647a58f4a24fc6da8f88958b1b443668ac4984f1a7c6134f878d1e3f1c8324f7d9432447c96c4a19943214d429b8c1a9df33be456e853513ad2b7e0638214943328542998a1894e350f453849e395c214dc4f149e193c214dc56f4f378a6e4cc2613c6a10d46309a70ac6891c292eee5db852f17753b6e19581f685e30d3437d86b110d6429c9ca86eb03ce0bc260cc5370a623062769ca650a5e294a65fc531197d3b06324921a9d5718e45aa4ea98dee38725d5cbb10a662eaa716c0d71c593a5e2d88cfe9d271b443668b329c2b1a3c2a58e1519492f5e350869f17ad253e984894e9ccb009c925865b089139463598edf2775391602a8059038d38f606b8cf89c57161ca0c839b212138763598c650dd60b141904365827604f41b24d3f878a34fa6d5c6fb219536866d0872b010b1a24348831b0236054c06b80849acb0e1c08182d4857b0af49464d55818e036c26b4c6d98da16fa69fc58707b231c2691c3d309a11d169b9874509ad16362988537198108069bf8200810b163413b80849a3b325c89f90e69a03) (ReplayFast.packedGroup 6 0x30fe25d894c8d531aa461586a5187d1aa635386a919c128ae97f8a2aa323191413c8ccf1e51463e6828171231b0f34304455f8dee07aca02855ea2bf457c447853313e1461e6ac918704f53d367dd8f4d02be375a8c4c27b12c93126296853315b5233637b9319119a31228c3cbb30711326637b8c98a30b19045b14c4981ae036462451818dee43ac3765099a132230a8bfc641150d37ee6b991109bef0b2c7764b839bf637dc5c151798a3212028b9c9ff0a6a2dfa86dc7f119d13aee83f90771d76436a4bcc979002d4036806803494a312f425c8a50a2df4c4c319516d8d660c6c8b5d1b90dd94596732839d249521eea10944684fb21ec13e515b8da21b346315141a1821baa892d303083e143a371c6890dc618b2790c29b01ae036c32e8f20879f0f3c98150ef92261bb2785c18d03ce1bb20bec6dd0ddd030e2aa817c815f261c02980c3015e11f40648fb8866700f419946fd8dce1bf4316473588921cd4785500d8c3640321c0cd31070200d2849c69721dd3fe69ce90929e3319d478c47958aee3fe20b7c16f0f2a345a87ac5790ba143be42690c710211d263a48176a1bb163c32a86b111da4d3431750d38c7e2cba3a1c3390e860cda863c6d10d9e2caa0a6c14d0685322e1d7872e8e870a340b587429477322c51d81ff14e5045e08b8d86a12734c46474a3b991628ea847c64715b93f7e6d8856708d614924a1c63f17091e964a187a51b0d3c4670b8fdf02c23c42846ca5d07c629d2844d32512264b8262fc58f18be44443195067a1a6120a830c89f0c36149a821d0431815253e2b8894ea08702cc0628190a077060c27584470a550e061c08e80a01b111c1d64ffd9c2e423c201908c9ff3191c9338c4d0c59322e0fa81f319153e1e2988cbd8a6a32f278cc69921e92b865708dbe9e17196c3774c5d8d9e1b4462e4e818882499a733ce0d1fba057c7b74e3b8c8218fc5af443f887e14aa4bbc09b012a32dc4bb4563897a158a24cc499274d38c68f18ec892f3180c5b04281850225e2708c5131c6138067fa84031fd9250e71d8161128537de202840320c12b7623e93111339240e25e84b915b902162c38084895b12b47b147a5aa56368a140c90305021e92181cda30606379a6fac64709053476878935d1a15333e4538707004d325e64b8ddc85a33fac16880e11d3132e687888f0992f40b4201903098eb43c42ee8d0a989f040ca814c4d85860a6a60cc62f0c62026c6984b9d91062e748ed4ae195c23f6224ccc190506126260cd0431cce41725f5d35d07592f1e613888e97774acc5b045e18bc217c25d9c0c701ae08525d5c0db1e092ea68e68214973b17848c34b839bea0ffc6fb4b6b820e4a52574d0871c1a101483b48f191e22ba4a348e0896c33834843840320fd2d16926935d23592c8666c81f514c12ba683383ff1c052b862028fd289af041426b4ad9857e198a567d4b727612b2e87f8f3295933c2c6e54ac787b204f49814aa593320f4c7c34a55a4861ae2526ccb90a622932515ca2b04c116362c68a54946714cc297853714c528ae1e98649299e261c02a80af019203ec228911c88af115c29b90dc942b285429b852f13e928564f8853116b5280e50185370a5e289a501cc4d0a6228924ecc6a1054614c42978a4c93a7313c29b8a2a930714c42978a50927333cc98149298d424c5a465cd5d08d1231660c8a150a5e285a43dc2c50dd521be44a847c8f8b1b347fe47a79d02333a3cec6b908d3212c426881508d11dce0978d5c8ca312e4a4b460f8dbe54922bec53314c5145635b86088933381c707860f1bd5115e502852f14111026a848e011c210f7626f8bc686ff260c50143718d62442c34a436da076251216bc53b0a290b3e27294a125c101e603c8b2300f21a8c35c82cf10961e2478c8b0e859f0b5c35186b910921e4c425878900f22c3c1b68a9321de0b3a1b6c6a30d72212c3c482d700f22c3c8ce823f06da2464097826110aa1ec442686b7065a1a5c0a8893928460f745708f9515e10db603c857d17050b5e03c8b44850f091c8ce4267826e0a1c17e407980f218e45898a7f0d7e21543d888510e2a099c1658d6f0cd2201c590426784ce2c72145c2fd02c20a2a143c28502d1099e0ff945283df08fc097826080f3099c14386b7065a0b4c31c86a30d7221543d888510e2a207c35b82d706da0b2ca5687a30cd207bc32686511f1a01e21b6c6a30d72212c3c4836d123e29f21b6c6a30d721a5c3ce89cd10f635bc89289d885af1a8c35c88550f62085c16b82cb1a663f2c0ff89f685af1a8c35c916b10950b3e351919d0e2609fc5f540798c1224241fe842b082a107c6f9905520a601e424c41ef86ba07bc1b84267859e1a8c35c88550f62212c3c486b7065a0a1c16b82670c720b2ca4b84b107ba0b4c3d185070c12161c6c9836d06aa102432483d3192e465c68e91b3049e0dfc0128b9c88131f1425c8b9d0ee62eea1eec2cb1232514c0ad81610a0e0b4c7ae88991be5099e53e86970d461ae416782d71b26214438a884b0f1221248ce8919047e04bc13083dd04ce14bc20490d11521099e462826715b1102657288cb22490b5e14386a30d7221543d882d705960db41b9835503fe054459642d7850e0b5c0a88aa485af0b3c16b8c9087bb345c0b78457150d0b5e35186b910961b3434b83cd218e)) (q (ReplayFast.packedGroup 6 0xd9427a49198b06012c35b86090dee1acc6868c650d7e193406382c510a2022438a8965150a237c5434829a3020e223e2d15123720c5a386c20f0e1a2d422c1d18d0096341435b8171079a16241e28d9707b2467c638865523a50ade359868682fb2adc2998ab08097012c0be82b714ae05442c18f3b28fe2c742998b1688c31a2c49d41af85b624320bec2b7009634140b8817d035e0ebc443846115f61afc36886b70d2e212c3c4880d22061e9c09791248e6b14cc98544618d7e2fdc2308bfc835f05c46cb834f035e278a0bec171078a16246cb8645056e012c37a87c527ca309c44386b910a21c540be91650e6a342c326865d0cb6199c10684b123f905f6322921b0a9613940be40b18d9e1b445fd404b809602c415b882912321a8ca11815111b2153c4474a19978e14cc2968b5a92330adc414804b0162508c0a886a3158a1ae4447884b0f122864981812f1232433250cc6b728e1278e1ec83c5006a13cc0bf938a91831adc195404b8d461ae44258789056e230403c89e3041e0d4435b8919025e53d40e0804b264a0caca2749e38d4623044f180b1161e43246c949e3856e230403c86b7098d230635b8a18835f16248f5417d90ea05f40d7864d1939133e1a7921a816302c452b82b710521a8c35c884d0d2e508c0a88e93178e133c5ad852d111d133e299888e81630adc4148a5713c61a8c35c88531016214438a807902a22f245948b2d099e23044d3864d0a7202c25e4c6a309ca1adc6ba812f28e213d252bc2b71052295a5e3cb6f1f2a2d72414c171079a1adc68291f10c11131e1a888290a96131a4f1c9e316052b461e68af093c71a8c4f18ad1161e01e467086b910a6202c428871516123fc43588b0c95a30adc52bc0790d6e3b6a414c20f1dde2dac41449e38d461ae40b883cd0d6e28642688d05199e24a44f18b08943334140b883cd0c1219143e24a0b8dee432a4f1c8510f9605c41d7846113c62eda230c8510e2a212c3ec8460911b18e43208a56910f190458b47c58dfe19543588e49194a4fc231ec7c5161d0ade15b888d079a05c456886a30d72212c4438a0b0dbe1b6c57891ef0d6e18f4195918714321fa2578c5fd21e52b4635f884b15f62c8c4f49117162d282e4468e47079a17043478689059a170c0b882b70d6e1a8c35c884b110e286431ec2c70d461ae442887151096508c31e8a0b0cde12ec2c289f0943310ac19592ae9417508c96c9143161d18f634b863d16fa27dc88b8b5c8c7b282c5e4863d161d221e3c486a328463be453e8919111e04bc36786cd110d278e25e840b19f60a141418ffa911b0adc4f184d1111a47d425e8ad10daa2864351915e95a31adc503d47f06563502446c6bf10960adc268869713ee2c745a78b5d0a6e18f444d84b916fa35046a58171199e44ac44649e3a846341435b86091ebe508a494c6411605221e9818af0900f161453f47b597a205b450344f98ae23f7215bc5070d6e166c195888723c6427c5b591ff058e33ec35f88510e2a19a415b86bf10a21c548ff82c7100e19a215bc6091ab23a6c81a83f920fe13e43da90772a0e38347628b61056d221e7c391ff110e1adc19591ef0df6480c49483711e6e278650a947e92531afc42887151096208c35b86091a8a403c82d8e0d050a2f1c4f189e1225224a45684f87a3fe221c88291891f0d480ea838089277e03f4307838c894f09bc253518986e2115ca3f4f87910e2c3c8a28f87058e35bc5864f878d6e1824443910523fe24b42a58e1525ca4784a2d950701b6462453e48878d6e47bc68286450c1215344434f378d9e19cc33f86cd2a2a29a22bec84d1f2a212c366863d0afa20326b0d4751f0e203264dd1291e6d24a6327892916b124b635c884d111e1f6c6b08c9b0b1a24b45264d618d2e14dc5df8d6114ce193c53451ff8c822c0c4f88585162d289e3688a26a3fb15d427786fd013947ee28a8d04a3eb04d44c5947ea3df01e48f78d0523e3333c89551eb85de47aa8f7c079231b34140b886b723191186230836123db10bc8f6412d85320cfc0968034a3db193468551eb9a0a333c3f04343a6fe0d0a8f0c6090b7d477e31c8b22a3bb1904594414f8d66053a8edc99d085a005a600cc01181601548215163a2c62a52808c0cb0182033406793c521ce476a790d21304da11fa70dd2411c352eae808869485433c8415048a5a1820a7c45280d71755476e4b288aaa3b31acc06b8c64a02308f46a1467da022147c33e51d79b2e2cc270dc6df2426386a8e8c5671381053e0a78320a39b036422551c18d6645ac19051ab8946128437743038606385a8d2c2531bd91ffe2c787fea2c70b2c5a3443d887a0372895c5890c8a1ac432a91630ffd340e54383611519204e4099484989327dc4fa894d13e50a5e14b80dc9803125470f4b318cba196c06e48878d62191432a8e4922c643c45b244cf98022ccc6708b30898f221c10786f71ae2131c2679013121a1bbc32e82d48a9f3124a6640158a9e1a24486801505b6008468148c1a16a214459688c11651300e37b951c9803300c5fe8bf7225630028d1c42f2495468630493e286e3139470a83709ebf19548cf8ccf1ebd20e634b8838a2c7009c68585fd114e458a8cfcc750c15466e31f8a8ea33317f463a5193939614d45464ce1a16a490ca56477b85961dea1e4c3c902e1) (q (ReplayFast.packedGroup 6 0xa04686864d056638ec33b867f13423be46818a810e2a270a33fce3b25b20c246668e3b0d2e19fc33989ad160519de28b828085670a040168e591c760acc33b8a151512431c5ee4677829a0a0472c82b30cee00b471d89a08cef00b471d84571c9a157e5ee8b0485673964686835f0caa0aca140c14d005a0a0471d855f13423be453f86a312421ae433b812f1195157e41f92d9069a1bdc57d8b0916061a8c85a84bb10a2214ca43871510160b1c1b083890c9a157a140c02d050238ec4a08893125a0dc450a8a811d6229fa4a0c02d1c760a04449894115022a4454389cb0da214dc6b44941912624b60168e3b13420532449c02d1c760a0441fc69715f62bf458189e7216a14dc449475185be0b84555467f911e0c2436889408cef223c3678a8a85031adc33b802d0ea2237c6138e3b058e20fc3a8867723c61bdc377832b217905360a682811a1a145c0168e3b0c9a331c34b8b0b0cfe19cc59788410f161c54666836116bd19fe0168e3b198e39bc4964517a7763434359834d278e343c8b34281805a05347e38b0b1c76331c447867f2a2a27e20a6c02d029a2c2c14093bb1cb214e41598cbf2962268c34b8b2f0a2e223a159c2e905660d7a140c02d161605344d186b70ea2288c14089d912ee226c55c49779446268c4e9897693b30dc465f49d3913611cc3c5497793a6226c5ff492d805a2cba3a8c34d214e21ac33b91cf031600bc00e803128d624aa33bc32b0ea505360a6802d161638ec34b87512776396429c8cbf165e24b428bc78b0cee0a8c28b84768ea300b4585814d0d6e0a041b88751129f141c3054281805a30ec35c884b0f120a02496ce6f165d053646f835f069a1bdc35b921b06561d4c7aa91e30d1a42f40a648df8caa3e32464c6a11f81213e2bd863b1a2920a64258849075e3dda403c1f50e771afc429880b11851266302842c86130c2478c888e873337342009008850327e448f8b1e8393201c53e41bf86a20cac1c2404b9b4e460a016c36515a21afc4258789109a012c2c389d90d6a1adc140832f03920e643f6942305a606fc87985c10dbe20a446c909311be3c3465786ff142a126448a8097003600b49df894f21fa23c44bb4499889a083424c94ef1259126635a858709ea348409793bf023e1cec16e82f90bba453c5878499219120a61b28ad10d6e434428741bf86ca2b44140804b0b0e1ad44ec86b7065e0724a1183d9078a20a44648097012a213c37a84f313c206fc2b584fa93c33a844f041c985d2072418c49d995a234146cb81710caa34fc63a91d291934e742729096912f0d3c99043ab85962a021b2c365079a05c4a1188c90756054402588970d7e264c42685bf0d66276435f884b0f12054444b8a392606323c097841505ba0bac17c873b161e10bc68b8b0c938f0f141ec939d1fb6271a1b2c6b70c1247ec46483ab02a2508c02586b30d7e225c426836507b20f147ed89c713b3236446f49c79472419464748df8d2e2864a3f48c98a0e0eac35b88df119203344c991e0925b13546a148df8096463437a86b311be033463248df878a0f641d586f5009632bc359918d1fb62324063937d1382387469491750ad606fa464c04b0d661bd48c68c648e5b0ba45c6457d81ce1cb21d5c9e3231a0a0435b86bf125a0eac2be9471094d0eae49686bf13c64634140804b0d6e0eac2bec57d138d0eae17486b30756323a2bec8510e2a212c4118697119215f446f83cd161e29c4a0793028afb214c405884d0afa3e546738c831a8e29a2496c9e3231a012c37a8caf1cb2295c46c947f13b2141c4964a578d660ba49f68e1d18d233e24f1d18d2845232646f91f5042e134453888c928fe12e469749c7a8ea1a5c35f947f138e212a46fc6cd193651fa1d5c3ab1a52237a4e3cd61149d237e1978e2e8b070d0c19042c38c5a147c378428185022b442c1804b11be0a042c19423079a0b0c1a8804b121a054437b86b31a1a4eec60891d907124504632864d0aae033416284e5158e4c0c4c98bab025e4a7416e86bf0a56212c217878910460be458786130afe2c324c9c68f22d213d241cc6f7277630448ec855685870a041e68af11072160c02586f70d6634349dd8c1123b2319416193c7094e155a41cc5070503160c02586b7050220e41a886f70d66343415f88f505aa4e1c8e78b6b13260e6407c868701aa4274287499386a22fd40a84225803a04f460540d586a20dec06a81c70276089249dccad0e1924661078351194d20e648c858705020b1c2c1804b1276508ca5f87ed1a1a300c326938705aa031469f90f30bbe129c35f88d910961e2435a8cf91a3e1a4c16e84f5025e0be422b883892330a042c1804b11bf1bdc3598d0d057e23d2140c281121a324244bd423109d20a62c38d3f07321fb2140c281009624642c386f70d6a160c49d91410fda3044a1186b7109e34fc81f84a70dbe20a2427d39d1d42264a140c04b27760a042b5838285031adc02589190dee4eec42789c70501213e427903e8503012c2c386b50b061bdc49d91410fda4eec9d783d91a7e541c01488ef027e0a04427c6df0ad60e22140c04b0b0624ec35a86f71cb23c2c686864d2906486c2ef83771156237c1408896894f129c98147ed85d6213a1ccc6b50eee0a7c86087ed01b60e6249dc6b505d24f1c8b387771eae347a1b2d1e10d1e) (ReplayFast.packedGroup 6 0x27ea14bc297033216142bd4297833215ec351818700f2183418486b9223e212c42487990f2618fc14b854d111e18c431d8a2906aa0c1c19b87a1105e1c4a31dc18700f21df41844631830e27b214bc6a30d72212c3cc86470886392414b8743145a322c837429794421e8451b41998af61a8c0c386b9061201e40cc89e7052e18fc3188531160d18c635186b910961a6440684698d9e2c1a14bc8510e2a212c40a8647196a110c724863f01f60ebc88484690a6a2fa207dc4430c8e44649b89501096203ec333864d1ece1dfc3188553052d06660c3857b00f20c244f386a30d72212c3cc863f0c763934447853117422ebc1aa8199067118ee35186b910961e6465a863b0a6a2e8c3a18bb08c7718fc64586748af72bec4f4863f0af62c6c2988b1b0d9e51fa2bdc18700f20c2465a8d8906c10b0614c892a839344649b884cb2451061e397857b06120b040e4860d10d618ec36686b728fe4ac438483af030d0b062bd81c90c761b3416086a31b1251fa160c1c90e9e15ec31d86cd05822cb47a989ea830f469437b84e512f6061c981850f0ee6014c23f84cb1fc91d3e8a281c90c7615ec36689e71ea62c22397c6a10d462c622bdc1c90c1a15ec17890a710d6309c64c84291eb24d122bdc74f039215ec36686990e5e1a8ca73472f83921b3431d947f0c1a27a458c85311b3a2c6c1d7872e8e9f45140e4860d25620ebc3a782f1214e21ac64c8f591b1d1d3e0e491450c1a4ac431d83af0d9a223c4f38531160e1cbe272854b260621d460a88cc8a9b1b3c51341c98b360724397854d282a1d3c4fe8b7d025e14d4a3f86751aba52e22a6c3090dee191c969863f0f2a110c2a68e491032309c51f4795a18e1c24a3f472f83920c2458786470dee4b4c31f8309228a1ae442588150a9a3c5439d454d89ca110c3978917075e00bc3ca859e8393166c3f081c9282a268454941c98612191c2a68cb5218e42e462b81c913951f861848b0f0c8e153465a91451c9a279c583863f14611e765bd8b1d16ce270c5b74773a072143a3a7c30516451cee34c90c710191c26384852d0a6227da384cb6f093714d44fa43b38c8e1532184c59b06110dc6018818a86130c2404f823f1ad90c261b892d9013e08fc4bb830886e3027c11f83b312ee0dc418443b38c7e027c11f922f13060c221b8c37108ad027e016809f06ba126c66383b28937027c0168709197e1d3c24d4709805a027c1ae83b39796294c1d989b0893700b404f835d14a62f2c2c28c1c86bb00b400a809f168227e424d8641005a027c1ae8cc713450d761ae809f005a1c243a78cbe8e1300b404f835d0c821c2439d86a1111e1b3c5b8874f8d66069239dc9b117a91c2652e86a1111e1b3c72c8a648abf0bbc3f0435d8abe1c24320813706b91c26016809f1615157e04f802d13f10d7604f802d060a409463e435b8dea32bc59893ec813f0d6c04f855f076627c45ae85350cea31f41d7812f26060d722afc35b16050ece0168e3a86c319d43b98c7c813f0d6c04f863f0d6606941aecb590d42274a1adc35b0a6614dc04f86b313ee069450a435b8c8619d41d7802d076a005c1ad8c7d025e141c981835d06c20ecc24dc1f90e750ece5b388c916dd0d8600a8b3b167e30fc59e435d93ee12ec624435b802a00b43218675076a005c283835b160e1b3c2af435b93ce0ebc981879d025e43a435f8de10352214c22f880b0aca2c22160c6b9256215ec41442878b1e425a0d2ce152216323a04fc1a5013e0b0435186b910961e241438b0285830b045c742438a22433a0d2c09f0c8626840d292d908ae0dc428389d8834b190c04f8675076a0c244d0802d002e069444d850713c106960168472813f2a1c321802d034a168404f853708ed027e0d2864306b6168412182490cea31f41d783b5076604bc17a835d14fe1a8c44d86b90d9e1b4409a88490f2621fc04f93030a0e2bb21aec9cf2606226c36789da86b7005454141a5802a00b40d28537139906963218a9b0cea0ed435b8a97002e226c2838806813f1a8c35c88550f62214c40588510e2a212c3c48757026607e496391310e121c141ae835b0e9e05dc0d2809f08be1f0c1b0849b0ac1278600a86b70f3a201e10b832921d234b23cecbb1100e280233ac6970f3a19d4339938293b314bc29b8643002a00b435b80170c060ed40a18a1d14ce152c9708a5f06524c9463349d3942a3f045ad49c38af20f724d1ca6d13622f9a4bbc63f12ed2626028930293072f3429b8a0e92ef19045e547e18b2e1f824a0ca33149d053e176814e8fdb164c3f6493d8b1e2622371c6db0dc524b629689829243165474048f5991e24f2465c3d31b41224e320945e88c712bc231483f86d2340233fc6b317790f4637a8ef485670bac1e8414d8aaa4e7416c4015802a00b40a68d0d1c760b1c32693490d7d053600a802d029a343433f8655056519fe016814d002a1bdc6c08d0d00de081435b86050cee2cc4159467780364042263c4a925c905f633188f5095212bc96f4015805a0534159814d002a1adc32e83510dee06fc16a820b27b50056016814d056605f40a686b70dee06fc37586ef239e478c2ab88bf002a1c32159c64b141505f635b802d029a131c37b8e3b037e1bac37786b10c0a356419589131a8a403c68c8473156605f45ee42818bda1cb20a6c02d029a)))) (q (q (ReplayFast.packedGroup 6 0x2345b39031206612345c18ba100da000420c857d205d10660318ddd21e2106481a4ba197062d9c81880df01922e3e3f184c108be2e3a5c6c0651e9d2e0e81a8b8307fa28e45c180c9206e2e345c7d2b320552e365b39031080a377407f866520452e0e1fe8b672062325c81683ff2a0e40aa1edc39d01a6112c1ed90210c1a16dc9938ff696fb36f48868ff696d71efc0b091bd1de52d7e0628ddd16be3ef25b3c1011bba04147de8b65818a2d7e0b08b5d8f7e45d47794b5989e63bca5a8cfbd1bba1efc0b091571de52d0679492d4967f1a6498a4b338de6364246ac6b31dbe41021a9c8d502a105260a4835286ab01e46468c4106aa318a42ec32f12451fe629d852d10ba3b843fc81eb298d2cbe14691a30a3513de34d8f8e88bb0e4c22e84f729a6028a594cf1d02c238a20c7d043031d15960fa85350ac92c8e00f926e962f2aac0a84afd8416037245ac251002a0d3445a4aab930a1acc5554af39c8a093a573c13d1a852b7e9e48b8495bb2e149e48b10958b473c76e4ab986a2396a4a3c34f1d82249c990894702fe0f5c55c829902a10f5e1eb817117d92ae632490652392409a4f1c6ad13c52ac62c385fb0d5a42446bd80db058a43f4780491986462462555c34d06852a6e09b81f5118d0d0e17483430e5927864f08b40952f1bfc6578f0d01b92a0e7008dca8bdb1a5411881290ba5067e162819f0bda177c18685f294e31b6c2424a6d999a07fc534d13d168122c637c806e907f22c441f81f5190d268658189a1150d0a7e0a8829e909f213c5424a5fa94a47ca52bce071c16144c6d44a5199da30c412f8af292f723544bd4a4f8c923972281c50321f9290e2448ceb10c528fe0f48cf8947317749ae40e581ca3b3a51bc23f1467465c01644898912115442f4a3183c64102516d0411322154459849ed859627b22bac5f118c215d2514ca89144f0b2c59d4a218caa1ffa50ec089010e031ca044a19956e052c5734a0fa7f23cca500c873132127f67738dc702ba3d024fdc80707ed27ce03180691c090c76137813f1fb60c72374d24d26ba1ba244ec6dd298a07140ef889c87330e64803405f827a017a4f8c6b30f8a4eea1b2c36513d70f4c4a249e984c20d9224bd02d092e40ca4f1c5fb0d9527861658a8e8aeb12ac2ba49d9879a264c2dd49d3a18a264243fc87f070d273e5288a429387330c5c149b1a49a22541fb83a50a49268e44a8883229211f24c4c6451b55260e367853b112525ee324858902e2110c8b749778d72214438a816e8f471bdc48c87a2928345f41c1493b80aa1e0248cc351056d245e27292d7197524162d48992840308ac100473d8e7a13d23b5c2570ed64b2a466c69b154d232631c8a9287870f0c1eb8fda900746bc401887090ff47a41c2484f848e2c02417c65516c920a6587824715250c6ea648b0686330c649ba831b01ae054a40cd06709a1201e1378970900300bc175916c8edb45d43b647e1826e27fa3d1cd0d182247646328ad915be0e0a0e6c2e9039a459a3d0c26f21ed1e7636d86df07191e56608855727751dfe2aa93ba8efb04f47b284f4880f45642034773827a26223a7c35119450f3e09e83ce8e874c0c09e813b1a62403239dd13710021f72389c6b31ac513e627384f88cb328cc32c405f87aa017a36ac195235d19d6175802f0d6608dc7284659928224b465e463ba7aa481c08084848c5b1acc8e844f98782134c2208bea877b191c22083bd08f90f2e0568e32801b02b41e54005801a08f40c3859b0d6e094419682d300f2141c00b860b201e416c00288b91c1a0a1475c84f906d641b2002c647270a021c5b08ae921e20f048a49003000915ee65c847c873f13cc0e34181888200d2006c23d00f2061c006939d0301003611e86b70c7e166c1288329001a182c1cf400d847a01e43238187078e54042fc86b70b3618b41a7863b0c0a163c2bd8e490caa24f435880d702f6110414c86f104ca00340e1463b847a1adc31f859b04a20ca41cfcd45201e51fc666852d073d18b611e86bf0c7e01e4316858f21ba1954358854c873f0b4ca648b3d0f462a8a0c0c64709ca2354221905f10f24bd40c08d31073e1b9c75b462d9092212c39d862d160e14b4584462d8daa1e742968b730f422caa2fcc4cb227d15362fc84150be910fe2a995128877180c56e4337827a532a184cd431c9d08f619b818706a21adc37b8a0b23f2344c11e820f188e153466d85510e1908f631d8187066e1cbc31686b1066e061c37b8d130b4e18ec397862d0d16417c344868d06a247e41058205141618dc35b8cf309ea04ec0d581b7061208fc21d81bf297e479c56c823d134a10fc01a443ba35610ec23f81b709e918b61a886f723f2344c35f884b10461adc37686eb0c9a12bc8c0893909ca04bc0d5862d1b0614aa31dc1870d6e0d4437b93da8c6311ec9b5462d961e35d4599443b81b610ec13289050ddd1696269933b053200d22bdc659087b191c99d862d06c610f22a6c20f0df60d446b88c1520250cde2cd829686131afc427884b161e2054a3985a5025e0ebc9818c0a85830b048134307923224ec0c8429784a200520ccce890b963a8a0c3c309030e01e42bd8199052e161416f86a30d321ae44258851102a1c5431f830713ea1b3c447870913e6137c421857911be27ea183c647088603ec72483af2212) (q (ReplayFast.packedGroup 6 0x12345c180df255e2474168871d055a0a9c392903720423c9405283e7205d016e08180c5018e032476a8e8701fa37745c18b672062016402d92af205624748d8929a8143014428892e10142064c00080c50252062417480e51d0e03d407b8b5081cb21dc00080a1032604a406281890682408404890291912014481981dd058e03946ee80fd1f7a06740ed8ef281cb2d9c81880512066123400086910d1a1a4c5c180df00e6018c01c8feb0f5621a4957902f08be17b481540a196ce40c4028903301be02ec743808d01ca3ef407e81031bba408c0318039014240a45208722824b049493e40e581ca40a2101c45f29aa36e2072c05120662d9c81881eb00020314072895306d6408c07f81b98f7e04940a940e580a240cc0e88b672062156c246821a81772d9c81880512066123406f80f501f203dc6ee90231f7a018c05d902906d60aac4a98ba30ebd02ee07b80f50f7d014607281b901763ef400080c501ea3a1c0288197033a3e647798ebd03b7013464f41b981ca064c028c0512056000405d8fbd04761a443468b672062037c06280ff01ea408c743804508be36e4394876320520dac1558203096a33e45c6886880a302ec7de8b8316ce40c406f81db1bba03fc07a90231d0e06e4210902d00d2122c14882c91de60104050872300a240a2164c421277d0a460ce8b588477073c81441db80e603965af80bb80021a4434680c501fa377405d902b19f201960328f4e817702ec7cc80c5018e032476a8e8701fa37740608ed920460004348868d19f23d3c0e9902905562d9c818845f1706018c332903700021a34062869119f23d3c01c883104761eac393902d205e1c7c44a85dd0af902ee06280c701923b547438b672062117c07e8ddd10621c8c3d9856b2202094c2888863205d01b66ee806582ba2d62007c4291f310006007902d00ca3a1c000806d205601a45b390310916117c81480fd1f7a03fc811808d1e8e1c8c5be903480db4904000c0651d0e2d9c818800f205a00045c180c9018e03046ee806d1f7a3b64072903501760a440ed902a852308fc06080c9018e3ef476c902316ce40c401c8b83072220c439391710f7235340fe83b90cca1a9487a931d26a508763a991108177408c7fb80bb236236f20edc41f0b6e005a072c00101820324063806d1f7a3b64811845300ca3a1c5b3903100021164817851f0cca40dc9e687d280db07ac0114065800203d407b802280a30dac7a3838312d1008e7de8b6b1bb9003e00080c9206a10542f0924c80030324000800f205a40d420a8a3907f2435487c400f96ce40c481984bb018a031c0648b672062156c7de8ed51d0e03f46ee803900c6040c811848d1706037c418872722e21c7c2be891d01760b24434853f1a9a0fac81585c50b6e107c3034001a0660004816800f1d0e01447de80fd00461064817402381fa37740118b67206212345c180df00ca13043f2872510610196081902301fa3774046806916ce40c42468b8301be0324062845308be0f9c8159021073a0a9c225860d00ca45ec8df873127be075c7a78f231f310196153839d00d20a44993821d1fee174c03280e503ae076c7cc81231e9d019638f8ddf0af90146011808d00d22d9c818848d1706037c06481d100ca01b439887e3066645ec2608ddd08a6116422f80ff205e40ac8118051206a108c1ed40658666377407f806487cf114c22f80d3073a40aa199c07303d62d920acc4f32055008e81b802310ed01fe28893f080472d9c3329030801f0004816903316ce40c407c9023001e008c3329036804740bc1ca80f71f7a03e481180f51bba01a45b3903120662e0c326802300fe40aa011c48d007e122422a8de30fce1f9401182850f721f3c15383b91026359a03fd02f01ee3ef40e880f9204603d46ee8b6720622e0c06480c700fe408415388610b8a198c81a924b083e005a03fc057205e03dc7de80f9204603d45b39031018e01fc05d92cf119e16dc5e240bb9bba4abc1998ff680ff024c0348b672062123438d8f472051003e07b8fbd03a203e4811806916ce40c42468b8301be01fc260866508a640d481b815920420a9c767800f22e202ea0acc0d31376176c8c1400f81f2408c03480df0192003c1c88731205645ec02b841f07b502ee5c18b67206203e48118665206e123406f84c108a64f3407b8fbd03a203d46ee80c9018a0f9c41d84fd0b8a3d3c4dd902112a21ff42a285110752112434a80310d66056203fc0f701ea01a45b39031091a037c3f1807f01f201965c79022800340cc00080bb205e019443bd023020603fc5af40bb96ce40c424680c501761f943928b8f204603e408180ff1d0e3ef422c887716b92e3e15590288afb4ee448e40bb97062d9c81880df0982116422a8e87205603e481182ad0af900065b390312066000474380f501f203dc6ee9023171e19940329037206a40bc05d848920552e3e6ee806316ce40c424680df0fc601fe61a8ba10f7d01965b390310cca40dc8a6903480032d9c8189033091a2e0c06f80c9011a00047a7806503b61f345c7400196ce40c4819848d01be032406380c100023ef407e8fd11bba408c031807f174730d45d0cd291f3115f681b80bb206901fe01c8b8316ce40c406f871b0fc601fc26086652772117c81b80bb205510666ee803916ce40c45c1857c8003) (ReplayFast.packedGroup 6 0x53fc37b864701ba54740228ab90c0a016c9f681bf23ce0cac0ab8d1908e6403a02dc2c515b225943b990e680a31bdc37793bb15b206fa022c04515722a5432386370dee144454780051a1a39649dd814d0c9a14e403786bf10fa07ac425885110a62a4c666881510461c544058147276a413c2b18dd2808b10fc06194ff01ba1bdca8e8ab917722ccc48c8a8f14fa191c3a88a9315222a3454494570e76142c427404395720942020c6f70dd500ee84b93e8807325943c190691c720a1480f40238dbe1b6c1c3400f911a28143c58a24801314442284007895e0372000c0072062010c0078fbd0002001c818857100123bac10a4009801e3ef400390310ae2002474380411bba00e407080010326011426c84d101b6121c24f849d0946114c816902f01460e5439187b3086a183414f93a68013001c818800f1f7a008c01d80ad001243b46ee4009800e40c401d846d205e11e4229800f1f7a008c0d68f99036e3bcc087819302ba3d3c683806500da0de481990292046124c28982ab01d6002201dc03b000e40c42688045800e40c4021c425206900ee0078fbd000e15c48184023800e40c40078fbd0002008c2b882148047484c6ee800f1f7a07840218f4e800f00ec003800f1f7a0114011876f00a23772011c0072426008c816800f1f7a07847a781e3206613f42588c970a0e2d2a028d14b0f023bcc00e815d02a63d3a022c0072426003c7de8001007608540f08f4f000e3774021c15d008500ee011902d091601a400384b1001e3ef40008193036e06b47798f99021e01146ee8c9702ba00ec7a781e100a20864032805b02ae248c27a406d93e2244a032c1d52051016e6ee80ed011e016c1bc902920461c2c15590211fd64f8c95785b72269016e000896680a3001c0078fbd037600042b986e100a2259c8154051800e003c7de81ad1f3201146ee856b206615cc2ac8051205e144c5214051801e3ef400381bb0dc201146ee80ed036e3bcc0d68f99021e064c011902d091601a43ef90210e1640a2022d213000d008e0039213000e003c7de80230087452c77940239bba008c815800f1f7a05747a781e1024a49f40188043082a40d2021c157124610141fb8d21002d008e003800f1f7a452c779815d1e9e0784092840d02ae248c8a490f92069001e02180071e9e008c036902a8087008c81580010ff5001e0218e87001e3ef400081e1236e055c0a98d291de600a40858f990336014402d850f0ad615cc8198007205e0114942405b83c2101c0ab4051804640ac20f9034808b0afc254920880870004011902b0ff612c40078fbd008a3d3c0f0804307fa325c81a839b024a0fdc0ab892321f1010e02181931d0e0004011902b0ff6377401c902300a23fdc957920f23623ba2028c04303263a1c000802320561fec6ee902323ca15f438e872502810116000802320561fec03640438002008c81587fb1bba40d4032841f001e3ef400081e1042a14240ab927d0c16182401780291a7d008e000802307fa10140448ddc80473a1c22f83af0962003c7de80410086008c066804521ad008e0078fbd2052008c6ee806301ce02340008051032636e439187b305aa473c15282bb057e1f340389021206e07640ea90331b8a3d3c7cc902f02463c7c9924051801e3ef481480231bba018c22f80e7011a000402887e50fc61f3c16a82a505760afc3e68071204240dc0ec81d5206637147a78f9901a240ba028c85f0ab22ea2022d029012e026404d8daf1f32408423f833512ad010e0208ddd1d0e01143dc80411bba3a1c021804588be1c9c4184043a046377422f80450e3e15f41db902d082a199451c9036808340d4000940a8047123c246903712e640ca007c001001e37740118f4f02b6471c77940239a52003c6ee800100464984920902b1f323bcc0ca91b9206601041fe8427082e40c424b80f10ab6080c9098e86808300040444023801e37740008080801f003c03981eb02c23bcc3df811b0cf60552007c07303d6008c81981611de61efc07486930d1a1a440208e870072016c17f82e905d640a4279902b0142010c81684971c7a2e8481981d101d2065c814903300c6014414d90211912003a021c11b02a634a40658f99032e117481783a3112a43c44b1854d1fee10dc0219020814313cc815803900e60ff49d5840521e240c491f8d29205e09bc7cc819308b9016e03981eb02c23bcc8ca87be80a30564814808d00c6000492991710f860aac16a9022808301cc0f5802302c23bcc3df80e900c606e48ca81e51f32023c81480d700a6025481981d102360bfc17482eb1fb604fc1c7819320c213cc14d902119120cd40078c510a2640bc1d1902d092e4eac387400f866a023c2a081748003030406280010d1a016c7de800f1d0e03d46ee8041032605845a88ef300a60c72020c00f01763a1a007c0512066016c7de8b672062156c2468b8301be039426087e50e4a029c0208ef300b63ef405080c50326065c00740e596ce40c422f80e5205501065b3903100a240cc02d8fbd0ab612345c180df00820674101902b01ca535405140e581422d9c81880c908a611649f8902e80b7016c77980fd1bba00040ae81251e9d016e0508051206600042098f9903ae016c072822f049d039606280c701923b54743808d01fa377401c810320462d9c81880512066))) (q (ReplayFast.packedGroup 6 0x3e120eec65500831ac402041db877e23f20ebc3510dee36041c481e315a906662c4864500420f647328171222245bc06d844882274e3c3964101a7fe4c0a042d197065e021207ac6c91e0d03766f986c91bfd02e6193800081071bd42a584fb0a12396405c8eef01ea152c0418507018a4b941b393028107020c19480b91dde044c07a888b033203740809089289d06661e880f501723bbc2a58e570cba1a2c29285ad09e905f60cc8ea68243193c5c541138a9612742518cd081eb139407a82b12216044c355869482270f4407a854b0a4a187408980830562048409f8543007903d62a586f50dde02e4777817d0a96131472b868b0a4a11ac2d68689099226c4820862d0226316c0908083254e075c162813f029a150c07a417d822602e472b8eef0a961a2c51e8524822702e477786f51cae1a2c355887503663f7c37081db0a0e0f4405c8eef0a961a2c292849d0dea044c0be41db8106191401e40b98172076c0d588750d16395a0edc54b1cae1a2c29288950d1202e472c85092396020c2b8832909e6141c0a688f112f228cc5a58c171786292c3a58c728173396405c8509010600f205cc0830a961bd405c810324021bba05cc54b01724b920eac1ad0ba902e62a580b90dea1bba05cc4a90172198c22383fb03aa041407e8509196a020c19481db005a0f84283860927c62d8454241db81060ca4283827b23422a520eac54b1c4632ac43a40b98952031c72b868b10ea197406b87f701064fcc76040839116152c37a90a72776075405c820f041203b410890890a52037482089c10dde19743458875253a0d5c00e80310896141c107808309ea28ac9b2860306ee140205cc54b0dea1bbc2a59041017204a41c141d7996a198a05cc0b91ddd075637a81d523563bba0eac6f501b2152c853820f0a5212a437741d19fda3f9c2008dca8393142c283815122b6509c5bf8b3516c614cc1708cc5025e4c0c1e68add0f1506ee2a984c6814f142c5bb81bb0a16029c5b6852d2145029e2858b11037607fc29681f503d61b3c285850703922c8426f853b130629640538e748393142c28381c9069e07440ea8b171fc1075629686cf18f6204494887f883a3141c0a8850b047e401456e41c98a5a1b3c2858811224e07240e8823f06562b7c1e681d5273603a44c985bf0856513c0979103246e30120eac6df06a217044ba899283a314b43678811224e46740e883511811074629686cf1022449c8ce8c2b180a07ec3fc41c98a16141c5a386f70f2a473c03741bb8a16141c5bf41b98fea20ca0cdc5070a160f1c0e48938814f1b3c14780a72389065e229835c83132aac1978712828f0f340a34179895612b20bad2c905d237bc09388d482b31bdca16414d89ca149c98192d72099051e2fe8c36828b03441ad4143a6e2139498180a310f10506345869309d20c62094d3bb06550496a5485bc8233162c2e0411184f64dfc960410fa28e46cc6a8410788e629fa07dcadd201d03d603c832715ba4abc1cc8ad681db08441048c030dfe0372075d195292213d2074d195292205e2073c6f702a2191496940e5931a0f4c4cc899281c3390c01640df92f60442068c4cd227d02ee350894d21f6029e258842f2239028e029811d036204fa050c25f0001026655c8a2b232e016407140818d1e16c427a40738d3e29542e8407187ca16042e7406d9c1e0a0c82e4065a526383a02dc64f05963d0a024c40f229100f603280490c7e00f402d825105a60cbc80082cb0b422bfa02dc5a114f900f6534803d05962a2402480710636019435f88510f96016c6668a69007a0b2c128806d013e2a1c272850707da182c427832f076a12e483b9087081613cc49a857102a6512a036c04900ca0014038831b0d42016c6668a69007a0b2c53e88ab0c7e1394283806d09ea1524305884f065e04bc9df8ebb1aea2ba444190fd225a2a02038c0650d421afc426884900b63334534803d059629f445580490c7e412c36784df1f2a42e44d0853108ee141c305884f065e01b483b859d221e2a0414a8d13069e191c2b78a9d0af501b600283af09de0f541e0814325622a44143882880b729a401e82cb009218fc032904b1512016c522831a80b71af44288715109621243508559059629f431f805b150e14cc1b0405b8c7e01b40a192b100b62a4432a882880db29f41d7859d00da464c7bb8353150101b631f806d1f1e03ec540405b82864ac45488e53105100f601e80490e7e2c1201ec05b07fa0194024863f0d42521c416848f0d72212c82582d3065e416c69c86050856107c20a85c51be6414c82a89f3007a16741c883e90f821f243908ee9048e090446b8701028a138c7ae88431a5204647d2405b85a6182c02d406d9b2620a2024c9e105a60124302805b865e416a024c9e100b60b4c2e2832f20b6182c20f8415084a0ff4829905520b201241c881fd07761f0202dc9e104a20b4c02d406585a609448b18add00b70cbc80040438086282a028c6f717c60b52021c4e50085011613d86b127d1010e0219121015610fc022810708fe148c82086470dee13ec02840458086082c75740438dee53fc061843f0c8e0d4406e951d008a016c82089910d5619341628ad90d0e010c03286c9007101968e3921300ca07142918ec308fd01968e3921321ce3c840e280211235016e021843f0186) (q (ReplayFast.packedGroup 6 0x1e241ea8ca103aa191c3f9808f012602f46fa80532606001647d88810a62146a001c08b0f120e840ea8647000600cc01884e709a611042ca83c1075a0c2423e85eb0822268a001c08b0f120e8440a81d5011a0cfc3418073053200141308013075e024400182f50b46241a048c08b03aa01cc14c80131a86023c049812308e23b4417a8f96800b022c0ea83a100e60a6401a82df011e024c09d811d023602448a5876f000a3e449228f30800b075407b862b1466047c35980048123022c0ea8299006a04740f3836901ee1adc047808d1ce639b4314862b065a39dc638811f12120c4c243407385be1a0c07b81d50116096c048834b11c204746988035146601cc002409183aa022c047809301223e8c933811d1a610d2e0ea808b08e205c40028073006a04741a54005800a03da12dc2df0d0603dc045826104b6118c238801300e60016002894a88c7024c0488fff05ea3bf212dc08d01223a1417a800280e703dc0ea808b005e157c2cb87ed0b4a096c484864d00e50cfe0f380f70f120da435b82f9025e098401e41238116075414c803508e2123419f812323f2118c14384930d12160a249c1d50dc61a52246c1e7011e024c7d693dd02fe35f40da446383ce0da407b86b706590e8634982dd05f204bc87b831f1f050dae0478093133626cc11dc52f0a3507560ea80f712164c14412884d0d7d07560ea890901ee0244677890a83ab06b442588230fe61e6407b81e706d201e4359808f012602440ea89bf06d60ba496e86390c9a186423186f10d020e844d941d581ee079c1b4807903aa0ba46908489047611e417486b3124e494414e86dd064200bc8dc84fa847703dc0f3836900f20ba469084dd0fe6023c049823b0a72148428e88fa847703dc0f3836900f2208c3ab86151ec219340a8808f25ba2c3c451823b137911e61749321112e0d2c36e89c909f5075607b81e706d201e435b84791a420cbc07b81e706d201e44918df903a912262c386b301b6198413990b11e9617f42f8447981ee079c1b480790d6e0bb423c8df91ba2035c7e6447981ee079c1b486b7065e07560f38369011e02340488f9f1d1607540518fc51df6484c0b08dea88c706b4425882301ee079c1b480790d66024c04884e5191e34842bb89bf0c7218621d0c5390a39079e07b81e70d7d034e049808d01223a940698e8e86d724bc30b896083cf239c0f380f7047a212c1d089071046024404986390c3215dc07b8a370f120dac46e43a1921603dc11e890711ba1624519884b0f1208fc1b5d19d11ad09fe0ee918c83cf239c42581e711ae212c3cc861711c62aac48541e7904626ac96e41ad8d7e03de23c88e711ae03dc047808d03e604dc0d0875b0f5e514c45440f7910203dc48741a78c7e22847898cc509ba36b207bc4790a1203dc0d686f31666079c4d78809034d079e07b8b330de6079c29681a683cf265c29781a7834e4f920dad06b1fae0dac82b41ad81ee060c0a8903b069e022c35586f30dc218842728463191d03de82081b5035a023c04881e711c209fc7c580f71d5a099213fc091011e3e84047809105a63e741b588e683cf1bcc35591410c5226420dac1ad04a641020d6c4890de61aac0478093012226440d68fa31f6223b48a08c4d218626dc7cd822d1b9e0e847cb8f911f4e09fc1b588bc835b264482084890de6024c04881b5036206b40f386e121863bf47e4876d02b63d6a244c6f30d56024c04680911d1a39cc8a090411322260486189b71d6d121e73485cb112a39c223cc4790a12243a0bec909090e02340488e8f137605f2243c093011a3a9223cc901121e235c23c81a70a6614d4440848710561e6c30b88f31666238a243c6df11e62ae435d8907260a242a23cc6f721962204047917711c61d5411d4475847a11ce2cd846b8d6e00f2231c77d1f05117e33394d10ab91176323847d090a02b40c044598b3600f221fceff1eba05746f942039ab6080a073c0e7041e530203bc753180901d603b807515090eee1dd8b08886f21ec4fe4187865a085c7ee8a3b030e28d221ad0e504b10dc64958371068d060604d8180885318bc720863288470bdc584441f8f42114220cccc505c22cd2209c32b0d0d103e3f08b10800f078c003440b999a07d423b4407881e491a1f6c0c723750f7636783dc87d70d4437c921887d312f42b2406780ce13fa1f3c56d09ad0f968e7942c87c311d426843db9ab20e121e8c80721f90efe34c88cc8777440c59643b78f4202ba1dac5dd248e46b21d1d48915090e6612f8c1a872b12ec2998d351e5e20f2026c04d08590e467dd8fc304fe3f3a1c7cf3d1b820574771436780fa2bb21b0d18b16590d7658f823d16490d4e63281590dd6031c1488214866b24844954213837a48a20eac1d5035a084a199c6d510e10ca634b84bb040619cca43431da24e455202dc63900b5086e893884d25ce0bda0bac21b1159044636e86af069e44ec55792c902ea272408843198b122632168c00b12a907560ef81d480e31a9403842c98e0e2d02161c6a121f50aee2c98b26856324f433e42ad984e1aa2005c657001504b67c1812c854f0ff484742a5931e232a14fc68b05850a6e34486fc8523083c231428f9556324a142caab19290906324803c847704dc3ac421ba28e2ac2101c4bb0e6907f657b8c3883f722bc59641e582ba) (ReplayFast.packedGroup 6 0x9cc1e6858729e616ec15e86df222a416c9cc82b722c509ce2c385fd03b653cc45b83cd0859076e0a385fd007e076c71391232106104484385ef0b0e103420b85bb20ee1b6c22a89e315c64f8c4f882d283b700fc2fe85870d6a17d44ca8e9d04e60aa420881da85530fbc2c385fd0bea389c3228d971a16049401d861b219d076e2fe90870b0e17d47139123081a17f48418e270b0e16ec83b87770db611544dc89e319a500fe1f2803f0c9a161c2fe8e2729e6076c1e68c6d284612c474a41db8bfa161c15d8e270d6a19146cb84a5024a076c1598e6308922f1201fc5fd07ca19342c38e2707e20fbc2f784110002421c1fe859b05fe103420b85bb186e41dc7068637089600fc841839308aa1afc1dc88510f761ef438a91530e420aa433443e58b0e048c2fe8e2707fa166c35a908b0bea265445b83f107de10447069087091e103461b90770eee112c01f89b90fa2420a1edc0270c150f5e78181611bfd0eb683b8f0f20fd0e86320869b0a6626b218ec5310f2e1fc40b68b2f25a1024e2998811063a024a1cfd2190c0d0e5e008899086e31b24714436b86460bd2136cb0704da2a2a1a5c3fd1b9213447c242c185aa0b02136c509048e166c00a807d07fa0dac1a5911504a2402c1368dcc86971b241a5436b802a12f45b7434b84a240747658dd6868b177c3e243379e562614303432984460f9218dc08504c1039e32094f081631a347728d730d621bdc33186ef068a269200ac2db16ee00545838b4d167a02c45b882d51516039c7138b73234e35bc425885110aa2dd43c487790f620384a298309847e0a2a073cb5b005a1904194823f05462dbc88f882d0dea3d2458d40b1802a0b6c22c4015960e0b6c5a6830912da2ddc18d80e70a0e005455c8336802b005411f834b223e1e443d3888701621b621a5d18b223e2fea19fc34d1312243410791d5004a2bca073cb7706360cdc19580e6866f2c6c2c289f486370c4c5bb8b2b2776304437b831b0f2a43ac71680cb03d2473c1c4806f0dbe548c8ec858901c2444495c9147238608047288e651bde0f0c27a431b85461ae44258789231608fc01680e102463ee446d4313820a2c5c28b430996ee2dc431f831b0b410bd637986ab0dda20044e987c485b7142c5a642d5a7ce2cf2160c4bd03fe40548fb87af0dae3cba12dc02d07ae2a94519423b950a3ccc4ce421383e2041a0eac605149e18220e4c5531afe1bba0ddcb091bb6108a0d6c6b30d560caa083c6ab0d660cac08381ad01061bdc35886b307b60e1c1c281030d561a2434586e105aa478c32482bf1aaa2ecc0dd8015228e16e42da83fb0e8a143a0ddcb890376451c2da83fb1dad06ee32286490392112c6c281ba8393008487381c9078a16fa0e4cb890c8a19240008609082a07247ba94eb00c906ee5c486450c920fec2258ed716c616cc65b4107820e1bdc35886b307b60e1c35586050f0a3462083c1ad0dee1ac435986ab0d3a1a340dd94dd219618dc0ea823d172e2ffc08388ae83ab2e2461e8abb1736249460241bb835a1bdc35886b307b600041c283870d5606ec61e8abb1736091c3028251201d06ee041810303d61bdc35986b1047a0754612904510ce14e437792e103760afc71141e78142052c55483f513c906b637b81ad070a0e1c08182d5057e15ac37741d599e22bd412f8c32835b1bdc0d683850a721bbc15f8d6483872e2452881fd0a76063a0d6c6ab03aa2a5435886b30d561bdc1ed800103aa0e1c0f581ad0386097c59241d58dee0e1c0f586b10d660f6c0d681c3000208f40ea825f03ce303c4338c2f24321e9a0f3c6f7070e07ac35886b307b606b40e181d50002097c58e41d58dee0e1c35886b303d606b411e8a8d181e219c57792190a9d070e35886ab17122dec6078b72835b0f6c5b480011512097c58c418f98560284575417da3162fe40508ac28247293c01640d786a2035c0bd942d0382070c1cb9366820b1acc37d834d15560ba45ca8bf481ef06340c5801d06e1034e0fa8d2b0e6502f610783510df61a2c349950d017a007c26a829d1dca118205ec4e9041e0d4427894f50382063c16d8158812712ec3208171075e0e2c8f6939081232ecc725408f9dee023622b863c8117132428484f107a6159c32484cd098a36c4109808b01ca0534219408b8c920f4c24180590c12451c9388059133204ec0d991b312c61b1c2ed802680e71b7c23d839e800703dc001884b00e5000e00181ac80e71ae435088f68007235c3cc86170006238a002c6b30d29000e3f9878900060014039823f05fa0bdc09786852606023c04988f3047623ea039c005000603dc42687f30f121a5c016809f194201cc1b588f311d623ea039c34f03aa022c9818183207604f409d8f83069200d2002c00301ee21343ec8697012602341d78005005a241c47986431f2a119447d853301062402002c3af0f120754045823f00ba0bdc8ce82dd1aee241c1e288dd000a02dc02fc34f058100162db83cd078a024c04680d31d4a3a6c878899502fa0c4c74b4003800600141e98250800b1e24001823f05fa04bc17b86852606001487b81d50c8e022c1a7825101ca0b0402a83cb066e04146d884251031000e0ea864703ce1e241b48003003e00741ea8ca100e6110c002834f27ca117409e80ad00be36c444e40058fe6023c049800480e7))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac1a686f7158900e615f8388802301046488011047a30ec00b80df0d2e1ae4428884d103e00e40338a7514ca29743ee8bbf14ee0ecc5294067992200e40208011047a30ec35c884b069a037c34b86f7052e0ecc49b94b1101a14c45b840398d6e037c008823d008230ec35c835d10921fac42580170072299452e908d09be3b4a01cc7890072247c00740398f12247c0e4401b801e0dfa008c6b70a1e01040f680110056006c12b93870ced004602086f70d661ba46578d0d182207b400b86b700720b640088ad9057e03e407f82970c8e0a9c8bc897906ea4d9201cc29703da094402086f70d661ba406f835f195e1afc42887151a1a19349dd80170d6e0da467b856b07121b7c70d843b15063ff427784f307ae03bc0e786750072045c6268b2902c2466c33380691be212cc45d404183da005c06f86b119221bfc02086bf277634344c2828f10965054452881500ce1b7c0358a97052e09440cd87ed087202a43b780f90f420f4463891db0aee179c1d784f30b3e259408b81c9026e277a035c0670dbe010435f88510e2a2614a0a8d0d0c9a00ac00d80950136095c04f8f710901019e37b80412776019c060938724220e22033c0670082324465786ff180607b437b80ed052e054c1c4819b00d61e941e884f323b5019e0208c910dfe07b400b86f7005200740188d57152e03b404390fd013e0e240cd80f923b62a0c2798061022e05846b540419922300c06f80410caa0ee41a68c151b76154403343b981be08f40208655296250541dc86b711360d721dcc0df047a505450d86a30d72212c3c481c9217e04dc4fc41c98d2e2f7c5068f731749066e60186b10a3215449ca40df8772108c06f8297039214e404186b70d7e212c3c4819b282a24e409783bb09b611dc17e887d1419066e041819b0a1d0ee606f82970086020c279844a8393108c37b81c90772115406284ed01be0a5a22ac89f0dee4e54377868b01862cc21dcc6f70dda072406f868b25ea0ee20e4c0df0dee072422a864b219511560e486f721960724272852508de010a0e4c423277608f406f8a23010650542728525085e115432681c91806309c35c888f109613844118b810c25115637b86ee83931bdc0e4444b8d6e24e20e4c4fb0dda198c34581c888930f1c23f41858aaa061460f44239cfa22141a686b70dee041c21186eb06560ba414083428847041c343441f9252462c8ee4417999e18243588a20881b19045e943fb9c7e447c8ef40df81061adc37b83fb005a28cc1e98ab904c2207406f864913d61a242878425090a48a40638c6487f7020c37b83fb069a4b4c2dc8645260605443b343fb8d6e10341fd9302881b139420b80c315720d4435b840d09e630dc96b86f722ea32ec8a386b3059e0cac94e87711ccd105e96b9270881b4b5c37b85b50b6e432c938930287f7020ca3843f595f20284620436186c22c221f9cb9b04be2aa20dac431036905b60fa816d1005080e1018abe87df1b0448b436586ca2414519439385be1a8c88f823f005a337c130437f8d9e49720a7c14f11a90a1633c82f717ad04661e2811884e329f453f89cb15120bec546412380b232ea01fc1252365003e31f8b0a8017003c2c38a33024600fc00785870d6a0ba434a8c8f1466122423c91b5259e0af400588df0caa0cf47758f04844b508c5e941238b0e1ad4174869507de12249678478822736c4478400f801e161c35a86bf10961e24519823f02260bdc17e82dd025e323c09182711455048e35f884b0f1208fc8c591dd0449044e13881231332044a138c03f0b0e28cc35a864518be43c44174113807e003c35f884b0f12161c519823f0d6a1adc09183d3228e245c95c811317da00d46d2827107a6192435a8917228e261c0558587131a13d452f911d173a4d5425184d91b560e4a091c03f001e1afc42587890b0e28cc11f918b0d6a1adc142812306d23cb417e867907560df4169832f258a3bb2142cc8f138e044a091c6bf10961e240078587146608fc8c591dd109a048c6d292b91801048e34b835118863e5462241138d260b7482884f4807f003c2c386b50d7e212c3c486b71c4e048ca91863702260a1401f869305d63034127403faa461b7c2c3803f1c4e1ad46478d2109d23004197813d07e90a16091823f23160bdc16e8c8f044b280c5e941138d6a00fc73c82e915560d34089400f8b0e0dfc0a38b0f0d9a28cc71395230dbe508c11f86b50d7e214c40588510e2a212c34b83f3122e0fd402a850716124edc1428ff11b1a089400743f5a572451c9cc824f1fb609c472843f39cf200fa1bfc6bf10a21c541fa8d0d130a19345878e3f0cce0fec58483f3173212f43508ab906fe364a1fdc9851c7e1afc42887151a1a193433482c70cce12c460885871466020c48691470c7a114488e845687eb0fd435f88510e2a0fec5848b0315fe34d453e43fb87ea237c71f8b0315fe29f43288b0087eb266432483d307ea237c65780830dfe3c347608a970a324ad4068841e87eb161c51986b516122c1405d8917160d0fc61be95070b810fbe32a86450b0e0ba414f8d2087cb1ae434f86a116d10ee6128809e87274e641e98a2b065e2fb47f142bd8c92536a033c18b24fe03da001c00300cd0aee001911a8567000c38142a980061cda139c0030e09076e0019160807f2b442fe81db007e) (q (ReplayFast.packedGroup 6 0x42dc148888517660f4402286f7069a1aac37093951eaa1b241a994190c9500e62858dd5019a410401c856b0d56004437b80d50b4e319451886ab018e50fc34340d5982234346d987a2819b41042b58039146207ac1bd83230d922644500864d019a25945469099150d033635589171bd1023e4818a848073410435586f70dd6300c01c807704ea00cc0228981002215ac518865f059e155a03bcf2b0bbe343201cc03906460c5c8ac91b8807315ac51886ab00222644a5584d71bb22b5439c81d70072142c36486ab0a0617dca0c8076807328c46ec8ad501fa1aac00886f7222a21644f185dd002e23c4469803880ef164401cc56b22020b3c253893506ad004637b80110d6219543754011802200e403b808f001e02f612880fa811f00e4008860480ef00e40088605007201dc686832a80ef196c01c832b27760f9c01c832b2776078c1bd801104a219dc03b8211166101de01c8011001e2b74135901c8073004437b86ab146200e40e68daf155e4e547aa94ab14021bac39c8b3120c615ac36480fd122609444b2850b002e493411d890309e63c9c037c1e51c6900e600880390a160cda01cc99114621aac00885a710e61ce4598821101fa082c01c86c904a201ae4b28270807300449d49114802301ac4c88011007201ac5188d970d561ce48eb820b0c8a16241f886f70dc20ddc88a836b044646441f792af04e101ae008850f007300e4063810300d63434013899106560874802406b8b121914035860120821aac6588f17178901ae01c820b002201ac37380110072082c0359101122e463a035c00f17124eec8c8832b00cf063c00081fd07e627fc17d8b24807300446cb81eb001e1bdc01c865b0cba475c71180071462081468893bb0dda2e24979919106561a2c00081fd07e6149c8c2869b18ba070c770403980221bdc01c86ef1f7e1554a1f40399a16009c6b982651bda37ec80240119b2e162432281eb001e020c6d5821106b6464400883fd0a1a00545c4832b031e00040f383f3143e04dc62788c700ed0046104821123ae365c1ad80830c8a1bdc37586ef145a0a6c20b94f8801f037c0078039157200440338649103a28cc4f483d3076d019e008800f00722ae4020d2b9238628aa008c00f0072004435b8d9703ba0104686865d07924ae49ba8e510d260f0c09184f48083010401c83b30022037c37b8329216d0106007804104fd012e36786228083003c020858903ba00e40088231003e192455c86b70dee47e44c683d30c12038c21294911c360caca27893b0909010601c800f03ba365c2c486b7008226346a180550c12109415e4041801e162400892bb0d2900e6008800f01be1bdc016803900d60104322858922de1c64025823105423992020c03900d6169c020800f005a004406f806f06a2083c90d8e45017a08c4033406f801e508c06f803911b201ac016823f00de1cbc447406f88ae447c462406b801e002c6088039005a004406f86f700d631940cc810e80d734349dd80cd058a451c95c8edf0d264b347ed404181be00e4007802d1bf6451c73288d900821964a11947e8083037c007802d007237ec00886f706a24e640358041056d01ae007802d27320d4400886b70825019e5058d430b7216bc27a811f216500e60088f5506262302008c06700de003c01c802d00221ac406f835113120cfc7228c99035e4f3a033c00f007200b48a3800f007200b400886b30d621a3434580df0d6e141c96680d500ce399464c8609031a055c345802d0a0e08fc344808f025e53ec27a85b9196601aa033c00f007200b406f86f7294608b4626864500cd03568d98ee480df003c01c802d0022083c03785b90d1649cc27a40a984de533a037c0110d6608240ab800f007200b410782110d621a2495c92230a0e01ae35b832b0c1204947b78e0d027e05747844039801e00443588689157200e41e986490d6e16ec2e0893b04ba182201cc6b30022003c3248ab90d621a2435b80390b761704304825d0656250201cc3d3001d004600786b10022037c8c6914700d637ec73292b900721a2c35b850f259a40e2035c00f00221ac434686f7069a34948c692b9158a084a01cc00f0dee004432290ca80231acc34e8689001e004401c888f146e0fea008c689001e037c0088a33025e08fc77b8f1515724eda01cc0df29710046358868b001e037c37b89e909ea0f4c2dc90cb0cb1003e37b800f06a200e410283870022230201cc297002208f401c800f00d6037ca5883510d6e1bdc037868b0d3a1b8431b888f18ee4da4182812f19e613d2037c00f0dee004401c806b02a2169c03787390d6e06fa037c00f01be0d4401c806b02a24f3c03781c1032204ac3188a0a80df04bc008823d0072003c03580df29620d4437b893728fe31dc182936880d7003c1a886f723f20a5a034c6ed095e1baa033c29b0ddd00e635b800f1db60046007835101be1bdc3598c1127763434008820f121a041401c829706a2473c0288e7f015646a411a40119a1a1acc00780df0dee282c0088b17218601061118d0d06a21bdc9cd806f239e0b6407c80d48023003c359835101be1bdc1118386801f004428386bf10961e24426804101be0ff400a869700ce0dfc00790d3153611dc8c54067999a0d82020c34d0022037c45a886b008203dc0c5802f053a141c6b94041916a) (ReplayFast.packedGroup 6 0x3e6478801681672d6c07d807b07d6058a00cc015002e03ec03d813f06a21be479581cd06461d3c0b285c502c6486400c84d121962a742d985b511e20fdc44a83f90066008406d80c923c609dc05992af196e2b6a00cc3510df2486400c80f90e19059603d80fb027e3cac19186f9039a0d440b192190bf633045f08c590c821a6c3688203108e339207cc0f9060d04fe09f8b3c82c703ec1368b70827f04d407d836905b60b045b741358a1203ee0b2803d026a059416a8b7702ca01e45ba8d6f01f504d65bb813f026a01ec12d823f1636447c583413f82ca00f209acb770d7e21543d888510ef2212c3c4816505aa00f459e8b071516514c09f813515160a2c583413f96ee1afc42a87b102ca2cf4a2988510ef2212c3c48309005904d611f816e802b0ff400a40938656024a099c03305323992052c4b9002d01ee00a817516ee04fc0b98137054601ec05281f321420dbc77686b90b0a545ca8a823f0556212c42982e305ca065c3ab87890e2e099c0b1824d03b206848ae8176814b0a8c09a8c7f214208fc04f881d14660f4c3248c810b1225dc641407b854604fc0b98137026a1afc6ba884b10a620543ab878928e61c5c099895d047e09240cb807b03e62cf203dc74102d2058c03d818b04e60ec436b81a9034602940e987490e45062e393874d106206840e9817682e705d45f2813f026a2ebc0f982a3026a2ebc6fb8aa2827f276c0c5817514d60a8c35c884b141204fc005817314c9062e0ba83fd026a299c4fd8a5b07c61824197907e827f282409f818a82eb14240ba418b826a11aa0bfc95b04c105d65b7817502fe126c4fa81f916ee005425e8135208214e42b0880f0f620b541b9417f826a2cf20bac709002a1afc429880b026a2cf45b7904913e904d609a816482e7091c6af416f80160f2209ac13500ef0c8c4f8807706d5059e097872a826b04d40b2c00f16ed04fe1c98a16826b14242858017027e04d4285801702ca2e4c50b81f5026e2ad456783e882cb052c285801702ca282455181f500fa059c3a3880f07d1059617d89f4827f142c00b8bd11842335452d891f03ea04dc3c7871727622b9209acb0914c630b409b891f02961e3c38b836702c9040e32482e9112e133c4a394812366040c0a8413185a6458c1938e90822318244c640a1914e346a02dca8f1c262a4a025c1310575005e025850900b6005c050804b02220dac6374017822202840b7804b002e205c45685fb0b0e397c4b5805d29f213bc84b41118222012c00b8a85059640543d68715027e264409a8a7a827f016c5a94135809617ec4c786411691044602580a112fa016c65486af02de005c72f88ad02130f641e28fdb1d2d028602580170d5605bc0508e5f0eea26443eb85fb1a1238aa050cb4b0212012c379805b02de31bc6098ca901420b9c9f28c4a821304245a5816f14160282084c04b002e05bc0ba40a180b62f046098ca905f6291a02dc0a1166e044441a87a902e6012c00b813f150a0b2c050805b02de04d4169945302fe07aca5a899111de3aac32685890cda12c41f88d33202a27bc5a7810906b504460b9813f150a0b2c050805b0b8a04d43c482d302fe203475580170b122c0402586f302de1b848cb8111047e53620bfc04b1a6e1b2469d4173950a0b2c02d8173026a012c5a48641296905ce0258a850d362edc1ca8509161104fe58a80a1009617145428a0104be0c9400040a18096005c35586f30b8a05bc505836b21de0284364813f13d60526939872a827f005c0b7804b196600e43d284f31646209c2e140a18b8a012c1b58a01150a028458a405b82de012c02d931b06a2052202dc04b00b61abc0b9813f12fd05ce00b804b0106245c5a7817304c214cc5a44149827e1d7202dcb15150a05bc02586ab002e1bcc37083a3166e016c4488b55207a05fc0a489d482ff012c355898b034a1f6a0b7c0170c922d24580804b02de04d428483a1169d05bea46804a827f1424025408197322c22025cb57027e05fc00b8b57027e143c580804b01621acc65780830dea1afc12d800b109608fc77b878905ee04bc16e808119f23872025cb57027e143c36b86970162020c35f87db002a002c42588510c920f4c0258a470e2a05bc524417f8d2e04d47558de4827f005c2c4813f16022d5c35f884b0f12213434b86b3146608fc17b82dd191e002c5a68bbf0c1205fa09fcb570b1228cc11f813f162905fe4c68b48827f447c580412b8c120392092c00f08d5047e53e8aff1a7a279a08bcb0d15f6097c53e403f8c8a162435b918d0c1200fa087d0f114dd041e40686d30d9a2f4c587410585de0d22081c0ad0c8e05ec0bf8183012e0d3c02e83cb1c8a120c22d835916620d8c21e8691055d03fe32284ce81f7002c5b940f78d7e212c3c4802d047e107c5e940ef8d2e20345e98e4c81db2e445d68b9f0f6a0ce206ad11f110e2f4a066c7eb0f260b7c1ee814b0616172428240b1801e01e2003c00702b1024e00394c08023190404940079b5e0d3437b80b10106083c1088011272a1bac4328006802302c410780110422344437b868d1dca3494041818b005e4844a4f86ee816300440a88d11069a1bdc43f8bb321fe004401c80b1110a041c3758c6506560ba414040b1869a1bdc05882228073142c3558039272a07347aa856b06f62644a558a310022))) (q (ReplayFast.packedGroup 6 0x2c4a2080a70d362c42006c043009e141c01983c701e6540487b800d00be0542006c3c709ea1a4c87b80f30bf20d3c00680ad2996130c4c381c502f6388c85d821880670f1c027850701e65404021813b027a00cc573803502a211041de8d31127d00ce09e83c701e60d3c0198055130e0a6419a4055869e06c4082815080a702c40078052809f0014283804f0162003c1e380eb065a085c02a876f289e2c8c01e882702e1015600280b10c8e003c1e38f8900a7109461b8186809f013c02980050122389c8c8832b00ce2e22029c04f008600141e387a1012226643248a2b130e014c0518f831a4a0cb451d82171a565104053405180860132027c0430d32166c026c943014d010e00283c7273a4c0c27290890a0e04bc02680431c4e24cc0588e83009e01440408f8300a602841968a3b042e015479c8bdb02962e6a050c04d0a0e4e744358185234a300c7d9844881232fc461e8cf519ba0bec53c4081878e4c0c021804f00a22c8c0268e27007a3b94601829c80ab0cb451d82171a5a0202028c4e5078e4c0c9ce83cf02761734436404f809a010c713800501621ac449983c7260604bc272939d009e0f3c09d80c311d200d4436823705ba1534326866115aa3ecc2fc80ab0dbe11fc2178c2901621e343c388210f2601448278b8480a302c46718c41225e104c1aa404f809a0014058915b0086389c74183c7260604bc2838b11009e45cc7a8404f980a28bc91b4043808601361e381428087010c212804d057a1812026c3c72606028c9708043000a0f1c98185070c0a13949ce804d132606f48cb92190dca048a026c0b117120cac29c8b2304f200040fe83f50d9a51048a580d313fd010e27283c72606010c909804f085a2254026404f89ca0f1c981846d009b028c29540438a0e0014844939d078e0cac0218649057a0214072804f029a02447334043800a0cac05880bc800b010c002850b0079010e002850b065e010a002c50b009a412c00280a1001e250a002c00509964e7402a84e5000a1094026850b099619d412886b301be34340288a95218a3b0a02acd0d0efe2b52026c005078e021402692d700aa10942194085878e10944a2404d849e4ae4175822b1ca1010e00284250549004e5ed8a6115363152002c0050a16004c713803d078e4c0c09791190a0e139406f80431a1a145c32689b5085e01345878bf125f239aa026d15b282a45cc20c401380260f1c00291190a164c0c9ce804d0c92046415e8a4f010a014c0598993220e3aa2026c0050a16181401e83c72606446435980431a1a1e842cc8ec70099004e00286b3122d001607d8005078e004c4cc8e2711a2114406d80d900f202bc9ba81131bde13d2089d2b909e21acc4b140af8c9226641e38a4f04c2264c05740fb802603563248f348027142c0098d0d0079004e2858013000a141c41c8e27282a412c050c00f014d004e050801300a61acc197803d0636389c0a08cba814300141e384f50d161a3c349824111e9004e15e803c800b0f1c3238f8908fa484c050800509ea004c21682b11129004e1e3800509ea1a2c323850b00262aac20a882f078e001427a86471f12142c009950108fa110405984e90d1e191c0ea82011ca100163238f892426028428583c708fa00140138d1b04aa1262002c6471f120f1ca80847d0882189405984f10009004e05083c70c8e11f47c4801309ea014c06a8c190c5e046c19794f681ab11041e386472a0202cc3128004802713c43238f89078e540406a8055002608ac42e40d58d1e293c01e40a181aa03ec1e384f50d16142c323847d0c5618a47c49213155646d44768a4f0a9a028424c40fb878e13d428586472a023e2407d8013007a015413040fb8466217206ac3c70c8e11f431595011f121104909805309e2142c14380a1085a46d40ea40b38d2612447ed40a997b604dc53040a1878e104443740818d362dfc8b98b4713fe203498f8805081101e68ba815309d213d2027c4271f110106050837d001e049402780810152028435b832d008200741ec805902aa01e42b8944e8083020409280b10c8a013c30881250142010405885890c8a020405986b7065a044c6cb85890c8a03542db822d1a8603ec0ab812d243503ee00b80d912622eea06ac013260608b421440b3809e49cc05040818082013c050823f1efa1344050823f0d6e03544948081140d022e24f83d08083013c05081250d6e01041e98c370c120f4c61b832b002e466428788f1011615c4075944e80f3049435b801700f20c9c0598c36809f0494058804f13123242027c6b7009e143a059c0b311e1013e09280b101f6028402783c507b2093c09280a10c8a16241168113810610a2027c125016219142c480fb01421adc61b804f003e00bc019822d045e18241ed84290bb63fe2027c125016230dc05986b7065a19142c48d9701f6028400b8743026a1a2c2738d430852013c01f8a6f02260d3c626413581424b3412740fb824a1adc0958125016203948cc8125003223fa059d1991a390286092802d103a14544f5407ba59a489a00cc6450592028200ac13f02c602cc00a8017096e059407d8453026a134401c807b06a200640748a9d086e13cc0b48e090d9238d20b4c15f15c21b247fa416581f602cc2298015026a134403d8351003203a400b8f6b0d920d2a0b1c13516dd) (q (ReplayFast.packedGroup 6 0x2c090410180162e2207dc00b15b903de005917281df002c8c240ed8016458a073c00b04d503860058bee81bf002c4cf40d380162f6a066c00b16c5030e0058bce817b002c52c40bb801627fa058c00b176902be0058b7e814f002c5a340a180162442038c00b1669012e0058b248083002c5b6403f80162c4201bc00b152900d600582951bfa2e12016c00b171500ae00594408037002c4e08eb319c5003e2728014801700ac35b800f00161acc00d803d0c8a162451980c3228e46cc48b84288037003c35b803d0016006c053802b01862b1c0cc400b801e006c053802b0d6e0104016800b079e066401e400b805a1adc00783270082002c015803d0c8a162407083cd232208fc8a391b30002045c0808428803700fc1fe80af0056029c1a7800f0016006c35b8697007a0b4c6cb86450b1203fc07083cd13b208040509147257202cc1f28d29065e19fc00a8133085200d421284150856214442489590002309c367882715e646d401b8c0d103e045c21f93f909ba0a7c513809f05060ea408a864d00e235e47018627009500fe01580a7001e002c35b8041007a00fc44b40af814e0d3c01681250fde040a012c8a7004a09e2053c00b00561adc007803d0c8a16248c68201015a02bc1c980a70dae221c0c480f6814f002c01586b7001e00f48c6823f003602bc10d88370b1202b40538bd2815f002c58686b70016003c01e802b0b1202b4494918d00361a5c8d3885110aa213438a87b1014e047c4088b09010611a2056c0050221029e50a84e5259a46cc013864d0cd227b416585371671027e1658b42811b0b2c589400b811a002c35b829700790236002800b00561adc30582d08017002c0208147005500b6002804080570494053802d013e08fc01580b10d66245c00a80ad011a02c400586bf10961e24142801510a2207c2838017015e14bc5268ccb0fba1632057c0150d9e508c89c40ad961224b411240a7818602c204fc6b7015a027a016c0b1014e096c016881d273a0d92053c6b3001e1adc005832f0282013e9668cba8057003c35b803d01621afc42686b30d2e030c0169423122e029a00dc6b70d2e006c2ac802b024a02bc0a880bb002e013c35f88c9005a3be4425823f020d02ee057801b0d7e214c40588510e2a1564015815101621acc46484bd2326117a057c1250056006c34b8589015e003c02086bf05d21acc05d884d191e45fc05340af824a03842c486450056006c34b8147000a45fc10080af0d7e0ba4359884d191e029a057c125001e1adc1938a7f00020e4c08b40a1830602ca015c1250142006c01580bd002e1afc42588530f12202c05789d10a6a003c8248abc817b0284015801b000a0f3401686bf047e212c4298ef702021e243f9880b002a462c4e88333158500ae050801b005600b411f86bf10961e248c58ac10a661032015c6b7000a00aa050c0a1017a001402080c3801e02ea05eca9f15321b4400d80e7154102860508aa6815b192400283d306d9006e0568125001e006c05dc0050c921adc1e9903f0c76005c00589a30c120cbc1d6401b817a1afc426869700362c2405d8a9e8037006c04f823f0d7e212c3c4813705f902f600d86bf109a1a5c4ee80bd0176275a05ec01b139a049405686b70c9200141e9903f001608fc30481671ded006e35b801b001e00f205dcbbf0019006e546801b017600b411f917f01061afc4258789109a1a5c00a80ef1f2a43248c58ac081772a34056805f869e017a059c34f092a444a00dc0ad0d6e001400d40afa31608fc0bf802c815b003c2358a7f072629f2055d3030029029e1bf80148143003c23940918a4a0052042c6f527d90206970801480cf191c0a2405fa4361bd4990867f0eee187c9f6405589de425c1954053802e3bc44ce40518d36216a026d07520e2144c7d440438d36301a019c0170c0e1ba44ce402b8082006e005812a80270014095400d81060052002c50b0056004c0028e27055a1ae442587990f121924283801b001a010c00a83c7001e02c4029832d02e2464423e823f085e06ec16180ed02fa2da2015c125002700ac7138b89000a0ab40218015001a006c2838033002629cc61c8cd9123e137c0668786802700ac0218015001a006c283803327860014009853b009a10bc46884b1084a02142ae872b047e4d64402404d8372098c0fa8a1e80672c245088ba702da2f6a00dc507078e006c27a868f0066465c072800501d60cac2158e271aa6000411f82ad001a010c00a8ab905a610fc8b18a29022e02ec0fd4033878e006c27a84dd001a010c00a80050056003c23a80b11f8e191c35c884b1092214c3f98793101600cc16b8c7918a614f46124033965a321466b88b3186500ae82580508037003402a8647141600141968033005604bc0218015009a11d400d8e2706ca464411f80011dee045a00dc6971f8e1ae4425884d0f120eec85f801a809b010c02f904b0099017e2788055078e191c2fc8a0b006604f4002832d01d6010c71380e502e246448738425045a08c40008f89004e070c0db86e71ed9015600280430162017c55c832705a6458ca208d3700a9017e002804300cd00ce09e813b078e010c002803300be3e242418425030210cc033d04b01623a0c02a405f8086001431b86490c8e412c02ac0b1014d00ce006813d027602541c08043000a) (ReplayFast.packedGroup 6 0x3b2011c069215100562ff86ad0a121b2400a8e310706438405f8f62802b008c00a8038807713c40d58107012100562ff86c90bf6050c00a80f921e2008c23f914b21ee04fa00ac023018217fc2fd81430d92142435684f309de01445d9821521fe484406581df03c20f4400a8259026e0e74004807f0b1e0c7c35d825121b200ec0b440518bfe1ab4028813514723d8a028c35109e617fc2fd85090d92050c01186f9219601440e28d2904a2096402b80bd1b99015e0b98ccc80a311ec01c40238d921be4011835100ad008e01184f3018217fc2fd81430d921ab412580510bae043c959405184a20454694876508ee0252011c5ff0bf6050c36486f90d5a03e451c85e30bae03e401190cb0ffe01441e8810f81b203fe67c944e80a303e4878847d09e209bc969924701fe051402840c18bfe17ec0a186c90a121be406480c109e603e41e88351021d030606285ff0bf6050c36486ad028e030408a8cf902a6055c2ec9158818317fc36485fb0286051c0ae86f90a121b2408786df06f213bc35680c70bf601ec1a885ff0182050c0a681690bb200ec1ea803882d34abc18b827082bb0f0401c410f8192031406380c110fe043c1c3414d818a01dc0ab4147819244cc07c4145820e0136026817514ad050e36485090df23b2c9098dd5277e022478d822906fa021c3ce80c501920e3400e90cb03e213d43b2800f13ee11dc8548fb68283041c09bca5702ee41f47d5851320f104ae0c28e0c80a301440b241299f0a13cc793806f02b643947fa41059f6a42b428990aa81ff047432991cd263103de0b989dc81e73fcc7f785131f2502e68398e0902f641ea059c1731d3d009e006852f0c9a009c00180b302023dfc0ee8539005a10c417082f90f0e436c02040278c9a009c016864f1f1a0402013c45301de0034297864d05c21a6c19886d11a1619140138041048623b404284df02560ab4080832d0b8e0002059c64d0c9e00b4013828d08a603bc0068989017614bc19d40a18d66284a02fc0f7161101469948014806b00c4444816901010096052866e8037026c0b240198db6191c01a401381e6004c1a78019019a3b0401e4019804a0404229803701e6029c00980a105961904169805f007e00f41938d39003205ac0a2852f00a21fc437a80ff0dfe1ac400d951d041a05b40da401985960d3c05980b900321ddc1a340b98fd24abc2fe871121c6029482c405f85d203cc0128101002600fc01e869b1a42137400680ff0c2a39540164025804a012c02f8012804b171401b80f305fe097c01280b881e7050445f801382a20284082801101e6004a082c10501e60042082c0af0a5a04a40a88aab0096039ca09804080270d3c0a2800f0efa0d3c0a28013020a2b4c70f4129815e004407980cd0a660544073803f0d3618dc09b86cf238a14ec020410f840a2bf2009c143029a0592008c129069e486c0a88a0b002233f43588e490caa004c0a3810e8027002c2178151026e1b3c057852d167e1fc4857804080230d3c90d8151141604dc3678129020200fc057804b0a5a0b7c3538011034e002a008c0af0d36004c00880cc826f0d3ca378145001e0594082877d029a409a094c34f2436054449381291c92094c19e4129869e1acc1a1410783164202078c11d0601037e001800b020203ec122803e817b05dc80440a980fa373204ad0091b9a05dc8054061818604dc05e405780461b82001c00303ee041a001c0030422083c90880568007000c02bc5090251015671b8e111b6d000e284850706d215642b38055237234a448981e9005e00a4018831500f2491ca83805702c201840018e2880c3182c69f860880070584188812f1c6a36dc7888de701e2122c0ca81cb000648b202bd507147e015c7fa8fed02ee372a02bc5a90c15015637d812f0ace141c02a84f50d161a4c2ba8057086e01841c7817502fe370a030c16102b636640bf8d9a80af1bec283812f00aa13d4349868b0aea14242b38eb500c2015c0ad8f7b1f0a05fc7c0406186fa182c307838880af3fd47f3817f1fd901562839507025e141c9248567086e1e9402a85090df615a486540558a1204bc28387a50152029402b806102ba370c0b781010c1613bc2c392fd07b2037c02a40619b1605dc79f40578a1204bc05485070f4a05840ad80611b36353c0b7809500ae04040c7858700a9063e284894e80ab533c02a41078a12041a0c6cf6b02b63f620c5d0850a263eba0c4c6ad0b0e17cc67f4187879a348a0c2c177210d060e0f190a8830312848544155801e02420a4c65b02aa052491c401787be005a0bfc3ff002d05f625f801682f7100400b41778806005a0bac405002d01f603e801682e712f400b416f87c6005a0b6c511089905a6288844e82cf14440c840158a4e00520b2c52b0029058e221801482ab111400a414d888e00520a4c553002905160c18014828713ac00a41419556352209fc5ff076904f62ca84f881af081406b413b8a12081a00cc019232104d61cd84068267142459941318d9e1fe201dc03b057104b64e1801682571ac4417412583ba0bc207bc4bb0185020e07b8083002a14c405d41218c9205242e140fda42602249df80fd023f031439e41198d923f5208bc1d1002d04562798f1b289d044e11b827c8017002c5c24111801604c2054c00b0151041e005840e8207)))) (q (q (ReplayFast.packedGroup 6 0x1a3c2df86cf00560efc8cd80130816009c666402b8722102c009d017203a05fc80d40078006001c3619114800f000c284850b00363cac9d08007069a0ddc015808b09a2048408b82510816004a01bc8f909a100ae025804701b243c42558155253200fa003c0030036142c003804721e20f44255815501b200ac01f80f109e9001e001801b0a16142456580030a16142498d8007006e3b240ac403780063cac07585090a16006c87f849f022e00dc26840138026375a01bc0030a12006c87f864904a2102c7a6400780061424285801b0df2001c87f80371c620e2201bc0030036001c06c850b005613d498c804721e212ac01f81548057000c00d80d90a161be4273800f1eb200ac92391db2432014a015c00317e600fa003c0031e56142c02580030a16006c1e8850926361be477584d1159619245c3811704a2102c0158181001e02ac0b2811d000d00ae001850b0a12006c77583d12532055402a867102f6406a00dc0030a16142437c8351003600ac79580370d862a7401c80d901ae3bac025c503008f00f4021c041213500f601e8e2102fe38a2020d0a502f638d201cc003007239ec02083971161010600180410a160d4401b8a9d0d8600ac795801b0a121be401991db02f2140c0ee81508083000c5058e7b006e1b0c015801b06a2142437c8645132616fc0a88e45197613c423081c08073000c2858351006e2a74361802b1e56006c28486f904160a4c20e86ed00722d1486f80e523b500fe02a867102ea041201ec17502ee425201bc003222a00ae00183510a16142437c801500560e7c268402b8006142c1a88a9d0df21b2400a801b01f243c41fc924d07ee05544b8802b23c60e32015c0030a1603e487881ab009a00ea013c52d0165006e00183512636000c27984ef06a2142c28486f900563cac01b86c30036009c2c392190c8a38ac0c4938b02a21a5411b826905e5009e001801b06a213cc48a8027083a01ca013c003003600dc361802b1e5613cc27783510a1624d44d4864b0b1e4e2c34a85f305e643c41cd9003068218d200dc0030a1614241f08003004e0d4437c83890036486401c401b800600f401b86c309de00ac79582cd004e0d44074850b0a1201ec4af801a804f00dc279835106f6009a00dd149003604a40b98a18807b000c01b86c309de00ac795850b22920d4454e80e909e6142437c803d24321914a5586eb00722b64458403d92b20b3401e803f0472379c6c38da3060638d470b876b021a308c24581d9056a375c0be81db008e087c00b82b2807f256401e8de71b0e368c1818e351c2e37c40868c230916076415a817d0552076c8a9816f138900f61b88002806f000c285802b274645241a88509153a0f84016c12b20fd00ae00180150a161eda013c1c700e604e2012c0030d5a17ec4f18e2b0f3d006e7c081771f09004e80d817b202d002e0d58216800b1424001c00b014e00140014011812e006a006c07d1be50016002850f001a004431b80ef0056009400980050632237c30440258026001418c83d302e2002c076860905a6105c31d8655025a3d8477581808023000c01386cf0016004c002864907a60044041803f261a1c54012881d01da0b4c31d866f096204b2012c0250025009e01380710a5a020c0098003007e2de411f918b0f1a1e1c40f87930026000c4cc83d30c92001402080af01a222cc0258a9700ce0404016857f0d4a05bc08185ce804f1b3c038803f00060b840098cc503de1e2a00cd0f102a9004e01e800b8032000c00280270086002c01b82950026143a021c6b10b0e026201bc037004e00b4005803f1c4a01c2013c1dd0033006400180258c9202b400283d30d1e1a24027903e8033181407d8251006e00fc080800b0af2000c00287c7025e43dc1fb901b02de0102008c0190021004e00186f525a6049432480de8007000c02040078ca60592001c03f0026009400380030ab21b44198869b004e04bc25d898311262afc055853902c2056c2878421083602049528d9e804f001c009808301de3d42012c083000e03bc06180611ea1004e0668027106a010c0018533004a0d4400386d101de014434d8f51025e004c1d785330976230c4a4846680a3000c01286f70ab203bc02f88c3134e07ac29c866a80872014013c0ef000614cc00384f7007d0096001800701de03342998027004a000c06680430d36260c0204043804a000c06680d30a76269a012c003019a003c012842f012214e40218805134d010e0078025085e024429c8003019a14cc00380ef09ee02c40708e18804b000c0668533000e03bc0128027900a203c27b87b10162038480a4025897614cc368802507160ebc055812f25de3d4405840258d364bbc0584013826202aa001c003015e001c01686d1001a00fc34d80cd086214bc73087f11036349c08086b1008233a429c89c08007004c01f80af000e000c881878711be037c4c4800d000e02ec18e84df0081004e01f80af007a003400386d101de029c066852f004e010c01b400780e2033400383130125001e009800700a200dc16983271a7203bc0418d370db21ec44208715007a009402b8111007e020c0259237014e02ec0ce837280af1dbc05a93af016e031c578827b255d014601f8037010603bc05380bb00a2003404286cf0c9a010a028c0af01ce1dea003c2c7000e) (q (ReplayFast.packedGroup 6 0x360008051008d001e0118072800300b40008067014e01cc1a2807080030214000400389a201ac32381630029000602480050002003401f8057000a000c584800d156e00fc029802514323dbc0268d91165a33340038f78801b0004012802b001a01ac045400d800a000c1288ccd0151000e0028049000600bc1658173002e38c445c800c805f00140248173002e38c401f8003004a22e404b81ff1f9600bc0268d9107561f5453f402f9172001404b8e6680070014001804900be05cc00b8e3100fa22e40468df280070094024803b0006052c03e8d950057490407e4003809200040318005007e05cc02b80171172025ca2784f100f601fc80c40018092001400184d1002e00c4048800080070014012802f000600dc0168075016a012c04892af007216dc01580168073012c00392af1be616dc0ba9052806f2c2455b805300ea026459680071ef208fc5bc4003800a00bc0168075012202d402580d500064abc2db802b29fa03e2015c06b00c23bac00d86ed09b200dc0638c650302058a001c0030122012c04e88e51565000e025802d00ea00140178029000605bc03280ad02ee05ec00b81870055000e01680051ed238140b9801700363ccc0af80028063029401f817307323322017c02f2426490401280310ed2047ca054031800a484c012802f01264904027868b09e900be02493be804b00140178025000a01740248045018e032413d83f9013e13cc01880f9007238c404092af27c601642d5806901c50116012800500ba513c02e804904de13cc05783f701f200e471884d9094601140404025800a017402480b7004a00bca27826f09e621140188ecd23c64abc040803900da36fa018c02f00ba012413784f3108a43f407c80391c624abc040402f80ba01249ea93bf0112490404388b9004e0314064801d0042005c1808765006211fc0178a7123f2002205bc049143a001404f80af80922c8c2798275018e036c1e884d901f1027e002805d289d015e2c38057131901d6303802c80db48fc0ba801680cb027c5484045815e000403680650b96505a01fc08f09a2005a018c173139d002e00b804900aa00c400281ad008a4efc02884f309e2010c878803f061e01d40b2800b002501d600b804900aa01149df81ad0062014427984f1008600fc002806b061e01cc0118095002500fe878932b0be21a5492380cf01b2055447480f1007d010618685e88063005c022804900a2010492683f726224efc01883a707360e9402a83f900ea055406c8167007d010600b93bf00a20104279909a816b19243034007800e4d2a001c11900050236003808c813f001c04f40b3800e29b2058c14f000502be003883e815b037400140a785ea000a04ec0071451026e0038eac813304cc0014097800e283a04aca310005024e003889c81232804001408b93c6000a042cf450005020e09d80028103001c75f407f800e29a203bd1ad000501d6964800280e7410400140719322000a035c6f3000501a6360800280cf1abc00140638d5a000a030c6ab0005017e0038aac80bb001c10b40578bf6000a02ac0070649014e0038acc80a31b24001404f8d96000a026c6c50005012e00382d2808b000c07a8f268077001c59d402f8dbe1212005c007001500b688a800280532d140014017808a012400b8259005243c427980b88053000c284800700963f6400b804504b2085c9fc84f1007606ac0c18164802f001c001804b1fb207840228e09009201d403e806302a61e140178029003a00c4085812705da1abc34a8509042e4fe475682890326409c87e8ed520b241ec0168e99120a1dac04e900b208e483c54482210e4e005c139404b80920114704816118d63c1c279811b01f246e48788d29020e0202024c50b00050116001850b008a4efc04380891e0e00740628153031901166ea842b210d00e600181170d920464564817b1fa5006692480188057001c00182d30d92414a013d507277e02aa00fc5470ec1006ea558002802b052401b40138006215c63586c91c6a057c7c2400780060054003850b0026541c36486c3064613cc277801b0a121be460190ef008a00ac00f950700d50056001800709de004c361802b0df20c8c0898027002900ae02e8cba804f000c00380130d861be419190ef0a16541c36484f3003f0dec3d240158006004c191850b000e541c364801b0a1201aa009c013000600549d140138006001c009801b0a1614240c38acb0c0e09447ee840b201d004e001800709de142ca83801f0d82005402486070b520f141ec869500263f6c04b809b002237640a040138006001c2859507003e005430385b70d8213cc2778509059a009c95780131519009e001850b000e541c00f86c1002a181c2d487b709e6473c1bc80fe803f000c003850b274645240164013800605cc84380f500261e14489889910ae05847f44013800603d421a818c800f000c28580070026050c001801f000e004c886850b277e183a00fc003000e004c11486c90df20e12009c0030a16004c00380150d821b2400d85090df22d1403b80f921de2b2ca2740138006001c00a86c90036142c284826f07ee004c07c8e310705004e001850b000e005400d826f07ee1b242848acb01f1001e0018f2b0036142c2848007277e021c45c80891d6a3754113837d0156007c063827509ea) (ReplayFast.packedGroup 4 0x2249df808700560314064801d0042020418090a90012007c07b80f280170004011800f009200140338025001a00a401690fd2506001c0058095011e004a005c00521ee04bc0058173151900b632f84ab00ed00960078049000a019c7758006804700042799241001e0144033800700d6019c04a8db50f49003e00080230006003c024802700a201ac00d807100e6193429c8025015600b492690f107a243f42f28165010606cc05186e1253a451c2df8637000201440028f4d005e004c23f808e805f00142588667107a02cca158ccc805b01c400d8005002e00f4021943507da198a012c00100e2006c0078049004e014400284f30032005ca1a866301361e92011c0010006003c0358067062234a41878db502ca470403c842f006a0ebc1e980710c9a016a001c00100a200140338049004a191c1688bd9134604f400184ef07aa005c7ed80a1016201c419080070c4a34a40b24007800a01ac003400380020094024805105a2008c002806b23f2386c03380331dd6000c0c08072804b00040128049000a023c268800b004601440358067005a00cc037831112dd00b6000804900a2375401580811fe900960008049000a023c268802300a201ac033893522d604a2011c00100a2019c61b8d051b2e042200bc001033e01c200ac0550001))) (q (ReplayFast.packedGroup 2 0x424065800700210016024800500ce0024775800d000e02aa006c001000a0fb4718800300a2019c278800d02463b0a006c00100ce0ae4020801680130004004800300a2019c0068029005a43f42f8830d228e002e02589648013019c0138089018a001a001c00100a200140018049001e002c9098dd51172) (q (ReplayFast.packedGroup 1 0x14920800300a2012427780070032005c005400780020014277804900124904001805100ce006c0388007246a067c8e789648013001403384ef00f6) (ReplayFast.packedGroup 0 0xa80010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37851 : (runProg 6 (evenMask 217) (s37851,get4 s37851 0) p37851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h52 h56 h64 h76 h84 h86 h90 h95 h106 h107 h108 h110 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3757,(R Z7512 u28 28),(R u1 Z3 1)⟩,⟨Z778,(R Z4939 u90 90),Z778,Z778⟩,⟨Z1822,Z5426,Z1822,Z1822⟩,⟨Z2706,(R (R Z6839 u28 28) u95 95),Z2706,Z2706⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4055 u22 22) u86 86),(R Z7754 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z973,(R (R (R Z5059 u22 22) u84 84) u86 86),Z973,Z973⟩,⟨(R Z1974 u110 110),Z5627,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2945 57),Z6939,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4227 u22 22) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1355,(R (R (R Z5196 u22 22) u86 86) u90 90),Z1355,Z1355⟩,⟨(R Z2210 u44 44),(R Z5991 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,Z7123,Z3319,Z3319⟩⟩,⟨⟨Z632,Z4490,Z632,Z632⟩,⟨Z1652,(R (R Z5298 u22 22) u86 86),Z1652,Z1652⟩,⟨(R u57 Z2521 57),Z6742,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,(R Z7276 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3801,(R Z7568 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4966,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1859 108),(R Z5473 u107 107),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2751,(R Z6861 u52 52),Z2751,Z2751⟩⟩,⟨⟨(R Z268 u22 22),Z4096,Z7820,(R Z268 u22 22)⟩,⟨(R Z1074 u86 86),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u71 Z2012 71),Z5680,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z7017,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4270 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1393 u95 95),(R (R Z5217 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2334,Z6213,Z2334,Z2334⟩,⟨Z3359,Z7160,Z3359,Z3359⟩⟩,⟨⟨(R Z673 u30 30),(R Z4590 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1695 65),(R Z5332 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2582 u52 52),Z6761,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3610,(R Z7334 u95 95),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R Z7625 u52 52),(R u1 Z40 1)⟩,⟨Z868,Z4994,Z868,Z868⟩,⟨Z1903,Z5504,Z1903,Z1903⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6887,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4143 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5104 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z5727,Z2052,Z2052⟩,⟨(R u108 Z3105 108),(R Z7051 u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z493,(R Z4334 u107 107),Z493,Z493⟩,⟨Z1490,(R (R Z5241 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2412,(R Z6551 u28 28),Z2412,Z2412⟩,⟨Z3430,Z7197,Z3430,Z3430⟩⟩,⟨⟨(R Z701 u110 110),Z4686,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1743 106),(R Z5358 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2611 u122 122),Z6785,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3644,Z7420,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7705,Z88⟩,⟨Z932,(R Z5027 u107 107),Z932,Z932⟩,⟨Z1945,Z5573,Z1945,Z1945⟩,⟨(R u127 Z2869 127),Z6910,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4198 u22 22) u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5144 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),(R Z5809 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7073 u95 95),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4399,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1576 u63 63),(R (R Z5264 u22 22) u86 86),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2478 u64 64),Z6723,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3470,Z7241,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z736 71),(R Z4916 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1771,(R Z5392 u90 90),Z1771,Z1771⟩,⟨Z2647,Z6811,Z2647,Z2647⟩,⟨Z3679,Z7461,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R Z7524 u28 28),(R u1 Z11 1)⟩,⟨Z794,(R Z4944 u90 90),Z794,Z794⟩,⟨(R (R Z1843 u44 44) u52 52),Z5441,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6843 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4062,(R (R Z7766 u28 28) u52 52),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R (R Z5064 u22 22) u84 84) u86 86) u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z5634,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z6969 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R (R Z4235 u22 22) u86 86),Z386,Z386⟩,⟨(R Z1364 u28 28),(R (R (R Z5201 u22 22) u86 86) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6031,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3323,(R (R Z7135 u28 28) u52 52),Z3323,Z3323⟩⟩,⟨⟨Z646,Z4499,Z646,Z646⟩,⟨(R Z1656 u95 95),(R (R Z5305 u22 22) u86 86),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u121 Z2538 121),Z6748,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z7294,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R (R Z7588 u28 28) u95 95),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),Z4972,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1863,(R Z5477 u107 107),Z1863,Z1863⟩,⟨Z2761,(R Z6867 u52 52),Z2761,Z2761⟩⟩,⟨⟨Z286,(R (R (R Z4123 u22 22) u84 84) u86 86),Z7834,Z286⟩,⟨(R u7 Z1135 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5688,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z7037,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4284 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5224 u22 22) u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6275,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3376,(R Z7170 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z678 u30 30),(R Z4602 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1703 65),(R Z5340 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,(R Z6769 u28 28),Z2589,Z2589⟩,⟨Z3615,(R Z7354 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R (R Z7650 u28 28) u52 52),(R u1 Z45 1)⟩,⟨Z884,Z4998,Z884,Z884⟩,⟨Z1919,Z5526,Z1919,Z1919⟩,⟨(R u126 Z2815 126),(R Z6891 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4158 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1189 56),(R Z5116 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2067,Z5733,Z2067,Z2067⟩,⟨(R u108 Z3117 108),Z7057,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u12 Z500 12),Z4346,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1498 u125 125),(R (R Z5247 u22 22) u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,Z6653,Z2429,Z2429⟩,⟨Z3441,Z7208,Z3441,Z3441⟩⟩,⟨⟨Z705,Z4715,Z705,Z705⟩,⟨Z1750,(R Z5366 u90 90),Z1750,Z1750⟩,⟨Z2629,Z6790,Z2629,Z2629⟩,⟨Z3651,Z7428,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R Z7732 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,Z5032,Z941,Z941⟩,⟨Z1951,Z5590,Z1951,Z1951⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6919,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4205 u22 22) u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R (R Z5159 u84 84) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5821,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7079,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4423,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1606,(R (R (R Z5280 u22 22) u86 86) u107 107),Z1606,Z1606⟩,⟨(R u108 Z2486 108),Z6728,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3489,(R Z7250 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4922 u22 22) u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5398 u90 90),Z1788,Z1788⟩,⟨Z2655,Z6818,Z2655,Z2655⟩,⟨Z3696,Z7469,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3767,(R Z7530 u28 28),(R u1 Z15 1)⟩,⟨Z804,(R Z4950 u90 90),Z804,Z804⟩,⟨(R u108 Z1849 108),Z5448,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2738,(R Z6849 u95 95),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4073,Z7798,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u22 22),(R (R (R Z5068 u22 22) u84 84) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1990 7),Z5656,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z6982 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4248 u22 22) u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,(R (R (R Z5206 u22 22) u86 86) u90 90),Z1375,Z1375⟩,⟨Z2295,Z6107,Z2295,Z2295⟩,⟨Z3328,(R (R Z7143 u52 52) u95 95),Z3328,Z3328⟩⟩,⟨⟨Z651,Z4523,Z651,Z651⟩,⟨(R u1 Z1663 1),(R (R Z5318 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6752,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z7301,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R Z7592 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4979,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z5486,Z1879,Z1879⟩,⟨(R Z2769 u125 125),(R Z6872 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z295,(R Z4130 u84 84),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5091 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z5694,Z2030,Z2030⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7041,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4294 u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1447,(R (R Z5230 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u62 Z2358 62),(R Z6395 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,Z7182,Z3384,Z3384⟩⟩,⟨⟨Z683,Z4624,Z683,Z683⟩,⟨Z1715,(R Z5345 u90 90),Z1715,Z1715⟩,⟨Z2596,Z6773,Z2596,Z2596⟩,⟨Z3619,(R Z7364 u95 95),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R (R Z7688 u28 28) u95 95),(R u65 Z65 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z5005,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1923,(R Z5551 u107 107),Z1923,Z1923⟩,⟨(R u56 Z2829 56),Z6895,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4176 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5127 u84 84),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z2077 u120 120),Z5743,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7062,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),Z4362,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1542 126),(R (R Z5252 u22 22) u86 86),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2437 127),Z6715,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3447,Z7219,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),(R Z4907 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R (R Z5382 u90 90) u107 107),Z1754,Z1754⟩,⟨(R Z2635 u52 52),Z6799,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3665,(R (R Z7444 u28 28) u95 95),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R Z7742 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z5038,Z958,Z958⟩,⟨Z1957,Z5594,Z1957,Z1957⟩,⟨(R u57 Z2934 57),Z6925,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4210 u22 22) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5168 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5838,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z7096,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z620,Z4450,Z620,Z620⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5286 u22 22) u86 86),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2498 108),Z6733,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3500,(R Z7258 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4926 u22 22) u86 86),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1797,(R Z5406 u90 90),Z1797,Z1797⟩,⟨Z2659,(R Z6827 u52 52),Z2659,Z2659⟩,⟨Z3733,(R Z7477 u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,Z7547,(R u65 Z19 65)⟩,⟨(R Z809 u76 76),Z4959,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1854,Z5456,Z1854,Z1854⟩,⟨Z2744,Z6856,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4086 u107 107),Z7809,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,(R (R Z5074 u84 84) u90 90),Z1067,Z1067⟩,⟨(R u7 Z1996 7),Z5661,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4260 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1389 u95 95),(R (R (R Z5213 u22 22) u86 86) u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2319,Z6173,Z2319,Z2319⟩,⟨Z3339,Z7153,Z3339,Z3339⟩⟩,⟨⟨Z656,Z4528,Z656,Z656⟩,⟨(R u1 Z1675 1),(R Z5323 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2556,Z6756,Z2556,Z2556⟩,⟨Z3591,(R Z7322 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,Z7605,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4987,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z5492,Z1898,Z1898⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6883 u52 52),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4136 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5096 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2042 56),(R Z5717 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7045,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z454 12),Z4318,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1470 u30 30),(R (R Z5236 u22 22) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,(R Z6495 u28 28),Z2401,Z2401⟩,⟨Z3390,(R Z7192 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z690,Z4642,Z690,Z690⟩,⟨Z1735,(R (R Z5354 u90 90) u107 107),Z1735,Z1735⟩,⟨Z2605,Z6779,Z2605,Z2605⟩,⟨Z3635,Z7404,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R Z7692 u28 28),(R u65 Z69 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z5010,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1928,Z5561,Z1928,Z1928⟩,⟨Z2864,Z6900,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4192 u22 22) u86 86) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5139 u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),(R Z5800 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7068,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4386 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1556,(R (R (R Z5259 u22 22) u86 86) u107 107),Z1556,Z1556⟩,⟨Z2454,Z6719,Z2454,Z2454⟩,⟨Z3454,Z7231,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4912 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1758 106),(R (R Z5386 u90 90) u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2643,Z6806,Z2643,Z2643⟩,⟨Z3672,(R Z7448 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3967,(R Z7748 u28 28),(R u12 Z158 12)⟩,⟨(R Z967 u84 84),Z5045,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1966,(R Z5619 u107 107),Z1966,Z1966⟩,⟨(R u57 Z2941 57),Z6932,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4220 u22 22) u86 86) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5188 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2204,Z5858,Z2204,Z2204⟩,⟨(R u126 Z3303 126),Z7107,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z626,(R Z4478 u107 107),Z626,Z626⟩,⟨Z1646,(R (R Z5292 u22 22) u86 86),Z1646,Z1646⟩,⟨(R u57 Z2509 57),(R Z6738 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,Z7269,Z3512,Z3512⟩⟩,⟨⟨Z774,(R (R Z4931 u22 22) u86 86),Z774,Z774⟩,⟨(R Z1816 u107 107),(R Z5422 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z6833,Z2665,Z2665⟩,⟨Z3739,Z7494,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,Z7515,(R u1 Z4 1)⟩,⟨Z782,(R Z4940 u90 90),Z782,Z782⟩,⟨Z1825,Z5427,Z1825,Z1825⟩,⟨(R Z2713 u120 120),(R Z6840 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4056 u22 22) u86 86),(R (R Z7757 u28 28) u52 52),(R Z189 u76 76)⟩,⟨Z976,(R (R (R Z5060 u22 22) u84 84) u86 86),Z976,Z976⟩,⟨(R Z1975 u110 110),Z5628,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),(R Z6944 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4228 u22 22) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R (R Z5197 u22 22) u86 86) u90 90),Z1358,Z1358⟩,⟨(R Z2212 u44 44),(R Z6021 u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,(R Z7126 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z635,Z4491,Z635,Z635⟩,⟨(R Z1653 u95 95),(R (R Z5299 u22 22) u86 86),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u57 Z2524 57),Z6743,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3545,Z7278,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z821 1),Z4967,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1860,(R Z5474 u107 107),Z1860,Z1860⟩,⟨Z2755,Z6863,Z2755,Z2755⟩⟩,⟨⟨Z269,Z4107,Z7824,Z269⟩,⟨Z1075,(R (R Z5080 u84 84) u90 90),Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z5681,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z7020 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4278 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R (R Z5218 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2336,(R Z6227 u52 52),Z2336,Z2336⟩,⟨Z3372,(R Z7161 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R Z675 u30 30),(R Z4594 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1698 65),(R Z5333 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2584 u52 52),(R Z6762 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3611,Z7337,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R Z7633 u28 28),(R u1 Z41 1)⟩,⟨Z873,Z4995,Z873,Z873⟩,⟨Z1905,Z5510,Z1905,Z1905⟩,⟨(R u62 Z2789 62),Z6888,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4144 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R Z5106 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z5728,Z2057,Z2057⟩,⟨(R u108 Z3107 108),Z7054,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u12 Z496 12),Z4338,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5242 u22 22) u86 86),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2423,(R Z6559 u28 28),Z2423,Z2423⟩,⟨Z3433,Z7199,Z3433,Z3433⟩⟩,⟨⟨(R Z702 u110 110),Z4687,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1744,(R Z5361 u90 90),Z1744,Z1744⟩,⟨(R Z2612 u122 122),Z6786,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3645,(R Z7421 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,Z7707,(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z5029,Z935,Z935⟩,⟨Z1948,Z5582,Z1948,Z1948⟩,⟨(R Z2874 u120 120),Z6911,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4199 u22 22) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R Z5146 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2099 57),(R Z5812 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3242 127),Z7074,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4408,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R Z1577 u63 63),(R (R Z5266 u22 22) u86 86),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6724,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3472,Z7243,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),(R Z4917 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R Z5393 u90 90),Z1773,Z1773⟩,⟨Z2649,Z6813,Z2649,Z2649⟩,⟨Z3689,Z7463,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R Z7526 u28 28),(R u1 Z12 1)⟩,⟨Z798,(R Z4945 u90 90),Z798,Z798⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5445 u107 107),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6845 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z194,Z4064,(R (R Z7768 u28 28) u52 52),Z194⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5065 u22 22) u84 84) u86 86),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z5636,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R (R Z4239 u22 22) u86 86),Z387,Z387⟩,⟨(R Z1365 u28 28),(R (R (R Z5202 u22 22) u86 86) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6039,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3324,(R Z7138 u95 95),Z3324,Z3324⟩⟩,⟨⟨Z647,Z4506,Z647,Z647⟩,⟨(R Z1657 u95 95),(R (R Z5308 u22 22) u86 86),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u121 Z2541 121),Z6749,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z7295,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4973,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1864 108),(R Z5479 u107 107),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2764,Z6868,Z2764,Z2764⟩⟩,⟨⟨Z288,(R (R (R Z4124 u22 22) u84 84) u86 86),(R Z7835 u52 52),Z288⟩,⟨(R u7 Z1137 7),(R Z5088 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z5689,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7038,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4286 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5227 u22 22) u86 86),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6309 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3378,(R Z7178 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z679,(R Z4606 u107 107),Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z5341 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2590,(R Z6770 u95 95),Z2590,Z2590⟩,⟨Z3616,(R Z7355 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,Z7668,(R u65 Z62 65)⟩,⟨(R Z885 u22 22),Z5000,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1920,Z5527,Z1920,Z1920⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z6892 u95 95),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4159 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1200 56),(R (R Z5118 u84 84) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2069,Z5734,Z2069,Z2069⟩,⟨(R Z3119 u122 122),(R Z7058 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z503 12),Z4347,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R Z5249 u22 22) u86 86) u107 107),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u127 Z2430 127),(R Z6683 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3443,Z7210,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4904 u22 22) u84 84) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R Z5367 u90 90),Z1751,Z1751⟩,⟨Z2632,(R Z6791 u52 52),Z2632,Z2632⟩,⟨Z3656,(R Z7434 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3903 u84 84),(R (R Z7735 u28 28) u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z5034,Z942,Z942⟩,⟨Z1953,Z5591,Z1953,Z1953⟩,⟨(R (R u56 Z2902 56) u64 64),Z6920,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4206 u22 22) u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R Z5163 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z5824,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),(R Z7080 u52 52),(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨Z599,Z4424,Z599,Z599⟩,⟨Z1614,(R (R (R Z5281 u22 22) u86 86) u107 107),Z1614,Z1614⟩,⟨(R u108 Z2487 108),(R Z6729 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3491,(R Z7252 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z758,(R (R Z4923 u22 22) u86 86),Z758,Z758⟩,⟨Z1790,(R Z5399 u90 90),Z1790,Z1790⟩,⟨Z2656,(R Z6819 u28 28),Z2656,Z2656⟩,⟨Z3716,Z7471,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,Z7539,(R u1 Z16 1)⟩,⟨(R Z805 u76 76),Z4954,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1850,Z5449,Z1850,Z1850⟩,⟨Z2740,(R Z6850 u95 95),Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4076,Z7800,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R (R (R Z5069 u22 22) u84 84) u86 86),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5657,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6993 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4254 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5209 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2310,(R Z6131 u28 28),Z2310,Z2310⟩,⟨Z3333,Z7145,Z3333,Z3333⟩⟩,⟨⟨Z652,Z4524,Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5319 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6753,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z7302,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R Z7594 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z4982 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5488,Z1893,Z1893⟩,⟨(R Z2770 u125 125),Z6875,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4131 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u7 Z1145 7),(R (R Z5093 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2036 56),Z5696,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7042,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z446,(R Z4306 u90 90),Z446,Z446⟩,⟨Z1458,(R (R Z5231 u22 22) u86 86),Z1458,Z1458⟩,⟨(R u62 Z2362 62),(R Z6443 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,Z7188,Z3385,Z3385⟩⟩,⟨⟨Z684,Z4627,Z684,Z684⟩,⟨Z1718,(R Z5347 u90 90),Z1718,Z1718⟩,⟨Z2598,Z6774,Z2598,Z2598⟩,⟨Z3620,(R Z7375 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R Z7689 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z5006,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1924,(R Z5553 u107 107),Z1924,Z1924⟩,⟨(R Z2851 u63 63),Z6896,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z5131 u84 84),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2078,Z5748,Z2078,Z2078⟩,⟨(R u62 Z3181 62),Z7063,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4370,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5253 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u127 Z2441 127),Z6716,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3449,Z7220,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),(R Z4908 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1755 106),(R (R Z5383 u90 90) u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2638 u52 52),Z6801,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3666,(R Z7445 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z3919,(R Z7743 u28 28),Z141⟩,⟨Z961,Z5040,Z961,Z961⟩,⟨Z1960,Z5596,Z1960,Z1960⟩,⟨(R u57 Z2938 57),Z6926,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4211 u22 22) u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u90 90),(R Z5170 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5839,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7097 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z621,Z4462,Z621,Z621⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5287 u22 22) u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2499 108),Z6734,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3501,Z7265,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z4928 u22 22) u86 86) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1813 u107 107),(R Z5413 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2660,(R Z6829 u28 28),Z2660,Z2660⟩,⟨Z3735,Z7480,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R Z7550 u52 52),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),Z4960,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u108 Z1855 108),Z5457,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2746,Z6857,Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4088 u107 107),(R Z7810 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u86 86),(R (R Z5075 u84 84) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1997 7),(R Z5674 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4262 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1390 u95 95),(R (R Z5214 u22 22) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2320,Z6183,Z2320,Z2320⟩,⟨Z3351,Z7155,Z3351,Z3351⟩⟩,⟨⟨Z657,Z4531,Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5325 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6757,Z2560,Z2560⟩,⟨Z3596,Z7326,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7607,(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z5494,Z1899,Z1899⟩,⟨(R u62 Z2777 62),Z6884,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4138 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5100 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2044 56),(R Z5721 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7046,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),Z4322,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1472 u30 30),(R (R (R Z5238 u22 22) u86 86) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2402,(R Z6525 u52 52),Z2402,Z2402⟩,⟨Z3425,(R Z7193 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z692,Z4654,Z692,Z692⟩,⟨(R Z1736 u42 42),(R Z5355 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2607 u122 122),Z6780,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3639,(R Z7409 u52 52),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R (R Z7695 u28 28) u52 52),(R u65 Z70 65)⟩,⟨Z917,(R Z5021 u107 107),Z917,Z917⟩,⟨Z1929,Z5562,Z1929,Z1929⟩,⟨(R u127 Z2865 127),Z6901,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4194 u22 22) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5140 u84 84),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5803 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3201 126),Z7069,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4388 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1558,(R (R Z5260 u22 22) u86 86),Z1558,Z1558⟩,⟨Z2463,Z6720,Z2463,Z2463⟩,⟨Z3456,Z7232,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R Z4913 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R (R Z5388 u90 90) u107 107),Z1761,Z1761⟩,⟨Z2644,Z6807,Z2644,Z2644⟩,⟨Z3674,(R Z7450 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4051 u84 84),(R Z7749 u28 28),(R u12 Z159 12)⟩,⟨(R Z968 u84 84),Z5052,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1969,(R Z5623 u107 107),Z1969,Z1969⟩,⟨(R u57 Z2942 57),Z6933,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4223 u22 22) u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5193 u22 22) u86 86) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2206,Z5957,Z2206,Z2206⟩,⟨(R u126 Z3306 126),(R Z7108 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z628,Z4486,Z628,Z628⟩,⟨Z1649,(R (R Z5293 u22 22) u86 86),Z1649,Z1649⟩,⟨(R u57 Z2512 57),(R Z6739 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,(R Z7270 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4932 u22 22) u86 86),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1817 u107 107),Z5423,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,Z6834,Z2694,Z2694⟩,⟨Z3750,Z7496,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R Z7520 u52 52),(R u1 Z6 1)⟩,⟨Z787,(R Z4941 u90 90),Z787,Z787⟩,⟨Z1831,Z5429,Z1831,Z1831⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6841 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4058 u90 90),(R Z7760 u28 28),(R Z190 u84 84)⟩,⟨Z982,(R (R (R Z5061 u22 22) u84 84) u86 86),Z982,Z982⟩,⟨(R Z1976 u110 110),Z5632,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2947 57),Z6947,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4230 u22 22) u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1361,(R (R (R (R Z5199 u22 22) u86 86) u90 90) u107 107),Z1361,Z1361⟩,⟨(R Z2213 u44 44),(R Z6023 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,(R Z7130 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z641,Z4494,Z641,Z641⟩,⟨(R Z1654 u95 95),(R (R Z5301 u22 22) u86 86),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2530,Z6745,Z2530,Z2530⟩,⟨Z3546,(R Z7285 u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,Z7581,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4968,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1861 108),(R Z5475 u107 107),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2757,Z6864,Z2757,Z2757⟩⟩,⟨⟨(R Z270 u22 22),Z4114,(R Z7825 u52 52),(R Z270 u22 22)⟩,⟨Z1129,(R (R Z5081 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5683,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R Z7025 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4280 u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5220 u22 22) u86 86),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6247,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3373,Z7164,Z3373,Z3373⟩⟩,⟨⟨(R Z676 u30 30),(R Z4596 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1700 65),(R Z5334 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u52 52),Z6764,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3613,(R Z7343 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,(R Z7645 u28 28),(R u1 Z42 1)⟩,⟨Z878,Z4996,Z878,Z878⟩,⟨Z1911,Z5513,Z1911,Z1911⟩,⟨(R u126 Z2803 126),Z6889,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4147 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5111 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z5730,Z2058,Z2058⟩,⟨(R u108 Z3114 108),Z7055,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u12 Z497 12),Z4342,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5243 u22 22) u86 86),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2425 u63 63),(R (R Z6563 u28 28) u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3437,(R Z7200 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R Z703 u110 110),Z4702,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1746 106),(R (R Z5364 u90 90) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,Z6787,Z2613,Z2613⟩,⟨Z3647,(R Z7424 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,Z7713,(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z5030,Z938,Z938⟩,⟨Z1949,Z5587,Z1949,Z1949⟩,⟨(R u56 Z2888 56),Z6912,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4200 u22 22) u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R (R Z5157 u84 84) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5818,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 Z3243 127),Z7075,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4414,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R Z1578 u63 63),(R (R (R Z5277 u22 22) u86 86) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6725,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3473,(R (R Z7248 u28 28) u95 95),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z742 71),(R Z4919 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,(R Z5395 u90 90),Z1779,Z1779⟩,⟨Z2651,Z6815,Z2651,Z2651⟩,⟨Z3690,Z7465,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R Z7528 u28 28),(R u1 Z13 1)⟩,⟨Z799,(R Z4946 u90 90),Z799,Z799⟩,⟨(R u108 Z1846 108),Z5446,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2719,(R (R Z6846 u28 28) u52 52),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4066,(R (R Z7780 u52 52) u95 95),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R (R Z5066 u22 22) u84 84) u86 86),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z5648,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4246 u22 22) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R (R (R Z5203 u22 22) u86 86) u90 90),Z1369,Z1369⟩,⟨(R u108 Z2285 108),Z6079,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3325,(R Z7139 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z649,(R Z4518 u107 107),Z649,Z649⟩,⟨Z1658,(R Z5315 u90 90),Z1658,Z1658⟩,⟨(R u121 Z2542 121),Z6750,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7297 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3822,(R Z7590 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4974,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1867,Z5481,Z1867,Z1867⟩,⟨(R Z2766 u125 125),Z6869,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z291,(R (R Z4126 u84 84) u90 90),(R Z7846 u52 52),Z291⟩,⟨(R u7 Z1139 7),(R Z5089 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z5691,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z7039,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4288 u90 90),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5228 u22 22) u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2351 62),(R Z6311 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z7180,Z3380,Z3380⟩⟩,⟨⟨Z680,(R Z4614 u107 107),Z680,Z680⟩,⟨Z1706,(R (R Z5343 u90 90) u107 107),Z1706,Z1706⟩,⟨Z2592,Z6771,Z2592,Z2592⟩,⟨Z3617,(R Z7356 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R Z7671 u52 52),(R u65 Z63 65)⟩,⟨(R Z887 u22 22),(R Z5003 u107 107),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1921,Z5534,Z1921,Z1921⟩,⟨Z2825,Z6893,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z4162 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1202 56),(R Z5120 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2071,Z5736,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7059 u95 95),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z519,Z4350,Z519,Z519⟩,⟨(R u126 Z1530 126),(R (R Z5250 u22 22) u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,Z6713,Z2431,Z2431⟩,⟨Z3445,(R Z7213 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4905 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1752 106),(R Z5368 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2633,(R Z6796 u28 28),Z2633,Z2633⟩,⟨Z3661,Z7437,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3907 u22 22) u86 86),(R (R (R Z7739 u28 28) u52 52) u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨Z1954,Z5592,Z1954,Z1954⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6922 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4207 u22 22) u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5165 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3260 u95 95) u125 125) 127),Z7088,(R u127 (R (R Z3260 u95 95) u125 125) 127),(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩⟩,⟨⟨Z609,(R Z4434 u107 107),Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5283 u22 22) u86 86) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6731,Z2489,Z2489⟩,⟨Z3495,(R Z7254 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4924 u22 22) u86 86),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1791,(R Z5401 u90 90),Z1791,Z1791⟩,⟨Z2657,Z6821,Z2657,Z2657⟩,⟨Z3718,(R Z7472 u52 52),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,Z7541,(R u1 Z17 1)⟩,⟨(R Z806 u76 76),Z4955,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u108 Z1852 108),Z5450,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2741,(R Z6851 u95 95),Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4078,(R Z7801 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R (R (R Z5071 u22 22) u84 84) u86 86),Z1060,Z1060⟩,⟨(R u7 Z1993 7),Z5658,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6994 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4256 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1377,(R (R Z5210 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2316,Z6149,Z2316,Z2316⟩,⟨Z3335,Z7147,Z3335,Z3335⟩⟩,⟨⟨Z653,Z4526,Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5320 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R Z6754 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,(R Z7305 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R (R Z7595 u28 28) u52 52),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z4985,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5489,Z1894,Z1894⟩,⟨(R Z2771 u125 125),(R Z6876 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4132 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u7 Z1146 7),(R Z5094 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2038 56),Z5698,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3059 121),(R Z7043 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z451 12),Z4314,(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1461,(R (R Z5233 u22 22) u86 86),Z1461,Z1461⟩,⟨(R u62 Z2364 62),(R Z6455 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,Z7189,Z3386,Z3386⟩⟩,⟨⟨Z686,Z4630,Z686,Z686⟩,⟨Z1724,(R Z5350 u90 90),Z1724,Z1724⟩,⟨Z2599,Z6776,Z2599,Z2599⟩,⟨Z3632,(R Z7390 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R Z7690 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5007,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,(R Z5557 u107 107),Z1925,Z1925⟩,⟨(R u127 Z2862 127),Z6898,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4190 u22 22) u86 86) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5132 u84 84),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R Z2079 u120 120),(R Z5789 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3182 62),Z7065,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4378,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1554,(R (R Z5254 u22 22) u86 86),Z1554,Z1554⟩,⟨(R u127 Z2443 127),Z6717,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3451,Z7222,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),(R Z4909 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1756 106),(R (R Z5384 u90 90) u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2640,Z6803,Z2640,Z2640⟩,⟨Z3668,(R Z7446 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3931,(R Z7745 u28 28),(R u12 Z155 12)⟩,⟨(R Z964 u84 84),Z5042,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1962,Z5600,Z1962,Z1962⟩,⟨(R u57 Z2939 57),(R Z6930 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4218 u22 22) u86 86) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1296,(R Z5172 u84 84),Z1296,Z1296⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5841,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7100,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z623,Z4464,Z623,Z623⟩,⟨Z1643,(R (R Z5288 u22 22) u86 86),Z1643,Z1643⟩,⟨(R Z2504 u110 110),Z6735,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3503,Z7266,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4929 u22 22) u86 86),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1814,Z5419,Z1814,Z1814⟩,⟨Z2661,Z6831,Z2661,Z2661⟩,⟨Z3737,(R Z7481 u52 52),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R Z7559 u52 52),(R u65 Z21 65)⟩,⟨Z811,Z4961,Z811,Z811⟩,⟨Z1856,Z5458,Z1856,Z1856⟩,⟨Z2748,Z6858,Z2748,Z2748⟩⟩,⟨⟨Z247,Z4090,(R Z7815 u52 52),Z247⟩,⟨(R Z1072 u86 86),(R (R Z5076 u84 84) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2007 71),(R Z5676 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7009,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5215 u22 22) u86 86),Z1391,Z1391⟩,⟨Z2321,(R Z6195 u28 28),Z2321,Z2321⟩,⟨Z3352,(R Z7156 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z663,Z4546,Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5328 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,Z6758,Z2570,Z2570⟩,⟨Z3608,Z7332,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,Z7613,(R u1 Z38 1)⟩,⟨Z859,Z4991,Z859,Z859⟩,⟨Z1900,Z5497,Z1900,Z1900⟩,⟨(R u62 Z2780 62),Z6885,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4139 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5102 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2047 56),Z5725,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7048,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4324,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1478,(R (R Z5239 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2406,(R (R Z6535 u28 28) u95 95),Z2406,Z2406⟩,⟨Z3427,Z7194,Z3427,Z3427⟩⟩,⟨⟨Z695,Z4659,Z695,Z695⟩,⟨Z1739,(R Z5356 u90 90),Z1739,Z1739⟩,⟨(R Z2608 u122 122),Z6782,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3641,(R Z7413 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R Z7696 u28 28),(R u65 Z71 65)⟩,⟨Z921,(R Z5023 u107 107),Z921,Z921⟩,⟨Z1931,Z5564,Z1931,Z1931⟩,⟨(R u127 Z2866 127),Z6902,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4195 u22 22) u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z5141 u84 84),Z1235,Z1235⟩,⟨Z2083,(R Z5805 u107 107),Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z7071,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4390,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1559,(R (R Z5261 u22 22) u86 86),Z1559,Z1559⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6721 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3458,(R Z7238 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R Z4914 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5390 u90 90),Z1765,Z1765⟩,⟨Z2645,(R Z6808 u28 28),Z2645,Z2645⟩,⟨Z3675,(R (R Z7451 u28 28) u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4052 u84 84),(R Z7751 u28 28),(R u12 Z161 12)⟩,⟨Z969,(R (R (R (R Z5057 u22 22) u84 84) u86 86) u90 90),Z969,Z969⟩,⟨(R Z1971 u110 110),Z5625,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2943 57),(R Z6936 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4224 u22 22) u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5194 u22 22) u86 86) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2207,Z5959,Z2207,Z2207⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩,⟨⟨Z629,Z4488,Z629,Z629⟩,⟨Z1650,(R (R Z5294 u22 22) u86 86),Z1650,Z1650⟩,⟨(R u57 Z2515 57),Z6740,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3519,Z7273,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4933 u22 22) u86 86),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1818,Z5424,Z1818,Z1818⟩,⟨Z2695,Z6836,Z2695,Z2695⟩,⟨Z3754,(R Z7499 u52 52),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R Z7523 u28 28),(R u1 Z7 1)⟩,⟨Z788,(R (R Z4943 u90 90) u107 107),Z788,Z788⟩,⟨(R (R Z1839 u44 44) u52 52),Z5431,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6842 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4060 u90 90),(R (R Z7761 u28 28) u52 52),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5062 u22 22) u84 84) u86 86),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1977,Z5633,Z1977,Z1977⟩,⟨(R u57 Z2948 57),(R Z6961 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4231 u22 22) u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5200 u22 22) u86 86) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6029,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3322,(R Z7132 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z644,Z4498,Z644,Z644⟩,⟨(R Z1655 u95 95),(R (R Z5303 u22 22) u86 86),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u121 Z2535 121),(R Z6746 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z7293,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R Z7586 u52 52),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z4971,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1862 108),(R Z5476 u107 107),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2758,Z6866,Z2758,Z2758⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4122 u22 22) u84 84) u86 86),Z7826,(R Z271 u22 22)⟩,⟨(R u7 Z1132 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5687,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z7036 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4282 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5223 u22 22) u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6271,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3375,(R Z7165 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R Z677 u30 30),(R Z4599 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1701 65),(R Z5338 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2587,Z6766,Z2587,Z2587⟩,⟨Z3614,Z7347,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7647 u28 28),(R u1 Z43 1)⟩,⟨Z879,Z4997,Z879,Z879⟩,⟨Z1914,(R Z5523 u107 107),Z1914,Z1914⟩,⟨(R u126 Z2806 126),Z6890,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4154 u84 84) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5115 u84 84),Z1182,Z1182⟩,⟨Z2061,Z5732,Z2061,Z2061⟩,⟨(R u108 Z3116 108),Z7056,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u12 Z499 12),Z4344,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5245 u22 22) u86 86),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2426 u63 63),(R (R Z6595 u52 52) u95 95),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3439,(R Z7205 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z704 u110 110),Z4714,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1749 106),(R Z5365 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2626,Z6788,Z2626,Z2626⟩,⟨Z3649,Z7427,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R Z7725 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z5031,Z940,Z940⟩,⟨Z1950,(R Z5589 u107 107),Z1950,Z1950⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6918,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4203 u22 22) u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5158 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5819,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 Z3254 127),Z7077,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4422,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R Z1579 u63 63),(R (R (R Z5278 u22 22) u86 86) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 Z2485 108),Z6726,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3475,(R Z7249 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4921 u22 22) u86 86) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5397 u90 90),Z1787,Z1787⟩,⟨Z2652,(R Z6816 u52 52),Z2652,Z2652⟩,⟨Z3691,(R Z7466 u52 52),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,(R (R Z7529 u28 28) u52 52),(R u1 Z14 1)⟩,⟨Z800,(R Z4947 u90 90),Z800,Z800⟩,⟨Z1847,Z5447,Z1847,Z1847⟩,⟨Z2735,(R Z6847 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4068,(R (R Z7789 u52 52) u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u22 22),(R (R (R Z5067 u22 22) u84 84) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1987 7),Z5655,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z6980 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4247 u22 22) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,(R (R (R Z5204 u22 22) u86 86) u90 90),Z1370,Z1370⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z6103,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3326,(R Z7142 u95 95),Z3326,Z3326⟩⟩,⟨⟨Z650,Z4522,Z650,Z650⟩,⟨Z1659,(R Z5316 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6751,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,(R Z7298 u95 95),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4977,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5482,Z1871,Z1871⟩,⟨(R Z2767 u125 125),Z6871,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4128 u84 84) u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1141 7),(R Z5090 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5693,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z7040,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,(R Z4291 u90 90),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5229 u22 22) u86 86),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2356 62),Z6331,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,Z7181,Z3382,Z3382⟩⟩,⟨⟨Z681,Z4623,Z681,Z681⟩,⟨Z1712,(R Z5344 u90 90),Z1712,Z1712⟩,⟨Z2593,Z6772,Z2593,Z2593⟩,⟨Z3618,(R Z7357 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7672,(R u65 Z64 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z5004,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1922,Z5536,Z1922,Z1922⟩,⟨(R u56 Z2826 56),Z6894,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4170 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u22 22),(R Z5121 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2074,Z5739,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7061,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z531,Z4354,Z531,Z531⟩,⟨(R u126 Z1536 126),(R (R Z5251 u22 22) u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2435 127),Z6714,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R Z4906 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1753 106),(R Z5371 u90 90),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2634 u52 52),Z6798,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3663,(R Z7442 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3911 u90 90),(R Z7741 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,Z5037,Z956,Z956⟩,⟨Z1956,Z5593,Z1956,Z1956⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6923 u95 95),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4208 u22 22) u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5166 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5833,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),Z7090,(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨Z615,Z4438,Z615,Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5285 u22 22) u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2497 108),Z6732,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3498,(R (R Z7255 u28 28) u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z4925 u22 22) u86 86),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1794,(R Z5404 u90 90),Z1794,Z1794⟩,⟨Z2658,Z6822,Z2658,Z2658⟩,⟨Z3719,Z7474,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R Z7544 u52 52),(R u1 Z18 1)⟩,⟨(R Z807 u76 76),Z4958,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u108 Z1853 108),Z5452,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2743,(R (R Z6854 u52 52) u95 95),Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4080,(R Z7806 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1064,(R (R Z5073 u84 84) u90 90),Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z5659,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4258 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1388 u95 95),(R (R Z5211 u22 22) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2318,Z6151,Z2318,Z2318⟩,⟨Z3337,Z7152,Z3337,Z3337⟩⟩,⟨⟨Z654,Z4527,Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z5321 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2551 121),(R Z6755 u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,Z7314,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R Z7596 u28 28),Z35⟩,⟨(R u65 Z853 65),Z4986,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5490,Z1897,Z1897⟩,⟨Z2772,(R Z6881 u52 52),Z2772,Z2772⟩⟩,⟨⟨(R Z298 u86 86),(R Z4134 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u7 Z1148 7),(R Z5095 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z5703,Z2041,Z2041⟩,⟨Z3071,(R Z7044 u95 95),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z452 12),Z4316,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1469 u30 30),(R (R Z5235 u22 22) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2368 62),(R Z6493 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3388,Z7191,Z3388,Z3388⟩⟩,⟨⟨Z689,Z4635,Z689,Z689⟩,⟨(R Z1734 u42 42),(R Z5352 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2602,(R Z6777 u52 52),Z2602,Z2602⟩,⟨Z3633,(R Z7401 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7691 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5008,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1926,Z5559,Z1926,Z1926⟩,⟨Z2863,(R Z6899 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4191 u22 22) u86 86) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5136 u84 84),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R Z2080 u120 120),(R Z5796 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3191 62),(R Z7066 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4380,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1555,(R (R Z5256 u22 22) u86 86),Z1555,Z1555⟩,⟨(R Z2449 u107 107),Z6718,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3452,(R Z7225 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),(R Z4910 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R (R Z5385 u90 90) u107 107),Z1757,Z1757⟩,⟨Z2642,(R Z6804 u52 52),Z2642,Z2642⟩,⟨Z3670,(R Z7447 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z3939 u107 107),(R (R Z7746 u28 28) u52 52),(R u12 Z156 12)⟩,⟨(R Z966 u84 84),Z5043,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,Z5601,Z1963,Z1963⟩,⟨(R u57 Z2940 57),Z6931,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4219 u22 22) u86 86) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5176 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2200,Z5845,Z2200,Z2200⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7102,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z625,Z4472,Z625,Z625⟩,⟨Z1644,(R (R Z5290 u22 22) u86 86),Z1644,Z1644⟩,⟨Z2507,Z6737,Z2507,Z2507⟩,⟨Z3505,Z7267,Z3505,Z3505⟩⟩,⟨⟨Z773,(R (R Z4930 u22 22) u86 86),Z773,Z773⟩,⟨(R Z1815 u107 107),Z5420,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2663,Z6832,Z2663,Z2663⟩,⟨Z3738,(R Z7491 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7566 u52 52),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4964,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1858 108),Z5462,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2749,Z6860,Z2749,Z2749⟩⟩,⟨⟨Z262,Z4092,Z7818,Z262⟩,⟨(R Z1073 u86 86),(R (R Z5077 u84 84) u90 90),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u71 Z2010 71),(R Z5678 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),Z7011,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4268 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1392 u95 95),(R (R Z5216 u22 22) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2332,(R Z6199 u95 95),Z2332,Z2332⟩,⟨Z3353,Z7158,Z3353,Z3353⟩⟩,⟨⟨Z667,Z4548,Z667,Z667⟩,⟨(R u65 Z1694 65),(R (R Z5331 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u52 52),Z6759,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3609,(R Z7333 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R Z7616 u52 52),(R u1 Z39 1)⟩,⟨Z864,(R Z4993 u107 107),Z864,Z864⟩,⟨Z1902,Z5501,Z1902,Z1902⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6886,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4142 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5103 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2048,Z5726,Z2048,Z2048⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7050,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4326,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1481,(R (R Z5240 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2408,(R Z6543 u28 28),Z2408,Z2408⟩,⟨Z3428,Z7195,Z3428,Z3428⟩⟩,⟨⟨(R Z700 u110 110),Z4679,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1741,(R Z5357 u90 90),Z1741,Z1741⟩,⟨(R Z2610 u122 122),(R Z6783 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3642,Z7416,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,Z3875,(R Z7698 u95 95),Z87⟩,⟨Z926,(R Z5024 u107 107),Z926,Z926⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨(R u127 Z2868 127),Z6909,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z334,(R (R Z4196 u22 22) u86 86),Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5143 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),(R Z5807 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),(R Z7072 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4398,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1574,(R (R Z5262 u22 22) u86 86),Z1574,Z1574⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6722 u95 95),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3469,Z7240,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),(R Z4915 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1767,(R Z5391 u90 90),Z1767,Z1767⟩,⟨Z2646,Z6810,Z2646,Z2646⟩,⟨Z3677,(R (R Z7459 u52 52) u95 95),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4054 u22 22) u86 86),(R (R Z7752 u28 28) u52 52),Z164⟩,⟨Z971,(R (R (R Z5058 u22 22) u84 84) u86 86),Z971,Z971⟩,⟨(R Z1972 u110 110),Z5626,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2944 57),(R Z6937 u95 95),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4226 u22 22) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R (R (R Z5195 u22 22) u86 86) u90 90),Z1341,Z1341⟩,⟨Z2209,Z5963,Z2209,Z2209⟩,⟨Z3318,(R Z7118 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z631,Z4489,Z631,Z631⟩,⟨Z1651,(R (R Z5296 u22 22) u86 86),Z1651,Z1651⟩,⟨(R u57 Z2518 57),Z6741,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z7275,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4935 u22 22) u86 86),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1819,Z5425,Z1819,Z1819⟩,⟨Z2700,(R Z6837 u52 52),Z2700,Z2700⟩,⟨Z3756,Z7506,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37851 ok37851)
