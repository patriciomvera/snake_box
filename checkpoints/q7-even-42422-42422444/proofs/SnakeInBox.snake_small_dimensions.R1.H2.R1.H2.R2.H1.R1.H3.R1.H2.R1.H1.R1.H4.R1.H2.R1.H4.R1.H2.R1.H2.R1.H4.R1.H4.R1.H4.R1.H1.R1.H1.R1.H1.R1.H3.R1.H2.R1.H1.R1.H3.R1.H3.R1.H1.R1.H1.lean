import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s42666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 130854232965142) (lf 57349)) (node (lf 2886000675) (lf 837755299711893532) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 8412724220483030745172) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 1130514569895690302) (lf 15369543845) (lf 15369543845))) (node (node (lf 79174032212100) (lf 10470088732) (lf 101166076002340) (lf 79174032212100)) (node (lf 26941055131685) (lf 7114276904) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1130496974353940492) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 6124994647185017716744) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940557) (lf 112156226453515) (lf 8191246189211708604484) (lf 14026940557)) (node (lf 105015777091735) (lf 12885639232) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 1130493676758532122) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 8191020978444014092300) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442067) (lf 963872580610506776) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372719) (lf 8412580088802280210486) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558295504352788506) (lf 1130511269750145062) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 738671705165398036) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335429) (lf 3457387) (lf 891797393312579610) (lf 1335429)) (node (lf 10773096719422698307588) (lf 8855446047466539712540) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1777861) (lf 1026943867054456922) (lf 1777861) (lf 1777861)) (node (lf 131407143526599) (lf 138004682801220) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 94564040146951) (lf 101166210220070) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 136350985551916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 137998641659924) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 882780298318970888) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 1035951068658057312) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 117661971955796) (lf 12886417590) (lf 12886417590)) (node (lf 103367511432038939215151126) (lf 134701314785312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 7969687071156861091852) (lf 3326217) (lf 3326217))) (node (node (lf 837756402512576650) (lf 1080980466318344216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953567416) (lf 8486367067296275890234) (lf 12953567416) (lf 12953567416)) (node (lf 6376054863) (lf 1103489672254357546) (lf 6376054863) (lf 6376054863)) (node (lf 3195205) (lf 8191093040436098662420) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 972867685371379744) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 14227767336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 1130493675550572552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 1103500669920936016) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 253959) (lf 15033171975) (lf 8191327237512327004198) (lf 253959)) (node (lf 35737416622125) (lf 94565114265644) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948557) (lf 1130517865612050452) (lf 16174948557) (lf 16174948557)) (node (lf 16712130775) (lf 891787497708060680) (lf 16712130775) (lf 16712130775))) (node (node (lf 954848892909928580) (lf 1026906483658555416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 15301640282) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 138003608223776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277077) (lf 7969741114352389636108) (lf 3277077) (lf 3277077))) (node (node (lf 120956816408716) (lf 10469310492) (lf 120956816408716) (lf 120956816408716)) (node (lf 14161633475) (lf 8265060184905422045248) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315872) (lf 138001460478000) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457357) (lf 1071975468502810644) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 9060024344) (lf 108863999754272) (lf 13221798021)) (node (lf 58827831877675) (lf 102260621656104) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301387) (lf 1103496267042521096) (lf 121510062301387) (lf 121510062301387)) (node (lf 1080995317645164718) (lf 7674476113383164837896) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433759) (lf 963870384875814966) (lf 130854635896894) (lf 1433759)) (node (lf 3959873587) (lf 131953610063926) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 138001058545686) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 1071975467697504264) (lf 2056429) (lf 2056429))) (node (node (lf 963870386419851398) (lf 1080958476085461016) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356244527) (lf 136354877866086) (lf 35738356244527) (lf 35738356244527)) (node (lf 12691900407449987481624) (lf 1103496268921569316) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326241) (lf 1071978766500872204) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 117658213859356) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 8486511185782886891584) (lf 14295801989) (lf 14295801989)) (node (lf 7181492323) (lf 134703463465030) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 8191093041535610290198) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548869) (lf 3424613) (lf 8191237156723686408214) (lf 548869)) (node (lf 12013838499) (lf 864776897476165660) (lf 12013838499) (lf 12013838499)) (node (lf 14564253893) (lf 9150666041026793046100) (lf 14564253893) (lf 14564253893)) (node (lf 56631493189671) (lf 1130522266477199422) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 614411) (lf 94567060045864) (lf 999889283538354212) (lf 614411)) (node (lf 24741897609229) (lf 100067101294636) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1103490769752735756) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7305586267904576503816) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 963886877550231636) (lf 8191327255104513048646) (lf 1543675923)) (node (lf 135802102669463) (lf 12885770304) (lf 135802102669463) (lf 135802102669463)) (node (lf 9002984002601856041108) (lf 138001058578458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 828744804203675660) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 105559156588568) (lf 50031738707987) (lf 50031738707987)) (node (lf 7084410014100092207262) (lf 963870381855916086) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101304989) (lf 1130514568285077542) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 882786895388737556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3408241) (lf 7453223280784909303834) (lf 1335431)) (node (lf 94569074278532) (lf 11543085096) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564335753) (lf 136347495776346) (lf 14564335753) (lf 14564335753)) (node (lf 9076870067985174806694) (lf 1103500669249847366) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 12482723851) (lf 882806693175001126) (lf 112711552835717)) (node (lf 3288719399) (lf 9150422824656682041388) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 1130494775867523092) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 999873890375434248) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 1035953267681312868) (lf 46731190509587) (lf 46731190509587)) (node (lf 136352328261814) (lf 126458065109076) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441649815) (lf 16844718112) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260685) (lf 882782497342226444) (lf 3260685) (lf 3260685))) (node (node (lf 2214830107) (lf 1035945568885194776) (lf 2214830107) (lf 2214830107)) (node (lf 1581240) (lf 918836584605384762) (lf 1581240) (lf 1581240)) (node (lf 123160269340878) (lf 1103492970789290026) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162439) (lf 7305658332095684329492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 882796790993436704) (lf 4630618117)) (node (lf 127005875298467) (lf 15301640232) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 1130496974085505032) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630361895557480490) (lf 138004682899536) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81605370723245044590002182) (lf 15301927012) (lf 104465953177648) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 1080958476085968940) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 134706147524628) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577650871) (lf 936849886690279432) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836387863) (lf 94560953106456) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004372998013082) (lf 16643981402) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 48934106603545) (lf 1103475378200330276) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293463) (lf 936825693676109836) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 85769020833820) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 963875879414054976) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212113) (lf 134703730999344) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244369) (lf 82466593570838) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 1138712) (lf 122058139484192) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1008918473160097832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 1103503963624030216) (lf 121509793849485) (lf 121509793849485)) (node (lf 24696987696) (lf 5682263782215928414216) (lf 24696987696) (lf 24696987696))) (node (node (lf 1187857) (lf 1080963975187660854) (lf 130855038550084) (lf 1187857)) (node (lf 12282388643) (lf 116560715481146) (lf 12282388643) (lf 12282388643)) (node (lf 963886882651390098) (lf 1130512368188047382) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1941725) (lf 666609712812425228) (lf 1941725) (lf 1941725))) (node (node (lf 48929945346069) (lf 12885426200) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592303) (lf 7084387493895012302902) (lf 4362592303) (lf 4362592303)) (node (lf 15101272279) (lf 1130525563267301412) (lf 15101272279) (lf 15101272279)) (node (lf 3227943) (lf 675621311187435540) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459926) (lf 126454307012636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 8855473088855513284672) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 134704134553680) (lf 15369789635) (lf 15369789635)) (node (lf 3342681) (lf 7305658333195195957270) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 7969930271034297679894) (lf 548875)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 1712327) (lf 1080981565830021206) (lf 1712327) (lf 1712327)) (node (lf 16040911075) (lf 1130512371275055172) (lf 16040911075) (lf 16040911075))) (node (node (lf 1663115) (lf 105557411561479) (lf 999900283352629284) (lf 1663115)) (node (lf 3020201997) (lf 116559775957036) (lf 3020201997) (lf 3020201997)) (node (lf 14027448519) (lf 1103496267310956556) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 1071939183813246984) (lf 2023635) (lf 2023635))) (node (node (lf 5570256915) (lf 1008923970718318603) (lf 1071978771064275024) (lf 5570256915)) (node (lf 105015642742935) (lf 117661435084876) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 1103492969715548186) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 7969669056758351577100) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 1080969471201902616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 8412724203990356328502) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 1130522264866586662) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 999880487445200916) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597579) (lf 3359091) (lf 7231871359099246788634) (lf 1597579)) (node (lf 1026915284114751620) (lf 94564040146984) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1130484879457419272) (lf 1663051) (lf 1663051)) (node (lf 16712081639) (lf 138004682817606) (lf 16712081639) (lf 16712081639))) (node (node (lf 7527046280383705464964) (lf 13690830859) (lf 972878685722574886) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 864785693569187884) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 134702523645972) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147447) (lf 7305649318299359805448) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980732527781374738436) (lf 136347495776267) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341787) (lf 14362034262) (lf 4228341787) (lf 4228341787)) (node (lf 135804653068487) (lf 134703462531104) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 972854491231813644) (lf 3211535) (lf 3211535))) (node (node (lf 2214830101) (lf 125351037190168) (lf 2214830101) (lf 2214830101)) (node (lf 5033746499) (lf 8265105217603160948794) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 1130522265135022122) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293511) (lf 936849887495585812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 999890383049900064) (lf 10000343173)) (node (lf 1035927981531652230) (lf 16643981352) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 138001058430984) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 138004682965080) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 868359) (lf 999906875724562480) (lf 1433745)) (node (lf 62126769446953) (lf 112162400469046) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353681) (lf 1103472078725873686) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924214) (lf 7453367386077380771848) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279848181766) (lf 131948911853592) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 483373) (lf 131956428636256) (lf 483373) (lf 483373)) (node (lf 66526963769429) (lf 134702523777060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 936849886958714892) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 7084324429206577840156) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 8855401031261475225664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709958095056) (lf 134704670638128) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391829) (lf 936831191234117654) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 117656804573208) (lf 972888576092618784) (lf 1368199)) (node (lf 102816082665643) (lf 1008922871206674472) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 1103463281961631756) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194321) (lf 666607514862911496) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435957261) (lf 102263910252602) (lf 999910180299456586) (lf 5435957261)) (node (lf 1499191) (lf 125356808634426) (lf 1499191) (lf 1499191)) (node (lf 1531272257522516036) (lf 1130517865746268182) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 210014640521278) (lf 666609713886167052) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143619751945) (lf 737304) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341807) (lf 8264979114614571089974) (lf 4228341807) (lf 4228341807)) (node (lf 136904298930389) (lf 1130496976098770982) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522857) (lf 8191029990041315360788) (lf 3522857) (lf 3522857))) (node (node (lf 53330676293657) (lf 7527091322972686172188) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687948871) (lf 9150593979034708475980) (lf 56630687948871) (lf 56630687948871)) (node (lf 1035953273856082082) (lf 138003608961118) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473755) (lf 891795194289455126) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 738675003700281370) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8265105201110486532124) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 8855446079352376918102) (lf 1630345) (lf 1630345)) (node (lf 16040911047) (lf 1103500669115629636) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 11543085063) (lf 7969930278730879074340) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 125355869110316) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 138004682342412) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 738665108095631368) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 123151745499147) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 126457528238156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 1130525562596212762) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 7231817308207136849932) (lf 3211529) (lf 3211529))) (node (node (lf 6862900449933387776138) (lf 963886874261880856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592289) (lf 7527136375461634375738) (lf 4362592289) (lf 4362592289)) (node (lf 53332690034719) (lf 138004682555430) (lf 53332690034719) (lf 53332690034719)) (node (lf 3350935) (lf 7305649324896429572116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 90163174998048) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 12214255656) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979639883) (lf 1130488177992351752) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974501) (lf 1130522267282505802) (lf 1974501) (lf 1974501))) (node (node (lf 385041) (lf 14362001419) (lf 8191237165519779430438) (lf 385041)) (node (lf 12819226791) (lf 963864884297777196) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 1103490770289606676) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986798679) (lf 7305658325498614562824) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 10469212184) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115755) (lf 14362165334) (lf 34638576115755) (lf 34638576115755)) (node (lf 8191327264458147414166) (lf 138002668584992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326223) (lf 7674584201973245181964) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 1080987063388209176) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 1080966172667232314) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 138004682588202) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244363) (lf 7674728321559367811092) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 118753161773088) (lf 11074117765)) (node (lf 26940786663433) (lf 100061598367784) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1103490769484300296) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436235982) (lf 6051162634893771505672) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695883) (lf 16644104312) (lf 130856379940912) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 123157516910646) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107603027) (lf 1130496975025029142) (lf 6107603027) (lf 6107603027)) (node (lf 16712130745) (lf 8191246156226359771144) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782210711) (lf 954857684640038936) (lf 118209782210711) (lf 118209782210711)) (node (lf 368669) (lf 131956697071716) (lf 368669) (lf 368669)) (node (lf 12691900407449987498068) (lf 1103490771363348516) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3178785) (lf 7969903243938975268876) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 102265050841116) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1035933474257322048) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 16846274608) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 6125057705276382412822) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79790579942186610048679940) (lf 9060565016) (lf 130856782643232) (lf 79790579942186610048679940)) (node (lf 837765199746654346) (lf 1008923970718318632) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707800064226900869260) (lf 137998104789004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 8191020976244990836744) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 105559156588555) (lf 130855843856464) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 136351925076026) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330785989) (lf 1130525562327777302) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 10330573015638421454868) (lf 868376) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 96111964126363120197550110) (lf 7822284278442500816950) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 138001058676774) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 7231817312605183361044) (lf 3260715) (lf 3260715))) (node (node (lf 87046201075363972919787536) (lf 8412535038512355262492) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736550504854511622) (lf 8486466160781729382484) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603336999258325028) (lf 1130511271360757822) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375457) (lf 909828289865531414) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 7453367393773962166294) (lf 90117)) (node (lf 3422904355) (lf 864776896402423836) (lf 3422904355) (lf 3422904355)) (node (lf 15503909063) (lf 8855446078252865290324) (lf 15503909063) (lf 15503909063)) (node (lf 130307497435301) (lf 1103496270666399806) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 106507) (lf 10469212171) (lf 891802890870849572) (lf 106507)) (node (lf 3288703019) (lf 1026943867054456872) (lf 3288703019) (lf 3288703019)) (node (lf 5436465227) (lf 134699570036748) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 675614714117668872) (lf 2023669) (lf 2023669))) (node (node (lf 14026940553) (lf 1008918473160097803) (lf 7969930296323065118788) (lf 14026940553)) (node (lf 135802505339063) (lf 123158187999296) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 1130494776270176282) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 1071938084570038284) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 102261695397912) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 864791191127326774) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765570287405265141786) (lf 1103490771497566246) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260721) (lf 747678904554356756) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597573) (lf 3506539) (lf 936833390257373210) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 9150593952646429409308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564237449) (lf 1035951066443415642) (lf 14564237449) (lf 14564237449)) (node (lf 135805726941383) (lf 1130514570432561222) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 94567328858156) (lf 891803990382477350) (lf 112711552868493)) (node (lf 129753983254668) (lf 7084387488397454164012) (lf 129753983254668) (lf 129753983254668)) (node (lf 8781650092566125297862) (lf 1103472078591655956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040053) (lf 909801896485847048) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 123152416636939) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 14227816532) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441748119) (lf 137999849668640) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 738667307118886924) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1117009263874179096) (lf 1286173) (lf 1286173)) (node (lf 12953567416) (lf 864793390150582330) (lf 12953567416) (lf 12953567416)) (node (lf 105784551419033653416149022) (lf 1130511270018580522) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227973) (lf 747678905225494548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 999889283538255904) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 14362001448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 1103473177297993736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 199018786078794) (lf 1103503968455868496) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 385055) (lf 15033491552) (lf 1071975469710770214) (lf 385055)) (node (lf 35737416622121) (lf 1116987273641672748) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432081) (lf 1103500665894404116) (lf 14027432081) (lf 14027432081)) (node (lf 16712130743) (lf 972852292208689160) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558702747780) (lf 1035913683047514136) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816351084699) (lf 15435874394) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 16846274592) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 8191102043237306908684) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 837755296490520604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 7896161332227578953792) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 134703328297008) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490125) (lf 6125012669280108625942) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7231862348606289805445) (lf 196615) (lf 111063023042592) (lf 7231862348606289805445)) (node (lf 32438747488291) (lf 963875879145439272) (lf 32438747488291) (lf 32438747488291)) (node (lf 130306155323595) (lf 1130517864806744072) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 7969624018563054534664) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 1008906381149601846) (lf 909834889216999492) (lf 1695903)) (node (lf 3691405347) (lf 136351656640566) (lf 3691405347) (lf 3691405347)) (node (lf 14295916691) (lf 1130507970141470742) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 1071978766232436744) (lf 2056413) (lf 2056413))) (node (node (lf 7896026205551422750854) (lf 1116987273641295896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592315) (lf 16107044970) (lf 4362592315) (lf 4362592315)) (node (lf 123709622509781) (lf 1130517866685792292) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195173) (lf 675621310113693716) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 10469720092) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 8855446067257749012544) (lf 15369543813) (lf 15369543813)) (node (lf 6913024067) (lf 138001998348358) (lf 6913024067) (lf 6913024067)) (node (lf 3211609) (lf 747680004737122326) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155655) (lf 3457381) (lf 1071964473520586774) (lf 155655)) (node (lf 15235063971) (lf 8855301932278463594524) (lf 15235063971) (lf 15235063971)) (node (lf 1630405) (lf 1026938369496268886) (lf 1630405) (lf 1630405)) (node (lf 65427854647335) (lf 1130525565012131902) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155211) (lf 94560953106443) (lf 855785095276511268) (lf 1155211)) (node (lf 3020251149) (lf 102266124582956) (lf 3020251149) (lf 3020251149)) (node (lf 6375989323) (lf 1130512367516958732) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 7674521149379438624776) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1035944471588290644) (lf 8191327257303536304202) (lf 1812111379)) (node (lf 105015642841255) (lf 131954281152576) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1130507970409906202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3416479) (lf 7231799293808627335180) (lf 3416479) (lf 3416479))) (node (node (lf 85231410240267290920763402) (lf 1026926274868150296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327662) (lf 8265105215404137693238) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832804045) (lf 1103496269055787046) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 891794094777696276) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3441009) (lf 7674584209669826576410) (lf 1597575)) (node (lf 125355869642914) (lf 837764092583575592) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712265) (lf 1103458883646619656) (lf 1712265) (lf 1712265)) (node (lf 16175128805) (lf 1103503967784779846) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552966797) (lf 12885426183) (lf 891813892429758502) (lf 112711552966797)) (node (lf 4228259887) (lf 7896071249239915102252) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418129) (lf 1130496974890811412) (lf 62127843418129) (lf 62127843418129)) (node (lf 991351) (lf 130851010773000) (lf 991351) (lf 991351))) (node (node (lf 46731190542357) (lf 1080989262411497483) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644571321) (lf 14227947604) (lf 16644571321) (lf 16644571321)) (node (lf 135804250415255) (lf 16845832224) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293453) (lf 891789696731185164) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 1080981565829988376) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 918836585679126586) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 1130514568553513002) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211591) (lf 7674593213570546450452) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 909818389160312864) (lf 4630683653)) (node (lf 819750800901554310) (lf 15435874344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263389532298) (lf 134699301601288) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175177957) (lf 1103503968992739416) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187979) (lf 15301640203) (lf 114361557975088) (lf 1187979)) (node (lf 62125695672361) (lf 1116987273641803820) (lf 62125695672361) (lf 62125695672361)) (node (lf 16175079633) (lf 138004682407956) (lf 16175079633) (lf 16175079633)) (node (lf 1117028512710705334) (lf 972878683709308936) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47832447000599) (lf 327704) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126002723126591642) (lf 125359358771296) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526963769431) (lf 1130496975964553252) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326231) (lf 999876089398820876) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 94568469331996) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 8265105220901695832128) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 138002265882672) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260753) (lf 101165136347158) (lf 3260753) (lf 3260753)))) (node (node (node (lf 581639) (lf 100064618266648) (lf 15973416992) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1026932871938015272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 1130525561388253192) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723467824) (lf 666607513789169672) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1140957193) (lf 1080963973643681803) (lf 999907981276201030) (lf 1140957193)) (node (lf 12282388627) (lf 117660227125306) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1103492969447112726) (lf 1744981) (lf 1744981)) (node (lf 137455329968348) (lf 6051198665889813790732) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 18143619768329) (lf 13690830872) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592287) (lf 7527109351664846848054) (lf 4362592287) (lf 4362592287)) (node (lf 136904298930391) (lf 134706147655716) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260711) (lf 828744804740546580) (lf 3260711) (lf 3260711))) (node (node (lf 35736342732825) (lf 10469851164) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172895966150788) (lf 9150539935839179931724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 134704671424600) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 7674593214670058078230) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 8191327228716233981974) (lf 286739)) (node (lf 12013887651) (lf 7896161312436369653788) (lf 12013887651) (lf 12013887651)) (node (lf 14027382921) (lf 1117010363385856086) (lf 14027382921) (lf 14027382921)) (node (lf 15504007367) (lf 1103492972534120516) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155085) (lf 116557292929064) (lf 7969876235535350530084) (lf 1155085)) (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1130517865075179532) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 693629111553441800) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 1035945571099918422) (lf 1071978771601145944) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 13690945612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 1130514567479771162) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 8191029985643268849676) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769747) (lf 1116998268757737496) (lf 87421711769747) (lf 87421711769747)) (node (lf 860289795624386718) (lf 8486511180285328752694) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690034775) (lf 1103503965637296166) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244351) (lf 6125057704176870785044) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3391859) (lf 7969741122048971030554) (lf 1335443)) (node (lf 125355869642884) (lf 1008900880973791272) (lf 125355869642884) (lf 125355869642884)) (node (lf 50033081294923) (lf 1103464381204840456) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974503) (lf 1103496271471706186) (lf 1974503) (lf 1974503))) (node (node (lf 7527046286980976582794) (lf 14228185172) (lf 999900283486847014) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 7896161321232462676012) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771728) (lf 1103486372243030036) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974951) (lf 7969732104954111623176) (lf 974951) (lf 974951))) (node (node (lf 10182981044251920580612) (lf 136348770959466) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3959840811) (lf 123159664394326) (lf 3959840811) (lf 3959840811)) (node (lf 122609976533143) (lf 138001997414432) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 999876089398689804) (lf 3244303) (lf 3244303))) (node (node (lf 2214830093) (lf 136347495645208) (lf 2214830093) (lf 2214830093)) (node (lf 13356277955) (lf 1008908577555562554) (lf 13356277955) (lf 13356277955)) (node (lf 122609909481630) (lf 1103503965905731626) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342663) (lf 972878684514615316) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 130853024088096) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 837769590141796392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 1103486371437723656) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 138004683014238) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 868363) (lf 999907975236206640) (lf 1695889)) (node (lf 62125695639569) (lf 116560447045686) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906966672) (lf 1130493676490096662) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 206716307161176) (lf 7674728314962298044424) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517546408279781031942) (lf 11543085080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483357) (lf 136354475212896) (lf 483357) (lf 483357)) (node (lf 53332287332377) (lf 1103486373316771876) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 7453340366678639755276) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 7895981168451274506268) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 9150548936441364922432) (lf 14295802051) (lf 14295802051)) (node (lf 123709958062288) (lf 134705073340464) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424597) (lf 972859988789952534) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 9060433944) (lf 999910174259494944) (lf 1630343)) (node (lf 102815948431523) (lf 1035944469373550632) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 1130484879725854732) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177937) (lf 828743704423596040) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214731785) (lf 102263910383674) (lf 130855441203274) (lf 2214731785)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 1103500666028621846) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 25636356158) (lf 828743704692031500) (lf 25636356158) (lf 25636356158))) (node (node (lf 48930482233365) (lf 15033171992) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228341791) (lf 837769593363054646) (lf 4228341791) (lf 4228341791)) (node (lf 16711885013) (lf 134701314867238) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 6051225691885624573972) (lf 3162411) (lf 3162411))) (node (node (lf 87045020344130017658339344) (lf 7822239228152575868956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027664488512300269574) (lf 1117004865827848268) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 16443621560) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 972859988790083606) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 747682203089240090) (lf 1106053)) (node (lf 55528088969251) (lf 1116978477548650524) (lf 55528088969251) (lf 55528088969251)) (node (lf 14564335813) (lf 9150593984532266614870) (lf 14564335813) (lf 14564335813)) (node (lf 16040911015) (lf 1103503967650562116) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 11543830572) (lf 8191327236412815376420) (lf 81000834017446539126980612)) (node (lf 95119165653132) (lf 126455380754476) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040714443) (lf 1103464382010146836) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 747672307484590088) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 7114276875) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 13691076684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 138004682457114) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 7305604284502109274124) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 1008922871206674456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 7896071256936496496698) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338135) (lf 134701583302698) (lf 6510338135) (lf 6510338135)) (node (lf 3522881) (lf 7453223277486374420500) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3252619) (lf 101166075904032) (lf 1089541)) (node (lf 56628540153895) (lf 12482723880) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979607107) (lf 134699301470216) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040037) (lf 1130525565817438282) (lf 2040037) (lf 2040037))) (node (node (lf 647185) (lf 1106010) (lf 7969930279830390702118) (lf 647185)) (node (lf 16040452263) (lf 8265105209906579554348) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 1130512368053829652) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 7969741112153366380552) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 819740897712504856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 131955757547606) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571222) (lf 134704670638112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178773) (lf 7969732107153134878732) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 1117015860944044056) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 1116994970223067194) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 16443179056) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260747) (lf 7674755343157132083220) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 122052099309600) (lf 13221601413)) (node (lf 26940786647049) (lf 1035927976698888232) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920104460) (lf 1130512367248523272) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436235950) (lf 828739306377019400) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302663) (lf 16643981323) (lf 130856782643248) (lf 1302663)) (node (lf 91882494649641645491159056) (lf 125356540198966) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107619411) (lf 134700241125398) (lf 6107619411) (lf 6107619411)) (node (lf 16711884985) (lf 7674755336560062316552) (lf 16711884985) (lf 16711884985))) (node (node (lf 819742003734659206) (lf 963864884028997656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1423172670513840156) (lf 136354743648356) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 12691792317210438565912) (lf 1130512369127571492) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211553) (lf 8191264172823892541452) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 105563585773596) (lf 6375858207) (lf 6375858207)) (node (lf 14295867589) (lf 105560230543424) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 134702926594110) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 738672805482364950) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9739988966106397196292) (lf 9329000472) (lf 828753601907441700) (lf 9739988966106397196292)) (node (lf 837764100167843978) (lf 1080981565829988392) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132620) (lf 1130493675819008012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 5682272789415183171592) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 1008911876090232843) (lf 999917876880851032) (lf 5436088337)) (node (lf 11437512784544503480342) (lf 112163071557696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510330785941) (lf 138004682424342) (lf 121510330785941) (lf 121510330785941)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 16107044888) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 7896071254737473241142) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224275530) (lf 1103486373450989606) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 7305604288900155785236) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 7084387479601361141788) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 8855401042256591503444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676963) (lf 1103490773108179006) (lf 15906676963) (lf 15906676963)) (node (lf 3408225) (lf 936849887629803542) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 7674728322658879438870) (lf 155653)) (node (lf 11208532131) (lf 8412580074508629049372) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 9150593983432754987092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 1130517868430622782) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 864776894657298439) (lf 936838887815643172) (lf 221195)) (node (lf 26941055131661) (lf 1117015860944044072) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 137998104920076) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 828744803935240200) (lf 2056437) (lf 2056437))) (node (node (lf 114358941221000) (lf 1026932871938015243) (lf 8191327254005001420868) (lf 114358941221000)) (node (lf 101717107859607) (lf 125357211287616) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 1130496975293464602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293443) (lf 675616912067182604) (lf 3293443) (lf 3293443))) (node (node (lf 50029859659795) (lf 954868679756480536) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015911309487) (lf 9150449851752004452406) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 81367081943060) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138823) (lf 3285391) (lf 972862187813208090) (lf 1138823)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613961) (lf 1080987063388209242) (lf 1613961) (lf 1613961)) (node (lf 135805726941351) (lf 1103496271203270726) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 12214919222) (lf 972868784883105830) (lf 95118293049477)) (node (lf 1433647) (lf 837764094731173932) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1130493676355878932) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 936823494652723208) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 1080987063388209163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 123159530176596) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610110881991) (lf 138000118136864) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195149) (lf 747674506507845644) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 117653784674328) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567416) (lf 8855301948771138011194) (lf 12953567416) (lf 12953567416)) (node (lf 123710025162959) (lf 1103490771766001706) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260741) (lf 828753600833699860) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 91262686642208) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 737320) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113813212455107) (lf 1130494775062216712) (lf 113813212455107) (lf 113813212455107)) (node (lf 199018786078762) (lf 1130525566220091472) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 647199) (lf 15033171979) (lf 1071978768245702694) (lf 647199)) (node (lf 62125695688745) (lf 8855473077860397006892) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 1103503964429336596) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781975) (lf 855785093397463048) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1080949679992307736) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 868442) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287348821) (lf 1103473179177041956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 7453250294686092181516) (lf 3227927) (lf 3227927))) (node (node (lf 120956816359564) (lf 864776894657396764) (lf 120956816359564) (lf 120956816359564)) (node (lf 8338874188302428700867) (lf 8265096213702441074752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 134703462531120) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178833) (lf 738672804677025814) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 1105944) (lf 114361557975072) (lf 73735)) (node (lf 58827831894059) (lf 105559156588584) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 1103500665089097736) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 8190984947447971807240) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 1008906378532012043) (lf 936856486981271620) (lf 1695919)) (node (lf 3691405331) (lf 105565599039546) (lf 3691405331) (lf 3691405331)) (node (lf 14430134467) (lf 1103489670912180246) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 5534689831825006821388) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768341) (lf 12214255640) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211759) (lf 16643981418) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564384981) (lf 1103500666968145956) (lf 14564384981) (lf 14564384981)) (node (lf 3309861) (lf 6051207677487115059220) (lf 3309861) (lf 3309861))) (node (node (lf 14966579351) (lf 123155772080156) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 9150593972437638709312) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 134703731900490) (lf 6913024035) (lf 6913024035)) (node (lf 3227993) (lf 828753600967917590) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155659) (lf 3506533) (lf 7674755344256643710998) (lf 155659)) (node (lf 11476983971) (lf 9150449837458353291292) (lf 11476983971) (lf 11476983971)) (node (lf 13356277897) (lf 1035945568885227606) (lf 13356277897) (lf 13356277897)) (node (lf 1612353544697692230) (lf 138004682752062) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 1269899) (lf 94567328481320) (lf 936849888569327652) (lf 1269899)) (node (lf 3288703013) (lf 105564659515436) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 1103492968776024076) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 7969669054559328321544) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 116555346771979) (lf 1071978770661621834) (lf 1812127763)) (node (lf 105015642841239) (lf 136352327729216) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834291348) (lf 1130511268944838682) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3449251) (lf 7453160222693544607756) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 1035933474257109016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299327646) (lf 8486466144289054965814) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832803997) (lf 1130517866820010022) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 936830091722489876) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3457393) (lf 7969732114849716273178) (lf 1204363)) (node (lf 1026915284114751620) (lf 954857684640038952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777801) (lf 1130480481410842632) (lf 1777801) (lf 1777801)) (node (lf 16711999717) (lf 1130525565549002822) (lf 16711999717) (lf 16711999717))) (node (node (lf 6346382602072256233604) (lf 12885426187) (lf 909828290939273254) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 864785692495446060) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 134700106907668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 828752500516749320) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509573) (lf 131948912394251) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 138001460477984) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326221) (lf 909804095509102604) (lf 3326221) (lf 3326221))) (node (node (lf 1946378261) (lf 1117010363385823256) (lf 1946378261) (lf 1946378261)) (node (lf 4765294659) (lf 7896161328929044070458) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340830) (lf 1130517867088445482) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227975) (lf 7969741118750436147220) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 936839987327189024) (lf 4630814725)) (node (lf 1035923583015338118) (lf 868392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112163810721930) (lf 137997836484616) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175177933) (lf 1130525566756962392) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187975) (lf 15436144742) (lf 122058139484208) (lf 1187975)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206673) (lf 1130488178931875862) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 999900281473581064) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 105557411561496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227823600260169882) (lf 126458870415456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348761) (lf 134701180649508) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490073) (lf 882806691430170636) (lf 3490073) (lf 3490073))) (node (node (lf 4228128799) (lf 6715389547731715719196) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 8412679173491640680512) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013431976714764496) (lf 134704133701680) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3342673) (lf 882787994900365334) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 105557411430407) (lf 972885277557686304) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 1117004865827602472) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 134706147426312) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317723467824) (lf 6051198663690790535176) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 2214731789) (lf 864793387331960843) (lf 130855172767814) (lf 2214731789)) (node (lf 12550824099) (lf 12482986042) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 1130514567211335702) (lf 48933972369429) (lf 48933972369429)) (node (lf 25636552798) (lf 6124985642184786214924) (lf 25636552798) (lf 25636552798))) (node (node (lf 48930482233367) (lf 14227767320) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576148527) (lf 7896044233139708969014) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885015) (lf 138004682539044) (lf 16711885015) (lf 16711885015)) (node (lf 3309863) (lf 7674521155976508391444) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777241) (lf 131951865233436) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 963882476483821644) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 138003206307928) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 7969741119849947774998) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 1071975468637028374) (lf 548883)) (node (lf 15235113123) (lf 954848888949997596) (lf 15235113123) (lf 15235113123)) (node (lf 1777863) (lf 8412724221582542372950) (lf 1777863) (lf 1777863)) (node (lf 15504007335) (lf 1103496271069052996) (lf 15504007335) (lf 15504007335))) (node (node (lf 42334217805837) (lf 117656804573224) (lf 8191237164420267802660) (lf 42334217805837)) (node (lf 130303739125925) (lf 11543461932) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 1130525561656688652) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 6051225685288554807304) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 117654858416139) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 123158993305676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254343) (lf 1130517866014703642) (lf 65426915254343) (lf 65426915254343)) (node (lf 3383707) (lf 6051225687487578062860) (lf 3383707) (lf 3383707))) (node (node (lf 102815008792731) (lf 1035940071326973976) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 1026920777712959542) (lf 1581121) (lf 1581121)) (node (lf 53332690034767) (lf 1130525563401519142) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277119) (lf 738671705970737172) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3424627) (lf 936849887898239002) (lf 1597587)) (node (lf 1368103) (lf 94565113888808) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1130485978969063432) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040039) (lf 1130517869235929162) (lf 2040039) (lf 2040039))) (node (node (lf 7527046286980775231620) (lf 14227767307) (lf 130854233096230) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 8265096202707324796972) (lf 12819226795) (lf 12819226795)) (node (lf 12396716473473078755344) (lf 1130507970007253012) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974935) (lf 8191093033839028895752) (lf 974935) (lf 974935))) (node (node (lf 117108525670547) (lf 85764591550488) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840795) (lf 125358687682646) (lf 3959840795) (lf 3959840795)) (node (lf 135804653068439) (lf 138002265882656) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 7231862344203410636812) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 1026943867054456856) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1035930175722438714) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130525563669954602) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 130854232948756) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 999892582073188384) (lf 13221568645)) (node (lf 26940786663461) (lf 864791188308672552) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1130507969201946632) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 5460866824533992112136) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 16107233392) (lf 999913472794427440) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 117659958689846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 1103473178237517846) (lf 1728595) (lf 1728595)) (node (lf 25233924184) (lf 8191237149027105013768) (lf 25233924184) (lf 25233924184))) (node (node (lf 100615985488019) (lf 837764092583575576) (lf 100615985488019) (lf 100615985488019)) (node (lf 532525) (lf 126459138850916) (lf 532525) (lf 532525)) (node (lf 66526426865689) (lf 1130507971080994852) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 8191246158425383026700) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 774704903854850076) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 1008911876090445888) (lf 15369543875) (lf 15369543875)) (node (lf 123709823844560) (lf 138003608223792) (lf 123709823844560) (lf 123709823844560)) (node (lf 3473749) (lf 999881586956828694) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122313) (lf 125353386082328) (lf 999917870841004064) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1117009263874179112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 1130485979237498892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507124990160) (lf 7674512142180183867400) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3288473609) (lf 1080966172666970123) (lf 972891881070067792) (lf 3288473609)) (node (lf 11437260579116744491030) (lf 12483117114) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1531270608053633044) (lf 1130522263792844822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371))) (node (node (lf 48929945329673) (lf 15301640216) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309039) (lf 9150422830154240180278) (lf 4228309039) (lf 4228309039)) (node (lf 16711950553) (lf 137999849750566) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 6125012668180596998164) (lf 3195179) (lf 3195179))) (node (node (lf 87046200935750735069642768) (lf 7896026204447548293148) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736546106338197510) (lf 9150666036628746534988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 195719848542276) (lf 16846274744) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277151) (lf 999881586956959766) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 101165404782618) (lf 1138821)) (node (lf 55528357437477) (lf 8412724189696705167388) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712325) (lf 9150621006130030886998) (lf 1712325) (lf 1712325)) (node (lf 16577781927) (lf 1130525565414785092) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098442) (lf 11543085067) (lf 1071975469576552484) (lf 81000834017453136398098442)) (node (lf 129753983303844) (lf 11543593004) (lf 129753983303844) (lf 129753983303844)) (node (lf 14966972615) (lf 1130485979774369812) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 74770012176392) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 131948912263179) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 134701180551200) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260681) (lf 7453178237092054122508) (lf 3260681) (lf 3260681))) (node (node (lf 837756402579759242) (lf 1026937269984591896) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362477601) (lf 864793389076840506) (lf 4362477601) (lf 4362477601)) (node (lf 6376087639) (lf 138000118186026) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3375481) (lf 882795691481792544) (lf 872488965)) (node (lf 56628540203047) (lf 12885426216) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 137997836353544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040049) (lf 134706147967050) (lf 2040049) (lf 2040049))) (node (node (lf 385035) (lf 737291) (lf 8191291208715307974694) (lf 385035)) (node (lf 16040583343) (lf 8855401020266358947884) (lf 16040583343) (lf 16040583343)) (node (lf 16174948559) (lf 1130514567077117972) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 8191120055436793167880) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747794) (lf 954848888546885656) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911276715) (lf 136353804124246) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076770979996205891734) (lf 138003205521440) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195157) (lf 8191093036038052151308) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 136347495776280) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 1080966172667363386) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 16845832240) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342667) (lf 7969930269934786052116) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 104465953177632) (lf 11074183301)) (node (lf 1333091880732508196) (lf 100062672109608) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1495237412451287052) (lf 1103492968507588616) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317645164718) (lf 7231754255613330292744) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433735) (lf 864791188308672523) (lf 936853188446388286) (lf 1433735)) (node (lf 91882494649641645356941328) (lf 126456051843126) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 6107586579) (lf 137998776008726) (lf 6107586579) (lf 6107586579)) (node (lf 1121531563521802424) (lf 8191291192222633558024) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 963857191810515078) (lf 94564040146968) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 15435907174) (lf 1564735) (lf 1564735)) (node (lf 12691900403601495457816) (lf 1103492970386636836) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3244321) (lf 1071967771384430604) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 112160655638556) (lf 10671579287) (lf 10671579287)) (node (lf 15369609413) (lf 1080969471202115648) (lf 15369609413) (lf 15369609413)) (node (lf 6778806339) (lf 138001461477438) (lf 6778806339) (lf 6778806339)) (node (lf 3424599) (lf 828752501456273430) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740061023700435124228) (lf 131950455947288) (lf 7305658340891777351716) (lf 9740061023700435124228)) (node (lf 837765199679471754) (lf 1117010363385823272) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 1103473177566429196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 675614713043927048) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 1026926274868150279) (lf 130856380727384) (lf 5436219409)) (node (lf 101717107957927) (lf 116561118134336) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 137999044313114) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907))) (node (node (lf 50029859676187) (lf 16643981336) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691405487) (lf 864791190053584950) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224275482) (lf 1130507971215212582) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 7674539170375017906196) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 7527109337371195686940) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 9150548947436481200212) (lf 15503777987) (lf 15503777987)) (node (lf 15369789605) (lf 1130512370872401982) (lf 15369789605) (lf 15369789605)) (node (lf 3440993) (lf 972878684648833046) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 7969876227838769135638) (lf 286725)) (node (lf 11476967587) (lf 8486367050803601473564) (lf 11476967587) (lf 11476967587)) (node (lf 14027382981) (lf 1117009263874359380) (lf 14027382981) (lf 14027382981)) (node (lf 1892455) (lf 1103500668712976446) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 94560953106439) (lf 972867685371478052) (lf 352267)) (node (lf 3020251173) (lf 125351439925288) (lf 3020251173) (lf 3020251173)) (node (lf 6376005711) (lf 1130507969470382092) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 7231799291609604079624) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 112157300195339) (lf 1071967775276744774) (lf 1204243)) (node (lf 135802102669479) (lf 126456722931776) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 137999044444186) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 6124994649384040972300) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 963875879145439256) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309471) (lf 9150503894947532996662) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 1103492970520854566) (lf 15101305037) (lf 15101305037)) (node (lf 3326257) (lf 101165002129428) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204359) (lf 3375473) (lf 7231862351899992031258) (lf 1204359)) (node (lf 125905692565637) (lf 1116978477548781596) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777873) (lf 1117015860944044122) (lf 1777873) (lf 1777873)) (node (lf 131407143297191) (lf 1130517868967493702) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 12483354682) (lf 855785095410728998) (lf 112710479093893)) (node (lf 3288719403) (lf 837764095804915756) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 1103473178103300116) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007253) (lf 972852292208558088) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 1117015860944044043) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 125358553464916) (lf 16644513974) (lf 16644513974)) (node (lf 122610110881943) (lf 16442064928) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244301) (lf 101164465258508) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 1008923970718318616) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581246) (lf 9150449853951027707962) (lf 1581246) (lf 1581246)) (node (lf 123710025162911) (lf 1130512369530224682) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342661) (lf 7231871355800711905300) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 101166210138144) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 15033172008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 1103475376321282056) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 199018785882154) (lf 134706148016208) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 647215) (lf 15033524320) (lf 8191291210914331230250) (lf 647215)) (node (lf 62126769446959) (lf 9150620983040286703660) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556881) (lf 1130525562193559572) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 882806691161735176) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830433718291) (lf 1116978477548142616) (lf 47830433718291) (lf 47830433718291)) (node (lf 1126004372998078618) (lf 16107044954) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526426882133) (lf 1130494776941264932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 909804095509233676) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1008892084880736284) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9150539929242110165056) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 138001997414448) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211601) (lf 747680004065984534) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 196619) (lf 118759604551712) (lf 188423)) (node (lf 58827831861283) (lf 1008911876090232872) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 1130522262853320712) (lf 112713566560397) (lf 112713566560397)) (node (lf 24696987728) (lf 5534689829625983565832) (lf 24696987728) (lf 24696987728))) (node (node (lf 7600842271574581133446) (lf 1026920779659116598) (lf 999906881764573252) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 112162668904506) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 1103490770423824406) (lf 14430134419) (lf 14430134419)) (node (lf 2007261) (lf 5682263784414951669772) (lf 2007261) (lf 2007261))) (node (node (lf 13745439023113) (lf 12482723864) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 136355548954736) (lf 4362592311) (lf 4362592311)) (node (lf 136903762043093) (lf 1103503965503078436) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162407) (lf 6124994653782087483412) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 8855464081656258527296) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 138002266783818) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 7231871356900223533078) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286731) (lf 3539301) (lf 7969903249436533407766) (lf 286731)) (node (lf 12013854883) (lf 8486421093999130017820) (lf 12013854883) (lf 12013854883)) (node (lf 14564335815) (lf 117654858448982) (lf 14564335815) (lf 14564335815)) (node (lf 1612353544697692198) (lf 1103490773510832196) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1400971) (lf 1105960) (lf 972878685588357156) (lf 1400971)) (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1130514566540247052) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 8191029983444245594120) (lf 2023651) (lf 2023651))) (node (node (lf 3422773267) (lf 117656804606038) (lf 8191327260602071187536) (lf 3422773267)) (node (lf 100617327796375) (lf 116561923440716) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1130512368456482842) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 7674521151578461880332) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 105560230330392) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 9150548930943806783542) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832738461) (lf 1103500667102363686) (lf 14832738461) (lf 14832738461)) (node (lf 3309885) (lf 972858889278324756) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1335435) (lf 3482023) (lf 828753601236353050) (lf 1335435)) (node (lf 125355399856260) (lf 963864884028997672) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882010476680) (lf 1103463281693196296) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1892581) (lf 134706147934278) (lf 1892581) (lf 1892581))) (node (node (lf 7526974222789667537028) (lf 13690830855) (lf 936849888703545382) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 8486367059599694495788) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540220432) (lf 137998641790996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 7231862342004387381256) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 136348502524010) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228341803) (lf 136353669906516) (lf 4228341803) (lf 4228341803)) (node (lf 122609976631447) (lf 134703328296992) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162383) (lf 936825693675978764) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 123151745499160) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 963872580879171642) (lf 5033730115) (lf 5033730115)) (node (lf 123160269275294) (lf 1103500667370799146) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260743) (lf 1071947980711706644) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 972868784883023904) (lf 9463472261)) (node (lf 1035927981061849222) (lf 16107044904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 134702523547656) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175177901) (lf 134706148081752) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302673) (lf 15435874315) (lf 15973417008) (lf 1302673)) (node (lf 35737416572945) (lf 105565330604086) (lf 35737416572945) (lf 35737416572945)) (node (lf 16174948497) (lf 137998775877654) (lf 16174948497) (lf 16174948497)) (node (lf 206716307161176) (lf 130854232850440) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517438318590189256710) (lf 123151745089560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 532539) (lf 15033253984) (lf 532539) (lf 532539)) (node (lf 66526426882073) (lf 137999715532836) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162395) (lf 909828289194442764) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 6862963500321660567580) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918561476612) (lf 8486466149786613104704) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709958095064) (lf 138002668585008) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375445) (lf 891795194289324054) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 105557411430411) (lf 130855037599776) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 963886874261880872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301325) (lf 138004682309640) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194349) (lf 6124985639985762959368) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288473613) (lf 102263641817146) (lf 936859785516154954) (lf 3288473613)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1103496267982045206) (lf 48933972254741) (lf 48933972254741)) (node (lf 25636552766) (lf 6272559594774731063308) (lf 25636552766) (lf 25636552766))) (node (node (lf 48929945346057) (lf 14362001432) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341815) (lf 837769592289312822) (lf 4228341815) (lf 4228341815)) (node (lf 15101272277) (lf 1103475378334548006) (lf 15101272277) (lf 15101272277)) (node (lf 3326247) (lf 7969669061156398088212) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 136349911810076) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687883331) (lf 9150548943038434689100) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 134705074077790) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 7969759134248457289750) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 1071978767171960854) (lf 548899)) (node (lf 8338730055520019054755) (lf 963856088204754972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564253833) (lf 8486511197877514797142) (lf 14564253833) (lf 14564253833)) (node (lf 16577847527) (lf 1130517868833275972) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 123154362794024) (lf 8191264186018032074788) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 123156845821996) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 134706147459084) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 7231817306008113594376) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 1080981565829988363) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 125358016593996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 1130522264061280282) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 828747003226963980) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 1117004865827602456) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592305) (lf 9150620988537844842550) (lf 4362592305) (lf 4362592305)) (node (lf 6510338139) (lf 134706147672102) (lf 6510338139) (lf 6510338139)) (node (lf 3309887) (lf 7231862348601457147924) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3473779) (lf 747687700647411744) (lf 1597603)) (node (lf 56627600613411) (lf 1116987273641295912) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979623499) (lf 1103466580228128776) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712081637) (lf 1103500669518282826) (lf 16712081637) (lf 16712081637))) (node (node (lf 253969) (lf 14362402902) (lf 7969876236634862157862) (lf 253969)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 14027448525) (lf 1103489670777962516) (lf 14027448525) (lf 14027448525)) (node (lf 974903) (lf 828753600028393480) (lf 974903) (lf 974903))) (node (node (lf 117108525670533) (lf 774704900767711256) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959775259) (lf 126458199326806) (lf 3959775259) (lf 3959775259)) (node (lf 9076798002144061571270) (lf 134704133701664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293455) (lf 7453223273088327909388) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230805) (lf 1035951066443415576) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 102261695660090) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 134706147704874) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195211) (lf 7453367392674450538516) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 12348424224) (lf 10000375941)) (node (lf 22542605918217) (lf 918834384642424872) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1103489669972656136) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994217999302828) (lf 630578716770140168) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433739) (lf 16107044875) (lf 999917870841004080) (lf 1433739)) (node (lf 91882494582086001678942224) (lf 12214550582) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 16712130777) (lf 1071964472581062664) (lf 16712130777) (lf 16712130777))) (node (node (lf 118209782145171) (lf 864785690750451736) (lf 118209782145171) (lf 118209782145171)) (node (lf 532509) (lf 15301689444) (lf 532509) (lf 532509)) (node (lf 66526963769369) (lf 1103489671851704356) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293467) (lf 7674755338759085572108) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1026926274868363328) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 16443621424) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 130851950297110) (lf 3490133) (lf 3490133)))) (node (node (node (lf 22541666164741) (lf 126452897726488) (lf 130856379940896) (lf 22541666164741)) (node (lf 783720904639398026) (lf 117653784674344) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 1130488178260787212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 7969660047360073564168) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 105559156588551) (lf 999913478834339920) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 131953878499386) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307530389) (lf 1103503964563554326) (lf 119311307530389) (lf 119311307530389)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233353) (lf 15435874328) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309023) (lf 7527136373262611120182) (lf 4228309023) (lf 4228309023)) (node (lf 1117015867454570708) (lf 134702523793446) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244331) (lf 828747003763834900) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919820304) (lf 8264961085922410414108) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736550504384708614) (lf 8265105231896812109908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 195719848542244) (lf 1103489673596534846) (lf 195719848542244) (lf 195719848542244)) (node (lf 3318163) (lf 882806692101259286) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 882790193923620890) (lf 1204357)) (node (lf 55528088969221) (lf 8486511165991677591580) (lf 55528088969221) (lf 55528088969221)) (node (lf 14027366537) (lf 1117010363385987158) (lf 14027366537) (lf 14027366537)) (node (lf 15503777959) (lf 134706147917892) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 837764098019508268) (lf 828755801064947750) (lf 95118293082253)) (node (lf 129753983303820) (lf 131952938975276) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040714439) (lf 1130488178797658132) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 101164196823048) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 136347495645195) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 136353133035596) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 137999715434528) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 7674539165976971395084) (lf 3293449) (lf 3293449))) (node (node (lf 837755303000948874) (lf 1035944469373550616) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1441187619047604256) (lf 8265006138411358617658) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6376087631) (lf 1130507971483648042) (lf 6376087631) (lf 6376087631)) (node (lf 3178821) (lf 7969732111551181389844) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 936838887815544864) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 13690830888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 1103472077786349576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549855972) (lf 138004682850378) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 647179) (lf 1138778) (lf 1071971071664193574) (lf 647179)) (node (lf 1071961176664260774) (lf 9150548925446248644652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206733) (lf 1103496267847827476) (lf 15101206733) (lf 15101206733)) (node (lf 16712130791) (lf 101164196954120) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558232961156) (lf 1008892084880637976) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 15033172058) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061472918) (lf 134705073340448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227925) (lf 828753600296828940) (lf 3227925) (lf 3227925))) (node (node (lf 120956816408724) (lf 774704900767809564) (lf 120956816408724) (lf 120956816408724)) (node (lf 15235342531) (lf 918839883140268096) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315920) (lf 134702925594672) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375437) (lf 8191327227616722354196) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 9060024331) (lf 107764488110112) (lf 13221666949)) (node (lf 1400875) (lf 864793387331960872) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1130514566271811592) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436039342) (lf 7453115184498247565320) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695879) (lf 954863185621057590) (lf 999903583229689918) (lf 1695879)) (node (lf 1466419) (lf 12214681654) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 134702523662358) (lf 14430150867) (lf 14430150867)) (node (lf 2056379) (lf 8191327221019652587528) (lf 2056379) (lf 2056379))) (node (node (lf 963870385950048390) (lf 1008900880973791256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356244535) (lf 131956831289446) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449987498008) (lf 1130514568150859812) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3277089) (lf 8191327223218675843084) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 116558702215196) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 8412724209487914467392) (lf 15369674949) (lf 15369674949)) (node (lf 6778806307) (lf 134703329247300) (lf 6778806307) (lf 6778806307)) (node (lf 3490135) (lf 7969732112650693017622) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740061028098951421958) (lf 136348502523928) (lf 7969741127546529169444) (lf 9740061028098951421958)) (node (lf 1417261) (lf 125351037190184) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1130494775330652172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 6051207670890045292552) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 1080969471201902603) (lf 130856783380574) (lf 9731940489)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510599237781) (lf 1103472078994309146) (lf 121510599237781) (lf 121510599237781)) (node (lf 3252619) (lf 7969660049559096819724) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 954865381221548056) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405471) (lf 8265006136212335362102) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224209946) (lf 1103489671985922086) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 7969687075554907602964) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 837755298638151708) (lf 2885984291) (lf 2885984291)) (node (lf 14430101703) (lf 1117009263874228308) (lf 14430101703) (lf 14430101703)) (node (lf 15906676901) (lf 1103492972131467326) (lf 15906676901) (lf 15906676901)) (node (lf 3473761) (lf 999900282413105174) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p42666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43410091e68df7019407c91e1054e021c8fb81e703c6077c7298cfb1a36473c0b5810d01921cbc39887330dee1bec37f87590ea21d140fa818d0b26053a8fbc6df07260e3c18082ff072a33ec6cc816b23ed480602c91ff81fe02028fec1df237947ce13391551b721b7c06880d701c20ae46cc8dd905020a146b68c9900b202b40d191f307160e546a191ef23f747dc0b8816b199633ec8fcc11302b547de12c80f923c201a40f9875d0dfe1c6c03f51f381a245546dc82671bb20a046b6828519320ae46cc8201054a0384178830123e633ea8fac069047e1d9c37b871701ea47848f3816b000a01e28f9c059045200cc8de8d1b03a204346a191e723df020463751e780d205ac12c814d047e47963a391b5904a1daa451c14d00f222863a187bb90961c5a263c75b0667213439e42679bea3764263826706661b7c1158d6d04aa366445082ff0725131e26387ba9143099c19982b91b32376412a822b1ad91eee45188a123c645546dc86970d1a033c0f381e303be394c67d8d1b021a1eec71f91691c62150428f8ab8a2ab1b7c55dc08f23c92236232844a911302448aa48878e0e1db2263c6e30d2e1a3406780d501c6079c0f181df1ca6346c6a1859d0b2e15e48e98e3f22d2112c2a089d31576070423285d084cf1a5c3468a31236a099c0f381df1ca6346c2ce8579145e38fc8b4854084cf28d436f8a2b111a479c6dc826504ce0ccc54c85db110e22244458a3123c60d74263838b071e0bc406882b91b32376411f87690dfe1ccc8f780c901de03d464c8c6f23e3013c04051efa39e10e4379864323db2154381c84f1039131e1ca8a350dbe28ac44691e71b720994443888b1462478c6a18dd9158203e472491db0902473c21c87031ca638fc2d784c7089546d636f8a2b111a222451886e303c6477468d8183137e06fc08991b5075247ae180815aa3d31db406487070e6d46d636f91b50715477636f91dca3cf1b7c8f2c2b504f1478e8f08d42845708ac0108232a3c3071c36f81c90396346c67d91df811a4772060c0c30182472e100823e958746d467d43338666472c56151dd823606828edc2d523b303248ebc77d23ab212c3974ac181fa0b543be86f70e5e0324241848523991c0e36f80f905aa1df43c186f70e061cbc3af80c9239e394c2d785b503ee068c8e9819d1a351eee68d8d4323a6473c04286e30dbe15e45608aa504ca27540c681c1037e1d443aa805701621bec38184510e621eec21e80c9075e03ec710846d1c91474e0d181a5034e332c64c91d180ae02b28e7c48d0916473671891691c7d472e36f80db01ba0e4a561c63b066647241ae91cb057236646ec8ac3224a28da561c259158631ba8e5c33323921b7c1c981e319f6350c5618c6f02d625246ec825904b636645638d6c95872b0c04051c98dbe033c0688392a38b01c415c8ac7840a092a199cac706661b6c6fa4acd80e20ae4102824c958f0ccc1ae91c5085a18e43178c6f1bea2b345638a3705fe1acc6cc86ef04b2471e42c882d8cd21c3e387882ca38b0ccc2a1835d1551470e0688acb87520e3a561c6e10d2a1a1402980550c092aa635591a30ddd0cce1ae91b906651c2e011803704510cce36f91c10c7618bc55b8acb15862aa456384d90d66178437788550e162074419864506661a028e0c6e30d2e1a141ef8504a37f129423a51bd8dbe46ee04681a0a3730d74892471590a21c5441e838ca36f0bfc6fa51b5860237d21c6c6ab0da10e2e1c680e1071546ce41e86d0a3631a9c1ed858b0a091c4e389878ca35f1a9c2b386dca35b083c10886a0a35713cc388c7d70da61c4442351a3a34621428d4c1ed0b81469e050847ea34b1aac37851a38e2a20f436951a181ca16c28cfc6c30d460c7c36e519d8d561b4a8cdd157007146662e084d70ffa465e3e984f2a32b1adc378478990a61e228c9c7d1109e1fea8c8c4d909e50be60a582f8906b20d434047d390861f4a3a6c7110e99463e3e787eb90a61faa8c6c7eb10a620f2386c70d0f160be28c5c7cf0fb3214c3ec51898dbe0d1c1a482ed04ed461e8c286a08cdf19bc3755185806600d42f85183842a0adc13b51818d7a15348bfc14b0a4145f615a8274a2f70acc13b5179879e00643cf884b0de945de376866710a2214c41351758d9e45ce2df91719082210c3fe516f89ae13c28b6c209040e0d2a8b5c1170271111e1dd8446a2d3024424b83bb089d459e0898138a2cb04e4019822ea2c70b5c8b0c76710961df21a5c6df0695457e29985aaa2bb1ebc8adc8250e8d456606c80df0071455e104820b0d41455624c844ea2a7128407351518b0e11ea258c4830961170e2cb85c2a29f01b4040514d822604ea8a5c58708fd452632a86eaa28f0fcc25691458f5214fe42587c4888f024424b84468a7314fc3488538a2871724375513f98be15e463545ad81220ed489f45a98b5a038c2d45141892616ba89fc45f091e111a89ec6b10aae1b4a89dc65522731a5c34491378b1e1baa89ac2b704f144ce21b8646a2631b442fb912f907e201e4278806a25b1a5c34486552257161c3755129886e1602893c4bb099a039a892c6ab0da21bbc891c83d2243214c428511f8246066a88ed11d1806151c60c511d8a9615445fd511b8d621b4a88cc4e109c600e288bc20d0566094a88ac59309b615ea12ec23b04b9) (q (ReplayFast.packedGroup 6 0x198c332848105b12b0e37186850dbe1a5c4ae8955224a060c4b189370db606fc09f82330c02141251acc491a4a336412c816b1291222e15e82a900d2080456184810cc6197c303866522c6497a0c9c17f057a4a3c0ce82a9046a01a48aa8033005a00d444580cf01c6079c331865f089e181c332819303be02b49158229254248ec5188a3523b210e493b4193805a00d4071844f00660aa411a8069032648ac11492a1146228d48ec84392439222e01a802d006605fc15e928f033a0aa411a806922aa1b7c1c7839504524a845188a351116476c24084390cc6197c22786070cca487693b8daa833b05fc15e82a922aa1b8c36f81c7016e4ad41c9838f05e20c041ca928d011a46f40ce8033004e007c08a81c5045247fc950921d01814a369468ccd0392333a95ac1c71a4a07240e58d0524a23362959c0c9240e1dd294fc84b0ee54a2e94f928b19014ac66d591691b4d4abe04782b50dbe09e413e827f03f62b0a956c44b1916114401e8098a5570324954d23323954a9e41d8768a54b33646558c492547059c0a652a184aa0964620529f851e0a146a5529d8dc6007c027805300a247f490b8c790382347c6508cfd03560a3c12a89bea5371d7494cc83b0e354a260348259251147c607480f5188a01b48f852979b1245a46c2529580ce032491a8152a3e303d40778c4523e231fa949c50f0a3e16cc6ca529181fa0322645c09122d2112c64584651c4d4a3e07c80f518794a360e581d119f94a2e1408c7aa51300fc03c5287909a1c928ecd1d905ad4a1617891caa507448440252819c4e49e4722527f82020164056527d909a1dd2919d2330ed149ee034925ea4f3127492a52779b12317c92f80f522c549d60e481a701920264939c72f10961c8a938c05b016149be045804f015948b6371804f00a2070a446c48f11191c263d9870781921c2439c46f78ece1db437b87070e2e1ec491646ff8dfe49b639980c8a4d7032439787330dee1bfc38b87ad245b48b403e526981920fd4399926790761eb2932c29304f1498e034806b1b0949860fd827ca4bf080412043fb87620fea446c08b111947ce36f86990d1a0c648f9525d8762147c1fd525b806609f292cc0690dbe08fc8e581fb1b3a495e15a827ca3bb022c69481c90396341c8ee8cdca4ab14cc2d952539b9645a46e35251811a4772927d1691c5949363a2814ca497041c08691fd1a09492668791691a25491e0869230a48b01e4002814c85b30b640645243810201440298ca4a483025c16a8725109a1dfa91fc051010148f6048848f01cd48ee37181c11902352c6828d251b5636d414781a70af2275291cd235019148c691880c8a46f20ec3a252358e8a48ce41d8732a4631cd48ad814ca3eb08148fa42d98e6e0b643c2c7070f0948be0e881d519f148b600483f4a45702140438d04a453081402c8228a44f212c3a152258116068c0d280ad00ae329290dc079242303248ead1d50e2d47be28f8152a3c70ae403882ff04951d56412875484cf1b7c0678aca82ff1b8436f82672436022c0bf91b705720a74106827ca36f05fc6b6921b242236648db825723dd46de8f191b6a4470bc41ca9220a43b458416a51b7a36e37628f7cc6f009e453a8dbc17f1ada36640fe921b0116099c13f86e10dbe0a7415a827d006647f468d8085236e2b0c07c8d42a3c314dc0ae51b78dbe0ad490d808b04fa00a49088481239e039c0f38e5295870aa403486df0192476c39983950dfe0e2c3b482f1047d05fe90d921104ce09fc36f829300b236e46ec8087054e05fc06d81c703ce078c7298cfb1a86473c03380f901921ccc37f8769236e366456191db23960e54178838a958709648f7417f8dbe05fc37dc2b907260e3c17f83a882ff350c90d82671bb2488c63780f5052636e46cc820100d2487437d81a32402346c02c9211011602bc153808704fe1b7c8f08ac307160e5416a8ac10efa392437b846d08ca1bd43b98e211c7e09a402183af02fe00623ddc7bb0ecd488e90d80592422453a90ed21b1bb2016490891b71b32096490e51b780e20ae410291b7049547ee0e8814c8df71bec6a151f58c5e08ba37dc6fb01ba47d49118c6ea3eb1bec15c8d9901ba376436f8ac307160e548fd4ac3a436099c6ec8259052636e410082a705e247d45615223a43601649088080a4430b548b0823ea43f212c3b346fba436099c6ec82931b72016490886df071e0ea437d921da29e31ba90dd21704cd48664268750a42f1b8436f829f0546023c15a9212a423099c37086df01960344908829f242b0a8c909c20704f9484613386df019e03441c78dd9072a472406980cb04fe028c08080ff089639246a183a918de38fc8f082ff00ca02246cc82a904b22b028a3c45122d2119c2328e311c4239240358485075a483472984990b5e16cc2da850f228d483e42587a8a41b121403581d501921cbc39986f70dfe1f143d684ad0b260fca905c0c924131d44903c84d0e61099e1338df4a40b1d640fa51c38dbe470a901d1d50eb1480636f91f7811a06728e9d1d3034e022c64c51f387520e2a133d1551b72099c012802700da033406d80dd237a31bc68d8d4323a61bec6ec42679bb245546dc8267050235b41428c9900b2022c15391f30dbe350c8f0920118de1bec0d180ad019e47240ce82f106020bfc68d8cfb1b32) (ReplayFast.packedGroup 6 0x1d1c0e380d500ca1b7c0b5814d02a2041c2c99321833e068c0fa5319904a1e52956c1c701aa019436f816b029a07cc083931891db077c47682f3255a4c7e12c8dc0a407032490181f891db077c8f880650dbe333c67180f305620e9c983825907364b3c1b788eca59f47c466781df19c60e6c0f08cf9263a071c07080c90e5e212c3be82db0cca4b3a98ec48b091a33b48b48ce8a55b077c03282f323de34b4079816b00f21c5c38c884b109a1cbc3a18725255a4c6e1548dc0a633068c0cf52ad83be34b40b580f303c2382c0e38065255a32d4084814f0a3e37f48b48e0101124c5e24580c8a55b077c69680f303c2382c0e380e301aa019436f91d1022a321c0cf8083034603242458487091a4ab470053079b820bcc66e5301855a080404387350ed6032412386070cc6473c7295213a60209649838dbca40f006406492070df11dee3fb877a9a9f1b7c6a78d9d011e484a983d30104b21b34694817102d632bc66e9309260d4c566558db11b6a044c988530fa61e346a989c6d5105b20b4422531180de0794293815ca61f0cec6dc47a390761e8a986c22f2617081c14f5309822647aa983c3a706554c163cc87b2a60335e4366832b064e4c041d3530384b635d2980c3011a4605ac66b5273a4e6032297fc0590526081c11452fd8e620322904c33b019248240c5453f819214fc25652fb819212cc29fc53f0e5d4be60798d22a5ef042c0848d0323e2335a97acd9d06763702979c08f25a5260e0b38982a5e34a6c0f952ef85fe0e9a976c20523c534f69608d3ca5d7044c03781e302b54ba603280eb012e01ec973d2990e4d4b96086814ca5c70cec13452e189b6164c2be52d789b213c296ac08704d14b1e96380c8a593023437186df003e017402c92c8a5a71b7c96a478d93aa1e3496b92d28e571cdc39580c9090e122c24692ad1a694b5e0ef83a6a5a727544c789789a13019407981cb03e6053464fd2370eb9263e8de811523e2472464e898382e2333a3c6c9d523e21e3434c868d0dbe260c18b831903be0ae41c7498393aa1b7c64f8983069e263a64fc07523e24b0496e8d3c93ab1e345268d0719fa275461c82591a12340c17f83051a160e9c666816b25ad27569698c9f00da014404080d113aa346a96fc7ad07e94b7636d832aa5b71f343cc872ca5af1b7c96b52d98ef61fdc39547078e0e1f3296bc98306c6263a969d2d3187225e467e8173085a345a96ac20d056609f2969c97902e233f2968c979165604ac4f552cfa3e2038c966c65f19f5475606491d500f54b2e00f804f259307140cf52c7904a1cd2960d2c1199e05dc61a52c182de05b461e4d3d99ea34f40b58c668f1b2b7c960836f0f194b1606780db247d4b0e1d883f2a35713642aa91aaa5831b7c57a478d8dbe2bd43c68ade90bb21543f6c84f0fd91e368928b6525822d1435b86e30f1a1e7442e86f10b2216742cb8b39169e15ac2e752c185c21adc52682f704764afe31a8b5ca57b0af40bf52bb8b8245c436948419086210295cc73701914ade68591f119c54a763ef880310b51f4642787d0a51b09f46cf4b83872a1b7c5c1928ca52f1b7c5d18b8386de0d8c5c1528d86ce2dca93bc26f0eee1dd441d884d0ed21dfc8e5925f06ce181c16d86650cb14946332865aa4971ad42cd86f0a43b023436f921ca477077c1c9521d84f609e401980e1237947ce021807ca3e3077492851d1811a1b7c8e851ef811a1b7c01e803f190e32d48e8c115036a067a8e4c16b02ce32828e1c2bd227f1254565c6710cbd2146429885123491cf639e884d0e31064e0c9817e946b033c8e14a3180a628d2167d13f1871064e16782bd0dbe064c56542cf857a064c8aa868d0dbe1a5c07181c703be078c0f3866324560ea48f986270716150417891c91bc637c41678a310b3a28ba167c48d05860b3c6708d090a3e043494a51c9955a2aac2ce8df095870a9c1548d70945b12842d749d380ce36d46d3924b03b247ba49bc3b10031064e0c9817f057a31dc1ae8a29145a24dc4e982ff19ae348c68189d5188a096c0b58d4700ba08a40198ac293ab014451a49d3832605fc5148a2d057a31dc946915524561b7c1c58393072a038c0f386630cbe199430d8cd71ae247c46ca8067054e0b644e6c48d09164a5a49bc2bd18ee1b8c34686df0d2e06fc8e8807105fe47241c98251049603540f3862700421504056819d126e27544e689d30296167467c51d18dc606fc66b8d231a0632a40b281a5126d31de36f81e306020e4a516c17f057a1b7c0ef91fd072600cc00f82ff146a3114114825b1a8d26fe07f926e8d0b04548fe4233819e03548e8419d833a08cc63981a518ed08ce0d781a7193d06766508cfd035631e20c9c193033a05fc15e91550dc61a1434b8a35003e013c028805300aa4a748fe91eb0382142c07c8233145a48ac12a89be945b32940b28cd2937f455444589bf145a04ac6554233929209541194a3580da020406989558cc618cc32f42338dbe25544ae8053245a34040c18936832706740bf91550dc64a3c0c9801f23fa48ac8f58a35111609649508c3d186a016402e81c1185a30c40d78165126d064e0c9823323d701bc0f191ea846745540c991fd245605fc15e928f033a0aa4034835d146a222c12c92a1187a30d461c8ac302da319c36d823306560e5431791638cb6))) (q (ReplayFast.packedGroup 6 0x16a470085b526054be606780d5007600f40218c8725f237e2981c0bf1a16021407981c700ca01ec38b871b109620ec37a875d003207d41d793031bf14a3607080d50dbe07ec100928ca607033c06a81a5034e32d4643805725f311b405752f782d603cc0e381a325f207d43ae883b0e364bda97cc0bf0dbe0bc41c582f31a1604340a281e902d6071c03285b50b52143c0a7874310961c5c97bc6df05e20e2c0a2816b01e6019403f8259260d1d4e3a98751107621343a2875b029e07d491cc50f0b6a16a21b0c3950dbe0b0c178838b06ce35f2161c16b01e602fc0e3806506c2260c681808525ca1d0c3a3884b104a1c5c39a923901920b0c6a38041260601e2161c0f3019e035403282c300f200ec01e8c7f015a35d41498ac285870b0c6ba5239939a36540f392391af94b260b580f304b20aa44514d818c0e198a4c1c16b038e01946c092e50e861d1c42588250e2e1dac964825904ae038c0708d4f04020ab412386070cc637621b0c3611b020214032816b038e3604972874310961c5c964825704b21d1441d8753021a068c0708983031a062c2bc8d4f1baa097c0f392f4a59305ac07981c701c20194451807905520ab40208d4e9b0305ac07980bf038e360445192ad8552341a6c0c0bf04b2341a4c1c1a302d603cc05f81c700ca260c41287470ebe4b940a881f51a26143c2da91690b52343c28f8d18930705ac079871d0e561dac39a86e3017e070407981c701c6038406a80650dbe010c4c191690896223423380ab1c22385c13c84851b460ab40644983800e260c650c2591b95260e0b580f3038e038c07080651146090c15886071c02198c8db472b80ca01ea1b0c6e3017e07040d1816b01e605140e380e301aa01946818085021a4b943a187470e8a212c412883b0e2e1cd43a9818b031a0d846c4844b08ce4cc46c04361810a071c34c868d0af236540f3831d1afa2e0c1b08439019102fe0e380e301c2035436f81df03c21cac99080bf130635f46ca8d23267235c490e827d04fe00cc01b819f089e068c6c48089194248e61cd8d74994305ac99b92f903e634243af92f7104a32a439491d1012e31fa4c1d32103c247c407180e101aa4bcc99e89111306122c243848d239e198c32f86271c4e388c260844a92231b8c3468697010e020c0448d25190236ac9589169111a147c2a085d11b5a16ec4884983a5e6077c0e380651306367c69280f3247232840645239a5e647be1558d9c99434c849798d2501e6077c6cf80bf0e5e1ccc425883b0eb21d14956839b1b39260e99081df23e2071c06a80650dbe4c048f7898302d634b499f8ca1055e00f408a80c9033e1cbc0d1884b0e46025c13f82892592347a8f7d301017e4c840ef81c700ca4d0400291ef029a0abc91c5341a6024cf405f932103be071c07180e101b6035403286df2682067c0198035020e113c0a68747104a1cd43d780c9055e09347008e0d0c0e189c92e8dfca60301d4980534180ea4c040ef934503464cf405f9321038e0194064872f0e664d0c425883b25d21d643a2828502a24d046945345855e0a9c6e05343817e4c840e380650e5e1ccc425883b0eb21d140a6815102124cfc9a0c59b03e94cfe63c91d119414b2610292c904514cf697980bf264207840ef81c700ca382c6a08db501e6021c157933d01921cbc399884b10761d643a292ad0736375299ed2f303c236d404393211a8205ac07180d50dbe4cf471d9169089e38b401a83b5090a067c70e8e450346010c4468c9525d20a146ea533d81c603842448e2d1ca64cee3138662817f02fc0f0872b1b2a4b3c72940bf8e56077c0e380e301c2035403286df017e4be46be8d23139a4ce46b8921d04fa09fc01b8207089e351c6c480891aea0e6c155825b23b54ce63959337139a4c84691816b03be35f497c81c700ca021c15791d4a66f00f401f8c7f23a232a299ac0652663010c03d40bfa642038c07080d50dbe4bcc99880bf0916121c24691cf2562198c3138e231a66113c645816b006a00f46e3819f050a068c974533183be4cc49678e0ca6634bcc99892cf1b714cc699887ad10761ccc0e3806500ea021c157930101914cce1cd82daa6634cc497982f12642077c0e380e301c2036c06a80650dbe092c0198037033e113c0d18d351c0236ac079816b010e0abc064872f10961d641b381f2958f038406d8ac6a6630bc499080e101b60194128860724ba4b3c30f8e30a65f181c1fa532d8c0e0932991c5bb09654c868f8872b19ae33ec967c0e301c2498630d866291db181c3318cfa91bb038406a86df239608fc9308cd88e5747c40ef872b19c60ac466780f311da1a643468235063a01941d38cdd04b20e6c46e92ce8e5701d4395930181e64a3c694472b91da47c40ef86990d1a08d418e81e1038e038c07080650e56096412b8dc11baa34a46a79301104a1d1c3af9323264e4ab2395c8ed03c247c40e380e301aa019436f93210562228c4c1816b194235048e8811518f2067c04181a326561db43fb872aa657038406a86df239608fc994d2611a49228e03292450fee1db411f8013000e228a922c0650e3e1d249225233a4660912990c8ed03be07840e380d500ca1b7c8f78d2d1c1603cc0b580790e2e1c6c425883b0e861d740a68151020e166c99053278dbe0d8c5b753259a6a45a469953238ebe) (q (ReplayFast.packedGroup 6 0x7a496791ce83d3164433280bf04664bcc91581c701c2036c03291d302fe07a446e91d704b646d41cd82d904fe35b4924c205049a18ac11551b5a36a35528ebc0c90e5e212c3be92f30e0e4ccc102824b060a37728e9d2cf046546d66ee8ac7860a2b1a46ed3450556367a383c0c923b21cbc425877d2666367c1408d54846702fc0e380e301c2035403286e30dbe237496681e323a6197c332931b0466340c6918d7d1b2a273404280f3074e35d41cd82d904fe09e43388d710ba2363419d85bb173d08ce07091d311ba035403286df04661c1c6a080f3249237541cd91b503f608048eb52498e0e237499e51d784fa36d2383d31b01c603848e986630c0e02fc0e380d500ca1b7c946870719fa03cc5b691d704fa00dc0fd844f23d2022468951d7a456341410091e896db122c24692488e0f4a3498d80e301c2474c3318607038e0194042870716da475c8f4848b091a4c928ebc0f51a512db607080d50dbe07ec1008b6c8e0f03cc042928d04664c6c07180e123a6197c33281c700ca4d0c38380c90736475c16d534381c6038433180d50dbe122c246931f073646d40fd820104fa4ac298fc6191b8d4a3607180e123a6197c12c8d2901e619c438384871b9d1c1e05f8d07010a34a498d81c700ca1c1c07180e123a6197c33286712646373a119d31b01c603848e986630c0e4b340f188dd0466071c03292b71a5a4a34705808501e64d0498f91e8a683122c2468e0122d237f298dd2cd03c64d04158931aa6834b340f18d7d055635d28e9d2cd03c6474c994cd99056238328e9d32b259a078c46e80bf038e038406a80650dbe366468d8d431c1a394c8e7808501921cbc425871723a636e413e82071ada095c99451d3817e346c04281c700ca473c0648731109a1dd43a880e3019e035419d820104d209fc8e9818b031e005400285791c7e45a42258e3108a249d464c888d241a3922927d24f1c754ce606493318e5e212c38b807ca65703cc6a152cd84664b3467d531d880a105429d52cd846602fc66688dd19f2035407186df01c24cac66c827d19ae081c6698257263a4b3404281c700ca198c303933123d20aa466e51e9a3d20902995c23311ba33e498e8cd7259a02fc6668085038e038c0708065055a33ec3318607265609043b687f70e6e0324998c0f519b9237611981e519ae2374995c25919b9237611981e503ce338c66788dd07363372476c367047d237611981e519ae4b340f38ce30562038c070806511ba23b412052cd81c2035436f81fb040209f466c48dd80ca08cc0f281e719c602fc6668cd7199e03cc46e82b101c603843b3884b0efa4c1c16d86652599237615881c701c2035436f88dd0ece1da4425883b0efa1e4c1bc833b19b209e413f82d519b94ca6020807c8a7f14fc12251b58552038c07086630cbe181c33282410a7f458416d4233846614fc9989339236a038c07080d500ca1b7c69480f51a86198c32f86070cca0b6c3c0883b0ed2090492f932896db09f4692453f846602fc29f932b16da33f2995c1e71a592db69988233267208cc29f8d41072a2db46965327909e20ce419868096db4cc411986df07160bc45b691b5855234a25b6c065021a2db469a848b010a05140e3807526561db43fb87370e920324972815301ee34f428f8d39081e34ca5b6c1c701c6038406a86df22d2113c69980370a3e09f40a98d250e8e0ab48da91ca8a7f4cc41198145017e1a64346835d05e60c749938b8316da33f429f933d267f1b7c529c36314a54cf612c8dd48a7f0bcc1588145038e019403a853f1a7a4cf4972453f821a02140e380650a7e34cc99f8d390b9616a42878153267b1d1c412876b26794cfe0e3806501ee1214064873310761da499ed32b26730964694453f810a071c03291690a4a34d42d48439086e16d42e58d3901ee14fa99bc7c509592db6179932706c616440a2868d0dbe1a5c2cb859d16e22db42b4853aa66308cc691532186ce2db2981c367264d4bde36f8b7d06de2e72119c23301c603844aa817e930703cc1b0c06500fd0b0e02e8138846708cc1b0898284670d840a280bf03d20b0c0b580f3038e01946818d7d021a4b9497b8d090e8a31fc0d181a5107632a43c98233260635c4157836d86760de21b0c145017e07a416183611a0635f40d4836ca60709fc03282931aea351c155825b00820b5403c92f9a5321e021b6c0bf1a060b0c0b580f3038e038406a80650dbe07cc3a9875f06da0cec4128d710f0609f413c820704fe35d46a3825b05a94bde05f8d03010a0b0c0b580f3038e038406a80650dbe069c0f987530ebe0cec4128d710e5209e413f803d012d1d4e08680850ea6062a1b0c361074e4bda1b0c0bf05e6342c042928d01e605140e380cf01aa019497c8e05260600ec01e8043190e37e405680af04fe119c9838e0104b20aa424191da858705ac0798145017e071c06780d500ca1b7c1ca82c305e20e2c1b082f31a16021497b928d25f23814981803b007a010c6438df9015e119c9838e0104b20aa4241921100fd4c0e05f8d0b021a02140a281e902d603cc0e380e301aa0194371807b0e2e212c37a87430032053c1d5850f089e16a470085d5075e0ec46fc84091bf94be605f8d0b021a02140a281e902d603cc0e380e301aa019497c807b0e2e212c37a87430032053c1d5850f089e) (ReplayFast.packedGroup 6 0x20ec3e287510eea1eb43b4818b04c6197c33186650c0e49cc711933b1b120bcc100824684c738d424380f701b2037c069849f1c46099c13182688e0f15e40c380bf0dc21b7c0378707092a197c912932d1b56372c9a980e70116323c14f8285113d4d4e6e58dab06ba1b8436f81011a6a0e9c647829f236b0a148da532d81224d9c22552258dc21b7c047827904fa039c10393628e0f01bc1ae81d5030e021405f80650dc61b840c4825f055e489404891690936112c22780e70cbe198c228803700460eac1da80e90cca11fc051861b0c5608b49558e271b0a34cc6e3848704b21c1a955c1d5010a019424693591ac6363469c8dcf04ae1c1a912c57903aa02140328e3501ee121c064872f0e66212c41d87c50f5a489432f86630cca181c93986191c4549ce24380f700ca12cc2c983f8a44b02142bc8e3501ee0754032848701921ccc41d87ad0e6221343ba87510e5e212c3e2806f017e0364069849f1c46099c13482630316041c00a83f3241b143c0ae426780ca07ec00b820107ea4cb46c4426383461b8c370827f04c602b4059805b08e9098e71a8487191e02542cb84ac831315e40ea808503124d849ab92b0831338d42439352830f061c0c1818904c6483491280dd057a099c705522599f202fc36f92251c160e4c1c782f1072a34246a052298cca0b6a912c6df0676099c6da8029004a09f2906c183030e02140329225241a12949ad82a5057a0adc9148d9f26823704075803d050a49cc04b520da44a021437186e12556024424d844b089e11441d583b508fe024c9ad82a5057a48a49069324a6b74dac955d2250af2098c0c48183017e1b7c9a18e01057a0e4c1c782f1072a342469a52258af21b7c19d935b0052009401580dd01be09f491242638312061c037826304ce382c15e893798ee37c2392ce45010a120c3928db5055a4aaa392ce45090602149578dd484cf021405f86e10dbe0cec6da808f25a60adc13c936104fa365471d81fb040e0ac46b482570082099c722849526c9099e03280f7090647a406486070e62198c426849f0df224dc716426380de4d6c1319325057a02fc63b85791bce024424d826684c701bc9ad85790312060c0c3808500ca12349ae936d094a12548e192291c0203ac01e80910896113c22883ab01321c9c392883b109a1bf4398801904c603229b6c57900de4d6c37186e11bce024424d844b089e11441d583b508fe024c9b682a5057a4d64914536d8af2379c9b5c49b12a94da631986629bcf380415e8de6a6cf1324073535d80de02fc9ae809109364d846cf82bd18ee099e13380e6a6bb36ac70082b51bcf31dc6f3535b8af2061c04280bf0dc21b7c19d935b2636023c96982b704f209f40fd820726c2388c9ae849126cb039c9b1c10105454d8636f935f811e0adc13e80370936113a9aec0651c4638d46c48d5f093e03dc24382b104ae198c30391e8a6b70cec0c39356a6a7019436f8dab1c6a023c96982b701ee4d4a9abc48d0af202140329357094a12545658dab1a4a4d2c048844b01e600f422891ef24e92b2e24a82b715954d5e2468579010a1b8c37086df26aa024424d844b089e114401b83ab076a11fc049935726b24d2c15b827ca6b30214906c0f724194d5e36f82a5055609f46ce535580ca1b7c69a8dab01e6023c96982b726a709f46c482070562357c998c0c904ae01049985351a676371a9a7ce530a3e33ea9a6cc99111a3922914ce0b1c0a321c2bc9228a69736d46408dad0af222346d540bfa60202fa9a4d2f31b714d1e032800900f51ce639c80c8a68733e42bc8ceca67b493470653259bfa382c8b485791c014c6e95885791b694c56228844aa5f734940d28caaa5cb059c03d52cf82ce053a966c06502d6053a946c021049949ae28f8ceca49b0abc6dc524985e2092a912c44f1b55474e2dd92fa9beb4a643e44233855e0cec00a8017032210ec13740bf817e08cc9678dd8817f08cc96780be98f7019493547538a3e123438483f8817f02fc6a141e98a3e4a5205fc0e301c207a432f817f0ea607a411980e301c2197c0bf83a718f6474c97988dd017e1b8436f8e0d1a3636e48da829d040a08cc97980bf261e346c0e380e101b601941258df505e20c141bc8cfb0f2605ac086883b2499474e07180e10cbe383416582cd0dbe297c07180e10cbe02fc11992f3261d34260b58d0898f708cc97980e301c207a432f817f074e02fc3a986df174a4c3c7064753873638320f4c0bf04664bcc91581c701c2036c03286e10cca07a48e9817f0cea0e9c46e875304fe0a7414f8205111a0934125861f05e22b1c06482d90e660e6c41d8d0b18f61d146a5c16b25c92b1e71884891c7d1d4e05f823325e61d4c0b5817102ee31ec9248d4b244a0a045635249a62a3362912c2851a9531ee70581e519c51d4e33280bf04664bcc9158cd3251a31ec01e8753050a352c68581a725d1352e36f91b51a351d4e05f81e504664bcc0e380651a0a367c66c81a7073604343a9836f1a11334e032804104b601e438d883b0f020b5c99982811b3d31ee11992f3017e071c0678065251a07949248cd31aaa340463d92251a960cec3a952498466038406d9248a51b038406d92491ad1475e39780c8958f08cc8eb81e51ad22b1c6f85229911a38028ebc16b18ea48a466951b587360cec55141e98466)))) (q (q (ReplayFast.packedGroup 6 0x10e493c831d19f62e0c08682f31a862dcc0c18d08a3df36e404792d31b320d7499481d3010a02fc03280c90e5e1ccc425883b0e2e1eb46ec825923ce38c493c849d19f616cc08682f30a1e4a528f3c3b1011e02fc03286df07e601f4287803d008216cc64c8d6d01ca4992392c1d3010a019425091e725e60aec99d8da724e21c943d6883b0e6647bc06451e7817e12842d981d323e6479c93892790a4a45846b88db11b3a33640b7825924e70bcc4515271a44a388c6d384831596389a912c489090a36ac5658e34a3e70aac1588d74a3cf02fc25081d3010a0194064873310761eb43b4872523ce369c8a382b71b01479e25085b30a1e074c042927922c235c40c48cd8a2c30adc30c8662a28f019436f8d851b4e371c04782b704fa09640fd82408e4b02fc25085b30a1e0194961935483130434179929482fb05f4729872502fa062470e81d5010a45848e782af00ca0324399883b0f5a1cbc42587c50e4645a47188dd9228e02449a68e49050a123c98a8776a2c303ac07b934ca28f0194048859d0b2e0fcc25683ab08a21132392c17d0e4a38760bf8e0c8e4b0624048817d239e075404280650dc21c9407282a50896113c228803700460eac1da8e1d25e64c6c6d18d9d26b2010c07a934b0192024c397829f10961c8c3cf809b07a24a2c2f9822c9c3b062439280e5054a387407a80f7244a22346e74e1d82fa0624048844f076a473c0ea808500ca352e064872f10961c5c650c0651b323764710825923e51c960c4817d19424d243924ca1812202fc36f80e901ea03ac07b934b04fa00a4073848f1b9d1c960be835d265206248e781d5010a0194064872f10961c8c3924777807a026a392c091010a02fc36f8db904f209f413f8037040e11346b68451228e010404d8c98831315e40be8e3e830f019465091ca82fb021405f8065030e06240be809122d2126c2259361089e38b42288db507560ed470e80430e4a39144468c9501d6227c15282bb1baa3654142820104b209a403e92990eed227e048849b089e00ac996865e8e4b021403280f7090a1c9415282bb057a37546ca8e0b04b2074c99c4725890a03dc32f86630cca181c2579145126d05f60c48187010a019471d817d092a1c9415282bb057a0adc6ea8d951c1636d407a820104b2074c44f8e2d1a9610e493b4d4b80ca0324397884b080e1c5c8f98e1c913f1254244859f23d11c9689f817d831238ec04280651c8a03dc241817d01ca0a9415d82bd056e37546ca8e0b1b6a096410081d3113d061632c8665050647620bec1891c763914241818502fa36d439281c91a81270e12c82db22c2472a392c6630c0e062471d80bf0dbe352c70583930e4a270c6b4c48300ca0ec41fa4d4b8cc6181c24180f7010a019415780c90e621ccc426883b0ea21dd43d68233126e270e30c8e2c926f01941fa417d8cbe19940c48e4501ee061c04280bf00ca1b8436f808f25a609e413e8d9504fe00a410380e71ad2095c6ea82a30552476404f817d138506160c48e3b1c8a0364069849f1c5a0ec48f38e0b030a36d46a58937245d48a68e587670dee379e42586070efa48a432d4d4b8dbe02fc1c981891c760ec424180f7030e0214032872507ea181c32d86651a960a9c6ea4d4b890603243978731109621343e287751bcd1c961788e3b090603dc04280650f5a1ebc41d88250e661d1c06482ad1b2a0c446a08d4b2685061605f86df07260bc472280f7010a0194969827d1b2a07ec1038d6904ae010403e871710961bd400c81850e49479e0c4849f1c5a0ec406980d9090603dc0c3808500ca074c37f8db5055e032439787310e66212c426883b0f8a1dd43d683f50c0e196c3328de7895e114421b845308aa09b470e8c9518f709fc93846ff80ca1b7c969827d1b2a081c15893311ad1167e30382638ce219620c4c189094a098c15b82bb054a039406b857903aa021463d91690896223422783ab1bce489426080650cb2181c37f8d851b8e09642cf46ff80ca123437f91e6a44b03d40758c84a3cf019496f4de78af207540428065269636749588d7101d600f42468259267131ee15b82bb054a03940328dab1b96362407a82590ce2167a3b9c07d0e2e212c3b98bb1850609a22cfc2010cb2181c2cf91e88313098c15e82a501ca035c2bc8189264a3804702844b089e11441d593588313098c15d82a501ca035c2bc81d5010a01940c48bb122d2112c227845107560ed463d86070cb219946f38d8d1b9e389c70b825901ea123402193389bcf0754042806501ee121c6adc0c90e5e212c669c7c5095d31ee0ea808519a636346e78e2704b203d42468c7a99a70754042806501ee121c9ac8d851b8e080412c91e89763019471a8dcb1b1203dc243820104b2227e06491e90e5e181c42586590efa199414182d684c744fc13189548e0f02fc36f839305e2372c30d82a71b1208048f38d3484c7061c13185790dc61a3436f8697093e126c7118de70a824d0c28f85970ba22ec2131d13f04c5099e36f808f04fa00a491242638e0e0d7405f86e30dc2062412f82af04c602448b4849b0896113c32f866308a200dc015802307560ed433280e708fe03a4051861b0c5608b49558d5b19d234cc6e3816b19a5098e0c482af0e0e15e40ea8187010a01949a18e35021a03dc24380c90e5e1cc4399884b109a) (q (ReplayFast.packedGroup 6 0x4d5e64f81f8a6ab0fcc00a83b102a633b29a9c6df1766166c5d7534d83a638729a5c1d303aa382a99dc59b0ee508ce399883b0f5a1cc442687511ad224dc1198e00a46748cc064532d855a472a97dc0912659182e100860b031d4b0e42687b6889702442254e1180ca3842927c4870906493a960c06501921cbc425871700fa001c8f44e1187e60eac1d88c8b1c7d1dce03287310e66213441d87510f5a08cc1f9426d81be05740e980e501b2021436f8033020e044c13e8191031a0cec97d423383a605f404280150762064419d935482fb4c04136817d04660ae4930817e846705f43b9826d046637f45c18e0c82fb38443b9826d046638740be91451b1a373c154853ea28b470c70e417d82fa08cc13680bf0b6616bc70887730b6a143c04280751afa37f46e092c31a5a45a493c916115864b040e48e0119c6367c8a28439021a080496687430e8e212c41287590ef207d40c1826ea28b1dcc0be80bf04da16cc2878233010a01946fe92790a4a338c704810d03a205bc3d9c0c9246a053a29fc0bf00ca1b7c15e838f0726197c331839505e219943038619263e361412c853e8ee709b4119877311e638723b9c2331c3a09b43b99331228a12240be80bf0b66143c2d782330f66035c15e8e051c024cb625f844a8f674cc405f80650dbe197c33186650c0e19c47028d8d1b9e4cb41c7825907ee0e543d95331854a197c3388d8d0552373a3d9c7b305b61e643c3532d87560ec46458e34a58738142e58e08a28b05f405f826d0b66143c0428065228a03243978733109620ec38b87ad07e60eac00483b1191601f46e582591b11451611981c912aa0af4696477382fa02fc13685af0b6a16cc287823300ca451470e82bb0ee545160be80bf04da16bc2da85b30a1e08cc70e8e39890a01943b982a5057a0adc6cf8d7d1b82080412c8e3907e60eac1d88c8b1c0138e63d487b110961fdc3e2876d0966090433286070cb1385e18883929c2309b40be80bf0b6616bc25286e31a9715a42ea4773890a197c33186650c0e1dca645c091089d1dce1fc9145096509b6119817d09423872119d30102fa352c157833b046610c424c826d0ee62eae47991cc8ee702440be8499089e0ed48b48e11010a36146e382590402010c032877284db09b40be82330932352c2428bab11e62ef60488499089e0ed41d58035005602fc2d7844b097e0abc04280bf00ca36346e78e1704020964021807d0e2e212c37a87670032472c08682f102b633c25d5c09102fa126405f85af089612fc724426d82fa02fc11984990b5e16d42d9850f0122113c1da83ab089611448b48d4b055e074c042806501921cbc399884b10761c8c3e287ad258638440218dc7095a322c142809a8467074c0be80bf00ca08cc24085b30b5e143c2da928b04da388c93c852519da38e4086816f029e1d0c42587591a6a07e41cd8dca97070aec99d426d82fa352c119928b017e12042d785b50b660cec15781d3010a01d436f8483086610e45d58b8326622b1c9968e4924f214943a18747098a212c4128d431a7a2ef43ac877903f209b41668dd8a6630aec9984b8386ba02fc34c868d0dbe4d2c93c831d17060e9c5d1534b86ba1b7c6e38d33074e0e6c5d153318cbe198c26286191c4d4a2e05f84810b5e16d40e9806507da12242428ac71c6a172c89f8d351c720aec0bb8dcb1b1209641cd8d9180fe12c694d81f8846708cc6a582af010a074c03280c90e6620ec3a2817d017e4a2c2d9850f265a23cc6c884b10312388c93c8ceca65b02fc94585b30a1e019471892df0a4a04340a7816f1ca14c9633284b2896305f405f928b0b5e16d42d9850f1a960abc04281d300ca0324399883b0e8a1cc442687750e5e212c3e2833b0b223644100826f086e062496f93150cb2199425884cb26374a04678531580ca181c8f48259263d4b7e718927919f506260e9808503114a2e24e84a11c61182e1ac8268846705f4305823324ef38fc8f7c4a111e70aec93042339a960abc04281d300ca0324399883b0f5a1cc442687750ea205f405f8233251623ca305cd4b055e02140e9806501921ccc41d87690e6221343ba833b02fa164496f8d891b96080412c826f24be1784321860b103b207442788550dd923ce0388d4b055e02140e9806501921ccc41d87ad0e6221343ba87510e5e212c3e2833b02fa02fc36f823324ee35a48f783f30c0e114421b84550a1e4a34479826d0b6609fc06984a10162326296fcd4b055e02140e9806501921ccc41d87ad0e6221343ba87510e5e212c3e2833b02fa08cc93b80bf00ca47bc1f984370a1e09bc2d982010942366293bc0bf00ca49dc91cc493094239228f7c06507e648e42564d4b83a605f404286df23de10c404884990896113c2288037076a352c95592d326c209ec13f91cd090a38849a68ca100864b9c04d52ab8122126405f85af089610c49588485097e36b26a5c4990122113c1da835d00ca4aac96993612652352a961c06507e54aae05f84990b5e16d4048844f0756112c228843100ca4ac495587a90f5a212c41d87c50e6612b40648dad054a227c92652ab817e019493b4d91817e01946c29279093a335c2d9810d0a1e14940a7816f1b214a2e07292778b66143c1f95265892616ca8f7c17d0e4a0d7405f86990d1a1b7c6dc8e3f011e4b4c6cc91ef158e) (ReplayFast.packedGroup 6 0x1ea119cdd9021f061c05f86df021e0af41c9823311e60bfc6f142338466110429f8ac3055245846c24441817e1b7c15e839305e2021403284a1093e361471682590552075495780c92552369a119cdc7093e45845c1853f0dfe3672087c18702fa02140328233021e4bcc47988dd0942127c9a58dfd1b4e032419d8731109a1d443ba819100262ec2087c187046602fc3b9810f03a607449a58dfd02234954671410f830e08cc3b9817d010a01940878dfd1afa45a48b08259055238046cf80c904021cc498a884d0cc619643a887b701ae034433291d904fe0a141408c871aaa016405880ad08a2068c2208261031d043e0c3823302fa021403286df05560324398884d0ea220cc19d8bb70322004c088810f109e2ed42f086b30c1a23be9938812909f186498a8d8490670214032818704660aac064873310761da43b98443056e45843318607228d1dce0be808500ca1b7c06c80e50942127c9a58d851bfa0ac412c80c90e5e1ccc425883b0efa1da43b986070cb619948ec82db04fe4c0c13c82f12396369a3b9cd8500ca497c8a3423382fa021403286df1b82371c0e99169093e45846e58b831b3a4bd46ba91f304022edc98a80c90c822ed439886b3109a18343a888130322213c088810f1065061e119817f04664d341198e1d0466061c979933d010a01940648731109a1dd43a8872f10961c5c25286e10cea376416ecdb906760b720c3c233030e021403293290ee64d340644773a65202fc3978733109620ec38b87ad0ed2384428785b31bb24d3c037850f017e01946cc934f04b201f4003823f05e20582119c18704660af44aa4233830e23cc05f823303a64d2c2d985af0a1e16d471c4233830e021405f806504664d14064872f0e621ccc425884d10761c5c3a887750f5a1da4132807b067635f412c92c1239601f403f860705e2002433183f301ba143c0a5816119c501ee0be808500ca1b7c0c882dd000a01f403d863d24262eea132c08500ca4d14064873310761eb4398884d0ea2097c0be80bf0dbe4bd44778191020e005408683f3241a3372119c265046647cc1548d7c846709940c3808500ca03242219361056e36041194443810a0194064873310761da4398884d0ea21cbc425877d0e2e05f46b88d9f04b24b0403e8607000a001c32c8191047e19941af82da84cb37046ce9361056e1c949b18dd4830f09949a6818725e609940bf84a50dc219d46ec933d010a0194064872f0e62212c42687170ea21dd46dc833705bb05f404280650dbe06445dc8005002601f4165826884cb061c07280bf0dbe1284132934b1c2e48ba132c49b0942061c97980e507da05f405f80650d1a1b7c34b82dd071e0e4c1ca82f105fe0c442a0877308860a9c4e98c0f04ca2eba221c08500ca0324399883b0f5a1d149aa89d31be2110c93549d39baa147c66e477387da36d46d58cd90762274c28f874b260a0fca16ec49b0942061c06980e501be03640be808500ca0b749a280c90e5e1cc4119884b109a181c3e287510cb64a3433284b3095e11443b98e3b1c16115419d8c95031e068c05747738b6e4cec7048e0108a610846fc42dd893612840c392f302fa02140328d9f1b6a36746d582ab076203243988773109a14443db8db1087a114c2108da2830f061c9a6818718ee0b7412f8dd91b32021403280c90e6221343a8872f10961c5c0be817b04b201f40028e1d261e064263bd1b726510b7637080e501b21b7c25281871b7209e413e8207054600dc1f6808500ca03243978733109620ec38b87ad1bb20b742518d991c7e09648f342dd889a119c650418781ca02fc03286df0942061c06181d5269636546ea838f072609641ca82f104da48a46da426d81ca036436f827d04f207ec13f9220830f12840728085017e019436f826d07260bc40c38d951baa096415480c92552379a0c3c2dd04be061c38dcac30dff0ab46ba418785ba02fc07286df04da0e4c178838f072a126c042806501921ccc41d87ad0ed21bfc22181871b11110e042806501921ccc41d87ad0e6221343db872f10961f140be83b11ad2110c1f986070a1e196c8b1866504c212cc2da93528dff03940328dcb07620fcc6de851f18ee337216ec6df01ca02fc136838f072a126c06c808500ca1bfc13e82790066081c13f8de71a9e0aa46c48d470082096c03e87170e36212c41d87a90f0235a416e860724a1353e07280df017e01946ba8dcb1a9e0ec4020825700fa1c5c42587a907e6143c28f815d19b9379e07280d90dbe02fc1c783950dfe09e413f849b00ca0324399883b0f5a1da46f3916323b6181c12c8d691b11379e05f80e50dbe0e4c17880d91aea353c12b92588dff01946ce8d710552096406492c11bce1cba136c4a101ca03640be80850dbe09b46ca8dd51c16096437f8db518f70cec530426d8936039406c808500ca1b7c63d826d04fa081c9b18d7d1b823554154825900824ce29b1c08500ca47cc064872f04661dcc42586070f8a196c332859b096531ee24d80d301ca03640428065268a032439782331096181c3e2865b0cca12cc257933b08a235f47008dc108aa114c12c91d9190e31ec6fc426d893605f404280bf00ca36746cf82ab01921cc43b9884d0a1e147c3a8826d19b14d7624a849f1c4d4d6e25084951c894d662d985af0ad214f26f1c49f1bc5))) (q (ReplayFast.packedGroup 6 0x7a424f848101ca01946838d131a2a346468782ab0112044406486070e5e196c42586650f8a4c8c67e4773817e16cc67d8ccb1c62075c01f81670a4a1dcc728874310961cec09884ef08163882530c07b04661b7c04680bf0342045408391f100ca36e47298773010e473c3a388250e6a4cac06449d38dbe023405f81a1020e47c403d823319f64d3c6cc82f326564a524e6c0872529270e66c8d091a4920ce24080651066099e24080e501b2019403a82671ae2336404482f3019248d495248f199da32f444fc087007e059c8ea484f8dbe039406c80bf034200cc13e8115020e47c4427888b83ae33ea427d24d01ee12040328db91067021c3dbc0c90e6620ec3a287739b32019467d8ccb05e64a8a39bc5bb1a851c9603d8d1a83d303cc07b8d3882fb01ec25082330936120406c80bf0dbe05f46898e3b1b1247c40d08ced020e0bcc0f446ff87e60b76907871684cf01ec05f86df1a2636ac92d81a082fb01ec3c6843702f908ce0eb81db19f247c468c417d8112019408880c90c0e1cbc32d884b0cca334a088c06501121c246b4407ba60208cc0bf8233238601ea087c065138502d66e5848b1ba901ee03d80b50466043c24080c502fa021436f8dcf11e6363412c888b14c20984540410f86ba120405f810f228a0442119c17d0dbe099c1198dd905ba0cec1d38d430c170e6c5ce42dd9c1a08ce3058233057644fa119c60b05ba02d40628481017e019403a86ff0e4a4d046be8e0b1bfa09642d98d2d0a6614942878ce31a7a0434966874310961c5c03c804304651c9637f82dd04ce05f405f86990d1a1b7c19d8725074e167c5ce831d073649e469947258e4a1b7c0be826706760b746ca825914c11c9605a82dd139a0964133833b0dbe05f453046ff8c160b7413380b5090202fc244848d0dfe382c70092fb0b5d1bfe05a848d091201ec0be833b0dfe2ef494546ff84be1b8436f8e3b111a0a7c64a82851549182e13380b5090201ec0be80bf0d321a3436f8e0511e60cec6c6860b1c4e45a471a848b26364a04179831d16dd182e05a848111e601ec244848d1c6a2ef472242dd816a120403d80bf1b9e0b7415d9351113e12246e542dd9b82099c05a817d017e1a6434682dd1b8e494c2458dd524f20e9c18e859fa6064bda16ec0b500f612242468dcb177a3752133c17d04ce3764136ce1d1b72023c9698d99074e350c12c839b14c9099e05a82651b3e099c958843109161c946da4267891a48949558db484cb12049b0916124e1043e6e78d9d056e099a05ac0b5021e05fa0c3c06504b209b2088cdad056a0442087c0b5021e01ec05f86df057a0e4c0c382a704ca470c17880851b1a0c444798cf126ba4d6c08681d103d109960878187054e02fc05a86df057a0e4c178838f072a01ec042806504b2472c3b687670fee212c39b877d01920b6c0ea866526b6197a0c3c10f00f602d415e91c3022302fc36f839305e20e3c1ca80651b5a023c969915504fa363413f81fb04b20aa491040b584ca387416e826500f604440428065021e02d497988dd01921cc442687750ea205f436f833b11e206440c780130216068c134827f050a0a040c38e488887143c2d94187999632646b6805d030d110698183a725ed0b7605a92f31b72099603d8111010a019408780b525e623740648731109a1dd43a882bb05ba11041328e0488830aec03d817d010a1b7c19d88f10322063c009810b034609a413f8285050244fc6608c931ac623cc02e80d301590b7615d92f31b5a099624a92608467101c6fc4187820202b205ac0b502224ca403d8e49010a0194064872f10961c5c20e8ca0816b02d4088c1d3039234b205ac111016a4d14087817d010a019436f80c90e6221343a88775030e35f419d88f10322063c00981a304d209fc142828118fe49fc6a341878e6620ec3b4849500ca09642cf925e816b043c03d817d0dbe363405a8e048223043c03d8111092a2b2c9988d9f03a6110a088c10f00f61b7c6c68dad1c0a0ac404782b704fa09e40e981fb04fe1102087cdd9021e01ec8e18dce821f37646e081d300f6373c24a811125e60aec0879350822301ec6e784951b82074c0be808500ca47cc6ba80c90e6221343a887750222371c8b08d9d25ea182a088cdc103a601ec6e78acb021f09946ce407b82fa02fc34c868d0dbe01ec24080c7090a120c92791cd175614fc929811122d249e47008d89021e1c92088c48509064734927817d0dbe36146fe8e2304b24d8463d92aa821f0c74676833b05e62dba05ac25918f501ee087817f021e01ec979933d010a019425286e10cea08cc70e81d301921cc442687750ea21cbc425871705b901ee37f810f030e02fc718807b03a60744088934a80f7043c70e807b011e043c994808500ca0324397884b0e2e061c11991cd1b32096403e808500ca0324398884d0f6e1d440be803b00120014003803d087a06342208c9908a2068c13f80b480f7043c994807b04651bfe119810f0dfe4bcc99e8e1d03a6021403280c90e6221343ba87510e5e212c38b92f3094a1b84087867505b91bfe08781871c6212749a5810f04664ca470e810f01ca036436f807b04fa09e40fd827f1b321106042806501921ccc41d876902fa09648ed823f05e24c0a03dc08500ca0324398884d0eea1d44397884b0e2e043c0bd8db9261e) (q (ReplayFast.packedGroup 6 0x9f438d89c284c701ec9568d02822301fc05f86df022202340d0803324ae01fc0bf826309021b7c088808d017e06840839201034601fc8f882bd0cc60e3c1c9839505e2270c29f84890e0e33b2131c07f02224af40f4c6df011a02fc0d08107006648040d191f100fe01941c7839304fa0e54178898f1386021c064872f0e66212c41d87590e8a07cc0a68cce822301fc1ae807b1a0e344c68181110906451468a411184b201ec689808900fe02fc03286df01924abc39987251a0a20ec15e8769250a0e4a03fc07b017e1b7c03f8d0b011a068401a81111c02113c24d8e1c822301ec03f92b71a161b7c04680bf0342045465a8167020e009c0199301011204446be92f311ba387415d823303d207648f78e0a83d301940f480c8846712042448b831bf907a6032873310761d14924814c822301ec03f92b70222072c696411180fe370403d92b71a161b7c04680bf0342045465a816726024a2438b884b0e861cbc1548089020e0194064814f0902122c28785b31c1501fe03d807f02224bcc46e8185046607340f491f119f908ce04880bf0dbe08cc39281a1260200d408a844f090201946dc8cfb113e332a119c07b23e2346a0c2c49b11e5044603f916900f602fc0328111016e031411984990b66322c0f4850f07560ed48f88d0d1a0e343c681804304b21bfc03e411180fe47cc05a8091017e1b7c08881a1006a113c427848f1c9104468f98725016b45a403d80bf00ca126c9b08c8b006a0ed48de8d0d1a0e343c681922b1a0a010c07a825900fa1c5c425872f0ece032492f84850c0e098c68a407f80fe1c948f8888b00fe04448e6807f016a4bcc39286df011a02fc0d08115260247c403d878d1bb24934032808919f6061406484391996059c1d38d43073626220c2ccfb0e5e212c38b806504ce332a05ac07f0e4a47c40f4807f02224ca439286df011a02fc0d08115260247c405a8a8124a502d603f932902221c9404691f126021b7c05f81a10066041c08a80b500f61e340c2825f0e8e376421c826c8e8f022436f808d017e068408a8107260247c403287b6830b1b7c04680bf034204540839201034647c43b98a60822301fc08892f30e4a47c49808dd911161c9436f808d017e068408a91f1249a0fb45638065030a23c46d54185a49a019404480c90e5e212c3ac91f119f61b7c04680bf0342045490081a32392350c0bec39b03e5044603f872523e207a403f93290e4a1b7c04680bf0342045408380330d1a47c498083ed0d2e02d49ac807f26521c9408883ed158e274a088c0891c7d02d636f80e504fa20ca03fc11111e601fc088817d23e207a4088807f02fa02348f880bf26021b7c0d0811511da0adc08391f300ca02d42d9850f0e9235c466b8ca91b12021c0b3814f0e8e209439a818501911d2608880bf016a16cc28785af00fe05f404691f126021b7c0d08115020e47cc37187490cb21ea412c8bab0a4a228e26585d48f53372c9838cdd01124a5426584831b9d1d2608880bf016a16cc287807f02fa02348f893010dbe068408a88ed056e041c8f980650c0e4c7c12c88a324be021c100876d262a1fdc3a4818519da11061798152830b1a64346831d00f61e3421c8440816b044403f817d011a47c405f86df0342009c01a80b51b0a18645b640b5822201fc0be808d23e202fc98086df0342009c08a88ed056e041c01a91f3016a09644518bab16da061467687a919792eae67487a919752db6346869726390616100808700ca181c98a925f09161db467c8cc70fee0bcc0b39244816b372c6e3930719ba02d40449295030a143c20248eda3e6198c30c931f1b0a07a467488ed1975228e65587a919b106166ce80b504024c520bed1f300f602fc6838d131a1e340c07a825902fa16cc2998525199a345c0eb82f302de228a0bec07b1a1e458468282010112341c12c80f500ca08cc68c8b6d262a061203fc11111e6044403f91f103d24c0436f808d017e068408a91f312aa0adc0be8dcb150336246768cbd11db09643d4c2f302ce228a0f4c1d7039a333a0bec3b1091202248f986df011a02fc0d08115020e47c403280c90e5e1cc4399884b109a20ec38b86f90e8a1da40be81e919ae32a494992ce83d31b7c04680bf0342045408391f100ca080400c803f195e327412c82f3239505f636f808d017e068408a91f11b3a32ac66c8a811ae101fe088807b1a2623cc1d8848900f6341c07a80bf1a0609640be85b30b5e01fc2b48d1680ff02fc2d9850f00f601941f987a910961c5c03f817719f905f603d8d0304b2255415b8d050402122404482ab01ea019411980c923d21cbc3998607109620ec32c877d0ed2199447682da822301ec05f80650dbe036406f80e509021254250849f03d208cc08891f1034200cc083811504fa23740be8dc71c4633a465d808902ce03243978733109620ec38b8745251205349248d8482fb1b7c07280d9017e04440d0803301be05f4565c61b049923769a288dd1b39099e01f92e482fb1b7c07280d9017e04440d0803304fa045408391f100f61284119849503d2120403291f304ce021c064872f10961c5c0be81e91b1a33c46608dcf1503059c944417da3e601ec2508233092a07a436f80e501b202fc08881a1006609f48f88107022a099c04386990d1a0c740be8440822301ec2508233092a) (ReplayFast.packedGroup 6 0x61c0608dd904d209b415f807b034230f2220c33116d10afe8f98d9900d203e41cd808f03a6021403d86e318de0afc2d785b30a1e15a42ea86fb0eba1d7c41d88250e8a1cd4064848925be043422046fb8b6a03fc02781f7034612fc05742bf80d2023c36f80e5247209e413f8293158209546b6426da3e61b8c0e0826701ca16bc2da8d4303a602141cd80f904da31fc0d388850e3509b60e9808500d21c6c0d38c9884d3061c13481a1016909a61d386e30382350c1cd8e53193215e40d38a0284cf023c37086df242a09e2060c18723e6074c04282bf1bb21bec05a806d04da022c07f80e7092612749318db9067639241338731109a1dd406082011b31030607f804f01161b8c370826904fe0304058426d830e0e9c6ec86e30dc21b7c14f81c10e8e1d0437d83a723e609b424985af0b6a1bfa136c187074e376437181c10e8e080403491f303a602143a4884d0e6209b47244749867602143ba8269050a32623a3c6e1053e1b7c6928c810736069c4e8835113f5061e0c386df056e023c13e820704f209fc12f91f303a602143a38d891b96357c69a806904aa0e6c07c826523b51d1e0c382b70e8e038c4aa47478dc2023c15b86df04f209f410382a30052008413f825f23e6074c042807b04ca1d1c25080e701fe1d246264747874e47cc0e980850e8e47fc3a4c07b188a30f494792a100d20e6c8ed474780f61b8c36f8c4d1a52375407f857901ce12542e88dcf0b762f541b18bb2830f061c071874381c225523a0cd23236a31fa0c3c1871b560cec03d8c5f1b961b8c1d38d3507361c9425085af0b6615a405f47258dbe2e743718e3b0b3a165c5cd8b9f0ad2173a0c3c187092a1b7c1d387251ae235d4691833b07362e8c5ce84370af22e646ca84bf0b5d1c961d38187092a47cc37d85af0b6a1bfc392833b0e82068403d86df187a0e6c5d18b9d086e12fc5cc4741830e1bec8f983a7092a16bc2da86ff00f606846264737853a02c2392c07b0342312237fc06903a6021437186e10dbe0a7c0e087250676080439b86ff0e8231e414280ef154e09a421c92b28e831d0419d86ff0dc61b8436f839b174610dc5cc841f08f91d0603d86df187a46d46164737867601a4042807b0dbe31346948c8500da040c07681a7139e28044ff8289086e10e493a804524851c960e980851b3a320469281a701de0e6c38dc1f71412280c3af8439258d1c1e39a80c88df70e9c29f81a10c171b8c37086df053e0704305833b0df61bfc2bc8d41236a325237fc6df173a2a941cd828518f11bee36f8d29190a37540d3857913fd182e6ce8c811a4a36d40d3839b0af2280a29fc07b0dbe31246268c3d059e0cec3054187830e35c419d8d750dc61b7c1d38d2307362e742bc853f1b29099e24192908343013c03691fe830f06848f986e3074e061c133853f8942113e2d78d4b0b65099e07f806903a60214131833b0402113c398884d0ea21dd4134827f24de099c0d1818f031604349a1444f84da373c69c8e4501f24c5a136c483019203f407d8d2884cf013c07f808b00da1b8c34686e10d2e49bc05881bf08ea044c211840d23c1098e37185d11b3a34946da8dad073615e42dd8bd4830f0e9c37186990d1a1b8423d81c104c612842d785b30baa149c18e818684c71b8414f86e30dbe1744131833b04ce15e44ff8ba917662e74552809503de31e2131c6e30ba236746408d251b6a36b422a839b0b762f020d0d1f303a6021403d8c4518c63124626806901fa120c0648735104a1e5419d81d300f61b8c61e81a1073612842d785b306da17541798527186902de2bc80b6830f1b8c37086df08f60704136833b030e113c1798d8d1a46098c63f444f8dbe333c678826318e909b66d68d251ae2320466c8455034e0bcc4f842678dbe32546a08e4504c7069c22a89fc83431b8c2e8807b0dbe0b3c6358c63187a16ec5d941878dbe2dcc5b7843716d5061624980e68223147c5f640c38052008404040c1884a11d205bce530dc602da05fc42b0ba902de2e88e490dbe0cec39b8bb2816b01ec637407f809e47fa03dc07f04c601fc05f86df0182024403d81a1006a113c0728499071e0e4c1ca82f1022101ee0608091016a02dc061807f00f602fc36f8d031a0e061468282b5071e0e4c13e839505e200dc0c3844e830b01ec6838d03018201fc0bf80b5016e030c03f80bf0dbe0af424d838f0726197c1ca82f10cca043a060c07f017e1b7c060808d034200cc92b80c100fe06140bf41e9904a1d020c2c07f0d0a02fc90080b5016e030c1ae86e30dbe0af41c78393072a0bc495a81c523ba044425091450b5e16cc32f853f0b6a143c3328e39021e3632088c6df011a02fc0d081072402068c8f880b5022234240ec8d408223333c0e78cf8818302d405b80c300fe01ec05f80650dbe340c68382590182023c8aa82b504fa09fc1c7839303f6488a060c25900f6344c05a80b7018601fc05f86df0e4a341415e838f07260e54178810f018219943b6865f0cb61fdc24a849f0c0e1ec468a8d691a1d02d603f8111260202d40c2817e816b044404880bf0dbe02d40d08035089e0394240849b18ee07a205ac11100fe01ec6818d07055202d40bf411180fe0444131c0bf0dbe1bea088d30100fe02fc36f8111054a0e3c1c9839505e2098c04691f1240206840d18033020e))))) (q (q (q (ReplayFast.packedGroup 6 0x21c135418d810a06320c8c08503210fde03583f687eb01ac1fa40978106025a21fc089087d0fce03583f287f301ac1fc418f810a063a121c0690485091e0348246848301a4120424580d209120a9c06702a5053e033814e82a3019c0a8414d80ce053221ec089087902660418098813b020c04e426f810e09ba408c06f247d202e42188349013210c40a47dd90861f723c5c8430f15200e42188088dfb20ec37e47e590761f9239fc83b0e7d1ed642591d68deb212c37a479d90961ed23cdc79d0f351dc63ce87709003200c40047f390061fca3efc8030fbd1f5e40187d68f87200c3e147f7905e20823fac82f102d1f0641787c08fd320bc405470590a61c123f3c85310351f3642988108f331e643f447bd8f321f323d3c7990f4d0d6e3fb835a8ecb1fdc3b247b7904a1fd23d6c8250fcd1d7e412875e8df3213437c47a1909a1e823b1c84d0ec51a0641c86808f1f20dc340470590621a021adc78f06b5006638280188e031c0400c46fd8dfa006237cc6f900311bd637a80188e3703cc032871a8f5301a49964797821a019c8fd46fb83921bea3cac6c1235d1e4e04791828f1b023c8bd477d811e45f23bac05d22d502c604580b0849701c4125444981221122226c0910899094e0388252849f01c4127424d80e20932128c07104a109f6047827c84eb023c13a4277811e09da13cc08f04f109ee047827a868f1b7c1a345078d4e141a0adc06f02b50586037816082c701bc0b140af811602ba056c08b015902ce04580b282bf01bc0af415d80de0572302c6a50c091436353850c8a131a9c28445058d4e1412285c6a70a151b7635186dc869b1b7c1a643498dbe0d221a2c6df06891dce046911e833702340cd4199811a06620cfc08d033d1db603891168ed301ec635476780f6319a3a8c07b18c51d3e03d8c5e8e9301ec62d474780f631323a2c07b18911d0e03d8c448e8301ec620473780f630f239ac07b18691cce03d8c308e6301ec616472f80f630e2392c17703e91c6e97880788dff01bc8fc46fb810a042c0d2818a8c1716f46c8459f8caa0a7229fc2ab01f20e6c16a444f8caa11d2220c057027110160398404887348dc3c943fb8fee1e5a136c59b1571098e3cc87bc8193130423a408190961d3a03fc07f019202041334233810603bc1478047012d032603f807b04da01fc03d826304664bcc46e83a700fe020404491f100f631349478c35187a019c0eb839b07f630c4084816508720784635848b01921cbc399884b10761d643a281f9029a053c17885930b3d10e603d91f1186a019c0449201034607cc3ae875f107620943a28735029e03242878481091616cc63543fb80f6312462686e10dbe4744616829f050a0cbc551426d81023152131c08118bd08ce03f91f10d321a3418e83a706410206136826300da1b8c04091ff019e08ca136c115258a46f2133c07b18a1098e028808d0dc61b7c9654233838a480205bc06700d2335a03fc07f016e346c9798d0b19fa073468282af1a0e03e41cd82bb00f630e45188d070182343c03582bb25e634149158d010502186c8b1419d840a0aec0c3c071159502de05b8e0100fe4bcc9158e1d1b8234b407c81c925e6237415d80c1046637f403583b101921ccc41d87ad030e12549978662830f34b49798d9f0dc61b7c70288f30942174470585790b760cdc5d940b7874e01fc97980b71b9634d46d5839b067649dc39240b780fe0e9c1338187016e4d2419d819d04c509a6102822e84c701c41fd40b780fe0e9c13392f3030e36e419d819d016e01c404086e3019e034c22740b784c602dc19d8dd51a820e6c136418780fe0e9c13381d325e6237491580710576030413484950cc6181c0c3833b07f6067637186e10dbe0144027922d00aa067423e89ff140210dc4fe43fb820602020c3cd9d1a4a49c46d380f9030d09a603f82bb074e099c97980710dc61b8447980d901a61284305804f0c360934212820508ea1cda133d2f30a7e47bc05a4261880614f20c3c06b076249a2060c49f170501fe0608d131a1647cc68383a719fa01fc68d8d0b1a060984241818684c303e40e6806901120324399883b0f5a099c1304187830e3452130c0f9039a01a40648735104a1e54397884b0efa0e6c36f933305b209fc1308d05011e44d2130c9d50dbe09841bc8ba5047618cc5d042678942199432f865901c2181c30c85b304ce343a03fc0c11a160e9c6838cfd073601ec61c842b00fd061e03d842b187101fe68c8cfd00f630e40368d1313aa1b8c3708d150ba216ec5ea8437178201fc23d40c18182380470e8ddd00f631540c3842b04d10db615b8662857f16a40f2853c84d312841d387430dc61a6434685af0b6617542b58527063a0ca2133c50f07f5061e0c3807b085631520c3cd2d1b82382c2bc83a70dc638142e885bb073a2f52060c1871c7e030407080d5074e061c34c868d0dbe09a40f2831d057e09e413382930872348c6948ccf1a3e0bcc12a933f06d910e613f86990d1a0c742cf91f303a60214220839b01f24a5c21c8d991ada01a412a91da88831a64346831d1aea4c1c1cc836d8dbe110215fc6990d1a0c741d391f31bb2350c2cf81d3010a0e6c07c9297087233ec03380c90e6a20943ca81d31b3236e4179836c84d3061c1348dd884db1b7c5ce85791ca503060c38e3f074e) (q (ReplayFast.packedGroup 6 0x47460e081bf00ae02c28e7c7c3101947363648536a397176c68f8642a393165c2bd51c38bb620143f38642a36f178432151b58caa02ac14f51af87aa0f8c01c5199900620aa8cbc7d90a41401609590729e1f15b47224f0ba00a3c3c2298f0aa00b115422b9004a31715ac7225183897e17528bed1210ddd45ee340916b8fae13c28b2c08b005a0074046813f0385458e2c7847a9eef3e1c7bb81a71de54586045801d011e00bc11782a0a2a7022c047829f0536194c72951478ade141278fc08b011e3c7a8a2c6e9053d442e045808d221509863628260a27f16142b18ce2a26b3e040d38eeaa23f087488bc5db0bed442e2c481c0a10b10dc32142f98d7a0be2839c4d70a9213ca838c6bd029615240958521231613ca7a4c4370c912216045802d003a023444281bc8c2318443504f1f8c9e0a7a729c01d005e08ba386c70d10ad39462cb857c859f00f439592e7059d392637481c09c8b1b0436e4e3f835e069478f4e3b9016215a71cc1ab1e6138d638483f29c630acc106824c842b084c10a86a09c5b1a8410a834a9c4f021c15392b89c4708141264e218b62033c26943b7876e137c31783ea9c2f022424587b49c230ac40ed926c9c1b095c0fe82209c1703d407b90849c1305bc0a84e059c0a442c2dd90709c0b16dc2de90729c031acc3774dfd840e09d2428c851107937e62ed91309be313642be4de7a25e1b4233dc06f0cf517e62ed85f89bc711542298ef69bbb32543224dd98e1e21126eac7d3103d2e562ec85e11729310662083f29b9f3bfc0b78ee49b9721742be4dc786421b7233dc0730a710bee2428c5f07f10bd617a867b05f5370601e8455013136f62bc843c9b630a146d84db980ba04fa6d8c09725b24b526d6c1d1021a062a6d3d2e7012d274602589d09b47023c15a80e69b3f13bc2ad473d89de1cf43954d9d867e0e2a6ccc109021a3b9a39ec73d026111c623880b10c9e134a6cac12123751ece03387b29b230184300822e9b1b018401c4d898bda1b1c350426b854e07fc140826a9b0b077408d81628713077c1a082b507111df61a0877c9b0319146bec35d04be0d126bac7f310b61fc43fb86430cee1bb26b8c37b1adb0b9c1a24d638b1e34026afcd3d0b361f3c6aad1210dd9353e11d90a69a8f15148cc4d4386ba0e926a0c5d90bed34f626b854509e534e63078d358f9a2012699c5850a0934b635591aa828704540cc413d8286007c09e4d2987b61432692c68d0dd5348e25086609a3f17d468cc803103d345e08080b09a2b1f0422e4d0f8b2e1702686c83f2339342e3e888070bea19f42784d098b3a160a683c4d70fa213c2681c6a50dd5340605581c499fb1b242a04ccf999e191a67dc3df19f3137c2844cf18b36152c2e04ced87be1432674c7f70c91338e26f850699bb0f943024cd78a861732669c5512339333e3f387be999b165c2bf4ccba32e1fba663c2b5071d33063d087c6997b20fc3694cbb878e17d265ac5eb0bd200e2657c4a50b7d32ae2a884f3024e0712654c2b71943081c13b4c9f8112020c22d4c9d8112021c6424c998d9e3256420881e88b712a422d4c93a5c2321e3f788410da532162ed864898ff13642c04c7b856a0d0491d4c79803e08a2477c8ef0c1d31de02d80ae98eb112c64583b5229531be02e822e98d74a1c3d54c6781ee03ac07a8f4898c70fd462fc2dd00f920be033851f105e45740a94c5b835e025a62ac2ab07360de2628c6a5045d3136155839b25720fec1bc4c498b120712622c04307ea310616e872a987b013c0574c39892a197261ac1dd02360662618c65508f930b606980d10cbd303e0ee815a8e370e6c0e6871a97db075c179814c978303c4024845901352ef6020807c8c4700d408b8119080a188631086230d412eee2f886a09773162c5dbc6a70dd52ed62c686ea976706840de4bb18b1e02c21dec3bf077a1a825d5d30507e52ea604382af24112e9624e84049747121c3da4ba1807a11643958b9da5ce02625ccc05d22cd2e0e0f2815a96e7007c8a74b6fa44e48125b6c64d0dd52dae1c7839116d30b9c1a54acb86fe039a551c1e715452b1e2b284df23612b062de84ac95730eb41f94aa7802e0fd2552c4a113a52a8e15e915295034a6c0fa4a618bfa1a82518c459013128262de81f49407186420246738ce61baa237c101037611bc0574a018f6a1ce438b930500fa00241f949ff8d461baa4fec5b90a2607d464f814e93f7147c0a949f18f6a48124e9c2bd0cc12746277813087670ecc20249cf85e24a524e1c2990dd5263e94c807c9313014c8a74955875a0fd249bc2bd07212446300822a91e7040423680b087730ee41db86a091e3016414c8473016123b60ea87b491bb01448a7489f900216fa445c2a904aa214a442c13f0b1a0702429c0ef008e0a3c421484f909605723cbc16b0f2d213613f853e90971b2418a431b806a0572189c3130d260c6a3bcc77926320de2305c0650c15210e0419240907701a48f4483980d248ca087c2a9021d1bde03586f6906f021c971483581ee12b2419c487264520c62c8891083130ac40c4482f89164972412c08325d1208602e916484cb097c132481b83964b3240bc1cb25911dde2428936859f020c3bb407b80f60b3a40ac05d045101f6032807c80f3019403c418b810a062a11fc069047d026e041809a84d7) (ReplayFast.packedGroup 6 0x234c26a85cd193a164441187f30b05327e042808918fe1fc43fb9343010a022463f87f10fee021c46bd13311a522e645e8085011222e43f88ccc917322e446b87c10fee327c9a1c8b10ca2232c64e88d2990f321c88a48b98dd2021404480830c9a192c46988b11196327441187c30fe611741e383cb116a4d0c46288bd0b02445426a88b9268b15942825343810a02241e383cb116a15bc28284d50b0222f29a0c089010e4cfe323881f10820e3299ec21d1a8104ce2778132a67700cc00f822ea6670bf41275331840a093a997c66d1bb21b52996c0f5002d4cae34f8318914322843955329875a0fda059c10101651bde140853e802f005c37b532389424c7e0f385aea44b0804912531d80ba0502812c3cb0bf13c861ac8aa09c733c8471c9024a637161428353178d9214cc18c5315a33219a2987c5bd09654c1e0fe82b1047d30f607f8c3ca60701448a65301840e08b20a1c1e102854bee35083b925ef17bc01c51a38d56468a21ec3af08a610f295bc34b07251e36106878ca0fb41f412c92b6a5eb12642d752f1823647aa5e2c9c1139608744f3478b8b124a9233fc67f178a151c5f2467f8a8a152c5e3465b83c60e4232cc65901ca196a17bc6ef10ae1e2c40482f70cfe183a69cc5d91a723502660c459009203c424283ad19822ae43d592670f421f241e785530959330622c804901e215242a683cf198212b2974c5490a9a153c6024709810a01ac28881d50e122ae2972d26707e547ee35685d923f61b425d8c0cd00362ec405652e38b1e0712960c1af25814b7e2c5850aa347468c376483b83fa20ea969c88704814b3e2e585aaa59b072c07c87b2a59708a43024e27a5aa1dec7134f21835e069479052c983b24b1e28f814ea5830a3c04b52bd86ae0b5295bc25721054ad60d780ed01312db62c38b6ca5671a6c28552b18b16137c285407b8b22037c06d807300de01b401580270d2e1a3439a8c8b237a150428f807b121d4abe6ec8666a55b0bcc40b409b851e026a955c1fd047d49ee1b38e00a0671abc3694f41a066069c7a042ad855a49ea954c85107191dfe3b1877ea54b193c375483b84aa20ea951c06d0e8d4a5e013801b0d4e04fa76dcedb08ae3982949c6cf0e0a20f2948c7af24ce456c936800d029d4a3634d868f0a794a2e1589272a5131b1449052798396406a810cff702d6417a78dcf1b204206ac7954f1b835e069478d526f8d561bb2935c655015611fa734c3b10879318e0d38e68921720042e04017802e001c6314895912a1b6c4854ea98bb217d2485cea9112a037c06e80710ada18f431d86351216498e32e90b49217242c43080df01b6006c01482570b6208bc8484ea9912a15b406f80db00da498a485c8950ada242c44a86db01be036c2d88027003604fc0378f6b1d51242e2b988949127242c44952698e2e483c1f94ed998d60262471c22f112f194c37548958c7621944478897112a006c014822f24ea095c93c4897912a223c038806d1d76006c014863b045e3acc12a8ec2912b238c44b88610a9a49ac36088949d1f01c4037816f02ee3f1a471d28911c61b0474748e3a33e49bc47186351db224a49345289a5121b0c43288c30a9a154c45b892111654a26944863525094a2631d801b005208bc9444fd98a2e3f62622c3ad18894a26190925aa1471c743d6855ca0fb41f412d90a292531b0449048e791ce08ec4945285914a08ec466528184aa095c761527fa5f20b5a93cc06f00da49de7ef8eb302d64102935c89724d615344908894a4eb01c4037806d1d7649c67f6816b209d49be013801b1d1e248409f88651ecf01c4037806d24de3a040ba8f66a4df01c4036816f02d239ba747c8b710ca1534461492180e601bc26f853c91c718d4747926b11c6154c485c90b0476237a471c8e304762482935c8970aa6224a92fc7a1079d3b66747854d11c6248411d88969d1f218492f886a922701cc037806d1dbe3a3c28b8ed891c32254470823b0c6a244a934c91311c208ec44a52638b623b32742cecb02da3a128f2c1651d093dae8f2816b02e23daa8f2cf871d17059c7e54153848e47940a94e759d16059473a4ea980da3b3273cc06f00da3a3c75481651cf135566aa87f8a4c31bc444fc89f10b5495e92b91809edb05ac0b88f6ca4bf08ec43b525da40a2192900d2011135496e038806d1d6e428412d907aa4b3096412b9080a4af1f643fc52558e3a1ebc9a383f298ab073462a483b855220ea37bc6f70481494e34d869f042d494613e924f85ce0d1a3dcc1dd0a520572131c0eb091615e41d78457087a1ee413192990f461cb403e83d1043a026a926c13f027249262c68504818f0fd40638240a48b12b44c7c98f0f91490e011802b006200dc88c8508a483120c229843d079e1e8c3dc523f81a60344331523b88ce48e61da8448a46b46b412552338af206426d8c2a71b6148be272922d87861a82914c021027148961568246a447485435052218ad2173433d9126a42b126c1e18448a4271fdc3f8520d82ba0c72904c97513ce04ac5935205910204ac45952019192087444751ff80e2093401780e6a3f720fc40385f4a3f31b7c37551f38d5a1b3a8f7c4df0d921a828f4c5732361479e2ed85f4a3c316242e851d78b2e475c33e8679103b207432151dd82fe0af432d51d78b2e35d48e451d58dd2))) (q (ReplayFast.packedGroup 6 0xcd4352878f13be276432391d7104627943f9912b18fe0cc470e478f84be10c41a98ae90c8e475c38193e115de20a42a185870b9a12943334335a7de4d649af825f08624db49b184d90bb6192441187f70fe631fc9f389d906620cd43c791d70d56387469f935527e7161c4ff53e788624fbc12f935926c6176c32493e10a86475c69f858727cd4fc69f7935926be097c218863926da4d8c2ed864910461fcc9df8675098a34fa9f7caed27d70d4c4f153d389ea4e363eb880c8ce709f401b8c8a835b097c21886df0ce606b4352938d22564f3e59193cf165532663568c99236d4e3636f86a527d64f4c895938ca7db27a41ab8b06a71b18bc323881f10824fb48eb938d16994fb659f8b430aa247ca9e9c6a522564f4a9f5cb6527be44ac5a947158e2a4f229e2c69b0d1e14da9c6c6b3269a4f143fb835d27194f1626c85e10d664d3440f882310161fcc16f93c518fd4fa60ee811b03354f961b38adea7a718bc9e9518fa22a463c69e53e189b2207c41187d30fe64f820d6c67322d210c40d653bb872e19a299fc9ef06ae2c32896c391068d06b612f93bb0b0e1b7c375868b0d0606b264ac49b0cbd06b69dd912d27ca06b499f8b2e835b06b499f89ee835b44b40d68c950c8e1aac41187f70fe6216463f93db0ddd4f9e25f85cc992b2d0464a85430a8e14dc59841ad96921364323881f10461f4c3f98c7f0af606b42ce84f3167a150c29b53e596ca2d144f58b2b0d5613649f286cf107e1f443f693e0a7cb150c2a385371671332e9df84d90aa2332a9ddd3bb27ca4f3c59153e5a7ca4cfc5a953e5a7be154464a91d716814f8e324881f108246729f0cc7f035a13ca9efd1d7169133a667493be9bab375427953dda45e322a9edc35d278b05ec1a346738ce618ec9e253d982f60d7440582df068d4f5e38193d59052199a9e9cb4f16562d145ae8597277e4f4642e93c98d661bb29e2c6df0d461bac2c3825f08624f149e453cfa3ae2c929e2c6350c8e207c3818803101220a49e28b4d1696291c9e78b50a78b4f148eb8b4116862d1c9e7c5db0d664f366a086692797095430753c988621b7c35186eb0b0e11a45ab8b4f16562d1426c91c90fde200c15182191a824afa9e3c6c10ada14da9e2d1d714894f0e8a7842ea7830f0401a86a30dbe1b042a0922f05ce056a339d3a10ce54efe26c91c8a77b2c0457e8b03274a2c329ddcb2b27732d145a78b65274b13648e486ab27494ede01c82ef276b139c35053b189b24ec463f53b3968a2d3c5b284d90aa247249d8d18f09e134662ed8d190be9305e2ce8c16a75f0d74954536f9a1620fa9b3c061045d19ce64583b507861b7c9b386a50c0a0a4c339846126dd19ce339847ea6cf09cc6458023045e0a8c2329366a75b0d5c4f253ab825646aa9d4c023045d4e9e63f93a5a31a1b42674c5db19d21fc29d1c6df0dd611fc34584c915960d1a9d0c4b9273f126c33a539d95d20d3c57e5171a2e21b5268ccd190c91214642886d2a7371f5c423919ca73312fc9cbc5750b994e568908e00a7270f74302539193da0d5c585538fa4962ce29c6c8590ddd4e2e1138604993f327c40f538993ca0d5c58153879a3217da4c5c1ed13154e16582938386ae279a9c0c9df06ae2bf29bfc9eb26fb0d5c584537b83e224e29bcc20d056609f29bbc32707494dd620886290c7d4dce57b835313d94dc608a8140a6df19d415b862b0cc526662a589989a7f2bbc1a989e49a7734ec2db85bd1a7d4db64ef835315d13ef67c78fbd0b763efa9b5c2b70cbd4d9e33a9365856e4da29b1caf106a6279a9a9d35d26a54d862a8854516794d761ab834f13b134ee69d85bb1c954d6e1918deaa6b32bd41a989eaa6ab27bc1a98af8992b46742ed8c950c914d4e4ed835315c94d462a8855312f94cce03d86eaa48b03dc92242638082098a4fec1cf13f92ea60e98ba88c1703dc305484381de210a099c04b02654bd607b930ea583126c6454709891a1c2295ac0f925814a8e359860ca4ab03dc92a5241875e49026d8c0ef1b6138460348e108e4b03cc3924d5f8d6a357a710c4931c410bee07b82fa905f07644174623893e188a087c0f5021d026e023809a9d1705c4745523383aa48ca8f7c6a723dd11c608084709c1b01047064a3181e228c2838c4d720e1316e0228c5a9a13136c6844ba181e22e8241bc2af106d20ce07d8832906305144184825807a20928a3c585228d083e1079332887b120c21e526b83c24bd2915c1e10335346e02292b49a27163c93547b982361ee2682c367232924de0f38936981f046c60749cf810a022468980871a0a4d8468d419f8dbe067c01a91f701c6322c0ef807e80f71b7c01480dd04fa009c06d91bd245601bc03687350e5e043403987490056037c645874f09124a8c0388743055201ec3b485b30a1e074403f928f139e0e4a494c56712511dce0f0877288df015c237534b8c9e19349a880d326954d46326844aa69f0ed4285534d8bc219229a5c0b1004611329a4c4a1056e039a9a3c089122a445448d5343810a0224666891aa26715bc2ea4c9f90821b4246bc205049522e6173831491631ba428286910db9160e04388bd0b0622c445c87f10fee235a45cc8bd1172231464f88b50ade1ba404280890afe16442e745839172231445e8c9f116a15bc3748085011219448d884bf1196) (q (ReplayFast.packedGroup 6 0xdc1e191a704ee35c48d38b23165e1aac3e189df23c22c942cb902516520a443628c871641469e3278674a2e7165c8124c9f8d56327c8db516ba2e646726f3cde723cd321e2a58c8699af06b48b5918d165e10c4a0791b7103e4e04420858919ae47ca8b5c1ad164a2c8c2cb8431212b503c812d1b723da4f2268cd425153920368b5880c99d3135c609480390065072145c58f234d06b60d6828b272e06b4326844b091e0a2c3278ce9283e5022674c431035a193c326844b089a039401b8277091e1ba414585cd0a86192c8128ce90bb64784a1983cb282a3c8468c4ce98c6633a2812cb5b16821aac8f09209235625d2145c63d051533a654a90251535208e583835515350a2e0d6864d0c9610c41458b5727660f2c58d428b886206b4327934b0c96193422683b5004600dc118828a8523092c314428b90460a2c5a98b1f15422d24674859707960a1c84a428b8bb64ee4a0b9455162a0f2c1488c85050e0a2c79a53b9952e515454a4823a8962d6a0d6c63d104606b49dc918d281347844f553b9835a10c49dc54078dbe44da812c4d90bc21acc8db9025103e2154405943f0ddd06b631e81ac8f1f1fac3f3943c835b06b43c786a523f2161ca20518d891e50223c7c1ad19a61e3c0d688230862112c22680d3091e00d401180b1280e46348f089eea31b511c2c485cd027e150c0e1919d02f64632a23cd191395501e8f089e28f1f06b4a208587098a1e3ca0350258bc213643f68703264e31fc812934ca77b0d746b65139a88e2c0a0d6c639104606b489c93bca7c30f2c6855139886244e45ad8b4916a633a42ed84d9277e165c12f87ef0fe635c442d8ae3232a1adc1ae93e1101544e68b48431289a513ca29945513ca2a5c89c858f23f21a0ca2885430a8e14dc599545589b2176c35593bf0b2e1fbc3f887f310161fdc42d82df190a35f48d25453967e2a542a894518bb6467441f88070e0617dc1438c84a89f10c4a25544d8d5610c4a2585db282e4e9454b8a47226308748985417967e2c4c2a89416a8972d049d28b4aa77b06b42189445277a511c9d2944986aa2a82a23c355152d5116580944386aa2a520d6d39f0896501c0d691b4a87f0d749f0c2df0689208e9f08823283d5026262844aa7c3068ca039440a25b1a4c896502584be510a696c17b0691334e2c394089047068c2188cd32882501c1ac8f21104646dc8124cd3834610c4a20940719a6176c321882386b22a5441193e10fe6150ca1f85871a59510e0bd82df0695334e0d19441280e10c41ac8a990d4a47e42c3943f152e334c3f75441a73e112aa1fca95277e2a5aa1ed1b716864efc5a6543b95220d644ef543984be3212a1bc25f1ae150d61738d7106f61b0c18f878d06290a461e58290a86719341ac89dca8630d5457d542f8b361bb2a16c35913d14e5e3749396a857193c32591cb15311f363e6883ca853087452654278d8e0c62a12c3551611508e1aa8a98a83b272c1aa89daa39f1ab43684d1993ba279c1e585db1a3217d414591cea45b0f04916539789964e5a965c03700464b2a812c6311535200e1ab941c8f870d645484291903e208c40187c3204a0a4422e4cd39082334aa10c2e706f60d1aa0fc359153950761ac8a8ca5970f0c1da92caa83701640575419820202baa0bc3cb282b17d4a09d12f2339473e8e7845ca82327741ab8afaa73f123c9cf540f8c662ca2a06c48f089145be1e5916e9a3327744f383cb1a31502e36f82e71b11502626285d0a31b463463f5407835a1b7c14e829f274211a44e18c8b0d1600d41a59159868a077c0cd41238782048c8ac8c8aa80b07bc0f589b4a807162c35391f8a803024488c85050a0e0ed409a8038a7ff322c247847ea69f024401c8139269d262e4c58a04a7fb16748d153fb806a322a605c59b18154fe640f880323cd0cd62c583db0272142a0d6c1ad0b1e02ac19a867327ee46ec0e18db905454fde019803504fa0394645467381c2038c33953f183be0e3a9f7c34f15e54f8e6dc91bb03854e9e01593eea747139401c4335866a06b2928c17b038134b626285cc88bf4f7c5a94335a746097c218833508be4e9c323870324a220a45938d2d16594e9e5a08b470c8e34b43f38826a4a31364055858f0862207c41187d30fe631fc0bd81c3024e13d41e38d13091e4fda696d1cb0cce0f1c2528d1299971adc655c3670ddd117e36f80ab0b1e10c45a28b2b13fe2d94355845f02f64e9a22fc1c3024e34b44bc433584e609c436f858f04be10c44ff845f27e232ac5938b2311662cbc2ed83350c922bf440f88230fee200c3f9885919962c942628d13078e479a665c597199a4694682817b06ba49445694cab8b1e332c2c786df13fe02ac21893e319d232ac5a585db0c92208c3f98c7f02f6070c0938d2d12e533a65ad8ce916a54f8e2c786df13fe10c45a08b49167e176c2a893e2a7e302ac2c780910936322c01583b51a2613249f880e688bf2d1422f8b2aa7ef322c0e193f5806a008c09f53f1832a07029f7c0df19154f9e1e18c8aa747163c36f8d02995713642c793bf0fde1f4c6554e1d8fe6216c3764d01878e344a22fc6df0b1e10c44ff845f199713143c7cd130842173222fcb650b1e2d3c66581271a010cd6055858f012219d49d0845f09924e8c0ca80e6835b06b49ac935f04be10c49f793f126e6) (ReplayFast.packedGroup 6 0x52b63f58804a9570ef420254a98a7614f424e85ae9a2b34543f854a7837e0704a52c057027d1e4e36f8792a94746044a954a1a30225a2649c6af19254cbe168932ea93f047c0af5257a4ae16faa4ec0e309a546fe21891bea93719a4414948b104d526624c844aa92f0b2c334549589ca1a82a49c48f08955246218948f878e11d2a46c3330f55522e3819121288d4f3e5878b23165610dc9e747d38fde1f4c96b54898b364f22a43c5972905521617f8344a8d70084019946a864b18ec1924d819052209c38191210dda1bcc33b8d80a9071adc376542b8d5650aaa16c49908911e3e166941c864b4e9c192878f16262c8c59f8b490aa218e45a384a9285a52063178b42a85b199c6ec91f28f1f1e3c9d3845e99af0d54567478fa74e1e3ca168cd70aa251fe2cb91a2a8fb05ec0df4cd7864a2c3c21b862f19ad50b658d94610c7250b45b1547b8c5e2d728d9d43d28611e3e1928b25169e2c5421b86ab0c5e1e3c8d954798dea1e7c1e847118d621c4496b418b83161d54380547789b244a2a3ac4a90ccd4e9621b93a49ca313647284ddd9bba1b42a39d1690a6d51c6165941ca8df0bb41a2546d8d6e0bdaa35c13f037d51a6548946786aa2bf2012c08d004a515aa32d44d0689518e046802f2849514e0d680c8864b0f7c19248c7918e230ca2954618b2e2d12a2dc3551511516626d9180a86350c454753df8bc21912942c6b10d5e2b5292dca9306aa2bfa89cc6b722ed0c9631d8324a25b166c2cb8b30864b1634a1f93a7064a117ca2f94590bf70d741d34325a8b616342fd869f0a0a0b9c19282ed0d3a4e9c22f945f22721a9436f86eb110a04dc09a85ff082a18bc8ce883f0e06208c6ba912d250a496a896c039078a10c48db912d168935d651e8355145117ee35286df0b1a1baca2d8135274e17ec9ef835d068e0d140bd81950f1a35d40ae86a10c5e0cac18986caa8bf51744b9854f16655166554845ea7fb492c59d53df88be4f7ca2e9138a7bf4ff455493dea71f2a7c1aa8b0a9aeb516c34f869109aa04d49d38d7527be5174a2c8d7527be4e3ca2ec5570a9625baa2cd3a709aa35d4a2c93dea8b716340df817b28b61634286850b09c61a7c34884d50a864e9c9c74d75967e2ccc58a8b4f28ba10dc2ce8d74a8bb2cfc58a9129169d4e3e9fe93df233a4e3c1ae8347068a06543c6920d26ed516e2c6850d0a164e9c0df817b08be13542a19458a71f20f4890883f0fda4e3ca2d924b1661516e970912916214f7e5b28b49163e10dc9ef445f96ca2d2458f843708bd5166a2c8d0ca7fb2cfc59993fd16a551663f6945906aa2c2457d91291601516654e8a8f22522a52a2bc3470692023ca265455811a023c1a45453a89a00e4a28c1972849513e06985aaa89b0bb41778038a897008405853ffa7fe11f23c9c3450f261a82a24c131098e07d29a2c4df0b1a4d12923c067248d4bee36292faa55f4abc8ce54478bc236047004d2d8cf20d74322857d04be34b2a1fc4df268950f621b91d6a85b12a43559176a8571b4441e912124dd2f262cd8bc8a41b0dec173920ca83f1354282541d905a0e32a07c4df0ace1412a05c59b0a96468a2c0c17b0b01500636182e7068a0d1c3c68195032e48329d3c6a50dbe194489b52fb8dbe00e417692faa69f166c8d451ab876a1132642c6d3108e20042cb85be812b06b4642940f0896126c24791a7012944b658486ab0b2e4dfc2c694010a8644b44bc409585220254118c63d16c90256148940f089a46ac5ab80370896039413b80230462034c0588a9d169e2d1458d83b5078206b43668d191ae21aac2cb80950dd214142a18f3da33a20f489086f106ba4dda04ac6a723f216344f58a4d012a087479e534b8c9a27fa812d41f13d5302e2cb8c0a852318f41484c8786ce492a148c1ad052232162c2918d0ba118ae8c0897c8523503c22683c3078200dc225849b01ca321c8b481ad0d4e10c45a48b530b2e40945b0862b28160a445ad8ae30d261b1459e91150fe21fcc3fb885b190a35f48ca5189a8922c3289ec6c70bde1a8264fc59d0b2e306a643d40f089a0f0c1e08023006a00dc225849b091e03949d39169035a1a9c2188c9f190e469c9a782771ae246242c6940123f2150c89e863328a24d2a89ecb4b16822b6c4ba8597227a4094420941d16a9462622580e5089a00dc24d848f234e09dc6b883c3006a038c8b480910862066c8c4942b06ba45cca168a9a993f503c225848f035a505ca07844d004600dc9d381ad0d4e10c464f858d2802150c64c86330d562c1c5a68b4312ee165c896c1f12575327e22683c3078200d401b844b0936038c07291690862066c64f93ed281644b414854338f1a0d1268fc5db1a3e46da9edc69b0d224f6aa15d4250d2618a4148878d05720d22a12c34b068e0ad413b534f8b0a47849a7541d85221a4c96554178b0a1742a0ac64f23f1503e0d694098c9a500a9edc2490c5130562ce8c149e433c844f7534b8c9e50ac54d83c7269632629dcd12f0d9d4ece36286a0a72f0874523534b8a861412965c5970fde215c66687c3a7b646920d6c1ad0f862caa8d5c64b25951f0e31e87c2a2e746dc8f68e00a12b1a8c36f82e70d861a8266bcb23164a45cc5944c878c9651023e1c7c3035a10c45918cd3164a165c84a47c399ae06b48b4843108961134072848f0936)))) (q (q (ReplayFast.packedGroup 6 0x1482136c4731a5a155c4bc870108e634b42ab85510a8609b4a318d1f28b94b6e8988a409a3f25b443286a70b1a137c6718ac70a0a04dc4b583c707a610dc68f92fb12ed4b2e26c87c3907e20f43f691210f8615f2906c25f0e06530a8f6c21d269544c62ed9130a32f165c8cac6ab1e79425e2a5925a9c3b1544a334dd5951a254c0f88a892236211c4008d0e9a5b1c04a3f847290a31aac428479b95fa13643e887ed0f3613c266bca931512164c26d911b107a1f64a514c9399ae4a141aa8aff0b26136c367883d0fb25282171ca8d05c60d9c544485da82617da380c473152a2d144b88557148a08748974595a32e20f2239c019064a1b7c1cf86a710ba34b426f870108e635c4a1086c90456065410a827701ca16bc9ee859716ca2a84528821d270e324c84b44738b2e2d9457186b708e605ec2ca825f068a0d7437888550fda333421b8ac7163d16562cb859488e711cc5b24d2d90ba006413687011a5a35c4a10878d02f6065490686c70b2e2cf45b093d125c134b642e80191baa05ec2cb8b3d06b60d7469683449bab165c1a58d2d84be16565b28ae30bb61652649c43716ce502458f485d80322d22424c54b1925202e2b28ce28fdf10dc965479b878e1934260945308ea1644218857a873f0e7c00c8b53279e1e6c17382df00322d9457185db0d6e2d2426c880b0fde207c42b8d2c8f371c049e7801916ca00642ed879b284205ec6b8825f169239443f887f70c891e6e00c8ae316921adc2cb879b02f63874728479b8b2e11ce1a3834b06ba097c23947018032375455046fd8c9a11fa2ccc5971ca221748ca4595a90647b4322439f80320c945ad42e5a5b612b2171c551152a2a7444e8899151a2a2426c85db0d62446c41f884710921f4499388010f364b5c27982e305ca0f2c1e483cd0dfa1c043e481e9025e07c41cf85c10b8a16642ca80fd095e0b1c93653fd86aa2c026eac35500322c32391c79d0e450a1e6ea8829100e1c0c88b828729854fe69fc94c2a25f44bc36a4e27854e389a9cbd39726954f3e00c8b2ea6971b3c897d12f222d203e2aa8547134d1ede32694068bf352b42fc477184be192212ec80f0ee2097200cc32500321edc5a5517da2fa209a3dbc019169e006454b863d2695168e38387b70b454d2e5a89387148d4276173943311711bce1689315222d0d6e35a84db0b3a372c378426d8066514210fc63d0cad00661369435064a00645a0859715322b6c10f863d16b1087ea4188590e1e525c52440198c7a09b4379832506b650d435181a3065a195c8fc858d279e08ac00c8a9d12f250a410f4019a13a0e549a5889d00314d2e84e9401269625ec527821d043d4d2ea1e942515a1427631e93fc86b70c9413686f306b625e454e86df0b1e4d2c1158a4d043a087c26ecac716550d6e36f858f26964ff435194070b0650d41ca81a3065a08ac00c835b284a4e1c51c435b8dbe163c9a5897b149e087410f8ac71659087e2a9856d0c6a196484e40198bb62a5444c835b151228a435b91d72906360421d88550436087c00c84dd05ca4c9aa12d48310b21c3c6ea540195ae291435b821d1b014ff62cb9461152a2d1c5229387843a445c8cc8dd4a367159c6714e2d9296154c52046f384da0c943798c0b168250d459a8adb12ea136c8c087df10b6520a379c26d064a16a43798e2d286a46cc2cb8b39153a2b7c4bc814b0456293410e8fe0a36736140af803305de5092716d4351c5a13a42cb86ed10aa215c38187dd29860a1c5498a8928b2254a716c597286a13a46c0c6ed2506445a379c6f316892e262a2916e8de744b43798855100e1c0ca618a95050e18d46a08b428de7520c5c44473a98647b43794179824e05e2136c26d08e636041aa91b315393606136944308e51b5e2c6940e88e72c048d98b0884db0c94a1c858f0dbe4d2c1368b0b0dbe163c9a58355153d09b69c38a9d270e4ff46c0858f04da1b0435194010bb6165c7168953151207c42a982e70b8211cc3fd817b0dad50065638a909a5b165c2ed86f31a5a1bb29feca95270f0d546c04df185a219a26c0ca8d1612163c1368b010b2e37c42ed8e2d159e0b9c6c08dd49c5b136427585970d6e520c42a87ed264e394416f817b28d537c65638afc9bab176c3348283051a4e1ca6146d78fda37c2239c1bf069638b4093825f09aa3754a61426d88e605ec36b835504da2a549fe8a92971352cc5c4940106ba1bcaa59c6b50dd91b5e36b8b0124b64ff635a8e1d25c1371e35a8d559aaa17025e4c5970b363042136c59704d913a635a86b715a911ce239869305ce0bbc27449a58b2e166c4d246d78b2e2f22274cdc70ae652ea239c58f284a13a40e086a3006606fc01086d7249a11cca0346d789d21a8c36b8e2c89d3163c0df9425006e00cc27484f70c7a4ff425b86352965530e2ed8644a96719642d4912d222241e42de9112a7fb163c0df9425006e00cc27484f70d2213f41a3835d0696097c01486a3064a1b7ca5986352956530c25294391a3218f42ed86450e0620a43fb88590cce4ff2a61d2c5085d38b636f8e2d2849530610e894aa97f1784a5ec6bb0476183aa5dc58f294d51aea359424a97312642d554b798fe52d69098642a967163c6458da30142130c23b54b1864a50e6a118b04a76310dc1e592d727621f540bd87f728720d2aa57c3211e1d) (q (ReplayFast.packedGroup 6 0x65ca2b51e58d9252523e9c7d3277d0c2618486a09ed7291421b8a3e9ce70d3c54547319ed63a7c8f28e7283271d1c0c98730a76b1b7c55b53b187ca11fa9cbc1e7068d455624985b08e8b07740ae4193a2aa064c14287449463012451853218ce64fdc9f152fb840e09ea97bc1df237531e60198c78a5b71fac666468580f607040e2808d218a0454342805f00fe0ed401c5293a41a3e3c73b816b1edd4a160a7800d0f694966084814ea41b3a9c74681711fa53a9e0b281671d4d47f619383a8a1b70ad413e50c5806e00cc8dd91fd01c641e6645807ea02f0c6418a81e302b933a634b86ea864b033c1924bff857a198a5c2d0db20f243147718817202d213e427831285c70b8c6748bfe96eb1b1c75f86a094bf2dd45c24a55807e1caa529ca5f14a629524c3c9871d5a496483d51978632465608f86a0871f0344067838ea2ff1b249da4ebf85d245fa479c05b11e5261e4c38ebea2ff0bac01c4a5f86ce0dbc52f4ba7857609325c2cba706de2e12609c59b1825261e12d82551d6d26164c28986a2f7163488c8039026a141a8b1ca3d069e28ea8a8c0ab22c544c61b19320a25325c42ce896e935f0b4452349a5934a26bc2ce89a69d7f428492c8ebea12f017c09f4f3d961a0d3c57c4b7586ce0d8c5ba4e1d82b233f26eac58913fd045e08b81190d4130c62c78c309b970cac18a4d4b822a070266bc6db21c9324e1b18e0098530d8c51d4c1f86c644925e3c3670b312b2e1be8aca956f16243754987956e2f1a4c2c9850a8e26142aa898697a7006c015806d00e60fac2174bc38b3a50aa469c8d30ddd2afe2a789a0930b2f0c2a78984888b11148a84ab797a615244c9444598ea11144444ab3843e150c60f495b9566151c2aa895a95672acc2a7895888c7118c3754963956e2afc2a4896291a3162446849338a7a2e0c29b421f9266006410f85891145087e10f86a70032162436f88d11266307e00c8bcb897e13c2499c21f0ade0062324c25f0c9117e62fc91288c9310c4324492f81a2033c1c847df86560c623cdc5890b9d17ee2ed864288bf16448d142918b3a117a10fc291043e17ec55442919a3251a414882e705be087c3ef85db06aa2a5454484d90f35231e0a58ffc8fbf51a414882e705be087c58084d90bb62b3c3cdc6b125250a4668c87df043e51a43cd8a9527622a3c00c8a950b12131435586d30c9a136441f87c30fa2164496b8291291d1e6e1aa821f0fbe51a458093b115f600642c486ab0da61e6c41f47dfa71e087c46387de91a735f4a6148c795520e5c98947df96120a1c546445f89b645fa1cfc3c723f5087e22f82df0d160b9c10f839f0f6e2cbc58f8b6515c62d241e585db09b21adc8bd439f88be087c34580190b121b7c46880190b120e7c340c56923050e7e17382df00322cbc5b28b3d15c6176c26b86bd0d021f7c25f91e112fa16448bf421f873e087a22fc8c7043e117c5b248bf8ad2228a22fc8c7043e22fc22f48d18cae1baa22fc45f118e087c00c85890dbe301c5f58bff086e21ec2b484cb0976195c2258e370dd5231e22f8019097e006443dc5891a951bb640393d489e316242ea445f88be087c43d88bf183e2fcc61484d70796167427887cf0fd615f40bd86ec917f2c7c9d88b4890f7117c10f8b2e90f315d4451421f843e0062376c0190b1251aa22fc39f16ca2d2459e86b508bd18ae0a585df8d6a11cc37645dda5861f1a22fc59d08be1bb40bd8855241a0d2a22fc6b50b3a136c6e586ec873f00642c4835b8aea460a192c0d30b65087e2c486df043e27fa171c4d909b62ff20c5c58d0a0d00660c58019064a2d2a00cc2e3003209b61bd83a680330c94136818b06b60c940c5826d05c62d0400c919686b7155c4ba42ef86ce0d6a171c18b296109b6192818b00322d6a0c5c18b169e0b8c136869f0b1a0bbc2a18507026e14140c582ed07a6231a177c2ef03164bec54b42ef8032062c5a942e3873e062c13682e7152e2b643589130831709b417782ed0d3e0064171818b0b1a117c2a185070a0a04dc2ee855707a621e443d944c8bbb24cc4978c9288bf0b8c13682e700322d9454e946106aa4654584418b85c60e7c0c585511655062e136839f05c61aac16f81a3065a234c4688b2b168a518426c919d107e20f43e887ed264e342c89084f31ca217742ef83cd234a042c0e9818a85c718ac22f826d05de0bb4349869f17960b8c2ab88691c390b8e3158bcb05c6117c13682e705de0bb434f8019232a16342cb88bb117e159466b4bcb88be2f2c2a88dd515212f2e22f826d05be2f2ca3f8a949797176c35591ed148a2f2c5204dd58d564b6a171c62b08be09b4171888505ce0bbc17686930d3e3874a228dd50d5647b41aa8a3c9c3b16342a1892119af141c282813719270f4c01c42e384da117c17381a319260b8c5484c9388be4ff470e947e8c5709b4315912d05ce117c942801928ba3cf25e5c4d9252518ae22f826d05ce18ac54a8a930a96335a315c45f04da0b9c9fe90971925117e00c862b073e2b1c22f462b803209b416f82e70bb62b8c59e86bd1692164c26d93270fb618aa380c6c50d4217b62f692f6819319341ed80c88cff19fc5e5426d84da1c045a752fb8d564e5a380c26d152e1c043559131a262291a94ec59d0f8534b61e3941e9a3f0f5c285470184da00645a94473a53a) (ReplayFast.packedGroup 6 0x5d40b981270f861b9c27681c48f8754b4a8e44ed834230ea198c3310d4625f2198c5430d461a9c4b6935112de25cc276953112e21644345838d255220fc3e187ed12ce0cc42be55338b2250aaa98c6e70d061a2429b84110b9954be16e8f70aa5b1a8c2aa812b13dd4b4e3d881fd05524b4aa94c1fd04830aa41204d378a8634eca948d36aa57483c3cf55298b7216f4721552788ce0faaa92c46d18ed548e2058ddeaa4303dc99a551f83ce173a910c5a52441547635186a7165d546e2a885551371244e0258912aa33145c2898e2aaa2f1b1c18e4ddd8bc237723c9c3430ee61e4aa8ac11524552ed63538bb4aa270f0464551038d4e0c5418c81e3232e47bc0ae4cd799ae440aa88cd0b19790c2e3508629235a0c2aa87c27306950c2e15c830b049554362c583e50a0945fe8bf8038a72f07849cb550980ca5422a85c0f501f203f4752550980ce01ac744550783a2072473e477f81ea0a9c0ff80410502096c16a877f044154162dd81f6aa07019407a82a70e0d214e1cd82ab10a548d62919234aa03081463754ff8b2e49ba8bac6af0b2645d2239c6b508e61bc2a24c10903965122a7ec5890335519e2c69466a9f7016468b54f9a0f20ed403f47118aa21c42a7bc6ab1bcd53d602f8504a9df1ac436854e98942538a78bd4ef29d23c5aa79c58d0a1553c63599176a9df06bc78b54ed8a2e4a42a75c0eb00f9407e0e680fb0e713e2e15b827c9f13162c2864f199e3206ac0d28f289e333c640d7901e9ef73dec77c4f839eea3bb27bfceff1efe069c7c74f799ef2069c7c44f7b9f16069c7bd4f759eea069c7c14f179e4e069478b54e983564072a73c21d16b52a2656d821d15115396020872aa9c70af432f54e183ee3ff63af87829d0b3a140bb816b1ff9537ea6f817702d63fcaa6fd4e11d0521c6a6f817710e153860b68ec2a9bf3acc0b68e7ea9bb00cc09c54db807a025aa6cc10d029d535e08b8138a9ab455c6374bb78b0a2eda0c6c10d0319534e10a8274a9a3072c0b59428a7ab16149ea54cf841a061aa66c2ab2405532e3af81f8a993145c2ad54c7876212241fa54c5807a1caa9dfc1e502c121ce43993bf1ce14d5e0e593570299287e3d3872c940f287c4a181f1140d52ee0f29140941303ec50454b3841a0acc12554b1a48e094408f80e102b552b612880e102c11d1608d8744a2cf01448b354ab80a204faa51c49707761012a50ce01238f0b448e35497876a50b2a4ac64f0539523e089815ea9070aec128547f83c605829cdc0f524fe01f271dc5930b812ad624184ae92c7135c2a3939b09e5257e71d86f092b3258c4af855112b1258e2ab85551569256e4ad8962a8e7199c8cc85f49a87350c892546b8b1611faa33d1190a0916862d08706a8c71fd442c545d83b60dd4a2b545989ce14f28c6ce0125063502197c6ab0bc20e34892942b28e220fc42281db0e061fd438786450c1a01ac197918c8ef30ce4101877925a9515e07e848723b5504e2ed87e90fee504c2fb5453a3720e9a9ebd3d70c8551464449472a887151c683543580de515c08d8038a65b0aa4996543384e2006299cc1b5033549660329338a48f46b4127478781fa0b5c25787bd0f0d486601f810b034a03cc0c692190e550c1e1078405295600dc183824ea213076428992589fab123455c4f91890a145c55c4185820601b40f381849ee312241d883f29ed316e40e787249cf3046c915473d807e1cf24fdc1d913f5244e1d6890f89de0f3a439c17102d63da2438c16b1fbd214607a807c8e1b1c74395451ba866146c2a1890f23451b4e0378e790da63e440b58f708da7059c0b88fd48b2b1ad4386924a8a3722dc48780df01b616c428d80df01b616c44898895118601bc43f854d202605ac83a451b8d6a230c2a58071218201bc80980732212146c2ca891310e205ac07981cb10e6152c35a885105621b4a438c8c30a96212635a92ba8da71b4c4238801107a1f6441f87ed09b6212488a85bf0a42021424192468d531aa4a2191a328691aa635494351186152c2ab8870a8871aa4487459590a20bcc2ca9032a86b1aa4a19c8c311b222dc2cd8894a85303cc0f9929ba5361caa487c8c30b36165c4874d4f85e20c9a354c6a901be036c2b28d4e8d53037c06d86a91a9f16bc33d46a98d8223642a186c50d921b0435486931186037406d8071114a22cc46686d328520e4c453836f111e0c9c6a7542991764b2e2cb92ca9243159449054258ada19eaa0fc8070e063504a09d4c30432097c14e4d07a33a341c41f53cd8bb2215442b8859100e202438793cca803194c9598604a31b1ab48db85e10c8a199ca0e848b0c1e080407e8e2698eb112c326918d18e94ff63138ba6a733161c9cc4d398d6634e295ac045256949562429254a52305949fe4c31815630c21adc58706b503262c580c899bb194466e409b81de026a62dc0ed18b5431636f90c4a463019c9184c4d839a313223cc067252111de23c86e908ed4ff60e59258a7c71dac38e8079000e0902620c16b24aa456c40d8015000a31029eec05323354f562b785cea7a3027c15153cf81c2038c32f447d8116024423e517f9d7e45fa5b5c08d011606f2012c08d011e035406b8b6b00494efe0b881651d05486690c8718993f138c8dd4c27838a070408a8db89827327c6098c26894716a425141978072))) (q (q (ReplayFast.packedGroup 6 0xac41798085246205acae7c42d1ca955766c68efd1dd2121407d8c411caa55fc312cee91b1a3bf40e380fb0b7a05b43129235a46e1d74504835703f118960b680c31dda55743129234a60f0bcc9834d8d9b1a57262158e549b1b363477a81e303be079cad68ee91dca366478080f3083a104477b8ef9008622849644d8d9b1a3bc2adac48d2517104477c4d8dab6a4a2c7728ee901e6079478081c7073636340fc85b92b73109c77f4d8da5163b9477480f303ba3b9c04281e51e02030c77682b100d2071c3ac87b5091a363477c528ba51656d621395c2a517030c776928b04b23bc2945c0c31dda071cab4928aab5b078cad3cee902d63b92963d5c301863bb403481c72436021477381dd03be49cc77a523585e63bd26c6c0e309163bec1dd8c8a8def03e47744625838e078c0ef81e71dca36649638f00861f078c0ef8ee92b6a3b92061d5ad061e3954abb80c2861f56b40708c7318e20c3cae18f031de60c1412895a70c4a48d2187c30f2b5a3ba407981e31dea56e407080790e3e1e146c6824b2966081477786f71dd53636abb95ac861f56b407080db01aa31cc638804100863bac77b8205049a092c363830f02aa3632ad6d5ad1e05571e8ad871d06c156b6ae380cf0042453c77495ad1dc928ae7778eeb1de20a6c1408a2aab7b1234ade55ad9caa56e4079816b1e06571c102820d1dd63bbc02080790e2e1c7c91387852b5a1bdc77a55ad838e077cad68d99029d030e070824b019e030aadcd5c92b7157360b58ee8ab9356dcae455cb82da55faae4c0cf01c2030c12655c781c2061aae2d15d02a11bde37b8ef08e133bfc06780e12b863954774914f02da00847728ef30e123bb4182824a8e133bfc774816d1dca077477382b102ee39542128ef7083210ac77c8efd01f61c22ae1ceff02ee3ba2ac0c4212b020fd2ae0c4151df156fe2078efcab7b147c1fc55b99caa56e4775825b1de156ee30d865cab73038471195b78c363c0aadac7971dcd56ce178824aab6303dc92c55afa29e3952ad6c61b0a1e00dc01780292b563be428f85171e023bfc55181e72b0e0412ad5c49f080956a60f18162ab4f092c019815e887f120c1d7843eab4b105c77f55a38c0e0acc77780672b1a499c30f83f91df1054e0eb806705e6054c9369295254e004c1234153801a003c0a955a186223bd28cac11d23291eee3dd807cab3f056c772559d8a1e147cac1559b839e3ba2accc5331e01474e24391d2ab2f104477e5595842a09f29bcc34126f1564e37488a2a50b1f243e29237250956460e682ab0f69563e773832d0331563604382af24d9562e3dd8244ab0f12549674d8d87723632987c0fb00d6120c044806d1de2533cac387c924da07340e781cb03923bd47808ee51dce046cac5930f26223bfaac5c08d0cca3c0c6168aa2ab1307940ae5587a4ce3dc428795870396072477287451dcd561ea67806b0112120c07d87b50f8a10b407d84831dfe561c56054cf854a0a9c1548eef1dda533c7815587884a378aac2c0412af9560e0b18ee4830b12340c28f00ab030eb477b557f885a3bfaabec0f700f955ee24d844aaaf30a0412a82d6aaef0c1477955138932544aabac08701123bbc77d848f1b4555ce2158efc830b12242428efb1dfa02440c255719dd204140e68aa31de955be2288446a4e73b946e79272aadb072c0e48ee51dce4b8c73c556b87363bd2ab4c0f31dd1559e60794e19dce072477446178a7e0e6c0e694e08c23185c30851d58c9a475249fc93d127e15444a34c018aaa155c6004f7786a20d545724f179e2e3dda313c627290555968338e9f02de3f2a5cfcb7f06de2e7a7b1c16f02ea05dc7b1556398960e6c629513792a6272c0958a90a043136c89b4ec7a0423b1a7dccde31f713eeeab18fbb08ae3bf2ab1c45908a63bea4c7c0f7131e2ad2ab0c16b02a1557e62b952718b94ff624f93fc84d31a9413453fda7fa189c01b8404aabb072c28b8150a61f1214987555b8a2e0cc2aacc06107d50b3e07582ceaaaf015c0a0552780b61a9435383b52a4d2ad62298ab4a6b71a8c9ad55558d460cac658555181ee12cc6fa872aaa331f0c1985361a6c21f0e35186a70f8615142a58b2e8f871a8caa887c299cf339c7148cb92a320cc2aa9c6a30646313aaa8c54716a5553e07b94e5266a355a5b8c7b308f2299e00a83f2938b0d2c0ef8344926b271449a49c786c60d9c5b849c5938e07c40f689c4938f299c0f589c6926b253c4a681ef1269553602f954b822604fa8b0c64f22c15526045808f053d551e25485c489e7135c2a384f2aa871944aa14f7f89b204ac2794e399c723dfaaa2c56f1145550e2c583e508f952d61ef943e99db16142b78ceca26f10dca5a857aa26b195489b5019807a210a7bdd1351ee53c8e791901903563e02631cc631cd53c6e78d8f7a96d3023c0468b68aa83137c2b1853caa7f069c0fa501fa60a407a694c5731a5154f632789fea567162c1f292b319b94ee69dc91e6aa7711fc23d83c70862472a681c6531a054e2e32983e9271554e632991f8aa6f370c2058dc4aa6b0f2c8f35531965e0f2c58f53618d461a9c9b08b20aa5b03dc07a8dcc848707f412b8242aa3b0d5c4f05361a6c22cca9a8ca471696087454b44eda41e1f82198c5430dce0cc40b9817509da15542ab8c3b017e1f0e3538b2489db) (ReplayFast.packedGroup 6 0x1864781414dab2e064477287070299054e3328aa51e05053601a814d080a054c78085250322106472a8dcf0c4a143c7728107047a053a0a9c62503223b940ec8487061e00d40a684050a1e06447728187020e054c0a783370f65054e0c895a6829b06447728187020e120424e849709223c0477d8efd03b20224312814d0f66054c772414d89223bf431281911dca019c240849d1e0207640c384971df602243da8717029a052c2898eff0812105c77b93351ca905360c8814d22b61c7420c8e551de20d3437b92c68e1b1c3403e475784b211e4386c007047d05360c88ee5029a1c1e0e58ee8829b06447728107029a054e0a98e55069b10546e74153882e054c7744337a2b6000c386426fa52a074e178824e8323061c083803502363b9c04281d3066e3c0c15e82b705763bc477a8eef1dda1bdc19d8069242a064477c876b1e024b0477d92330916482a0c8c1d31e060aec77694e1056e3bbc00f80d11de255a43d482f1002605840e98f0305763bb415b8eef0402061c00f80d11de255a4034811b1dce0af477a833b0dee04741a68337010a047c083803318e631c4515826f03221d5c3aa877b0e0e20dc246827f1e0208b429a8a6084df007c0e980d11e060aec7768ef1030e453c72a80690dee0cdc08d8ee7010a09bc38c92fd0912121477d8efd08f216b4aae426f83a63c0c15e811d02360adc1a68ee71dea3bbc19d801f01a23bc415d8eed2ad228ac1008187229e39540728035006649f43d0883704de09fc1168c8b0be6180477d8ef7076210dc02183d0aad30964ad754e183a63c0c15d8eed00d2046c7738ef10dee0cdc0728085030e00d4953878324d94856781811f023a31cc63886109b1b106477c4337823653820e9cf0303a6047c08e8c7318e2184433141d39b1a3bb431081d31dde1204034811b1dce02140c381071e06128424d8f011df607543838755066e48ca310c6212ad23952310c6252ae5074e0e98ef50c423bcc18095668c4312046c68eed00d2046c7738085030e1c1c3aa8f03020e00cc250849b1e02485477d41d382363b9c08e810700660d7478186210eaa074c250849b2ad63c020e9cf03023e04746398c710c22074a3c1c48919163bea0e9c0351e0655bc08d8ee7010a061c0e98d8d1dda01a408e802d004e004c073878325721dec1ae810700664d5c777820117520d6441b556b9df648cc19d956a8f071e0c780848b2aef4b0477d47838ed63be42428efd0f06122477d47838cba1324a16476b8a6656aa310cf032ade046c77381d31b1a3bb40348085023e04740c38c7318e21c1cab88f010ed612142418ef91df614cc31094a28ed70474781811b1dce074c04281871b1a3bb4034956f0e0e00b401380130902039c3c1876b06ba00cc77e81031dd23bc472a839b04b20b6c332865d0c0e0ab4ab55571890e1234acb8ef8aadf009c016801301d2189407384951df955ae7779357868e09f26c6d5771b19485691991d3865a09f26ccc03304993636019824a830f3c0c6c682a50066061a6c6d5ad1dd92fb672a85b7090e18942058ef7266a1c843de956f10692286009815c8f2f073c8e94709868a46ea23cc25910a10c269828ef70c4a004c6398c7108f23be42428f9115722b04772850f0a2211447818f01242a05749df8ef305d6047c18444798b7a189423c8f01090e55bc25644799e0616f431284a500e610642058e55020a3bdc0bb93350e3a1c843af87bd08f20244ab88aa32ad607e223cc625094a3bec7dd848309590fe607980c382ee1caa05ec47907e5004e6c68efd0c4a0fe477c80c31dda004c2438f0103ca079c0f08ee51dea3b9c77482f3017a39540b58797047b456c38e92c6817b0fe477c95a501863bb46c68efd0026121c78081e71dea079477282f31dd207846cc86250b7a05b45f693568027363477e86251dd2228472a80131dea078c0ef81e71dca3b9c6cc8f01017a08f477f81a913f908f64508e5507f2105c77c40bd87f23be40b695a48027363477e8625047a228472a80bd1dd20fe477c80c31dda01a40e382b10e0e1d7c0098ee503ca3c042dd8bed03f2105c3844bed87363bc2384c1e50e123c02009c0c31dda01a46c68efd0c4a02f40e382b124da4a9c1fc8ef905e6091c00984172462054e0b68efe817b363477e862507f23be40618eed010a02f477381dd03be07847728ef51e02054c28995a491433ba46c68efd0c4a030c7769581010a000c0068ee703ba077c7728ef502d622845f6558181863bb4ac095ad85523bc2ac0c3f91df2102c77b8d8d1dfa18940618eed00d2071c9369299266a1054ae152c7a66a5602312c0fb1dd108f61fc8ef9047a0c3e20c8e54847b18940618eed056208f411c8ef52b5a571c187462587f23be431292c72b03102c77b52c7ab86030c7768069038e010c99a92c70e2e08ec91387b5010a0034773814d03ba3b92312d5c107f3363477e80c31dda01a40e380e301c212143128ee503c607740f28ef51dce3c0477482b1010a03ec936926723a619941fc85111dfe3c0cac086070cc155760218ef687f3030c77686251dca078c77a82b1038e077477380851b1a3bf477480fb03ca3c0403491d30cca1214936926701c603841fc86070cc23c0a312cd8d1dfa12140618eed038e189477f8ee901f6557428f8f0103ce078477a8ee71b32)) (q (ReplayFast.packedGroup 6 0x8d415d8f02846b08d4221c14d1df908d6adb84431df23bc4009824d046a47fa141c2a70505110e781861f0026127c8ff42f39dea0bccacf44398086263a1fac2f12ace3b921a6c2f105e6560a111c25703fa0104abe82230eca1c7a0a6c14d1e05090e121833780821eea187c24700864c14390957c861346b412642d780aa453a159d5991dc90a0e14082d683ef363477894cf08563bf43128ee903ee3b94abf80bd890a072c0b68517017a00445b840bd82da02f20fbd57304de3ba403b801318e631c40fb81cf039a07247808ef51dce14cc29a8ef9261e3bec24c956d089246ec19f922e83ef07dc778426f80ee22820fbcd8d03ee109477b41f7890a533c774862500ee0eb413793111e0216ec0fb426f875a3ba424294cf0c4a3bfc2de81f79de601ac7748077002605740ad91eb0a1e0bc477a83f307361ebc933875f263249b40fb8c55010a068cac740bd8396145c05e4247890a2552122cef91dda0aa40358625090201dc0098f030936128477d8f0101120ec4acd92b90f6a49b4443871724ce0fccace851105e20acc77f42359e06126c77d84a11e020ec404481fb00d618942408077002608d4102820d1dd63bbc15382812b364ae49368e270ef6499c13583f307ea1904ace851d0a32147c4778ee5067256820e9c54300ee373c8f58ef28323096415486f700ee004c94c92a706c21d5c6e782f102b5054e77b804304b2054c4c78efb0e421ef420583091dd1061e77281d724e505360c895b90c323be4303814d0206395477884950ce2061c776825905523ba437b817706c24f8c99687170e3e1d7c06295b5243e1e141378f01048a0e541cd82f1126e3bd20c8c14d092a19c40688660830f0344add414d892a004c0c895b91de2061c2158e55055201a477486f7092a004c0bb83610e3e1e1420e8ef70086074c1238ef510c2039c0a6808d03923b9a0a6c4950026039caba814d243509be16a835903e5091e0bb853f06b21c6a0e9c2bd056e3bd477782830a7d061e24a8013030e3bb412c95c883233bb40c3c2bb0c3647fa0c2c1cf1c2d05360488efb09124a2a092c75d25320fe203bc035029a3be403b84810f0501de0c88ee5030e041c013802d002604947808077048e3c0c0e984a101ce061477e81031dd23bc472a816b2599061677482471e06074c0928f01030a01dc0a68ef903223b940c38107039631043d995cb1ca9091e3108f0300ee09bc77681911dca061c08382bd056e3bd477781d705e6273203bc1251e02053477c81911dca004c28785171dfe01dc31281851dfa0394967407783223b9438380771dea053477c81911dca145c77f850f024a3c04013802d00263c0cac38aa3085a041203bc14d1df2064477285171dfe09bc7768067030e041c1798f0303a649b497e923125324a9c12383ef00ee0ace38695ce80ef09bc77681911dca019c08382370df201dcae7424783223b940c3806724da4a9c933826f1dda05341238ef884df124413781251e023bc437b81911dca0ae477a81d701ca004c22195a284df0494780849105663bbc04381871de21bdc0c88ee505723bd40eb80e5020e00cc009844304dd0616013802d002603a431280e709263bf2092c033030a3bb418782b92b660614776830f0572064477281d9029a3be428f81251dce061c0838337252a021c9bc8eee866f00cc19b430f8c420c3a19bc34d0c0e0932187cef5029a3be408381911dca0c3c0ec851f030e4a540e98f02861f06147768ef10dee0bc40c88ee503b2053477c851f0066093cad1824a83a700d40e941859de2064477281d9029a3be428f8187020e1bdc0c28e551dd23c0c18795cb0f650c3e01980871dde3e2c0928ee7029a3be40c88ee5020e0cb41a08ef505e627ec21c8c54830b1bdc01a8f03030a074e0449576830b0644772818703b2053477c851f020e57343d94125829a3be40c88ee500ce061c04281d11de21dac37b8607024a1d4c7804125861e3bd40168ef109ce009c00986f70f523c0c0e98eed032205ec0a68ef91dca00d400f8125090a061477e8e551dd2205c33882f126d60cda092c30f1dea00b477884e7004e004c37b87a901ce06440bd8035003e20bc1788393289a0492417c08503a63bb40c88ee503a23bc437b876b0c0e053477c8187020e4a5441c851704b2573c77f430f9de2074c77681911dca0bcc18747a99e06064477281d1010a053477c8067030e120424d84a10e723bec7809305105d1dae78181911dca0744042814d1df2019c0c38ef10dee1ea439c93050ed6126c2508efb1e0220be1d8851f07e51dae0098f031de2139c01680270ed51ea677884e71e06009c016801309021dae91f80e6866f0e4ca2692b6861f139c37b81d31dda00cc3b58337061e474c777476b829a3be40c88ee5004e00b40098481090a039c77e81031caa4ab477444e78dee3c0c0e98eed03223b940a68ef9006a039415e82b71dea3bbc1798783066d091e5538246869b053477c81911dca041c013802d002603a431280e71dfa124c2478f01105e3bea0e9c62102f656dc1a6803309220acc15c8eef1dea3bc40e98336892356dc6cc434d829a3be40c88027005a00cc0098481091a3c0c78082bb04a6039c1758125824a139c192430f83223b940428067061d0cde0c88ee5010a019c19d830f989a3ba20a6c14d047b) (ReplayFast.packedGroup 6 0x35042fa860f0cd2013455c81fd0f561d8c14682208307060c5b184f50b22231c5b2863516ba18ec5268dbd16ad373e21687309b7b1acc6ccd3cd27910be617082f89a0f4fa41a3482d905a1b4254ec4d9232215f44eac12728f9231ea9984f48faf161489944f583062d8c4638b6509ea1f5c2a192ae918f15d43ebc7d71612231c5b284f50c762d5c8cf8adf03062d8c31a8b5d149a17646068666918f25e43cd89eb0d56231c2e7496388061b1426f8536918f1b442c2883f16562d143e885551efd1f5e1ca879b26fd16969978a4c89eb129427a94171655052632a91f8828f05240a3920689eb25e4252818309d616942e685890b0e27ac09e8b1b168a04ac1a98af509ea1f543eb87f5108e4dfc4638fbf0b3a2ce44b1863508062d9429c911b27d2508456f49638cb23f02463c55516ca18d48cf863b16ba2b7c5268b5710f31764a5e44f589b2464427a855507962d9431d8b568b4b15d42b48b65167225e425291e113d604ac4b1445f8a9e231a0d6c6db0751067e1e5916f271a17d20c1c63d16ca060c3f48845233a150c0cf41838c662d7431c8b570bb2293431e8b6509964cf454e819f0a8615bc2b4842116562ce438d8b1b1a26060a0cfc63d0996117c2e68b450b1227ac2c28b2b16ca1aac9d589788307117c3268587098a060c5959359035a11d41e38d068307060c3538b6c830727ac36f819f13aa2bd40c18b4488bf18f45b2845f0b4a2cac2aa89788b4b117c2a185a51b322ce222fc63d08be2d922d2c8790b0a1a9c31e8b650b4a137c282838d16ca164441e9121234a0d74a7c86ea9b3318f45b2854f12f121e63748d991b7a21e45b24dbd9672193458d864b16ae564c2b78b2b0796510a6ccc6e9117d363654e835106b22bd400c89ea9abf082c2fe8c6e8ecb0b2c3b24d55899615da692c5d92792518c95146ed8dda479a639d17d0ccd31c62c5850498bf179c9d94c558a7a044c4994c4d84a20ae41a24c41862e0c6415c8308984b411c7f2816b1d6d308e9ca88049837176438d4c0d90562024a5e44af890a12ba50fc049079e287c04c4bf7845608bc327930a97db149c3a24bab8ade04fa5d1c4a117fd2dc60b5816d1cc52a9e2428c4094c3072c0fa4a2b83ce28ac99184a10b6622fca714a2b8b124c8a4fdc17313a127360b89218935b1bdc2f891852451266e30d948293333b4c22a8ed0931f3c2c8014955807a011c0248eae926f27a4594812b12ed02ee2ad87e10fca483c3ae83f3018a02ec0fa44ed891a16e428883f309da156a485c447281a10ba092c1251ed1131e0b98a09098e274239ec10b0e7923be2458dbc914355f4242926890bf317c7b8483982324e8a417c36d17fe0d1240bc1150335203e02b94188f77015c05747b3a2622dea3d4c5971aa91e0e3c187a91d3a095c82247a984b6095474d4783a0723a6412c90368ed7193c8ea4765a62a4cf23abc6b5285e177c6af885b02ca242a3a9c3c308991c6e1e585f48e1b0f9c96f47078caa0a8a37cc78d2a2d1bde01a802302711906596812b13d91896591812b13c514fe974853f0aaa155c5fb453fa5d214fc60d4621897e452a29fd2e90aa62ff228ecc0d0b36308a28ccbc91849110e22189bb134615144d644e783c252e2248c1e12375110e221880f1335110e2a8899887eb1a4434f831686c31764a39434d9d0a5592179c4df2a190ace1ed8f8884df194c302424589b64a7211fc3c7086230c211ec6831a4908d61a88aee83ef079c2d841d38caa00620c8c1010159061e36f8bb482a719548a8414d8d3a1a3c18a41119d2e40c412b902680ef04f43984017822a4ce2009c5790221003e07d8ba2800f05340fb8105001e001c3838ee4800f09bc0038ef90806004c77a800f030e3bf40038ef903ee395477882351dda096437b80171dca076478085251dfe373c1b0840b02a5005e0098ef5030e3bf400b80071df208d47768ef10dee07dc72a85290a663bfc78081d30b6e2fb40c88efb0f9212b42058de28027003c0038ef903ae076c159400f830e3bf400b80071df201cc77882351dda0aa40fb8e5504b21bdc03b8013047a3bbc1228ef70086080492c87170112003c90f8efb047e125c1788da305e50916003840b1df108f600b8ef1046a3bb415481f71caa1bdc032808724da07dc72a8ef1046a3bb412c81871dfa4a641008ef7000e3be420481908403010cabe4187800e4a2a00bc0071df2565c11e8f011de208d477682a90dee07dc72a8259002e08040c38ef5000e3be403984831e063bec0488aa2847b3bc411a8eed05521bdc0fb8e5504b2005c10081871dea001c77c80730026121c2458efd1e063bec15e923c8403001c77c82011e02121cadf4201800e3be429295bf000e3be42418efb047a528a00bc0071df201dc009815d0a6655c4780400788860fb477882351dda0aa40fb8e5504b21bdc0098245090a3c0c00b8eef011e0adc073806f1dca1c1c42f80650f6a49b492c8a010e2e4a9c0038361029608fa00bc2351dda07dc72a8ef104b20aa424286f7002e181c78183ed048a08045ff8ef4840308d47768201010e12140fb8e551de20aa412c86f700ca01dc00983f524da2804953850f069a08fa1fac48503ee395477882351dda0aa412c80770026075c77283f5047e1dbc90f871708f200240ae850f17550fd60eb83f4846b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4685803f000d2afe2a38abea17f126c2244c6b9bc631ac5e05045811e4d22476c08511d940e628989fca06f120c07d8185266d40c62ce8b32a04f114c3215003a236448c6654ffd8c8225ea7ead15d13f93dfe04382a724d90c0e1d48303074d3c0e0f0849927f646f2780c0ab0caa4ffa77fc49b24713bf627181389df7543434d8cdc8de31acc2cb86f09df315448c84ef78aca04f277acf6302e6399e0b68e669de7022c14d4ef1855203f4a90825924fd3bbe718829a9ddb00d401181409dd33ba43ae47dd87ea0ae43ee4eeb81f20b547fe81f89dd348dc4fe46258c4a25c2773c4df1a653b4e4be89ef02562cba768c69d18810ac615882af213d26e682f90611d3e40ec83283ad009a22824a2c9b9132207bc4a24ea78d261a2c34c869f2b2929360e48a4c939b07244e641258086049205ec0fb01793a5e0e595609cd31ad4a174e63810e540a342c6df0d092ace2f98ab2843f17cc10f4bcb8ade2f2a71dc4891cd110fe229843e9bc7121455c4d1f8b16347a0c9d217032534a62c58d289b1b03aca624d0b807a53aa680c169221133ee2888fd496cb159467d4025806200925b1c1dd23bd2d76080952496af01b49ee4b4f85d6465a5a2c3bb27810a4635a829096734a5c999460b82ee182a595c1691d4d009600e80248d03161c3404b1b85d244f2584c64d27412bd6115822f040e451256fc05d23352936076953e93fb0744a6c45dd8916114c2dd843d0bba20d24bcc28529b5231e0ef8da28fff078408a81b703351ff60b689fc8fbb1a44995466d8b0a15c42e6466b87ba11d22e1c42b084a344a2d2c2b904a106b61e585512a2106a62ab91712351060e0c18b4f28c206b45b28183169e378c0d48183169e17040d6917116c906a60d48b090306170c5a744f5835a2d940c18b4f09ea2cac2a885a5094a12a458d86d5107e36345ab81ad16ca060c5a784f5165615440d48d0b1a024dfa2d2c1ad16ca060c5a784f5165615442d245e5a6de1b5227ac97909ea2ce40d68b6503062d3c0d48b0903e2155c36a88471002551c5638b1a89eb06b45b28183169e06a4584854b0d5e1b3c42288470e1e200427a8b1b095217141ce866c89eb06b45b286af03062d3c2a5866b09ea27aa2d2c1a90b4a2c2227ac1ad16ca1b3c423880103062d3c0d48b090bca060c25284f48cd706a49be42318bb22e249c6871a835b18d45ae81ad03062d3c359866b167218f42b6865928c208c4889466b8c6a2d7435981ad03522c240c18b4f0b3608c431e86592912444c42d857310022cac30789788bcb17142e1c1f112f10d7e2cd926085f3193c5da42f386be0be2110c1d3003106b631e81ad12f1074e32a9406835b2d8c0c18b4f1d2e2ce42a98b2b158e2c6c25481a9161207c45a285c30ffe293438782d10cd506a60c18b4f04422ce473181ad03522d920d6c221167206b45b18183169e166c0e98b1b09520bca0e9c97904422ce435a8b4509b6179418f8adf03a60a442c7858b0fb627ac59587d11efd179631a82211672060c5a786b50b3608c40d684dd8cb243fa0e9c2211672052c3518183169e166c239918106de1f7457a87fd23f246a40e989ea8353088459c86af03062d3c2a58b4509ba2c6c3679175107e211c25287ed100244549708e3b0862060c6c681a90caa45444f544dd83062d3c0d68b63095213722dfc5d90bca51e226ec183169e088459c854b22ea2d1217bc5f30c7d08860c18b4f09ba08846f18b648443060c5a781ad16c613742df8b2b158e2c6c25484df0d4e150c360919f0c7618d456f8a4d16ae2d7435d823b05ee491c5ae850f16c6196411090bf0b2210449e345bf918e13767688b651da627ac2df919d107e1f443f68b450b1e060c5a78597153a1372768ced313d616fc2c786a31e1e18d418f8b5d149a2b7c11d8ed105ef1aec36f8af506de0bda2dfcb1b1dce2d940c18b4f035a2d8c2548b450b2e16fc3fc912127924afa773c183169e06b45b184a90daa211c40094610b7d3b4e4bc8ed322e22d9477386b3257d3b9e0c18b4f03da1ea45a24ed383062d3c4bc81ed28c21702170c14b05c106b61d381ad1689266e1038f8a835b0d747698b391d2e060c6c68b4f0b263b9c2df84a5234e0ea49918aa916ca18c40d6831f149a266c5ae90c104762b7a773ced31672060c5a7835d0ff244849254ed383062d3c31e8b651bc63b4a772c64f17ee0a8a769c1831b1a18e45ab8ed30c7a2d94327863316ba47cc2ec883f100e35042fa8219078e0a8c0558b1b27c24d145954ed38c722d5c31e8b6526b218cc5ae8a4d23e6176442287f5297a09b456f4ed1830645246c64eaf813e041274bc183169e398e2a689788463060c11885958a1e16a2170c36f05c2165227ac3db1a263632179c5bf0ff24484a4492be84630bcc59c863309ea08c272ac7730a7913d69d783a70d9a2c24954835d27ca0d8c3648af505ce0d14718832b11710bce59c8b6309ea2d5c31d8b6528f6060c5a793c910b2468c38785430aa22cac17994751635378e2ab89788c1f07c42a985c089eb2ce45b1822116ba378c5958183169e2b1c58d84a90c1e060c5a789790aae13d270bc249042d378e463863523462d92463c183169e154c4bc460f83062d3c8b584f58c6a2d92110c183169e4f246cc85d929e2349442a885710b2129c40388090e1e) (q (ReplayFast.packedGroup 6 0x4c56f48938026231a41cc013107117b600985ec8e03004c380488f802648f2440c01316e921fe0098cb490fb004c9db48778026519a43ac01328c9065e009819690d7004c5654865802645ea430c0131d7d2126009944c906f004c8d7480d8026368a369c0131545039e00980e68d53004c8934039802600e233dc013223119e638188128cd7403c36d8ff88bc7164c42445c782922aca2c0c30128fd15ae32a89fe8a370f2c0d686770cf220342fa44f5a7c232f2144c5550511070e0558c31038610c42c043d78caa02ac1504303886e472a144d3e11a1906661e5836082d34f8441440df85fe52ca06dc3d718e103361a091f6808f011c14481ff012e4b6441b406f8a3e31aa036c11302b9009e8ca815c8037266472e4013911e006c00986351199006e00d80cd002606642b5867b0b2205a48c5831f0c0e08ec31e863b0d6623a46cc88e68037033406d801b0026009c494813f033215ac037806d1d1e3d9c90640db802606642b5867b0b2205a48c5831f10d6218431a863d0c761adc43b887d1b3221d2066c8650606066400d8027019a04e48c0879a819b066406685850606143400980df01b610742d9866c819b0c0c459816900260c7c013801b027e03347b384f50a9218d444944f591c2004a066c01b004e04fc0668303a336004a0ccc013112a1644a12851a81bb0eb41e740cd80de01b494940138026223a03dc5910f35004e43280130d52009c00d851b124204fc45d88c301be036c2d785970da501ce84d8edf04ae4302038c255188500ae11d946c80531944335401380f601c4037806d0332132c009864f176e00a444d8b390dd6178c181868b0d060c9c92e831d23c20d743c1859111aa22da014c639019a006c2c48587015e3b92009c1990c72009c06e81990996161c2c28bd30ad2171c2c48bb101b653f400d802b07d600a411680270276037c224807300de49749008f651f323e5c7ce8f9b1ee6001c7d084590025037606e8198860701c40368f95060639bc12a8e708607095c12d8fa281bb006c01380dd027200a411484cb01be036c31c92011f2a49742b78ce30b66505a06ec4cb01be0374013801b22fe04fc46f86e526d219d20ccc4f50332229c43f801b02d2009c4408303114a04fc76148a581be036c039806f0ade550445248a78b12220243fc4f500f601c4037806d1136229c375868b0d064a5c18e835d0f062354892887e91ab01c4037806d10e6235466a8259186523560b58165185d232620e85d4914f194c0b484f50332036c013863f11020e9c1bd88a72376529a45bd2a910fd229e06f80db0ade4a24452c5b30f35226e03d801b0052314447144f59a9e22920cccd4f114a219444d88a71f06006c01381a3027201bc03684f503323d94736816b1f0113d60d192050ade1614671915111b2235446488b7078e1abc6f384f48333006c01381a3027201ec066807100da477c0cc80af0caa1bac6178257194d06660b480270346036c038806f18c60664173837b2a2e18fa631c01b004e068c09c800700e201b463151df8346036c066807100da009c00d94fd0b0e02bc63180069f07006c01381a3027201ec06d80cd00e201b4352865319da1bac92e94fd0b0e02bc8ef800698c73e0c12b8c62914f006c0b48027113601ec06d802918a208bc32986eb29fa50841a988a691370d6444d4f9580e201b47c98e6d04b23e528efcc631eea095c78a4ec380e201bc036801b005221941148ec310e61e0a77acfa31ce2095c7ca4ec391aa0b2c44d4d4f9a9e22ca637c1270e6124262ba919e91bf01ec066801b18921e2c5b680b09127224c4848c6f11bd3a3e0388f671f5931be038806f02963fb4038806f00da052c7478e8082d322cc96e8c6f02d2223c0368ef51d66477c7614ef59dea223c12c92069deb05a493a886498df00a400d822f241622ca0b4c865116601bc0368029242e31bc77a8168a42f2194447807100de01b490ac78329be05dc0b6887104aa3a02637cc6f241718ec19550599d3a3f240b79058a40f21944478071240e05bc84382572149481e038806f1fb63f8e12b8fe2a3eb487c38b8478a3e712141f951e582963f4a0b4c06f00da3d8c73e81691cd5477e038806d04b6095475d470781561c1a5e9c63917a522ce4598864a3ab15dc83351d3839e07d2459c06f00da009c00d88b309d604fc39848b380de01b4459834d0aca15bc28d51a98a02425a8cdc56d0aea146a389c6b11059178e038806d130d0bd638982f48b7f178c2df519784b63aea8c0c0df01b616ca8bfc5852a893a9e350834329a50ad615a8ea6a2fb16342865027a04e199a279c12b09e545d6353811709fa2b7a7bdc5e90e160f643024f159e2a3dea791cf230356069c7c64f23800e06947974f159e4606bc0d28f14a06344b48188b3ea2e31b9c2e6516b83b2147cae295bc9e3b020c0448f1ca06f16ec81b453f8d9214f494686970d3e14fa8a8c56f2293161428650d3a232142a29fd1e522fd110e29f8442a01b145c28990d29e1713bc276498f9e16263c8068f0ca27b014c8a780d123ea388a806c459201924fe29f893ea247151c2a88a78a20f12142419106a23712842d9511582264b140ae4ddd8d5a37727e1c059045d07467e181c903a23f1a7e1d2791f8539eea838e93039639ea83bc16f20ed44260b7904e9a17) (ReplayFast.packedGroup 6 0x4a1435886cf107e1c0c91e91ed069e2ba46d191d4a3db25b427a896aa3ab2c9427a8b149b471ac4367883f100e1c0c91e91e7108e20040f892bb0b8a16446d14ae995d213d45734da3812a33846878b1299c3114c8314c8785e61ac4367883f100e479c1e3934485e71ac4367883f100e445c93982f319c2321c1ab8bc4990f1ac4367883f100e445c10c8357190e27840a58938990f1b341948da306ae4d749c08c870dbe13d45b689dc9b472eb48ea4ce18d4e2a2c2c2935d282a200a545c6cd06520d3c5458cdf86ae24e2545cbad2a3a13260a58fcb02be3614a3f93bf023a0d1c8348aed0b262bba179d2730d621b3c41e8789107e2a2c2648cdf043e0bca66fc6cf108a193ca094c878c9e337c925829c940b1ac4367883f09921c0c366857708be25b427a8a05247a25aa264cda31641117e366832908be13246c2948f17652a2e35886cf107e201c8f383c7190e338450242f3a41a0bcc54591ed147533863279274990f49cc2c686b10d9e20f489086cd06522814453928b19c2321c4b9528b907a4484599912d1a0933860a58ce105f14a260f68d4e89e7276c4b484f315f94a162b4935b1bda1e2a0d6d1e7078e1ac49a28b0315f606b457e527f960a445c93cca3d043a2a3293acbb70d2e451a939c633160e1ac436788450fea1784a5e8a3ca4d30d5c4eb5261976e158c6f6525d8cb243f2925c15f02c23614a3f811d006603849ab523da696176c9dc90e584320f1c3244da38e064d2c2ed93b927c208641e38b110c92087c6d144c988be523c2644bdf8cf609cc9294a218c922b42505c97505e62bc24c5ca0b03e228824a0c941280a262c5ef4ec3a1ca200a28dc5510a35171e2c785c692f303ac4bc4ac181f62b023bcc0fb0ef12a9e0798aa689fb13f476140cd83be0332342c6e30d093c760428f1c856b0cf415a4d1f89c2347a919c6e1054548c6371804f00a207120a3c067028d28060358a008f270d043c943a3863e0e8a43ec6df10f948be03392848e7b05d439e522981f25642007c1cf001d090e12b82428c2f03e430b521b854e55e2560c48515811de60e79504855f0abc3bc5219a8aa50d290bc259265921d6a2a8874914f523c453520d869e259a50ed439140b087c739464987ae19246184941940a25040f88a1c9bf32eb44ed896903da2c0a5d6c35726f627924c0cdf9030525fe4bf85470aaa26024bfc97f0a9e2eb2905c64f176d481e01180a900be4ffa902c05f07d548061c694131089029e362840309be15944994063814e018a8fbc5430baa110a8cdc4030d8a137c62a8cf8925324a401c4d4b8b12352c62450418ade2fec22f4fa380323e8a0e1c3c703853666585834f15ed24b66cc8b04925724b464e892a97f7057ca4784e32635258e2b28962957f09cc10b49ab957e2fec2aa89aa939741048cd89caa3bf291c2a88a40a35f25641ac89df0aa227928cdc35113b1465659d854f12f527e61ab89f8a3031614871517b85ba531a32fc4950cbd233636f88cca2eb159467c515185524e6a037d06920ca3c9c82f906100de3f2a60ac6a70c9e1b7c9da88cc9817302c60a512780ba06f2891d3ef160d305e29d84090a812e363568b8c8a3b14742cb8c16980327041ac8a28933b30044ce51198b1a438a872c0191ce5438e36284030aca137c62a880aa1a700d427289329eef079c0f1853895332bc41a88a989ce73ddc7398a8ca08b1dcc29c504186b20d4c5454b8d8d5e1ac45c64bf997f20a727fcc86b074d3f1632a8bb89f472a7c7d0c35115ed1c0635387009f371aac3774f95a79e0e4a7c1ca9f06b227b27c0c1132b113d9e718829c8277045c09d4f4f80b201740e24f4d8ca64ed2773c2e7288d300ea8d8c030aae2682772cb1d030610dc5a34edb8baa133446e4ec38232425a75fc37b06553a3e0728404998f331c14e4e71868a338a72fc0d101ca134a2a5d1230a95064e0c9807e9cbb159472e853a92431d144904e5d83ce52a26d1caff069e2baa4dbca0703d607bc4db4bf9a8360a7a4d4c6c909be2e22264cecb1f6605c483344b9899212e4073499f93522fe42a7899e935315542a389a89b330d3c5784d4f8aca419a4dac597168126764da85511339345e1e988649a1b176c810422d806e008c1164c219c62388c14e430987ea0c2260acc151841341e4d694d699c728ec1a88a2899ab033c06985ae8df30b9c1bd80190df132f6067944e8df350846b893e90df12e2635386a10dc6141a537c7d11711152e537854b14e132d61c2838701cd32160d082a098c73fec0b58ec897a70a747e1829e9763055c09c4b75a9ea141a5a7c6ab19092ce659c896d0a9e2c8259cc5470aaa25ba56fc3d300712b2e35485d48a7f055c29f4aa39a0e0c724ccc2e7068e1d1418e4929826a2292490c1131c710c66089831891d32d3c80b48e78706039a471c165289123662c288d891c30f1c46fc5631dcd23662b185ce91ab02ac2c781c080f701ec95441c38b1e070a12ec25d2679233617c80188bc7152c2f148c7900a1f9ca61470189be1c02461c6e9054521c643888c3208205bc7e248c390e23a6245dc8bb118611542298f4c9187438c22c8f4e8037006c76d845308b2397a45dcf5121de115c87248b79a2e1752459d15726cd229e60781be8027004c8ba48a58026434a44dc013208914fe009853e912b))) (q (ReplayFast.packedGroup 6 0x14f4180807e9cdb0a743dd80d104f937b621391e09b4738c4a424d4f8a9a4d3a696c0cf2939184e309928c997706842158476983b023c7794bbb805e00c42f849b383420a7a4cbc9b3086e265a5cbd07d1d72095476048c7918e445a50bd15717752856a598fec942710dc9eb46bd8d7a284c26d8a148cf346dc33c94be8f9b53bc3e694be8d7b136426b8a168d771aec5c786b9172d1aee35d86bd1839326612882b9074d2a162a58a8514fa151453a4c05859620b25f8cc0507962fc2604c58f1e012fd69f881c0973f30245fa4b7f9e323de400348739eda39d22fcc3cb0bf120e601c8839022614ea0c8c8731f0a3a740b38fc8815b4ffc02b8191015a11d406993e68baf175c65d4a2396fe0d1a506c4250a09271e33391bf193117d62fa84749327271c5cf41eb83d6264c0f88a229327264c0f58a0c99c319342608be587b651aa4a3c3cb27a61c6a1c8c345138a0e420f7c1ef128d2e6e0ba8ec48bef17643068d350bed0f1634f83c49377034406986608f671ecc1b79131173507ae0f681eb17c907be4dd81ef132532ae60792eb068d26364db898c990f397c2174c158b523052639c6b318e5305660990fa98130f2c60445418a7610542a04c0d877a14f22f6c6c50bda18a2397c1c903961cbc8f88734979f45a4499803528a12f3693b825724e12f2611d894297273eec7dc8fb6972339b412a8e6e97173c445b88f309703404c0b38fbe842f085c44d862896ff1d141894a37a16205bc7f24a33946e28cca058a2e96f72dec9408eb304b2421a5bdd0a5232e41fa5bbc2a916ed2de6076920296ef03d412c807985b64be403c4b6d857a3e52574d1c3222d2af607981f89557124c2e74519979214621e2c69d0789146660c859d0a312a2e2cd8dbc94433034a3a4a1d8b0a15d426f880b0d82503c2058c54941721fc43091ee940b201c38191e7292217ea4fbcd890bda22024fac45308b23d6227ac54709e9070e8c892d7024e070a4f9c08f01160a8242ec5db1bce439488b45f5a94610ba1cfc5db0bea34b438242f385da09cc1a589c5102d06b60c181ad05e625920d6c2f3035a15541cf885d16f20d5c4f9485d873e06b42ab854f05e6217450289f513f227da502cb7b16fe27e62c294b490bb0e7c0d685570a9e0bcc42e89f513ee237c1e386ab1bce27e24fbc35713ed27d62a7835713e921765bd8b7f1702237c56383c716ee0c0c5be439f835a15541cf82f315a50e7e0d682f30a9e16341cf94b515a90e7e0d6858d05e6153c2ab839f10ba237c1e394f715b521762a78ad4873f2e445c590e3287e0e7c5c946b187960c0a179c2f310ba0c3a179c85d035a15549c08a05035a153c42e86b10b0a0bcc36888450fea282ca5a862f148652fc59b4a0b8d621b4441f88072a3a237c1e391e727090bce50281ad0a9e0bcc2c294b515fd0bce50281ad0a9e1ac41794a05835a155c42e9388937325b42a8897290bb217435886d1107a4484655485d90ba25a2470c557160521760d6855515fa28f40d685570a9e1ac42c6885d0da221143fa94b50c5e52fc5e7485d8d622c0c179cb0515fe23846f341ad830606b44b282f3035a516c56742f393720bcc0d6926885e70bcc4dc81ad10b90bce31c89b9035a0bcc42eca3915c20b4498942f3835a0bcc56d86d5107e1c0c40385db10ba479c5698219078e4f8451042f38d9a0ca40d689b90c9e1b54423880105e62b640f88d0f15ad26e60d68ace89e707ac4c544c985922af222fc6a51e990a461658aaa835b400c0d686b10d9e21143fa8a3d297e18bc58341ad88be4e1422f830f20060a4435886cf107e117c0d687d10d9a0ca44ed84f3027a2bf457f812b0ad23eca148c45f061e06b422f86b10d9e20fc40391e705220f1c46f86cd06520d5c82089e085231ac4367883f100e479c1e388df0d9a0ca4148445fa0062c144b481ad0d621b3c41f880723ce0f1c88b82190bb6162438186cd065249fc3248afb27c22bf4a1f8291a0822bfa0d6c1ad05220c3e66f896885231b341948291035a0c3c22f84c9027a1ac436788450e1e2eb47c38df11ff9132609e8b0313b607b457e812b1f0d117e0d6845f0d9a0ca45d68d4f15150c3e49a90670c7e10b42138421082a181c74f906520be0c3c830445f8d9a0ca44ed8b0303da0d4c833856509922bfa0d6d00312d20a4422f86b10d9e20fc403927f0e0626e4582923d035926e65028b0488bf1ac4367883f100e2c0c93f86cd108a1c3c31f91191616117ca3a8afa88bf1ac4367883f0e0648f44dc8bcd084e117a4dcc3db1a2526d61ab89c08fb3520c33a4789826e04d443f42918c720a42388c25922a10bce5db9275137237b2148c2f3270a0bcc9398789284625d459386b10d9e20f43ec86cd06520a4459a8711250a2d2a388c6b10d9e211c40081f10c1e17141a78591094a2bc404a815316822c5c6708710852325d41488b408f130bcc93986b10d9e20f489086cd06521e2450e864f24c22d2c4da8d048f130bcc93986b10d9e20f43c48b351416305450e49b98846099a179d2730d9a0ca41798ae9190e1b3435886cf107e201c88b91e7078e143c4dc835726ba4e0436f84f513ba15a49ad8b6c937308641948bad20ce109c21684151d3e26e412d9056990f1ac4367883f100e479c1e388df175a353a574ca1d24e6321c17986cd0652) (q (ReplayFast.packedGroup 6 0x399c735496185a20b244b04a7ba136435c12a90c093230b2c164899094e315242a68a70945f3eec28b8fdb1fc63a0a264d21516f50a461488a2f14c60b3453d429189920a445e8493b979224ea7e8d4b305353f26328912a9f772e5c84144c985a213227c6cf8d1d4a059c7e84fb98d861b7218cc6f70272218418c4063826e018a7dbc2eb230d28362168a0c91d31a444744f7d8cb216a460990fe92a342ac24690b2929b453c89e8a35062925264a88949059a2532791cfb31f46451a71fc573233d1a6e79190231e4638fc7be45e98ca638c412680d117f102c6352869b0d2a17a43648861016200e27d9c6530bd608943024fa38d364e2c33d4ecba2ae3bf2687cecb1a1d3e562c891769d97464c8c849c7a442039a25cc6cf108a1c3c4e3447b897211ea72ecb0503e225d26a7d0c5294d2b361028e5c8fa71b1c76541539a26054c1e384310fa508fe376823f27ad2afe69e91931a9d1d4616882c9153d0c5e80b8acd1c460c5c070815c8e831cdc3a88741157e1da2184c6c30d460c241894f85a982254a1d1c37b0745347e37b8d1e9eef48b42264ef3853e0a8c1038ef29a2f159468b8f6d826e0f84a7948e98d361a7c4744c2398463aa21f3c0db10ca0f9c09b850c9e9b2a841a88af89e634a0c7544efd842a0a72031c3e700c53be68f381829d97509c08990169d6754ac06e4ea784e651ba736c0a51e3139765d386749c2f0384071866291730dec45c4d179a2e21da6f6d1b11dfa0aca145c4c30515331e20a862897eb0f6c23b4bad8842109c68949b982060a2a2aac9b90aaa155c5924abf8b764d424dbc0372751226610c89b6898b270c61343fda6124bc40df43c587fa0f120d8c4bf0b0e44ca0bcc1b1071a21140c1817907ab1954a0941b183620e3441e9121108a1c3c41f8703100e1aac4e5832d07aa40942ed91171f0650aca0e86ef0c8a199c07e81db03fe121c44c8e2683630e344238801107e1f440bc84c5157e272ca048a951d6650ec8d781b11df12afe1c6883f100e17cc4f5cbc5222e27aa262c179098a161c326838d107e281481241b19d6606c468749c593da2d1c5968b510aa23be472881a51a1d17162ab85c4930308643558980936f44bc0c149ab8d3e451a470c179004a4e0ca298025160a05e6a29817928211d3673682a282f3514c470835702f227849bf85db152e278a0bcd45311c20d5c77589c5275a26ac355856509be0d5c9bf935305ce379c3688f6d078e211c13091750e9a26dc66f8bad028a05e2470d45311c22bfc9bf85db16022a5e2ce902091c3514c4e28b030a364e04366896913b623841959288938b514c9bf86ab1bce0f1c1e588df2701238647089688baf237c2eb91ee936f27942ab89389357277c28d89dc933f15bc2c281e70baa232425d943f0b651f7612c87dc930b17bc70b40db89c2036a4bfc4df1cb9256e90e8ea68f2f03ec3cb487f9f463e0a41bc395136d1f76242932c86bf1ad41af4625834618923c7c1c1038a045497b478d98ca374412d8d648a97007c0cd445f98f639221fad3970b610f8e88b818287ab0e3441f880718020a8688f818284df2c641e58b28844716446f64197a03e0fca0a6c2bd074d00963178f3107ea00941ef8a96804b3cc41fa8653004a514c77586a50d9a05340cb822304de30747b3869d0d1e17ac221832b1e9a0c540ab90db10fe0294150422387ea18e4a298eeb07c60f540cb8c1d10c205342a180250d9a256c111419787ea194ca298eeb0d9a065c1378f670d1e0cac8dc88b8832f0fd47758b691e6220dc01991b9032d088e88e899f0a95053622f83f50ca6514c77586cd0446053222fc3f51dd62da479886cd28a6009431c86530d4a1964111826f0d1e3d3419590fd0aee055c43f80a50545088e11183f5804a514c76140b182ae3102012cf310b12514c77586cd08be0f7c2b78ced296a451c8e08137026a0cac348869b0d3e440c137878d004a0e141fa87dd071e02c45fa4385ab12173a012c589004a42744e2838488bf3cc42c494531dd61b3455f85430f1e459422f89ab12fe307c4c249ab8ca605341ea83e310c2256e364865308163d9c19583151eee331a22fcf3108be1e3ea298e730c722afc2a18f3128a63bac36680250f1e1b242c4832b213a0e1c1c2478f935626143c7895a870b0e145654abfa8a63bac3668abf1f0a194c765814d84de17ac7b3832b02993b2e7c28223a8a61b34329827f0be61084212841d0656423c76590f504463d9c8584f859f0a2afe798858928a63bac35295391f2920de32982e707c620dc43f8f67157d3e5617386d5107a448441f87031a32511c4114aab955617527c2d4531ce53de61a78afa9edb0e3441f883d26fe4d4ca4593ec9e633baca298f309e9b0cac5114f319e620e320a6c14d21b60a72798c83f107a1c0c890937f26a63b9c9f64a978ca627cc54b47898d361e24a794ed1a2161aa443d499f83060cbc4cf4a238d361a547684a0b8d92288a1ecc3e907b2282a78cc58d026e071270bc2e91c2d3c062d89155094219d2779c37b21b5232621088c8832f0f8c1ea8196952f1634137878928012756a3b89d5232108d611a8a969bb31b3c6ec94749dd706b43668d43864e350a760c96706a624e254aca9506b2278a75cc9e51d670d6454b4e9d85560e6c7754e7583c2039a737c6c90d42) (ReplayFast.packedGroup 6 0x3e940d19302813710b404d8415215600440d99046887f143c6f141b39e7e3adc08090af090a03a421f84e701861f240d990a911de12b4622c45108aa2dbea4b90ac91df16d465e482f81d2033c68d82b5013106ce0d98ba089cf143c2938aa71fc9026e008841501fe030c04d81f381fe3adc08090af2156121407480d301a2010c622872b0c0e1c5c39092990f7a07cc332926283e70404857920f1bc6143c82390a1090a01ac0748d771af22ad425990ad0b6a139c8178085039248a47bf90a7216a07cc84f40c3a08e3d3c75b4011818600423bbc4152155030e08090af216616ec823409b884242a2008d0b3018642ac0088f3f208e020c0358101215e121c07481cf0136003c93687c5087e12b475b84590cbb1094854409ba16a0404857848721420aac15390a7213e1ddc3e487c724ce4b0c943809b215a0ec422a8f7111de147c8178fe506822d8a04dc101215e03a4068865d013641ec1038ca11f1609fc1a08c5b0139197622884590cb91dde08090af01d2034c256845108aa112c856465d9dfe42a221fc03d00ea040485780cf24ce4a646c683f9184a05c48588fa5022601b42878de3019b46a485440a3895a114491c4011818642ac8598011216a42b41d89047214203fc75b806b020242bc85980cd014642a2066c48700862f2422992450f921f1c81b825b0f464b0c15383d1118e10fa051d0ad0762411c0e790a100d60404857848701d2028c84f8f7f24ce0fcc28880cc814742b407f8eb7020242bc06880a30cba0a4c650465d9d6e261cac2907a81470404857848701d2034c06887170e42483c3de8d690966181c332865c80230404857848701d2004438b8721241e1ef405184ad0756114485f90b480230404857848701d2034c00884ad08a2112a066c4212161028e08090af216a121c07484b30cca03fc75b87770c0e26ea008d04701fe3adc0358101215e121c07487c90f8a499c051800f16de23b40088c25205e0fcc28787448147428407f8eb7020242bc06982a7216a427c0518449006e0eac7c587770c0e20ba051d0a1054e427c85a80ff1d6e040485780a308ce32a485489870401030e85980c3019a45a48564a819502363262dc1a7205d033608090af090e316c3e487c725321e8c96192872142040485782ab054e429c84f8dfd1e7e0334204443d881a3ada066c43d146215e40d180cd205d37f607f8eb7020242bc20590a90086114c10083af087e0f4412d88c698b7040485780e9095a114c20440c3820242bc859848701863cfc07f877d1d6e01948238101215e121c07487c516de23b40bb8c25205e1ee48584b6f80ca1f243e29299001e000c395477d820242bc07484b30cca42d430c89ba8df7111c85640c38186411a204c40b2151030e0418101215e42cc24380c30df6003a061c101215e03a438b87c5095a116485484092162103475b803d01851bee03284191d6d0ad640b8fa4846706bc5b7929083e70ad4a898611247d0406074810102063cfc75b803d1f761cac85a904703e6073c0e681c9039642cc853902f1fca28ac73c41f38e3a1d7c38c92870e2e02047dd81031d6e411c0808f3f214203a406882331f4a06bc95a8c5b03e625e483d827f0736427c6fe8207214e0cb43be86fb205d08ce38c9287216a040c75b81011e7e00f482390a101d2033c40b8097046625e413f8fe2902f068c0d38817205d3fc6915902e9fc741ec654909e9fb710448554fd980da3f927ddc1031d6e411c0bb8e669e9f30940b885271f023e92733c4272161358e8238eb7184a05c437f8fa49a9f1f143ac80f50b7a07e416892f4847f176c055953b094a08fa4cdc6a304412636155866884bb0b2c10e825c928b1c1c4cd91b489e713cc4a24837906e2632687ced3126e3774968484b90c2212a39bc2251ccd1cbe3978736844b048c11283a70c5e18e48ee42258dbe4d4a091cd0f0c0230c411282271ac6235408a8123175a4932339c6df0ce646f2687c58f0156194c35292330dd53066138829e94ff07b453f44c5a6763d3c2628d4f045d1316262822a94bf3bac52f4a2f945e2dea44fc59b113e39a2391c3af08ae23bc3918098954325d41b0897a8a8b15242a2897295070084a6e4a0b9506294245cc37b05ce282c45c4a87826e19ea541d4e715411dc613980188cfb0e3441f87030fda165c21b92a9239233341ae867d02f61dc41a44a7f8aa6343a4ccc2e71b46266253ccc1905a229e2535ca6b150e2a0ca1e8a7e9ec701ac044848924d912be154825525550bde39687bd0e4e1e8c93383ad048e12bc1e886070cca0bda798c113077222525f1c1c503820454a554be1a6a207c4503d279160920de503883703da2f824c5c56d132113ce4c581ed09e62f8a758c52902bd3a0e030805b054533a6674850a9d03078c0364e7f803209e2325c22b0d4a192c73f93b525f539fe00c92fa9cfb3cc49e447578a8a166c26b87569cd719449c94e678d4a3f226cac4030d8a31525e8d4fb0532450a5e4c48308a620d219fc33f1b29299e913920f0a3e123453392c8972f010c395952101e641324c8c15f02c2007c067914e92c32e5c86b446388c2118a4abc99112c2255a5cbd00d1fea14447f84a2f945e2f245e88255172e145c7404bd19d62145c73f4bc9a0fa096c12c8fd896574a4c7b18bc9165605cc73e4bc99ec6)))) (q (q (ReplayFast.packedGroup 6 0x427c158809c808f044c6bb8d790a5205743a280d5205e069c39190ad0776528c44a8cc720f63e2c023909e819b002479f807502ee42c406190b3039e05c47d28c25022603cc975948f1d62143c8558951004f0334853808300ca040455c40098d3a1a4c03a81772162030c85981cf02e23e94612811301e601946bb8d7900ae00240f181dd205e009ca478eb10286159409d414392a242ac2878085214e015c04581a30196084c01c83ab07e60406933926d01d30aac85040cba156427c5d4958d002a4b92013c1dd205e02140f190a701c2015c04590b3039e044c17382e910c2056409c83ab0346009c84f82b1067602745d78579215a0eec85589511c6902762ce833b010a063c3aa85a0804f429c13a827f052642841d089870736185c532859314c5002602b808b0d3a1a4c0618c251aee35e46b18027061a0b9c174884b0a1e14a485383ab215625441f992672b1a427c001cf8b2169000606580cf00121a4c82380011e7e03fc75b809d0346000c0b88d631f4a015c18c400380023cfc07f8eb700ca428400190b3208e073c08090af0b76121c00480e9019e0ad484f814304fe0a4c4c389831d3a1c5c38e8721214e1d7c3de833f03f220cc81782c711d90ad603281cf0b76121c04382a71cc63dfc3cb875f253207e416889828287000479f80ff1d6e019485080032166411c0e78101215e16ec24380090d3a1a4c34f80e901a235dc109827512b60cf481790a7010a0e6ca66409d80023cfc85080ff1d6e000c8599047039e0404857848701d202743ae875f2532398c84f8143172e539439590a920f600ec30082932601050e00480011e7e03fc75b90a1020242bc00190b3090e411c0e7809d0ebe398c84f82130286047406780d102e2358c7d282e700ae09d404f8138813b000479f8143214203fc00190b3208e073c08090af0b76002407480cf0ef207d41cd90a7061a358a000c0032166411c08090af0b76121c0748083056a12b43e387c50f964a1c3af82e50ef20264000800f21420b0404e42e585ca3e9482380cf102d0ad608090af08b20ad485442e5820242bc00190b3208e16ec24380e9008a06bc0f990a9056a0b9404c42b5820242bc069845108aa48e48564233a5ce2f020f9c45905ca28c20a1c101215e000c85990470b7603fc75b80e91fca3094530875d0eb24a645338b97081242aa001c0030649048620b90aa80ab145c553400380120404857850f00aa42a400181431d6e548438b871d241e489c3af8de32156149429990b11fca07cc4fe90a7205e075c09090470b7a1c940d1922a8287000c02a90a90a1e040485780e901fe0ad48508f3f208e42ac292853321623f942de81cb04663e9485a805102861c9c39492370fca1d7c4fe855b14c240bc27581a326e1050e0048693020242bc6bb8a311782068c0d3827f050a40bc84f87930285000e0019047056a42ac2928533216205b47f242b580aa42a407f8f3f0092040485784590a1e378c3d5928711dd000e02a90a9001204048578eb7056a42ac2428c25023a149c5c190b1061a330485380031e7d0ad62928533146d015608090af00aa12140cbc40b2155015608090af00aa42c42118eb70136411a02ac055056a3adc0cb8177208d0ad62a180090d261a7c15a840d0a790ad600486930d3e0c3408e85331265065e02a80091d6e0ad40cb8fe4856b040485790470b7a03a40e5923503e7411c0e5850f0012040485780e91d2e206c4fe82f1000a40bc6ce83950021065e186811d1705015682390a703e63adc02a83a1032e108c8584197a1420e6c15581cd00063cfc041850f0012040485780cf019616f415a817302da3e947f285330dfe42ac430806b0756065a15ac08310da2de20f9c1cd00063cfc041850f0012040485780e900ca00f404d90b10b7a05dc00883f90e2e1c7491387b50ebe0ac41b28a4d0e4a382481781a31fca0d0c61a4003820242bc07480ff1d6e4284823839b039a026c858860b0022000c55e409b8a4a139c85540118b7a05dc25883f88013040485780e90022026c85880091d6e0ad479f90a1208e16f40bb81f3215224bc296852f076e0fe4853871d07360734a65452d9aee35e42428483216a42ac856852d0a62119c91143b7925e0ad479f81f32152016c04d90b100123adc8238177020242bc2de801101d235dc6bc852f07f2554439086650f7a42d42568aa508a20edc308452f925e143c0f990a9208e002475b8011020242bc0658d771af200fc0208fa520f61df48558aa71fca14d42978f30957b05dc03281cd2452353a497c32500211df620481f3813642c40048eb7056a3cfc8238177020242bc2de90a1002207cc5cb871d0e421d7c3de8bc9216a42b41dd877d018a2af41ca839b214e24bc98b861917490ad615a9046988b120c856482f9aee35e437542b580123adc01e809b2162004408090af07f21c6494382b52152311441742b580123adc04d90b1007a0fe438c9287020242bc06784591462346c15a40098012106485541b3881a42aa004c0ff1e7e026c8588011020242bc0d990a9188a04048578485208e03fc79f809b2162033c56087c90f8e499c9438d1b1f4a23bc00483f30a1e145c7ec48ef81fe3cfc41790468367411c07f8f3f020242bc074845900922b043e487c724ce1e8c9438f9101ba244c04c8fe509d6) (q (ReplayFast.packedGroup 6 0x411a02ac0490b6a000c7b890ad216a411c530875b250e0264228957a802335dc6bc801100aa118c04041019b1a03ac5ce4081858e068c0088055091e000c00084d301023cfc2158eb721420404412408180220154247808081bb143c142405580220154733408180ae11c4237882e80ab000404088111d6e42b40088003082242ac02a8f3f0286143c28890b3092607942d54055a15a004420890ab0912015485480010102204475b804300ca022404580dd034606d4823902f01e60fe409281c90e2e42cc3da849303ca054615280e681bb015c06e914d010342b402a90a900223f942138411085642c48558eb70a2e010c7b893050e420fe482340558022000c20d841f080e42c475b90ab00aa3f9428b85ad215a050c7b88f3f0f5e2d748ad81b5031d015606e954c8023037400890a900be552c7f290af010242c400890a902a242ac21280551d6d063622a8f3e82a30044204414fa41e489c1f98015029d043607d8003007a363438c9287013237042288b6e8023020485890af0006000400890b30b6e121c823810d1fca204475b9521024a1c840d187bd013620d2086c1cf01f6121c2db80030a260544817810d20721ff43a581a30f7a026c2564151800604540c6809b033612b40ef87c9245e429c91b837502a106360d181b503e63cfa008d047078e020400080111fca0794408842f093a457a008c01105ca3ada008c1cb215e020485885bd01f6000c021952100221c74390875f0f7a29840d1809b096a253c16890a0810342bc0008081058104ee7ea8de281030204163409b8002114422c87bb1e7d020600184212152548439087bd0e3a1d7c38b8081244e01d482380fb01ba049c0008d7903462e8479f81b5037640bc04281c903ea16ec859809b1f0215dc7f2813b13fa063410989a1156a463a163c0dd0279084e07d80031d6e0194021952128521c5c38e875f03ea129c3da82c7214104ee3b589fe80ab015482340dd81ba42c409d90af04260cec854831321560a1418a43138006106475b95210e421ef41898bc9215a528c30c90b4862b037419d90a9216204ec85784eb00060cf485584191d6e548418a871c867b0cec85480dd216204ec85784eb0006378c18a87ae8677084c06e90b1027642bc001840b2156411c2de8285134d0c660018d8d0e421ef418c85112166411c5608455285a42b218cc0031b1a1c743d681430ab642b42db830da85a42ca109c0dd216204ec85784eb0006143c10990ab061a0c649a2430d8276037410990ab158e143c85890af09d6000c00087bb1e7e0c348548319884a3adc92a83158f5a156c189c5bd208d0c366f1804908b23aca109cac7215e13ac00180010832102c75b90a9268a010ca9084470f761c6485688bb0f42084a142c5110a2e42cc7c08fe481bb04ec85784eb00021404854828508a20374160c8dd1d6d037600180432a421c643d080dd0eed0a1614280030aca25ba142c501215204ec85784eb0006105485583ad05820b9475b8043050a5482172c00111b90b0628090a90002116479f80570f76411c0d181b5205e0b048a78eb68583072407d850f0006010ca9094290e2e1c74040875f03ea16ec8598f811fca0d3c6d642b5aa42114c1d78285a4be1c6209dc41d027642b414290a9075e13ac001850f287e11bc79f804908ae0f3c3cf87a7241e1c847b88d8d2156104c75b4285800616a44d290b2827704eca494275ab1242ca09dc13b1fb5084e1d783ce838f3bac609413b827642c42758003208e0f6c8548c71075a137c27690b3096e16ac0e381e703c20794189902f1fca043428b814f0e961e64775855c831f27f48174143aa5e363209dc45109d6140485484291d6e411c07980430006103c39590ab0e321e8406e40038006411a080c27f050a0a3c84f864b20f5033609e813902321412065c42b215d030e2b7813c804f4fa481740038002000c75b80271fca059446e8fa4813b00048a7404788b2287a013c0031d6e000421690b102e620447d2400980022dcc21190a9205e3e940d29311216610a420b90af12a203ec2dd81f303423cfa001c07502e205dc6128fa52162044c06190b3000600242948eb102ba1d143e980e3205e0ecca5190a9215a103c2bc85dd215d0026001807502ee42c406190b302e23e94612811301e642ac013902f0012011c09e84eb0a0242a402183ad02721bdc02b8f3f034e1c8c50f8459215a1144a0690ae808f078c0d180e301c240bc85981cf022603cc8d490a90086011c0af83150d8602749fa94a50aee3cfc72486210e461124856409da16615bc8184047a14e40bc4a880651aee35e428785230a56032c10a93568013009c03a81772162030c0b88fa5184a044c0ae80091e7e1594a524009a05e254485590b3039e03cc0d3803d02260574287808500ca00048d490a915721c8c3d59267001242b2013c07502ee42c406189512166073c0b88fa5184a03cc0ee80171e7e009c0d193e8804f1d1428790ab022600f401390ad235242a47b884571db1009e04187450a1e07740898065000246a48548ab90f56499c004d28724da28c4152888f215d000e03a81772162030c85981711f4a309408980f30d3e1a4c34e80091e7e00f4066830d05ce0ba485391a92152011c855895100062d8c8174003a166073c07981a7214e42cc03280270006) (ReplayFast.packedGroup 6 0x3f9447185b524d50466247817d089503e6823812f216600447d281af002a42c408580f903ca050c39f89fb0231050e3ae8142825f10c409780111f4a42c400180ed039e06bc2dc801503ea107c3ae90a924ce33ec06e412f9d6e03ac051d0b1215a00447d28eb7007e000c0c690af0b6e121c39587170e42483c3de84ad08a2063c051812e831f42b424d90b4814742c40c690af0b6e3adc243800300223e9401f872b0e421ef4051418d80223e9475b803f000606343958717241e16b4858812f825e42a20c6cd771af2118a097ccfb088e42aa086c407215500560978eb7002a00447d290af008a000c080845108aa42b41da942d21660434823412f884a005685790a914621c9c39f9267000600447d28045002a42c409780111f4a04240858fe5205e1ee43a2843f2155005651887270e7e03c427789d1002a011a086c0111f4a06bc2dd810c82fb4b8c9f441438392000444790b50267000c15e90a1013a429a07cc0111f4a03e475b80f30e7a04662d690a881f300447f28fa50216000c20f90a913a21cec91394ed01bb104c855409d81f205f204dccfb291a274204cc50f0a3e1d147f240558816105402a4081aa4237d45e4405580223e9402a8fe5021242a485790b10006106475b95210e320ccc099405589e2411c85490b100223e9427780111f4a000c3a2893d034a40ba008c01100aa027404090a901ba3f940898099215e026c0c693031d6e050c08c418d8b0a175204cc0991fb5037604c90ab01ba104485740dd85ca3adc06e8115205e026485580812152000c6bb8d792a421c5c85a92270c46143c4fe40dd80aa0374817818d1d6e014409c418da08e0204854809d2162015400885b50006030c38e875f149a110479f4119aaae3cfa06ec0dd216602748588513013242ac04090a900aa00442da8003208e174c2098eb701861c743d6855b09d604f206ec081013a015400887731a6604f2061c04307f10266040809d2162015400885b50006026427585850a0a04640618fe50a2e53243f0922714ce27f47f890b28187004404c858501020274282811911be13ac85483ad2162000c82384ed04e9026604c80010022027404083ed097e23742174099800201543dd8f3f07da027485880110b6a000c04c8fe50a2e030c4a8904701ba545481740dd9dd2293204cc09d21620204854805500064c0c75b8d8d0e2e483c67d90b31cf20262061c055013a42c404090a9002216d4001851715721ebc8ad87ad13fa157c81788e1022a4c72040c09d018642bc20f8eb700aa2d7479f840b2156017c85880031b1a1c5c38e92270ebe1eb404084eb0282044c08a8fe5205e145c4fe4081813a42c402a80110b6a000ca64855b1fca144408980808187102c85580550006000406187c925320374856818d1e7e3634160418d88ce1eea061c40b2156063c0ef809d2162121402f8055002216d400182e51d6e03dc061818d095a3cfc85684511b1a0fac38e87ad0c0223842af85110619077e02a8eec831b00442da80f70186063425640dd813a42c493380dd1ee1063e04e80550002063c01a83b501b642b463b8f3f08aa050c2128eb6831f13ac8558055000600042128eb7031e1f2494c8d8d1e7e0f6c3dd418f81ee02748588485002216d406184ad1e7e114418c41438006363439087bd0e3a1d7c0758055002216d42568487010342cc9158081205d030e02a8b5d215e00043dd80110b6a03dc092409d8022030c02ac0110b6a000c0d180551e7e015c0da9047205e07240a190a9031e42bc07d81f50eba4a64a90809d1d6d063e0a190a900aa3cfc82381b5205e072400881a30b6a000c2158eb7008603cc94d81f48287015479f9047036a40bc0e481a30022050c203818f0397107c75b418f8b6a000c07981f50eba1d7c94c818f29ca41ea0c7c8f308da35dc6bc829317a2428484f89511cc5050e02a8f3f208e06d481781c9010a068c00885b5000642bc07d81f50eba1d8494c87bd028642ac035848513e2063c75b898309660b14850418fa15e050c8558485208e00442da8003034603ec0008423031e42c20a1c43d00aa3cfc82381b5205e072400885b50006068c85780fb03ea1d7494c80011aee35e4a72907b11e22ada092c45108ce311425640558022068c2da80552152049475b9047028642bc086c0eb00063634086871d21661d7c8e94143828640bc82381251d6e015485480110396106c85841cb81d6068c2da80030002363438c871d250e1d7c0fa8f69039a42cc85384931126427c0cdc9792141050e04980110b124942092d047028642bc00880552152049400084232162068c2da8003081a42ac242818f829e20447f2414f8396298428b814f0eb1050e02a841f21510496078841f215d015602a80ed208d01560d180110b6a015485881431fca04942148417215e42ac24281f2824b068c2da80031d6e411c0928a60828701548588011034616d4001800102264c4485988111d6e411c0e78a80824b1d7494c8d8c813340bc00885b50006363438e875f01032934823405580aa3f940d1808108a2116422b90af292642b2040c0490006000408088111d6d015602481a3002216d400180550a2e42ac8238a610eb64a1c092809880ab004402481a301021ebc3948055013242ac092c45108ae1bea040c1a3002216d4001875f14c2))) (q (ReplayFast.packedGroup 6 0x4654051cb4701462d648ce8eeb017202eea298d98817320fc40386df05ce175c1228b3a8147467441f87030136060c77291b70c5e2d7a04dc09b0b161a9c7c1814926e5026e1c6883f0e06201c35581830146026c5ac40a39796048c43f409d8e06201c0c1809b90ba2a7c5598fa081331f443f69073153a1902049c057022a06d409c40818476000202acf9b183e19141ae896704be35b2027c4d90385012e1de8536808b3b3c12c90ce805b442474d402780da057408f8508802b08ac9c78011002a009c1959080804f0b341658a3c802b00449c7822b1aea0cac84082d1151900469c78a0700220b446ba4011a31250749c7400f94860874549400d9fba3ab40b5903a801700b4019853e801306840d68b61000222ec536823b170d0006000904680070d0486d40018016003c85785bb01f60034856848b00223e94001800121560024854804b075e114c04084ad1d6e1f2420b87a3121e42c2004c1970003003c00a8f3f001642bc2dd80fb039e0034856800300020ec400490a9084242c428891f30f5e499c3af87c901462822004c00d215a0ec4005800f215e16ec07d848b0006114c04084ad1d6e1f24004926723e5003e00581cf001a42b40088fa50006003c854804b004e0114214840f1d6e42ac079872b25323d8a022d0b1001a42b4044800f2152002c24581cf004e015475b80111f4a13bc1d78003082613b485540098016004428880990a3e00248584027804e002c20890ab0a22399a013c0b9004e3adc0088fa5001e42a4025800d215a002c24580030e561c5c38e920f0f5a2ae4855840f216216e46cf4027801a42b400790a9075e002c0088fa50006104c21490ab1e1642c2007c00f205e023401381dd03960034856800b00223e94001800100ca00fc079872b0e2e061415280e7092a42d2013c00b00223e940018fe5083e3adc01f80f30e561c5c533810c801f002c00690ad00223e942bc89cd0395002e00690ad0016122424190ab215e003c20390a8801f42cc007800d215a002c85a90b100223e940138eb7007e0fe438e875f0e321e8438b929f018a120400084ef075e0f3c2288457086a10cc79f89cd011640bc0f0889b01ce427c09990a1034609aca0d907a804f0034856800b091242ac241809a8017011485381cd001e42c400690ad011200447d2800b1d6e00fc07980e90175002e21580111f4a42cc85a8001008a429c049800b009e0ac444d81e1205e069408581e51fca073400790b1000642bc2de84c7029e06cc854400b801e42c400690ad00223e94033800b00d63f94855809d215e103485484ef08a6009a04ec06b01b9013e02290a7039a003c858800d215a02240088fa50006000493687b50f461d6404e8f3f009e032c0d180af08a242841cd81f90b7a42bc209841f2156244c85440cb839a003485680890f6a1d640018a09019502760e680111f4a000c0d7809d214102ee032921107f1028e0d1812518ed026e20990ae804f003485683af00223e940258003079e1e940f4813103460694013409381f6032a02ac06501e648440614045801e42c4859800d215a00447d28001008a42a402584ef075e024c75b80c30e321e841e7845700a9024e2158092808b024c0e580111f4a00fc85981e70002024c249880d213e003c85883f90e324a1c0228f3f035e066a022c0010089024e8598001002a015679f804581161b4c85a400f801e42ca00ac0111f4a06bc00a400f882a42ac00690ad00223e9400785a90a1e149c7b880451fc9003e21090a9001a42b400185b50b9642bc040842d1d6d00360068f3f208e00447d281af00aa0052006c00f208e00447d280030002015485780fb0896038c24c90b3001a073c2dd81f503460694057854b205d01168ae9290801b0114854800d00061d7494c95211d6e04843ac8003008a42a43ae92992a423adc93390b3208e00340088de30132299c004c0091fc90156213800c808b1084006c0a30136003420690a8801b01540d1809b0776125c006902f012642cc0ea80111f4a042c0228f3f2162112423290af098e411a02ac09b008a3cfc051804f012642cc006902f216200447d28003000202bc23284671f1242bc85485b709de03b42ad85610a1e1b3402a80bb127d03b60088fa50216000c3f1833313a202ee0d290468137011479f80a3009e024c85990b100223e9400090ab0a22026c057845108ca119c85790a91bc654ac489409b812642cc85890ab014600447d2800d205e042c00181a301361972051c093216610c475b80a301ea4282049d499008a3cfc007c46b08d220ba006c00d2166003c0d1922b006a2222007c0bb215e42c40228f3f001a42cc24c923b215200447d28003001e3f9408489d10e76483c7c891692155003e00690b303c21264048800102362d8c5c182e7196a213a006c0bb215e011479f90b1086200447d280030b6e03b482381cf012603ec0fa875d246e34047f281dd001a42a4233818f0891003607d85b70006073c0fa875d0e7e1d64048843100223e9400089fb001600340c78151001d03b605d90af008a3cfc0d1843101da30f423489bf0caa20ba076ceb701ee028a05dc045111a3cfa049c5b900223e9400183ab076a0eec85490ab09de144405d4045a16200447d28093008a411c07681af025e005485980f9205e16b485484ef0232) (q (ReplayFast.packedGroup 6 0xc56254889e8627153492b430d98ce03f40778e60819b033428642e59df60092163c2d128390b06520812b13810ac652b8a5914b62e5454b8a5c85130d3402a42858ae2161473e94f11a4a0f1c25283ed0a1a3b6c217400b803e002a13ac12b14fd09c69988fd084d70f7c791423f8b1a0f9a0f4c68f03d108d62128cba844b2e3435d421781322d9a109c5ef042d01d603a8bcc8407044c1c241f989ca30320fac8df12fd07a63438a2283bf0bf46d141cf8aca466a0e4c79b0387267c1d341b5808247d425741b38bc242120c7c14f0366065a0a7c14f0c7a2d420a7c1830392070c5a585db029e1fa43fb870f2826479c32a90271629053e0cb818f036a2d4c18f919f0a86070c5a587d5029e2c5471f8f0f164a45bc599414f832e07240c781b516a60e8c0e1814f169506d60da8196839b195490041c38c5e070c31d8b5283872d340c78665032e07243568ddd286e070a0c7ca47039a2d4c0c78b4b15b21f343178b4c839b063c31d8b4a828705440a141cb8bb615140cf418f832e514c5a98ad9039218d45238b4d297e19e440988070e0635049ef821904be063c2cf8b14832f072c5a58183039a2d440e781971605072e58181cd16a2072c5a68a4705a250743168b52809f1f443f6804e839f2c0c0e68b510392060c9d6812301e62d2a0e6c1cb0c662d320e5c1cb16a606b40e58b53071a20fc3818b03030617843228c1f224a097c9de8aee83972c0c31e8b51039649ec6498e0115b22bbc1738183288e1c0c41493ba83972164387863d16a22c0c4d7866883933ae400c823483872bbc1ca86d1107a4484422870f16a209fc46088c5169a4f2470081db06e220b43339457065e060a0dac6cd0367514c5a94197832e2c520cdc4df1a2d065e2ed8a4705a219a441487030c86063e21b8b3e831b3df45b284ff11723df4655853b272e52a20bec9571291053e0798d3e82873aa44038829100a44847008361279249eca2e86688217162c085413381d6369c685412d9e4200647a640b985ce09144d84055832e25ec099814f12fa01544ba80b9025a050a0a7c94b0266065c4bd814f031e25cc31d8975031a12940be418f829e04cc0cb897b031e25ac254818d0335063e0998ac7029d05f63368591031d053e0cd894b032e25ec31a8977225236f20a1c05512ea065c0a1897a826704cc4ba805512fa25b405c896b0796065c4bd894b02fa18d44bb86b31d5205449e6880512ca1bbc3f38909029e25a20bec13312ea01544be896d017225ac1e5819712f625cc254836102f90696278879b094a3e52099c63b12fa065c4bd894b03060cbc099419b8c7625d205cc19b12ea02e40cb897b030606944a98655282603cc42c8ec119be1b7c4b493f3074625cc4b2948712e106960cb897b270e252a0cdc63b017311440cb897b12fa015405c8974832f18f44be80550c7225d20c7c6351b7a25da0c6c6650be606344b988df078e18d45508976831b25c42cb94f102f90156366945300a9061614381828293161c0a4405592fa25a40c185db1dd60e3441f883d0e06448402a417d8c6a25da0a8c8791a6a3aa20a7c36306ce060c4b38ee712c9050e4b5897328ea20ac42091cf026718bc4bb412d825a037401286a50b0a237c30191f91d8104b6434896f0d5e0f7c0968f23129630144a9412d92de1abc4b5897328be3762094c3df0b0a33b42b7805d019902e64b586510c5e0f744bb86ad017204a425c8182825325ac31789770d5a02e4367883f0e061f442f986cd10ce218c2c5858f12e225b449c84d923224b5c09681290b7e4c9c0c18d0f236e10ec1019478817302e42a183dd0c5e1944a2f8587097e452c0d085f4817318bc4bb8543158e15542c384bf01721c52098d47f074d04bea5f946319950496348869f09c60c5a090cf331e56147c782411f944e286c21b8a108237265c4de411985ce2a8a086d11b24ca19d2085c2251a0504263648dca81f71a9462f40f99416354207bcf8512e903ce2c78655047d03b620186c5014e1594a2c40e9a91e527c96f40e78a9a166c6e340dd8b1a52d205dcbfb1e21028e0958ad281372b8411d8a4e813302ec0c180dd0146026c60186d5107e1f4442388010fda026443f81231389037604d80a316a22cb45a393a51639028e051858913da1aac04d8b2d168e4eac4bd40a381321a9436f8fc91dca1aac58e809b165a2d1c26c80a30da220fc3e887ed0af627542c885430f35028e35288971f050276138837d0691026604e80a31676026c5968547206620fc3e8809916a23ff469e409d81362cb40518b3b0a8e2d64819883f0fa245bc58e86af013902660518b3b01362cb42a38b59206620fc3e8916f163a161c25f897b200a27b48f0859101322d1a05cc5910b99028e0518b5116b2026c596897b05121a0458e40a381362cb42a885b516b2146c36a8b1d107e211c3e887ed0e06200405180b9078e060c2ed887f0c92271205cc09b165a15442f28b588147026c596855111322d6204dc09b0172028c5a88b1d03064dcc33e8b46817302e45ac858d01ba52d459d40dd8146502c5a840b9a8a602e2065c3c71df102e60518b51161602e459d897b03e2155c36a8847100217042c8934512c60f1c8fd8b5e81732c2c0518b5112f607c42f18b468147028c8ca80b916b2237c1e386ab018b379c0c140b993f2) (ReplayFast.packedGroup 6 0x293c31d83430056467c5248a4f029e060c02a86a307ba290419f8553050e1d9c89a8a28805701544e0802b0c6a18ec5258a490bb2027409e8a4105821ccc0888a3f0276053c0f685531f1d04ee31e8a4f0b0e15ac0c28a288223251c26c8a44813b18f4527863b0c6a292c8cf8a1d158e053c51f84a9158e28fc52485d908122912015c6c1085610940d089c1233e015420c8237076e33e4160836f000d006e31a801b166e006c8cf8ad5074e0d74015409b827a01446f6402da676057c172401b8326467c36081510136287404e836507fe00b48cf86c10136137c0a8809d06ca102ca07801b181e1ffc2a0402d95061bdc360808b00ae103441c401b81362b1c360919f0326054404e836508161bdc1ff84491506093c20884190c76208450e802d0222006c09d8181207e40f422c833a830305dc02a413ba13227d48494111832618ec04d919f143a2b1c3608151013a0d9420c840b08222a0c12786f707fe1124016882109be13ac3c1813b02220c7a09dcf351cb23cec79b8f39008604ea088c955034e3a54815902d022240a409dc177056900b626f84eb0d9a04ec02a818f063e07b40168f1d1d423a6c7498ea51cae3a8c024806903fa49041d7818122f100b612b823920923c9480d904b005a098c2999050847305dc7a0413b8036095c020813b047205dc85183f8847341247928457209504ee85b89f52175027626f863b0d82467c67c840b084a0274499409b82a218ec3608193233e1a8c09e809b181e04ec0d0842508561064003825d04560a5411c8ca52961097609d8419085610940d0919f0136303c0c9813d02a2097211cc00704720eac21a429587562f1209dc3a9233e026c0a88193027a18ec1d3809d23d5026e04d8193027a10cc0c9813d02a218ec360919f034210942158419000e08dc12e822b07562f147cb8f9f1f323e747b98f65198204ea12ec00704fe09c420b843d13d208ec4eb420f95ea0a8a04ec0332676093c1be409b8326054404d813d0876027420c863b074e467c1d4820f027a0df499d91eb05c902768cf83a9041e18ec36086a321a608dc04e825d06fe454c14a837d081e0684212842b23d624cc1bb95130a710976360919f0d46515412e443d9e362dfc635869a8877467c1d4820f027a18ec360822b06fa0684212842b0832001c21a8237075510d61158bc512863e7c7cc8f9719823e721d5c22b1e363c5471c8b7f0d36330407b4377800e11dc5c98a0f132a0dbe78d8e3916fe330434d42e59656015212ed0d3081e24cc34f834727d2411204dc1930c7a18ec0a8813d0136097214ad33b23d61b7c49985390d3e1dcc8b692b71b2208bc14a8053085e124c8a1931e84bb467c1d4820f0c761b04115837d034210942158419047208de60782368473001c11582391f263e7c7ce8f151f2e3e64660893a84732f14544823b1ee908de72a853881370ea402a832d027a467c1ca827f041e060c32c8fc11f5e08ec11b823901362b4c56d85530d6636f49e6818f0dde16440ed939906f22b443c883cb24fa4b549fc420f8eda083c62641518c7618f40c9919f024e0b9467c893701463ff4904823b0bb2097489b836f065a00ac69c88791b7a05441bb821b10262024381882b0cce19a424382d325a2507ca6190270caa22bc713436f80aa467c051836f02564db21b7c9d906de00aa172c63b0326467c1e382e5126e028c0a8920885cb467c3608425032618ec17281270d46137c8d986e3248e2dec3c1817300a90b96093821926760b9426f83ab19f10b9649b80a305ca4822051c9650146275a219cb2b1d81103698f83a6876f0d9409e41938c7a064a17ad42d0a71064e17a819308650d0e3cd84f10b22129489c433f8b1e06fe0d08be283271b048cf86a30c6a18ec5aa81bf0b8e2bcc1a88a9b226a44ec2e180ab179e064a0dfc635233e0f74594863b16aa2d7c02a8b1907960edc2a9818f0b121e6c0df88c91db6169c37f8343067d0ede1e5919f07ba18ec31a83b700aa10d420683a6886b109421584f119ae12a40a7443385ea18d459b400f801e2cd220fc1c5037a31ec8a2441b8546117c14d44179f56001c7d48c6b1f4d104e0d089890545103e019801f230a21f217ac63d05e910361d48b7b267636e48f58b2a87bb1b041ee44099426060a17ac2f503050f9e151805315e90eae2058932837f467c2c484f1037e10ac6078b2a85eb181c1db8055233e19641d3835d07ce0bd41d58ae085eb08eca5f9053103205b417a43aba33e1acc37793cd07550f9e86190d9047609548c683aa87bb1b5c26f818b077b102c1b243b7a33e32621d5c63b15b50e7e99d8db886bf18f452742e5847634e2157c54d06bd06967b581828253099c5dc40b9a8be2ce405c86390a860b943668129034a085a05cc2af28a606b41c68b35125a153c05c42af83060edc13f8b3928be16141d585db1dd60bc42a186ab071a5074a15883f107a44944038703073e076c1cb82af0c890ede1d582871526153c5e1895c834b1aac0d243aba8be1b3410b917f16710e868058ed702d641ba1becef51722096c12c8f9286eb0b2c1688ab086e33eb40b281711fda3aec6078bb286cb137c62a402d805a3f1a1a1c17702da3a1a19fd06d1d4205bc7e6433d9d5641dc7eb433b9e523cbc2298f2c866707b4073431fa3d2277218cc18f0a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c287919f00e600b431e8d2d02c2397c12884110469011e03a8c8704a1004e31a8013017e011c924917d026e221443b919f1932494c0168771002602fc023924922fa04dc4428877233e32649298697176a04ec14b841b074d011e8cf809b084a004c05f919f0036143c2c688a703860272009c0bf0b1a004c02386010a09011e00980bf0d2e17fc5da4013843202fc8cf801b0a1e163445381a309d600b403986a3267608ac4db8e53002649248be844d0d2e2a1ca8089c303f6081c04b8989017610ac20c8635074e034c65e832d06ba2ffc023851d231a302a023c961008e441c888404781de030c0988049008e36c486340efa21e3d7c0239104812f01cc226802d0036143c31a809707da06042088405090203bc28e8c0b0d7217da077c0bf09d6027407780f102223b7485e825921a904460d1804681e33d0c73282591e9503be76a90b904b24342023c0f103e6011c1d78e04812f18d405f924922fa2a1c0fd858d0d2e0be45da827f233e006c28788a7034600b421784a5074e39241ae92f7065a19642d481110242258488980970187402428b9100812f03bc02480971b621c9c82a8ebd2532030a090c02d0036143c28c8c730a39044628785a9024207b44d28b8b16e2144408841eda22604c678985171ea9004e1d48e53136e08ac05f919f0036143c2c688a70d460184117820b0db21094205825d0026270c0e240bf817e04c40d080530c762bd421280cc834b0824103915922d904c68cf801b0a1e02fc02a863b10424cec0af8b2a817f015409880bf0036143c8cf81ed0a12527c0d241ed817e006c287919f291e0696016801b0a1e467c0c790310a9a404c0a589d703da41d2098c425075202fc09882370db218d48cf801b034a1a8c92384fd05c901d6351861f00e908de0988425013a006c0e1c40b145d06be2868051019902fe00d850f005a16a2051c0a3126e08ec0a58fed1fd23f9c7838cc11fd500b605f919f0036143c0168991034216142c48073035e16442e4832505ae453c011942d00aa04f40e18b93046e263a0e1c9dd161e41c456841af805a10ac2e9402d817e16142c4813d0036143c8cf802d277e0b92016c02d0c6a027400d850f0752467c2e983a70b0216942088a2e805b006c05f919f0a1e16142c4813d0c7600b205fc01b0a1e467c35182630baa2aac266863b017e06bc99d8e53074e21ac0e184c51b7210ca0e1c1c30b9d06be31a919f193202fc0d7801b0a1e467c1318235945e02720d7c4110ba901d612880e5060d01ce1ad801b0a1e16a43518073044201d40d092e30b1e054405d91b080eb06bc00d8055031e1534039863b0456163c8cf850f114e02744388a8900ea026e31a8c9880e7006c02a818f035e0274287919f00e6523c09e8a83102a3bec04d854d10e22f1454481ed23c901ce00d8055031e1534287919f00e626448188fbf2026059483a4073803601540c7854d035e0274287919f00e60acc11a407382be05840198c7901c240c41258072846b04f400d8055031e1534287919f20622e0411c41af852a08d4143858f0b1604f400d8055050a063c2a6850f233e3ef405181af206218aa14ac2850b2a006a11ac2870b1e162c09e828500aa006c287919f08c20a549df823516550a56252801b233e04f402a818f0a9a143c8188fbf014606bc189428780360154142818f0a9a143c2b590310b523932142c5872305098e9df85ce84bb1d9c39a85170e9108e628785a91dbe39dc74689a5046f052c05141c9a9660a720d7c50f09b6189435e41a78a92153459241a58ed21d9c2898734830318d45d24151837e04f205dc1a1258a327c0e04075829601d4746409d82a2006c02a809d0a9a053c31a8a4b0c762924522859d050a0d7a04ec0bb039205440c0809d0dee006c287919f291e015451c814b034a113433541819f8a1a5c8f440bb8262006c0a88055034e06040a5919f0a1e3dbc7e98b2b03da06bc0d080bb029d072604e8c00834f02744e04151813a27040a8801b00aa29c404e82c1027a01540c781ed1f1d054602a809d058204f400d850f233e05445208a391382052c8388f6f0b22057c0d381608263006c287919f0261069e49085cf003e033c2c380ae82a3015400d85491481027602a801b013a15240a88a710b121e6c27888a30c6a16442528a4f29e229ca0c9c2730689054600d8055013a15340e4814e82233f3c0bb8e88813f0dc4827409d8c76027451f863d0036143c8cf813102a2068c8cf8395074e3fcc0d3809f1fbe08dc0d08e8d03260a5c3bf8fee813f0e548cf81511fe6027c13f81a3238a26247f68e8d03260aa414c8110813f09fc7f981a301a2027c78882371fbe235c7f682a91086012401e9007084a3a3211bcf111fe608644458a150535069e0a88a4f034e12941158fdf074e0d7402a801b046e0abc9a8423782a233d404e86a311a1069e1158fdf09e24044254935083270154595815119ea02745da89ff27ea48140dd90071e22115c485900e8303467c51c4151803601540a5809d233e18d41584111a0323c4204ec6a30c76027489a811082772aec1d3411199c6171c524409d8dc21d9c91884251372453a00dc01b148600ae00d809d0c7a467c51f802b029e28e452784a90d6e45dc2cb8a44805700ac8cf8a390c7a0d0c527409d803600ac8cf8a390c7a) (q (ReplayFast.packedGroup 6 0x2b1c27585b50a1e06b492e86590ab21f8490791ab21e63dc420590ec80b7120c259404b80120f7c02591610c9e004c00e83e107a6159426f805b012e062c0cd81351e7a212413980490722024c60c409780264cfc02dc01d0359012e009800907be0f1c563801d031e012c0d68b5a8097085c0d68b61163e12a41b040138aca007400994ae8013026c8ba804b00ba15949a28ac7003a137c37b924d0226016c004844705e90026a57832911be4d142b28ac7012e073c99894af06522b1c004405ba68a012c8ba84df0aca017492681130dee026c00e94af0652237c563940d00b60d34081898881371594287802b003a47f204bc34d00b70ca40d6811b012e418a025d43f0dd24d145639175003a159428782a3187a1eec06786ff0512012c01583270511012ea578328809300e4424950e804b159400e86e3287e1a3426f86990d2a0ef45c4401d89be1b2402d8025003a2b1c2b2804907a6012c34a8b89089a01fc364809b182e14f424e81e71042101c27885ae81370184364815701de0c044a6404b803a1a9c02d802500921b2426f88b2809350fc8ba93450dc601748f789ad0aca137c5d88260803b009402d86c909be1a9c024801d01162eec91986a0803b0124025934507a6137c7b6809b026a007405886c90d4e00e404f8e31235a0cac3708c8504cd027e26f804b268a1594061801d0162016c36487df158e012c9a2949709be3db41e9809b026a00e4024801d0aca009405886c90d4e027c10a94950c7d027e36f80ef00fe0e3c408404980964d141e984df1eda026c09a856500b609844b18159183a00e412480488097026c2b284df009614145ba809c8097026c2b28ac7004a016c36484df0d4e1ba437185850a0647bc06a82f3013e17c401183bf03f2012ca5d8cd52785027e2b284df04c2100c4b194bb22ce10ba04dc565004a016c36484df0d4e202c051917513521ba437183e1013627cc38080be803b009402d86c909be1a9c00e809f23de035c40580a30dd202fa06bc6a7013e1b2402d84df003a00948f78bbb135a066c10a9495016218fa04fc565158e016c36484df0dc21a5437189f3171214145ba91ab013a01fc09a93d107060e044e394a9102203ba00ec565158e016c36484df0d4e0984201896302ae007434a8b89293239bc03f809f146a204200ec56509be09840ab8ac700b61b243538d89163603c400e819b13ee4fa45ba94210dd2035200ec56509be09840ac815712c6007406b80d902723b442d740f1901645d437483e113e600e2077c09f076a514206acefd0e99027e13391eb00fd01d62c59206804b016c07791ef09be02c43648b6507be15948a39345004a2e64a5481f501aa0e9c03a402587be4d145b28ac7004a016c07791ef0bd6137c07d865301621b247b3874d1d7e0462012c05b01de47bc2f584df01f6194c05886c90d4e2b1c5b283df228e52d49a28c410ea6055c8b381390bfa17a431c8057004a1d340c6809e81df1b8ca5a40b181620f7c07791b30ace137c5ba80b100b6027407886950f2a044405586848223137c35391ab081639ba078c0ef0162159c20e85d500b6137c35386c90162159c0778b75236602741dc8795002654f4a6a8c1d10ca08541eb840b0a7a4c241a291ef278a1094108813513ee063c2c883c701e204441a78e7d160d04465358e5d0f0503c657b8af115e636f451d409d813a04e2077c0b100b61b2426f86a70dd21b8c8f783b90c6a02fe2f88a171df902c62b3805b0d92137ca0786d718e233e437486e30f2a47bc5418d5f0e9a18ec4d686150c264c2408c405b8162016c17582e905ce15948ba934501e204e2058c05b05d60ba4058858b0caa11f408892b1007204e41dd8c308163016c17584df02224ac409c80bf11a9016e02d82e905d62b7c1ef82e905d6016c442813901de202a02dc2e905ce044402f806100b63a0c07886e90ace0714058411189be1954054870d00ba0a8a078c4df16ea1ba42c68e8319f21dd43a640ef8dd208bc4f940c38816473205fc2eb05ce124470e91ba816323849aa40a387a645d204fc8e10656025c000905f20763a7c8318f2704ae115c536409b88421b240ab809a813b055c3648ef70137102ca2c409783d607ba03ac5e70bd6089c19580b080e73a9c00c40498d8a100c01082130bda18cc6164047a5de0ea200dc635003500b61028fc28037006c016850f0b52006c04e802d008e467c0098055034e01248a78021049e262453d859b029d01268cf801b005a011c00981a10a1e03440698103197a09440248075012e18ec00d802d002601540d3919f0a1e011c4c881a100e602744db9559080a028c7de814e812f033c06883a7083e00641c94075a95618ec99d4049a33e0344128802d0036143c65e809d00aa004c0d3903114f5011e31d83a90db218f4009802d00e6027400d919f0d4601240a78055034e1d9c04b804716b22b6c5aa8075162d025e02a8ad316522c3c03a8b2c808f467c00d8073005a053c0238ad104622b72023c055003601cc016863d008e2d7c18c8b18808f006c1d48055005a004c0d3876700e618f48cf809d029e143c2ec823b033e025c40287cf1d5241cc80283c7024e2774023809e812f4484a444075829608ec2549011296242ea024c04900264cec6dc801b0a1e467c039802d0c7a34b40b082e48093) (ReplayFast.packedGroup 6 0x316462581fd0c0e129452782af188654a43b7930519f60a6c99442af8c3631b2150c4110d4a1a8c02082a11b8a37ec12d80f500fa1c7c3c283a71a62213400842a1883a010414a841103fa181c1508dc304b603d403e8717243e54a46bf861b1c3d0a861d682a1055e095c15a42af8082181c1578717241e487c06382b59ae60ac630d8dd6855f0fe469342a1875a010430384a504b603d4527807d0e2e483c67d83f7053714548bb41fd8c0e31946e88e29083a010412d80f51c3201f41d68717241e487c727861b1b1e031e0fe80c6852f0cc465640eb81ea03ac64142958d4a1a8c31f415582aa315c0268c3e808f0a6c02342618dce0af40f38acb023d011e20880470541059e5e9822a808f0a5c35286870d061a8c3538689084e4cec31f8607052a05141308327065636e41788167008e0e9c31483832235059e0a28ce702ce029c8b58cc482cf059c8b5955b1c950a5635286a7073e1a8c35282970c7e181c1578cb71936010c1938cad05e20c1414a8ca6855f1a8c35282970c7e4cec213832b055e47ac1d342af8d461a9c344826119e6339427781750172268a150c6a518b2109c99d8c65054230cc1578c2f0662143c288958918d10abe35286a7073d0a8635286a70a2e0cc41cf8c2e852f0a5c6ef829b80c21a9435386e5045626dc62883eb08da009214bc6a50d0e1a0c35186a7136e36ec62780430c7e104421386071bc237ac14b80010c52096423c92170e2e12249078de52652143c54284bf217d0a5e0ce8df2852b0964154958b08f10776a298a0a82ab010c0208d5681e3347414a8d1d0d460c9c37386a702e209ec65181dd02aa03c214ac27b02e201b46514287a60a0602142c17100a909ee35286a702e205ac64d839f19a103e635286a3045603e2139c6a50d4e267404f895884c7282c651425d8d4a2922027c553009d021e0438e50825704ac55f404f8b2e013a125ceb5208605ac7f042498b2e13644af423985ce526c0c14237903e215c469423586ae28f2118c18f125a4e7428d81f4844f196c90c4215907a448441f870327da511c9bf421398ee0a8a057cbf91f160084057802484230adc9cf866283f3199c0a1c0fd090e050a0facf7915cd07be1638a44828f19449d840038006051a0f6c003245107ae0018a00839f000c2d141c9800656c20e1c00324b107060019456836f000c41d41a780064b320cdc0031c2106360018d5a8317000c37a418180061ce20acc0030f69054e001926c8287000c95c413b80064762098c00305b1048600191da81f703ec6f5411f894207da08dd4df20b1046699881c88223006c19041038a46527a07dc331196103c6a53813c81df0eec1e1862881db0c1431340d5971e020453e40c3892639d205fc589221613c455584d11ff1029e6618c2f02de326a051c0191cfe09ec068944a812f02ac62440898006050a043d2131e9102163db8945234d013e02781530ff632ba041c33d02da05dc74840038006020c36886ab0005020e042883f0fda021c0418922810f1fb49a14085a682000a041c0850112246c63f8d090afe243448a859111b1000e05388ad012e236c05380c30005001e36189988007000c45683551139000e051899b0006001ca4c8083089a112c071849b168a40c47b040078006020c05f80070112021c7a28f1d06823d4c0768f2d01de3d6c2d480d5073221ba077c08901063d7424a8f570b760e6447d40ed8006020c0448f1d010e3d141a08f53032a16bc7ad8f471e5a0e6c47c859711f50356044808302ca05cc78685271eb102fe05f86df00063c740db86a301a902fe36f80030896038c24c8753089a0f045a29095017e07042c693f4817f06dca9e80fb020603ba051c8ad069e22a2001c003139e02ac042808901460be431b80bf120a240c4808ccd0fe21fdc64e8906817f232c0428089010602fc48c8b2518fe0f2c68a40bf917a02140448083199a1fc43e087f708ba32741e5890c8147000c05f80ab029e022405180ec817f0214044892511fe24740788ccd0b2e1fc43f987f710b63414475924f06ba24ac37880be81470214044808308b6028c3df92db1235040e088810311fd0446044808308b6028c3df87eb268d040e042891d11d60bbc48b40fb8d46022404388fb1246191c3fb8859069e332c57788e50d860b9c7bb40f191fe0d3c47a40ef811203b648391d71201000e0dc86a3000603562c186ea818703b406180038112020c04386df139e000c64080d5191d000e4e790c50dbe02ac077800304fa01fc072844a81df273c8f88089010e33646d588311e0636d2076c0890106021c06189cf243a32046d5888d1e064782053c0a711b6035e2ba801a81ab4fdc33940c38b063752053c0a70186247c0428089010e33343f887f70c8e24c2061c8bd0186006c2b988b481870214044808718fe1fc43fb8183193a232c9a680bf8c5a233a053c14f124d028e0448083010e333c22d409f86b209fc2f9809f071a20fc40389ea813f09fc00c838d107e0d4440382a11475026e1c088e6812f0d5c441407590e63e32025d30d0e0d004e32a807480130024563801d002644644b191810aca137c6ca8cd518ee029c0768635181e0f7c1e3832726763c5c4708a25158e0c9c78b8a27023e472a009c09b0025009698582a280270094025920b0026007419480090aca))) (q (ReplayFast.packedGroup 6 0x33bc0639519197d031e08986a50d461a9c3728db9294a37a46b082a303ba0caa047c5430d4e031c634808f1866121c2db80df185e044c84b813d294a315c0d181f31855037e19884ef0a22315c2058c58818f004406f80c70f924a6437385430b9a1a0c35186a70d12110c287853b0a6e041c6dd80fb2a46044c6dc8043023e3542083c6a306560c9c18083a681bf1b9c2a185cd0dca19d434186a30d4e1a246e98cf7088637bc2878537064e0cc407682f102ae33146c98db9036a359a063c5b7090e4c94008408f98ca31843538c6922e216dc5924061813e04ea016c547066100460168011052a181c030808f018e312c6cd8d732a5a0ab490f87170d4a1a9c5de807d1a9a00ec01f933b027e32b2063c08f00c20a54303802d00221a9437280c704564cec13f8bd3004207ec06f952d0266362c1548241254e487c3c0871705aa0e540834133aa5a1b94352822b17a607ec010827f2676181c3538133072a050403e803f027e329c66487dd0c3232e20a0c7170e3e487c3c2824105aa0a9c6b741338d461b94352822b17a607ec010933b0c0e041c38b921f04820cac00041078d4e01f401f813f2aa9037e03086e50d4a031c1158bd303f60a7c04782950c0e00b40088c611886041c120408f80c20a5401680110d4a1b94038822b053e023c06f8c611886313c62386070d460c9c1789225020f1dbc9828c6d0c32041a06fc6e50d4a08ac5e98021053e26dc99d86a72a5a09646c580df073e329c0b88d2081bf181c06f8d7f2a421c5c90782471b0618646cb40df8d4a1a9c20595272ab2360c6c380ab1ad205049828133194d023e03086e50d4a00b4038822b17a6008414f89b726760a5430380110d4e37346258d9b1ae636eca9680df1b8654dc21095272ab237446e480ab011e35a40a09305195a04ce3908a5481bf181c35180df1b8a091c3d88887064e0bc491240df8c32375a047c6a50d4e05d41cf8cac80c3004435286a3011e08ac10392ff04fe314401d806100ba037c6e68c4b1906370c656952d1782116417b82cf1b8a05d420a8dd081bf037c047820718a20174030803b0d4a08ac13f92ff052a00b400886a3061a04cc12c8d8b18fa35fc6538bc108b20bdc1678d8302ea186420a8e4e8267004404792ff061a081c628806100761a94115827f052a1a8c0b340df811e4bfc008820718a2018402e803b0d4a08ac13f8295005a1a8c06f830d0266059e6308c2b18ae2f0422c8c6d05ee186462c413382ce362c64882a900fa04cc38f87852579059e30381671afe387c3ee86191c1d059e30382010e2e1c649079287048e2f0464b86191911037e6e68c4b1906370c1198200811f031c6a6802d1ae6312c008952d00e2023c13f8bbd0e321d8c70640c7805a01c414a860700221b9406380df18c2310ca948c6d0ede023c30c93050546041e62c94c7048e557a06fc295005a01c4063860700221b94a9680df1b16365c04786190546360c5de8717241e35a41238d872a4e35fa06fc295005a01c406380410c0e47d4a9440c78c0e00b40088c3f1a8a037c6b04071818e01c461f82591a8901c612d8070818f312c6a682571ae5023e14a86070d4a1a8c047802d0022293c0638c4b1a9a35cca9682430e26282a063c607018e30fc6a280df9ad61f7430c8d58818f03f435286a314164494a1582ab090e076c0db8c4300820722047c02d002231846c58dcd1ac254b412c83372a5100b635286a3005a18fa023c6a50dca08140b3402d855e187c01682b10022011c30d86a30d4a08ac30384211c8e35ac727825b0082282c0478e2f0a8e0bea047c6a71481011e352861f005a08ac15880110c36391c0aa86071c5e387c6b5824705ba047a016c2af005a186c717402d8c3609fc158860700221a940238e471c3e010c12387ab260a4a1c3908bc1023e325c0168d6a808f1b9402382a32a4e023c6b08e33008245ec08f408f9ad638f4020811f05ba35a2023c06104d1004621380470d4a1a8c0088d65082207f431f401181be0a6c0238255082210740aa801103161c5c907921f020e023c6e28d731b860eb412b80c6811f096ca9482b51afe531c9948cfb1b0e143c6c9809104c2365a008c0470536037c12a8411083a0554008808f041a478c0c58717241e37846ef932919f6143c6f782611be50046008871703170a841fc8d27023f096c42840118dca0a7415c841d241e041c0088da11b4a4ca467d94c70a1e36cc6d481e701221aa408f8db6820f35646ab94c7265233ec6ae850f1ace02441308d6a8023483c03281ff002237146e183ad2652062c2878517020e336c18895a880231a94351825b01ea0a9c140807d0e3e1e1416a839500210956303829481bf1a8c35280df0c0e18fa06fc41118b2107462b8047187e3194625829b0d4a1a1c34186a301be310c9ba82bd056e095496942b7a652531c67d87c318ba31a426681e7111d037e0238c3f05361a9435186e5189e037c17f829d03ba0c8a15acdc52a52360a14dc427052a181c02386a30d4e104414d8d4d187e35646a98d6501ea019420e82ab02aa355c1438d6705421c5c90794c7265235742878d6b0c36351412c8a85097e5262150cd4d01ea1a8c23c872b1a8a05bc6a88327060a3342143c1db091a0a1c67d429b852a0a84625829b04aa0abc621429b8542107462b82950822) (q (ReplayFast.packedGroup 6 0x1b940634041808e01c400886651b92361c6ae8c8d05520104076c28f2735037e06f8064818f1074063867481bf0044319806118da031e250836c81830a5c6e84065802218cc030806517460784060868b008e01c4372829d1ce1030634586a526761c22032c06103c200443728675099645040304047808e004403280050d061a2405380c10c66093c01989328183109c03240a78022132c03084930d161a8c35383f503ee0e9c03393611aaa381a033c6a314bd011e0088065099601843198427008e45540708066808f1b9400886331c62011c14e8065084e132c00286830d1214f41828deb04e603e2033c01100ca132c2678061092600143418689057e47fa032c00500c2164400886650d4a1a9c37286750c6606745d387d91c620a74010803703f6016c61f8d611a9a35647058d491aa2019424282a7060a0bfc6688d5303ae3dfc0c69267253211441f581551aae553c6f183ad0005016e35286a301810016030859100221a9435186e5000a18cc208867500b6067471880df187d016e002841518ca104463086e70d161a8c3538c3b0baa16f402d83a72ac6554c084867e80b7104400886e50cea18cc5d18060800b104400240178646376a002c0110cca1b9433a952d0c66105420580051c3237447208043002e35943c6811f08721c7c71b8785050608446d740179ba2004431986650d4a1b941158acd04fe1c446c7400580b6143c008840b0d4a1a9c1988005002e00ec021815517ee32dc115933b020e4c7200bc00500b6143c198801108161054319952d0dca031c35286a700ce1c5c913801704564cec566827f01da029c98e810700ba2fda083c0ab088d029e0088665014e32b465f8ef1194d005e00280110dca19d431980610b221a9435180170422037e14e80c1a856282a00bc00500b6143c19880110816031c03086e7194633440b789fd19fe111c0f080170df9019e35286a70e5605bc0538cdb073e047c150400580b6143c2058415018e0304198952d0d4a1a9c03387c925320014395807d014e0e7c03840c180221b94060867480cf0044a9686650d4a019c115827f000a03b406f80110cca373455a8dc881db004433280ec800b00140218dc31c2a35fc7098ce509060aa40b781a71a5d027e0088665013e03b66e187111afd027ea9680110cca027c06fc7111b0e2ad46c54067aa5a05540388067013e041c038807d0e3e1e1438b921f244e00443328ceb1aba361c0b789fd036a486c9838b771a220bc46d48dff072a0e22033c15500e200443328dc31afe3394154871102de0d54033405b8022102c20a86332a5a1b9433a80c70d4a1a8c35380fb27fa528c4db815500e201f439087bd01be2a14a96815500e201f439087bd01be004433285b501da041c02d8e14820f54b4038807d0e421ef40088665013e2ad46c58d61051a1c42076cceb02de015206fc0110cca38647208ab51c6d031e03080110dca079429980c70cea0c6c07d40c780c214cc0f280110dca132c780408f86020c9a030c061084e1a24341808f0a6e018400884cb0ce24d84727408f8822018203cc6a70279019e07a807880c3031c62780c700c2019c619808f18ca14a462c806b18c231a424380df0a1e1a8c0768c571bc6499c1938301060a04cc62940ed811e031c2108c64818f018404780110dca19d4a9680c7020e1a8c09f8415081637447258deb1c32121c19380ed00860c046c781411c0d04fe28786830d1214dc210813f1bc2377c6dd83ad0086228412d82591aa20674000413f8d460c9c1808305027e383c6e18e1b1bee35fc24282ab03b609640f5413f808604fc7158dc51bf6360c243814183b60aac12c81c2827f010c03284851bc60eb493388a1027604cc6e982591b2504ee6bd82591b7d04ce0ed819b02a60aac6b94107aa5a143c3518e411c8637a42948e25091a10841938e1506020c1455c8e031b16499c0cd40c78d061a242a04061818e54b4032801100ce023c33286e70d4a1a8c0838dd11bd617347208e4b19e616041938305090e381c6c781db0556304c605825900c1041e37386a30d4e17442bb40c78022019c04786650d461a9c6258c6118d230cc63280df090e105462c806b0aee1d1462785b5186e160425981d518a61f141558158813f00443328dcd189610e46e44067828a1a0c3448541011e00443728675013e067403380c70d462cf2063c6a3028a1a0c3458aa906ba0c749bb81ac80cf004437286750d4a027c4db80fb045609fc0ce808f0cca1a8c35380671c8631a46e98e2b1b260aa424282590fba1e1ca15860904ba067c53a406780ce076428f80c681f7127c50140c7802219947128dc518b2360c06f84870552096409d409f811e004437286750d4a1a8c063809f00e2186c71893fd053a03ec50591a30a3e371412d8c5881f7359c28f8d58813f1a8c528863304ba1a9c35586cf108a1fd404f8a730bb2468c28f860c813f1aac367883f0fa21b9412e86e709ea027c4708a0500aa40144e4409f8d4603ec04f8a330e0e502c53440fb8dce1742063c0110c66290c0088067011e1b9433a80711c624ff414e878d0842031c61f8d611ace35346a48d591aae54b40ec84871efe499c6f140c78d4a003a047c5430d061a2404781450a761a9c37385cd0d46110a047c0c7011e037ea9680fd1895031e37385430b9a) (ReplayFast.packedGroup 6 0x3342b981a122d2322c07280e30936016c03184f7012600c401494210655018e28593db114900c6541827d17a500a60028267284e185444040238b162b1c0d8808d0046193431c822b0061008e0028023011a01c41ed858b158e018caa1862f0ca2051c01485f500ca322c07280e300b602247118ce918f213dc11e8005063a05fc44a40898ca2550c1ed858b1cd64acc3c480ac80c7008c046808903620f6c04780911916039431f858b002a08ac37c89cb04f2018c4c28928811f022403881b1158e2fd4047809f0802128a04fc08b002a1be44e580a1012f026c1d3408f811218fa011c023011a06c42c58ac70c9a18e41168031800a16a43a086ea8047008c3288f7a80470014270808d011201c41ed858b004611d41e1863f0d8e03bc09482fd016a1a82011c08f09c202241ed86e108d618fc0028023006a00c41e289f6811f00142708023006a00c4044807107b6162c6708be5028e11dc3709169078618fc3638629061627dc17e83a500290236044858b034233840a3808d07b6068423b8c8b0b161384506408d83420394069914f004209dc00a8d711e32272a044ce3f03623b0a03ec22b134a03dc0be908880e301c431e86350cb101c65638071036201f432c862f07b6162c0448477029a3252044c0550342005c9e7805b01120e3441e912129fe063a044c5a90456304c505824a80fb03243198b0900f32ffc1d34071800a162c03880790656099c33740798cb218bc00a40718b160684670814700290136021804d1d31019e00291f880cb1a7c430805725bd016e036815d09c6142a023c0050dd5010600285890caa025c89a80ab11aa481c862822f054500fea7f8017808e00fc032856d0036019c01f80650c7a011c2b6801b17ba016c5eb804114ca23dc28786b30eca36f49e68aad1c0202c40ed8afd002e2efc1e58c1b06c2201c24384ab095220a44c681ce802f005c01f804700ca15b400d805b17ae299431e8bdd0eca01e4556404180e2005c020803f00ca15b400d804700b62f5c31e8bdd00f303cc5ed4041807e01942b6801b008e18f45ee805b17ae01045ea8bbf095201c40048afd07961bb45ed4041807e01942b6801b008e005c038800915fa09fc5be805b17ae18f45ee88f70c6a01045ec8bbf07960222038c03f00ca15b400d944480cb00fc31d803f00ca15d400d807080cb00145a0803f002e0194038801b0a8615cc598814f2062015459184e915ae0b840a584d715da14842e387db14de2c4a038c047160101965a08055206200fc032863d182218d453b8dbd166d0196023803f00ca18f45ee8a651b7a019e31a8bd880cb00fc71f8b2300c31d5c0c7405b8c7600fa023c03f008e18f45a34047808e2b5c522803f1be20d3c5768827224220a438181831dce18d45a14047808e2d1c52291c71995011e5228047025e060a023cb430c6200fa020c0ab0caa4e6425f8444807f2d2401f81ad00822bb401f834f1601009632780ab1832163c1738b6908f646d40128195070e4d5a020c2e716920e3441e9121107e1c0c0c19447168618cc5a38b49007e07bc580403fa8a62d2201dc0050291005e0c189e3152a4fac5768357160200ec5a0803f1692005c6a1403f8ca60e8c00d862d15ae29145a1811904761b6c000403b93c60d5c58081791692006c2b985750ada0154591818f02562cc200bc38d107a448441f870305ce511ca40401181e62aca002c0050d4a1b9400880530456314410389b280230014216801700760cc4287812700221a8c3538ed3088600140d08c488077004400286a50d461b946b28a0b005b06841514017800a1b9c35381510dca005c15180110d4a1a8c1314011aa66004435380050dce06fa00bc1a100090046002842b000a10b403c8011002e00b401d8e411a76063a01dc6a709de34dc592402d80f2330c00286830d461a9c3448443083214da00bc6a7002e34dc592803b005a32da01dc4250009005e00284251c31004600286e70ba210a42e74005802e010400280110d061a8c3728689007619d4213853d011e37ca01dc061002e00443198ba2802f00ec02080470d161a8c01f8109002d00fe01d8dbf008e35ec1548c5301ea04ec00886650d4a1a9c1ca82db0f024a6423c8bbd007e354c1cf8cb28077004402086e7117e1a0c023868b00760c7403081e500221b9402d91410ce9016e516806080771a2c01d83470d464ddc03340418d16016c008804109960184023868322aa079418e80a680b7018400880410996124c0fb404180c2004437286750c66385c88d403b80c2004437281e1021a010401d888d00760104a938061000a10bc2b4926a8083018401d8499002231d4935403b80c2078400886e500ca010433a889b020a037c01d80c702aa0014020842f008e01c4a96807d0e421ef404f8061011a143c13f859117da024c02a805b01e21cc2046c04700e209fc52180610b22149c02a805b04f63472020c01100ca031c01d8155008e01c406f806103c2023433284cf099613040618671054a45542878041014609fc9cd8dd68147028c0594041808e01c400280110cca03ac020885f1b8a35640768c888077004403280df00c2078402386650d4a4bfc1158bf704fe00ec02e80f90996109c8aa850f01821c446c78331194d03e603080110dca19d42509364818f0194008863300c2)))) (q (q (ReplayFast.packedGroup 6 0xd3c00a8b04805f00fc2c4802f002a514ca1c403f871a20f4890803f031d00b604f8013011e18e4527838d108a1c3c0169475147d027e01685b523be467441e9121007d00b6a298235005a2702047c015149100b600a8a49148e3bac016800304da338a016c639149e35d413f802d071a20f489086ab0dde0e5ca0e402d871a20f489088450e1e2244355926f0dde507433381db0556070200ac38d107e201c04f808f071a20fc40383e3002a00b410c8c1c805b02dc0168219002a03143278eeb071a20fc3818017016a17cc36681830bb63d2412f8e6d0c7e261433d40c5816e1a5c5da802c816f3bac1c6883f100e00b404f898111c202dc0659248816f00b404f898111c20314a2980c905ce04d48d4838d108202d40c19147016e065a064c02d013e260447080c5026a46a400a801d28a60e344238801107a448402a9147031e03241a78e6915fd03265728aeb03e233c2062c02d013e2604470838d107e201c06594f2816b514c05a81ad071a0b9c42080c4818f010417c402d805a3baa05ac09f03e900b604f838d005a514c05a884103ea0b9c062c1830d5608da05ac38d107e201c1e5871b0cee0312016c02d013e2c3a016c02d165a0e34422870f107e02140c1408f91c208641f1402d9302005404f88e128a6193c36680b5011e0cac0168266816b027ca29838d108217cc11882e7031e060c05a80b78fde005a05acb0f2596005a055ce531839028e1b5837315c9027e0c181cd002b514c00a40698d2e028a00ac803002a51a4739838d107e201c68c8ab32a6a50c200ac017071a17cc366883f100e01a41e38ea9104618cc00a406980d23b0a04dc13729e501a673988df24b626ac122404180821b8415181a100821b8414e92f304fe0e543a3874300d20aa4950872f074e4a3c0bf82650241010602086e30dbe0e9c0d0878e8083099c020807f0136112c24d80b481371b8c36f801301564c848da40418dc61b8436f800304fe0e543c792ed07fa1cbc05582930e8e02dc561817f251e28ac3b480410cca5104098848b0e9d010636f869729c62db424f8cfd2061000e0018589018e340a001c589000606846a58c491db601445d54003819a0e9c2c483a907fa000c06b8055023615bc063809f29d2010446480c30741000e1d380cd01ae0ea488594530006124c0644003819a026c00b848110f6035c2c483a70752267c8fb950b1192031c04f94e90b2201041fe835d00aa2d6c17183a1173e000c6038beb1a1a2ff2001c3cb07920f345368bf317de0b1435a84730006086c6c040c9899a032204dceaf074e442c04d80d723f9033606b83a70752442c8f084cd0976032604d8326818f0e9c06b817f029a28ac3cd91e127aa15a46aa865e8187514ca988b5a818315b400d40bb8b2e005a05cc6550b0e011a011c6150c3a008a059c375159102c600d8802815b006c9a940858e06201c2ed902723cd001600280848153001468340a7800a3b2a005c0050015028e00288e8814300147db409f800a4a92048c0050b8d023e002878a811b00140e94089800a184203ec005226901c60028b5680cb00149da404b800a045a018c005156d00be0029414805300148ab4023800a1a82009c1b1004615cc00d80130642008c2b9801b002600a41ed8ac701d234a409b85a90c7a18ec458828b229e00c41a6807c8053008c2b9801b23d21a5c5dc86551005008e011804b00263bac9aa40239796004c1ed8ac701d2162c011850d00aa0c9c6e740238096004c56385a90046071c03280288047001456385a9004600bc00983db01d2162c31786510f12337411286cb05160c9c10289890412099c35084f70bea1294208807118262d8460a8fff21d6145c06a40718da2211c4008055031e3a142e24065958e004c0e385a9064e019432a822b21223bac505406580260f6c56380e9064e3ffc8738395026e068c145914f1d9a010ca68906880530e2c032402387b6008c2c5802908fa08fc2138be4805319540144023802602ac01140658652297c86f4063800a0882025c005009608845e5804b80263baca0186551e4100a600980239dd604b2009c0230096004c40140238096008c31d832b0051008e5638013004612fc260804b07b6130c00a8d2923d215cc2d4807d026e453c34f822b002e018c4388745004e078c1a38e7280c74d445f0859720ea416c2a682908097004c01184bf094a0f6c2c58ac71c7e012c03185050566019400c80bb002e08ac2d4807112fa282c6098eb5213605dc8214071831e01542ab8b4e80cb005c1158f2100ca4d445e28597035203da032c5a9206202e484d4063884e008a025c0230096109c77d404b800a008c26184b72a86026c32880130b161c2c83c86ea805318bc01183db0b162b1c2138505024a3bea009c005004600a400984290ae60cac13391350b161954033935280270f6c1598031002637b2018c0db181100a60148655006202ac736804a8063008c2c583db0caa11f426184b70136347c83c8fc48053008c2c5865507b611f47d98fa3084e46c2011c3db0b162b1c011865517ca068401485f50ae600c4085863e80630f6c2c580230caa2f94054844f0c7200c41178005234e47e49af94948063008c32a8be507b602a46898033066a1a5c7e240298c5e008c32a8be501520f6c2c5844f08fa344c5638d1f00ca) (q (ReplayFast.packedGroup 6 0x1ee0028055008e01e459089df01ae0ccc0c7407981820012027c449009d01d62ce85971431011e023800480e718f400240398b3a00e2037cec52116096c86440398b2e269a013c0050c7616342c580030dd2009c36e86910d8601cc01f842500aa0d340af81612676033c1094027800a009c2c5858d187a18ec37483e700e5009e002858d004e13ec01c80b0804f001400d858d000601d49218635004e01bc2024027800a01d42c2863d0b16000c2178d2d004e0b9203ac0050036163427c8039100501ce002858d016101be071802716560c3a01cc0050c7600e402bc635000900e60028057007e1ba4aa486e300de1b0c05383d3014200e2037c111000900fe2828c710a12492402b803f00ba203c374820e80bb18ec002403f800a492402b805d0c7608bc004803e80cb001400d806f126a2504279883721f243f48c68dbd0b6e264a02ec00518e2492428480030c6a01943dd8c3d01a60172032c8c30a09017621786f70809015e5ba83e10a12017402b88c2807f02b4002402981c24682002c005007e036a012d51f00cd007626b86b50e09005641488270e064484032400b9ea240d40d58fb0801300cc0d24003801200540058002802b002c00480dd01a9000e00180da8017159c00a800b06421e52005c0750c760074076807500160f94039801d227e16142b18025116e04d4885868507b1002e03a800b0dd252d2005c4df003a1b2403a807300f200a430285e700f645d403c807301d601d409c84ff02ae002c31c84190cb200f203dd4b500e900a663c8229027200a4371850a80f3237c00e801901b501ce03a84df07d2026c0394075803a01e42c680750ace00544014079803a01e403a8567002a3b0a03cc0751192503a03ac01d01b60074001c00301a901ce00e80d4807f0014064826d23f9000e039803f0005019e03a85ce80070014001821f0a86019c36f8031017e195a03acaab0b6500fe002803e80e7001400c4067800a0322027c04f21dd017e7fd816520c9013e87b85792069011e2b9801a807b020c19e901502d63b82015c06b050d009602f809c802b143c0154011807a0402002c011000a085a008c011016a005c0128003008e023c35881828023005c32a804f0306004400a818e809f005c06680df008202e40c78013011e013c0754047816a009400181830bb6002405b8a97002d009601282170c5e019a012c025008d019e07480470dbe01cc05a86530306019c03a818f176e005c02c808e80eb03a42f08a2128ea0264414882705ce522a02cc5e10d6606cc21b84d9103e52dc9ec9172808f016400b8653042e011c0c780cd01be010401840738e6e001410b818f008e005a002c005004a037a023c183002350f405a8011024601d2008c003287a02d4008809f06a603cc03d4011808e023c001943d016a0044039807a80eb01ec0c18047011e01ce13a80ea808f50f400980b4804b001406280050166193c02386df0062063c078808f002e00941a4834502f60b9c5e38098804b011c00b800501661b7c327803101e2023c039818f030618e400185db04be50cc01280990d6e0d9c124859905be05ec9ab4025808e01d400b800501661b7c327803101e2023c0c781830c72000c2ed924f004a05ec04380b480eb011c36f864f0062060c31c80030bb610c404a859124d6493c04c86b7103901963228d7d0ddd016606f800501b5011e0238059000a03bc06240478c9e019414e80470432060c31c8003002e01d40bd808f016a13642fc4075800a0314032834b00ea029489340758c720bb411740478dbe01f402340658682001403288d501890196023825f00b20d74077863301d218e400181830c9e005ca0993f910b21bc406540598c9e0194023c0c5000b060c31c8003008e193c31980e9098219d41ea8859000a12841d3835d002e334c378818e800b193c02384c10cea18cc1b686390c66011c26080050c9e19d45ff9495053e01644db88750199011e1d48047234e12f426783271e3e025a023c6330c720e54327866504fe01e41d382bd07523084075923f0cc6104c240849f064e0bc41808ef306f6542405780c70082011c0dd81b900ea064407e80c3054e04c473d810f03a1030e00180c327f101e625e807881e303bc1ca80c481df031c46680de8007000c5ad40ed800604b2075c00312f903a60018b6081bf000c79e40db80063d3206ac0031e41033600193548197000c5f840c980064622062c003267d02de0018b3c816b000c58f40b380062c3204fc00315f102660018ae2811f000c597407b800627ba033c00314a100fe0018ab3274e2d6a017d4b3049e1694a37402d805a2b141688aae805b0b241658be8802b161c0334003807e514c0019353035a0054001838d05ce18bc10a4003802a00b4329954904d616240df8015005a1b34001832b0b12099c681402d805a00bca38802f002a18e41c6883d224200b40478099074e0d7403d822323490266059941c811f00bc00a838d107a4484355802d058e0cbc377835d074e18bc557402f802a18e404c4015802a00bc0474015805e0054775826d2709023e00a9362805f514c016802f011e0b1c04c408f8d5600bc0d6838d107a4484422870f05e2005401688fd17ce507433386ef24de0b140ed814307f6023c1bc402f802a00bc496802f002a00fc0018a98811f) (ReplayFast.packedGroup 6 0x2b4213800b085a099c0f4816b00ee1cc4763800d0096008ca528bad1dde396c003c06908b202dc00340298e8a00a403986590066049c0de81a120d60a147674029806a01cc7c3906b005201b201ac00f014a063c02a81f101421d5c04f403380e603ac32c906a805f1084007402b8e620152011c5f301e23e1200fc05d166a007c0398101031e036c835401f803e166c0c7401f831e2d5400f90eb07e20fbc035800f00e6150c216842708423b3400590e70086008c8788b59291212a442d90ff07a2200424d89d30f3e433486f81ed0b81008e02183ef08a60f443cf87a70f3a1c8471d952109b6039c0b585de803f1054007400180e6003c0288001001e040ca3f816102be03840718033006a047483c801f0046094a00fc00f0002040c0b080e101c6057c08e803528fe41e401b801f006600bc077802b01f100de0448660805f0004072800e8053038407186608003015c014800f00a2063c00080a1011e015404b809b01020b84017807a800300a401b818f000228e4007854300aa07c42e087f922423412000c00f014a00fc02280011651011600780a515a500fe0078051008a2cdc56a8001807e0002022c029007e00dc0c780550c1e1fec3e88c6f20e500de014818f001e014401f859b01422cdc5218ad5000308ec1b38037000100fe216800e806f1694998806e805302bc007401b859a293a007c0a7005201cc02e803f001e00dc00d400f805208ac059800f01da420201fc029009d00de2ce8016803702e4014822b018200a46de801b2102087454d402981ba02cc01f802901c60582014c045016600fc6c2802900e600dc053815f02c2523c08e80e1068e1984015805521fa3ed406f8b9a808b02cca3f803f851200a6014842b007e068446185d48053068402280b30832041c215800b084a00a488a8d85037a005c78b85a913ca01d40824029816600a421888bb021201cc05386590166041c800851716210116212842b007e06844618044807f014c01f914e808b195423f403f884a020c348803f00a60174117820704164cec4db8073015610ac20c8219014e09fc05980d1019e034c07f89bb00c6058c57a8c270baa16c40324037814e02f406e808b0166093c2d28037290652b4010807921da43f405990e1008a400205ec0dd014e09c2022c51701a900ae02280008053029c039802b0052388426e4029820e01cc0538109005603d400580fd090a00a400082a909ba0404879849901ae16c405e81e5200100a60858029057643fa085c0a70215035e0838d2b20d2418c014849924d607dc2d8901d20ba079406b8fcb04a2145c0c4800081eb433408090ce8057029c0398107005603d40058e5f1872433a07ac5b7031d00ae0538109020e144459b80a100e600ac00585b714f100ae0538073094a397c61c810b00020aa4215841d1d9e011487480f5149e00ac639410b81ba0942084c07321da015c32c4107820e029e0538082820f01cc92e4037849e094401b8e8e820b16f483441018052348a07cc0df21c103de0ad8047051103ce4da8096805b12740138003080a0ecc27085048037006c01640a38036028a078c01b17c103be00d8226800f006c0fa4005800e0012076c01b052103ae00d8df881d3006c89140e59316001206fc01b14a503767dc800481b7006c72e40d78612001206ac01b0f65033600d91628197006c9a940c9803651a2063c01b1259031600d8d988187006c73940c1803650e205fc01b104502e600d938e816f425400240b580364e42059ce45000902c600d88aa815f15d400240ad8d860012053c6bf000902962b980048143006c57f409f80362bf204ec01b15f5026e00d8b068133006c5854097803628f204ac01b1609023e00d8ace810f1b6c00240838dba001203ec01b151901ee00d8ae480bf1014072824c80a315b4002400b80160152027c01b1ae9002e002800b1d9241940bb817118c643d47d885730ada044c7408db9294a013c86e908d1ea2068c865825b10a5013e0058ec9027a41940b88fb08017419400590f502da05cc7fd8fb10226445400194aa8017001403d81a1084615cc2b6800b00be3ec402894ab27ea04f48a781151c92034c1458cbd009e005a005c005003615b403d81a120ca44543a281bd0016063c0f889da80f700142ba8005231643d47dc807b1f62523c7fd816d20c901ee0b9906480f300dc424819280c7001400d8849212a0e42030c01b1005011e00d832080831acc35a8b3680370014020804700362c3c031805501ae018200dc073000a018c06b818f0036150c18a800500f218ec5ac4079800a018c06b818f008e006c2a18079062a18f45964079800a060c03180d70395018e002863d000a011c03c8b2100822c4403183cb0c762cd2031c00501ae063c03c804116222cec254801b000a150c210842719ad0106002807b0082035c039887f000a01f4023807b00aa035c0c7804100c61d5c5484063800a035c03d863b0082018c0c28a9880fb001403d80d700c6010403c8aeb06a22a4a020c04100f901ee002807b0c76001402a80d7031e01e40238b35164e04ac4f3407b800a18f40028079008e035c0c7805500f62cec596812b13d901ee002805501ae063c03d8083010e09d400b4087800a18d406b818f00f2278454589e88107270400280d7031e015403c812b1485))) (q (q (ReplayFast.packedGroup 5 0x2ba44028339076200741f94013810a507c32a809c80231764414882b100e20249e58d40801f000404f81990cce02744148655283d0026168809b0d6602c4162832d001e023c173805d001217646de93cd1c02076c1bc818307f600540fc4005802228a4527801300ba292402b80011482292c00c80050076060c51f8059002d00660008a41184631cc1e383cb094a03cc6898a3e8027063c009805d1491004e0088a29149e006400d801300ae292c35987a9002d006e00c800114820334079808d0cd205a451f4019800238b2009c39d012d00461aa8096801329241688094800b30a404b400394922d54a508094800300440058b69000601840118027000214341f085070cf600140058057002200a45ef40058006002400840038016008c01380010a1a0f8428380570022061c5b581c5005200ac14c89108003000401080110dbe006c02e83e100ae02a2000c011004210740118027119210941e983e100e6004c02b8003034604d400588850002006400f86590092005c04985a9089a0012010c0570046009c00880030a0a135400b8021030e04dc0058885000200a433d835d004a00ac8b6817b00ae000c02086ef10aa1fb40c7912d0af900ae039801300ba00445ef86568043008c013850509c60b0c010869f003601cc00980570022000c0058a83035e10bc01580e1070e34b41268385063900ae0118027035e10bc039801300ae000c02d80671cbe093402a84c901e5008601180270a0a005c27084e300ae000c20c8411080a00b407d87d701c6016c010805f01ee00f417880391709008654180210046009c001850509c2015c20280e300b610443eb80fb005a004c00b84470832138c00881a30056024c002c03d000900ae06980d900924742008c011014a009c02b807300061f5c55585cf119210ac8a482030b66038461c803d00a9004602e807300ae063c00b80c701d2031406685971b79001601c8ee322223d8488684550021000600280008053077c0004023810e000200fc3010001006e056800a801f00041788046801b018406180910181002e0238000800f001c3a88a28800f0b2400d4001801e02bc02b800f00a20004056800f003e17cc0528029000e26dc729933b062e36e434f869900e200aa003c029000207a401780ad001e02942168427082a099c00580071f96417c74f9061009a01541d684851d1601dc39881a300965294793845914621c9c39692670f461ef46f183cf106a147c6a34007801e007c0528001015a00bc0148427001610b413381e9001a3fdc7ee802300aa01dc3988bad0096529477780071e11003600f802f0052015400780a50002) (ReplayFast.packedGroup 3 0x37c4414870329860b44039882b10121bcc10d834f04fe008c02b8659002252846de92a306d24b543bd87b119f64362008c00104dd003e004818323ce46646f8400980ae003c04b809b001201f402e87650129002602e8183012a00040048097013e002c039809900ae026c33486b310524f3440387031c023b9c60d85fb06ba0274218807f0caa0042004c05d0012015c04d4009812a025c004800f80e60262004c60700121acc03d93cd1c02028c0078182802336f400880bb031d004601880ca801f000435993cd1c0236f42ec82d101620b2c03e809f05a60b14007848703024c140088013102618349e58d41118e)) (q (ReplayFast.packedGroup 2 0x4004805d001601cc02b8b5916aa0b44001836304722bc2000c073001e02e4004800100e6003c00385f306aa0034547801100ae02fa008c6692332306a000c0010192003e039800f016a03140c18001165a024458e83cb0606005a007c009030637c4379882904321c0ca61825f0b3e003c0c185db0012) (ReplayFast.packedGroup 0 0x403980048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42666 : (runProg 6 (evenMask 217) (s42666,get4 s42666 0) p42666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h55 h63 h64 h76 h80 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s42666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R (R Z7256 u28 28) u55 55),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z4975 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1797 100),Z5768,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2602 116),Z6580,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4058 u26 26) u90 90),(R (R Z7512 u28 28) u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨Z1077,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1077,Z1077⟩,⟨Z1977,Z6056,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6751,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4523 u109 109),Z7800,(R u71 Z364 71)⟩,⟨Z1373,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1373,Z1373⟩,⟨Z2177,Z6240,Z2177,Z2177⟩,⟨Z3323,Z6898,Z3323,Z3323⟩⟩,⟨⟨Z606,(R Z4817 u76 76),Z606,Z606⟩,⟨Z1584,Z5437,Z1584,Z1584⟩,⟨(R (R Z2320 u46 46) u61 61),Z6420,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,(R Z7068 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3806,(R Z7300 u80 80),(R u65 Z22 65)⟩,⟨(R Z885 u26 26),Z5039,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5817 u109 109),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2651,(R Z6628 u55 55),Z2651,Z2651⟩⟩,⟨⟨Z288,(R Z4221 u109 109),(R (R Z7578 u28 28) u88 88),Z288⟩,⟨(R Z1127 u94 94),(R (R Z5206 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6112 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R Z6785 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4654,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5373 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2212,(R Z6298 u80 80),Z2212,Z2212⟩,⟨Z3359,Z6928,Z3359,Z3359⟩⟩,⟨⟨(R Z651 u109 109),(R Z4865 u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5516,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u63 Z2418 63),Z6462,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3633,Z7092,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7407 u80 80),(R u1 Z38 1)⟩,⟨Z940,(R (R (R Z5078 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨Z1895,Z5976,Z1895,Z1895⟩,⟨Z2738,Z6674,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4285 u26 26) u90 90),Z7627,(R u7 Z311 7)⟩,⟨Z1184,(R (R Z5288 u109 109) u117 117),Z1184,Z1184⟩,⟨(R u100 Z2068 100),Z6152,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z3047 121),(R Z6832 u88 88),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4745 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1487,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1487,Z1487⟩,⟨Z2241,(R Z6340 u80 80),Z2241,Z2241⟩,⟨Z3417,Z6967,Z3417,Z3417⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),Z5601,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6500 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3675,(R Z7169 u55 55),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3978 u76 76) u84 84),(R (R Z7446 u28 28) u80 80),(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5107 u84 84) u109 109),Z1032,Z1032⟩,⟨Z1952,Z6010,Z1952,Z1952⟩,⟨(R Z2876 u127 127),Z6726,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4334,(R (R Z7740 u28 28) u55 55),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R (R Z5324 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z6196 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z6880 u55 55),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4781 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1555,(R (R Z5410 u26 26) u90 90),Z1555,Z1555⟩,⟨(R Z2268 u36 36),Z6382,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3475,(R Z7035 u55 55),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4943 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1753 100),Z5633,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2518 57),(R Z6542 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,Z7212,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3778,Z7269,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4987 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1846 100),Z5786,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2629,Z6588,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4122 u84 84),(R Z7519 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z5193 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6074,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z6757,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4554,Z7827,(R u1 Z389 1)⟩,⟨Z1377,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1377,Z1377⟩,⟨Z2186,(R Z6256 u28 28),Z2186,Z2186⟩,⟨Z3328,(R Z6907 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R Z4830 u76 76) u109 109),Z618,Z618⟩,⟨Z1600,(R Z5473 u109 109),Z1600,Z1600⟩,⟨(R u126 Z2390 126),Z6428,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,(R Z7074 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,Z7314,(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1862 100),(R (R Z5833 u109 109) u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2665,Z6638,Z2665,Z2665⟩⟩,⟨⟨Z292,(R (R Z4259 u26 26) u90 90),(R Z7589 u28 28),Z292⟩,⟨(R u7 Z1135 7),Z5233,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6120,Z2044,Z2044⟩,⟨Z3018,(R Z6790 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z447,Z4674,Z447,Z447⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5377 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2224,(R (R Z6308 u80 80) u88 88),Z2224,Z2224⟩,⟨Z3376,(R Z6938 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u30 Z655 30),(R Z4871 u76 76),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R Z5534 u109 109),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6470,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3642,Z7100,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7415 u80 80),(R u1 Z42 1)⟩,⟨Z958,(R (R (R Z5082 u26 26) u84 84) u90 90),Z958,Z958⟩,⟨(R Z1920 u117 117),Z5984,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6688 u55 55),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4290 u26 26) u90 90),(R (R Z7688 u28 28) u88 88),(R u7 Z317 7)⟩,⟨Z1193,(R Z5307 u117 117),Z1193,Z1193⟩,⟨Z2072,(R Z6166 u55 55),Z2072,Z2072⟩,⟨(R u121 Z3060 121),(R Z6843 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z500,(R (R Z4751 u76 76) u84 84),Z500,Z500⟩,⟨(R Z1497 u94 94),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2246,Z6354,Z2246,Z2246⟩,⟨Z3428,(R Z6987 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4917 u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R Z5617 u109 109),Z1720,Z1720⟩,⟨Z2482,(R Z6510 u88 88),Z2482,Z2482⟩,⟨Z3691,(R (R Z7191 u80 80) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R Z7450 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5141 u84 84),Z1044,Z1044⟩,⟨Z1959,Z6018,Z1959,Z1959⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6732,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z334,Z4358,(R (R Z7747 u28 28) u55 55),Z334⟩,⟨(R u121 Z1276 121),(R (R Z5330 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u109 109),Z6208,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3207 126),(R Z6886 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z550,(R (R (R Z4786 u26 26) u76 76) u90 90),Z550,Z550⟩,⟨(R u63 Z1562 63),Z5418,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u100 Z2273 100),Z6392,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3501,(R Z7042 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4947 u26 26) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1758,Z5644,Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z6550 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3732,Z7220,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,Z7283,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5793 u109 109),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2640 116),Z6604,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4137 u84 84),(R Z7528 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1093 30),(R (R Z5198 u26 26) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2010 71),Z6082,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z6763 u55 55),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4595,(R Z7847 u55 55),(R u1 Z405 1)⟩,⟨Z1384,(R (R Z5364 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2194,Z6270,Z2194,Z2194⟩,⟨Z3337,Z6913,Z3337,Z3337⟩⟩,⟨⟨Z625,(R Z4835 u76 76),Z625,Z625⟩,⟨(R Z1604 u127 127),Z5488,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2401,Z6436,Z2401,Z2401⟩,⟨Z3608,(R Z7079 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z7324,(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R (R Z5065 u84 84) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u116 Z2697 116),(R Z6652 u55 55),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z296,(R (R Z4271 u26 26) u90 90),(R Z7593 u28 28),Z296⟩,⟨(R u7 Z1146 7),(R Z5243 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,(R Z6130 u28 28),Z2054,Z2054⟩,⟨(R u57 Z3022 57),Z6799,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z462,(R Z4715 u117 117),Z462,Z462⟩,⟨(R u30 Z1450 30),(R (R (R Z5382 u26 26) u90 90) u109 109),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2232,(R Z6322 u80 80),Z2232,Z2232⟩,⟨Z3384,(R Z6942 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4877 u76 76) u109 109),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1672 1),Z5552,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u127 127),Z6480,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3649,(R Z7132 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R Z7420 u80 80),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,(R Z5992 u28 28),Z1924,Z1924⟩,⟨(R u126 Z2815 126),(R Z6700 u55 55),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z7709 u88 88),(R u71 Z321 71)⟩,⟨Z1200,(R (R Z5316 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2076,Z6178,Z2076,Z2076⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6857,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4765 u76 76) u84 84),Z518,Z518⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5400 u26 26) u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2254,(R Z6362 u28 28),Z2254,Z2254⟩,⟨Z3443,(R Z6996 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),Z4924,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),Z5622,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6518 u88 88),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3708,(R Z7197 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u76 76),(R Z7475 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5150 u84 84),Z1051,Z1051⟩,⟨Z1966,Z6030,Z1966,Z1966⟩,⟨(R u116 Z2910 116),(R Z6737 u88 88),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4392 u109 109),(R Z7756 u28 28),(R u7 Z338 7)⟩,⟨Z1341,(R (R Z5334 u26 26) u90 90),Z1341,Z1341⟩,⟨(R (R Z2157 u46 46) u58 58),Z6216,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6890 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z557,Z557⟩,⟨(R u63 Z1568 63),Z5424,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2280,Z6404,Z2280,Z2280⟩,⟨Z3515,Z7050,Z3515,Z3515⟩⟩,⟨⟨Z777,Z4955,Z777,Z777⟩,⟨Z1782,Z5736,Z1782,Z1782⟩,⟨(R Z2556 u117 117),(R Z6560 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3738,(R Z7241 u88 88),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R Z7293 u80 80),(R u1 Z18 1)⟩,⟨Z864,Z5022,Z864,Z864⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5799,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2645 116),Z6614,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z269,(R (R Z4189 u26 26) u90 90),Z7557,Z269⟩,⟨Z1121,(R (R Z5202 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R Z6100 u55 55),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),(R Z6779 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4623 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5368 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2200,Z6284,Z2200,Z2200⟩,⟨Z3352,Z6924,Z3352,Z3352⟩⟩,⟨⟨Z646,(R Z4859 u76 76),Z646,Z646⟩,⟨(R u30 Z1609 30),Z5510,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2405,(R Z6448 u55 55),Z2405,Z2405⟩,⟨Z3613,Z7088,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R (R Z7400 u80 80) u88 88),(R u65 Z34 65)⟩,⟨Z924,(R (R (R Z5073 u26 26) u84 84) u90 90),Z924,Z924⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6660,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4279 u26 26) u90 90),Z7609,(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5277 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z6142,Z2059,Z2059⟩,⟨(R u57 Z3032 57),Z6811,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1458,(R (R (R Z5386 u26 26) u90 90) u117 117),Z1458,Z1458⟩,⟨Z2237,(R Z6332 u80 80),Z2237,Z2237⟩,⟨Z3390,Z6954,Z3390,Z3390⟩⟩,⟨⟨Z687,(R Z4886 u76 76),Z687,Z687⟩,⟨(R u65 Z1695 65),(R Z5563 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,(R Z6492 u55 55),Z2461,Z2461⟩,⟨Z3665,Z7147,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R (R Z7440 u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z976,(R (R Z5094 u84 84) u109 109),Z976,Z976⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R (R Z2872 u117 117) u127 127),Z6717,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4306 u26 26) u90 90),(R (R Z7729 u55 55) u88 88),(R u71 Z326 71)⟩,⟨Z1206,(R (R Z5320 u26 26) u90 90),Z1206,Z1206⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3106 116),Z6866,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z538,(R Z4774 u76 76),Z538,Z538⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5405 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2263 u36 36),Z6374,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3469,Z7023,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4938 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5627 u109 109),Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R (R Z6532 u55 55) u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z7202,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4034 u76 76) u117 117),(R (R Z7487 u55 55) u80 80),Z162⟩,⟨(R Z1073 u117 117),(R Z5158 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1973,(R Z6044 u80 80),Z1973,Z1973⟩,⟨(R u57 Z2940 57),Z6745,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4439 u109 109),(R (R Z7762 u28 28) u55 55),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R (R Z5338 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2167,Z6224,Z2167,Z2167⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1574,Z5433,Z1574,Z1574⟩,⟨Z2310,(R Z6412 u28 28),Z2310,Z2310⟩,⟨Z3522,Z7060,Z3522,Z3522⟩⟩,⟨⟨Z783,Z4960,Z783,Z783⟩,⟨(R Z1790 u36 36),Z5756,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6572,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3758,(R Z7251 u28 28),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7266,(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z4983 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1799 100),Z5771,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2605,Z6582,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4059 u26 26) u90 90),(R Z7515 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5172 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1981 7),(R Z6058 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z6753 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4527,Z7808,(R u71 Z367 71)⟩,⟨Z1374,(R (R Z5345 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2180,Z6244,Z2180,Z2180⟩,⟨Z3324,(R Z6900 u55 55),Z3324,Z3324⟩⟩,⟨⟨Z609,(R (R Z4822 u76 76) u117 117),Z609,Z609⟩,⟨Z1585,(R Z5439 u117 117),Z1585,Z1585⟩,⟨(R Z2321 u61 61),Z6422,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3548,(R Z7069 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3808,(R Z7302 u80 80),(R u65 Z23 65)⟩,⟨Z887,Z5040,Z887,Z887⟩,⟨(R u100 Z1859 100),(R Z5818 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2656,Z6632,Z2656,Z2656⟩⟩,⟨⟨Z289,(R Z4224 u109 109),(R Z7581 u88 88),Z289⟩,⟨(R (R Z1128 u88 88) u94 94),Z5222,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2024,Z6114,Z2024,Z2024⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6787 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4659 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5374 u26 26) u90 90) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2219,(R Z6300 u80 80),Z2219,Z2219⟩,⟨Z3372,(R Z6932 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4866 u76 76),Z652,Z652⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5517 u117 117),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2423,Z6464,Z2423,Z2423⟩,⟨Z3635,(R Z7096 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7408 u80 80),(R u1 Z39 1)⟩,⟨Z941,(R (R (R Z5079 u26 26) u84 84) u90 90),Z941,Z941⟩,⟨Z1897,Z5978,Z1897,Z1897⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6678,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4286 u26 26) u90 90),(R Z7629 u55 55),(R u7 Z314 7)⟩,⟨Z1187,(R Z5290 u109 109),Z1187,Z1187⟩,⟨(R u100 Z2069 100),Z6154,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z3048 121),(R Z6835 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4746 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1490,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1490,Z1490⟩,⟨Z2242,(R (R Z6348 u55 55) u80 80),Z2242,Z2242⟩,⟨Z3422,Z6968,Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),(R Z4907 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),Z5608,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6502 u88 88),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3677,Z7175,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z3985 u26 26) u76 76) u90 90),(R (R Z7447 u28 28) u80 80),Z87⟩,⟨Z1034,(R Z5118 u84 84),Z1034,Z1034⟩,⟨Z1953,Z6012,Z1953,Z1953⟩,⟨(R (R Z2877 u117 117) u127 127),Z6727,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4342,(R Z7742 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),(R (R Z5325 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2119 121),Z6200,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),(R Z6882 u55 55),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z545,(R Z4782 u76 76),Z545,Z545⟩,⟨(R u63 Z1557 63),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2269,Z6384,Z2269,Z2269⟩,⟨Z3489,(R Z7038 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1754 100),Z5635,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2521 57),(R Z6544 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3726,(R Z7216 u88 88),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R Z7271 u55 55),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),Z4988,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5790 u109 109),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2633,Z6592,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4123 u84 84),(R Z7522 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1084 30),(R (R Z5194 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1992 7),Z6076,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6759,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4570,Z7837,(R u1 Z392 1)⟩,⟨Z1378,(R (R Z5349 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨Z3331,Z6909,Z3331,Z3331⟩⟩,⟨⟨Z620,(R Z4832 u76 76),Z620,Z620⟩,⟨(R Z1601 u127 127),Z5474,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2391 126),Z6430,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,(R Z7075 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,Z7315,(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5059 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5954,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2693 116),Z6642,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z293,(R (R Z4261 u26 26) u90 90),(R Z7590 u28 28),Z293⟩,⟨(R u7 Z1137 7),Z5238,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2046,Z6124,Z2046,Z2046⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6792 u55 55) u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z453,Z4683,Z453,Z453⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2225,(R (R Z6312 u28 28) u80 80),Z2225,Z2225⟩,⟨Z3378,(R Z6939 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z657,(R Z4873 u76 76),Z657,Z657⟩,⟨Z1659,(R Z5538 u117 117),Z1659,Z1659⟩,⟨(R Z2449 u109 109),Z6472,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3644,Z7102,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7417 u80 80),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5986 u88 88),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2809 126),Z6690,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4291 u26 26) u90 90),(R (R Z7692 u28 28) u88 88),(R u71 Z318 71)⟩,⟨Z1195,(R Z5308 u117 117),Z1195,Z1195⟩,⟨(R u100 Z2073 100),(R Z6168 u55 55),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z3069 u127 127),(R Z6844 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z503,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z503,Z503⟩,⟨(R Z1498 u94 94),(R (R Z5397 u26 26) u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2248,Z6356,Z2248,Z2248⟩,⟨Z3430,(R Z6989 u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4921 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z5618,Z1729,Z1729⟩,⟨Z2485,(R Z6512 u88 88),Z2485,Z2485⟩,⟨Z3692,(R (R Z7192 u28 28) u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3990 u76 76),(R (R (R Z7452 u28 28) u55 55) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z5142 u84 84),Z1046,Z1046⟩,⟨Z1960,Z6020,Z1960,Z1960⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z6733 u80 80),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4359,(R Z7751 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R Z5331 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z6210,Z2136,Z2136⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6887,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z551,(R (R (R Z4788 u26 26) u76 76) u90 90),Z551,Z551⟩,⟨(R u63 Z1563 63),Z5420,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2274,(R Z6398 u55 55),Z2274,Z2274⟩,⟨Z3503,(R Z7043 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z770,(R (R (R Z4948 u26 26) u90 90) u117 117),Z770,Z770⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R Z6554 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,Z7222,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z7287,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5012,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1851 100),(R Z5794 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2642 116),Z6606,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z247,(R Z4150 u84 84),Z7542,Z247⟩,⟨Z1108,(R (R Z5199 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6084,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R Z6764 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4602,(R Z7850 u55 55),(R u65 Z415 65)⟩,⟨Z1388,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1388,Z1388⟩,⟨Z2196,Z6272,Z2196,Z2196⟩,⟨Z3339,Z6914,Z3339,Z3339⟩⟩,⟨⟨Z626,(R Z4836 u76 76),Z626,Z626⟩,⟨(R Z1605 u127 127),Z5489,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2402,Z6438,Z2402,Z2402⟩,⟨Z3609,Z7082,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z7328,(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5066 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1873,Z5962,Z1873,Z1873⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6654,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z297,(R (R Z4274 u26 26) u90 90),(R Z7594 u28 28),Z297⟩,⟨(R u71 Z1167 71),Z5268,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u36 36),Z6134,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6802,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4716 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u30 Z1452 30),(R (R Z5383 u26 26) u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2233,(R Z6324 u80 80),Z2233,Z2233⟩,⟨Z3385,(R Z6943 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4881 u76 76) u109 109),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1689 65),(R Z5559 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6482,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3651,(R Z7133 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R (R Z7422 u55 55) u80 80),(R u65 Z64 65)⟩,⟨Z969,(R Z5088 u84 84),Z969,Z969⟩,⟨Z1925,Z5994,Z1925,Z1925⟩,⟨(R u126 Z2816 126),(R Z6708 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7715 u88 88),(R u71 Z322 71)⟩,⟨Z1201,(R (R Z5317 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2080,Z6180,Z2080,Z2080⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6858,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4768 u26 26) u76 76) u90 90),Z519,Z519⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5401 u26 26) u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2255,Z6366,Z2255,Z2255⟩,⟨Z3445,Z7003,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),Z4928,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1740 100),Z5623,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6522 u88 88),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3710,(R Z7198 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4018 u76 76) u109 109),(R Z7476 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z5152 u84 84),Z1054,Z1054⟩,⟨Z1969,Z6032,Z1969,Z1969⟩,⟨(R u116 Z2916 116),(R Z6738 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4408 u117 117),(R (R Z7758 u28 28) u55 55),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5335 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),Z6218,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z6891 u28 28),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z559,(R (R (R Z4792 u26 26) u76 76) u90 90),Z559,Z559⟩,⟨(R u63 Z1569 63),(R Z5427 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u100 Z2282 100),(R Z6406 u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3517,Z7054,Z3517,Z3517⟩⟩,⟨⟨Z779,Z4956,Z779,Z779⟩,⟨(R Z1787 u36 36),(R Z5748 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2560,(R (R Z6566 u28 28) u55 55),Z2560,Z2560⟩,⟨Z3739,(R Z7244 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R Z7294 u80 80),(R u65 Z19 65)⟩,⟨Z868,(R Z5034 u109 109),Z868,Z868⟩,⟨(R u100 Z1855 100),Z5800,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 Z2646 116),Z6618,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z270,(R (R Z4190 u26 26) u90 90),Z7561,Z270⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5203 u26 26) u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2019 71),Z6102,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z6780 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4635 u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1392,Z1392⟩,⟨Z2204,(R Z6292 u55 55),Z2204,Z2204⟩,⟨Z3353,Z6925,Z3353,Z3353⟩⟩,⟨⟨(R Z647 u109 109),(R Z4861 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1614,Z5512,Z1614,Z1614⟩,⟨(R u63 Z2407 63),(R Z6450 u88 88),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3619,Z7089,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R (R Z7401 u28 28) u80 80),Z35⟩,⟨Z926,(R (R (R Z5074 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨Z1888,(R Z5970 u80 80),Z1888,Z1888⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6664,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4282 u26 26) u90 90) u109 109),Z7623,(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2061 100),Z6144,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3033 57),Z6814,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4736 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R (R Z5387 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2238,(R Z6334 u80 80),Z2238,Z2238⟩,⟨Z3412,Z6955,Z3412,Z3412⟩⟩,⟨⟨Z696,(R Z4887 u76 76),Z696,Z696⟩,⟨(R u65 Z1698 65),(R Z5564 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R (R Z6494 u28 28) u88 88),Z2463,Z2463⟩,⟨Z3666,Z7158,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R (R Z7441 u80 80) u88 88),(R u65 Z68 65)⟩,⟨Z982,(R Z5097 u84 84),Z982,Z982⟩,⟨(R (R Z1948 u46 46) u54 54),Z6004,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6721 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4307 u26 26) u90 90),(R (R Z7731 u55 55) u88 88),(R u71 Z327 71)⟩,⟨Z1207,(R (R Z5321 u26 26) u90 90),Z1207,Z1207⟩,⟨(R u57 Z2095 57),(R Z6190 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3117 116),Z6869,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4775 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R (R Z5406 u26 26) u90 90),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R Z2264 u36 36),Z6376,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3470,Z7024,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4939 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1749 100),(R (R Z5628 u109 109) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),(R Z6534 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,(R Z7204 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4036 u76 76) u117 117),(R Z7491 u28 28),(R Z163 u36 36)⟩,⟨(R Z1074 u117 117),(R Z5162 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1974,Z6048,Z1974,Z1974⟩,⟨(R u57 Z2941 57),Z6748,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4443,(R Z7763 u28 28),(R u7 Z343 7)⟩,⟨(R Z1366 u28 28),(R (R Z5341 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2169,(R Z6232 u55 55),Z2169,Z2169⟩,⟨Z3320,Z6895,Z3320,Z3320⟩⟩,⟨⟨Z599,(R (R (R Z4796 u26 26) u76 76) u90 90),Z599,Z599⟩,⟨Z1580,Z5434,Z1580,Z1580⟩,⟨(R (R Z2316 u46 46) u61 61),Z6414,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,Z7061,Z3524,Z3524⟩⟩,⟨⟨Z811,Z4966,Z811,Z811⟩,⟨Z1791,Z5758,Z1791,Z1791⟩,⟨(R u116 Z2587 116),Z6574,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3759,(R Z7252 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,Z7267,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4985,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5772,Z1817,Z1817⟩,⟨Z2611,Z6584,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4069,(R Z7517 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5176 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6060 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),(R Z6754 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4531,Z7812,(R (R Z386 u80 80) u88 88)⟩,⟨Z1375,(R (R Z5346 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2183,Z6248,Z2183,Z2183⟩,⟨Z3325,(R Z6902 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z612,(R Z4828 u76 76),Z612,Z612⟩,⟨Z1590,Z5441,Z1590,Z1590⟩,⟨(R u126 Z2386 126),Z6424,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,(R (R Z7071 u80 80) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7303 u80 80),(R u65 Z24 65)⟩,⟨Z897,Z5045,Z897,Z897⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5820 u109 109),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2657,Z6634,Z2657,Z2657⟩⟩,⟨⟨Z290,(R (R Z4254 u26 26) u90 90),(R Z7584 u88 88),Z290⟩,⟨Z1129,(R Z5227 u109 109),Z1129,Z1129⟩,⟨Z2030,Z6116,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6788 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,Z4663,Z436,Z436⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5375 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2220,(R Z6304 u80 80),Z2220,Z2220⟩,⟨Z3373,(R Z6933 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z653,(R (R Z4868 u76 76) u109 109),Z653,Z653⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5518,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2432,Z6466,Z2432,Z2432⟩,⟨Z3637,(R Z7097 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R (R Z7412 u80 80) u88 88),(R u1 Z40 1)⟩,⟨Z942,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z942,Z942⟩,⟨Z1898,Z5980,Z1898,Z1898⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6680,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4287 u26 26) u90 90),(R Z7631 u55 55),(R u7 Z315 7)⟩,⟨Z1189,Z5304,Z1189,Z1189⟩,⟨Z2070,Z6158,Z2070,Z2070⟩,⟨(R u121 Z3058 121),(R Z6839 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4748 u76 76),Z493,Z493⟩,⟨(R Z1495 u94 94),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2243,Z6350,Z2243,Z2243⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4908 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1706,Z5610,Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6506 u88 88),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3689,(R Z7188 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R (R Z5119 u84 84) u109 109),Z1038,Z1038⟩,⟨Z1954,Z6014,Z1954,Z1954⟩,⟨Z2878,Z6728,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),Z4343,(R Z7743 u28 28),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),(R (R Z5327 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2123 121),Z6202,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),Z6884,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z547,(R (R (R Z4784 u26 26) u76 76) u90 90),Z547,Z547⟩,⟨Z1558,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1558,Z1558⟩,⟨(R u100 Z2270 100),Z6386,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3495,Z7039,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4945 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z5636,Z1755,Z1755⟩,⟨(R u57 Z2522 57),(R Z6546 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3727,(R Z7217 u28 28),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,Z7278,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4989,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1848 100),(R Z5791 u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6600 u55 55),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4124 u84 84),(R Z7526 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1087 30),(R (R Z5195 u26 26) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1995 7),Z6078,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),Z6760,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4575 u117 117),(R Z7841 u55 55),(R u1 Z398 1)⟩,⟨Z1379,(R (R Z5350 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2188,Z6264,Z2188,Z2188⟩,⟨Z3333,Z6911,Z3333,Z3333⟩⟩,⟨⟨Z621,(R Z4833 u76 76),Z621,Z621⟩,⟨(R Z1602 u127 127),Z5476,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2393 126),Z6432,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,(R Z7077 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,Z7316,(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R Z5063 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5956,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2694 116),Z6644,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z294,(R (R Z4263 u26 26) u90 90),(R Z7591 u28 28),Z294⟩,⟨(R u7 Z1141 7),(R Z5239 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u36 36),(R Z6126 u88 88),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3020 57),(R Z6796 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z458,(R Z4711 u117 117),Z458,Z458⟩,⟨Z1447,(R (R Z5379 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2226,(R Z6316 u80 80),Z2226,Z2226⟩,⟨Z3380,(R Z6940 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u30 Z658 30),(R Z4874 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1663 1),Z5542,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6476,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3645,Z7103,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7418 u80 80),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5988 u88 88),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2812 126),Z6692,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4294 u26 26) u90 90),(R (R Z7694 u28 28) u88 88),(R u71 Z319 71)⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨(R u100 Z2074 100),Z6172,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3071,(R Z6845 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z514,(R (R Z4755 u76 76) u84 84),Z514,Z514⟩,⟨Z1499,(R (R Z5398 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2249,(R Z6358 u88 88),Z2249,Z2249⟩,⟨Z3437,(R Z6993 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z713 7),Z4922,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,Z5619,Z1732,Z1732⟩,⟨(R Z2501 u128 128),(R Z6514 u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3696,(R Z7194 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3997 u76 76),(R Z7464 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R Z5146 u84 84),Z1047,Z1047⟩,⟨Z1963,(R Z6026 u55 55),Z1963,Z1963⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6734,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4371,(R (R Z7753 u28 28) u55 55),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,Z6212,Z2140,Z2140⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6888,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z553,(R (R (R Z4789 u26 26) u76 76) u90 90),Z553,Z553⟩,⟨Z1564,Z5422,Z1564,Z1564⟩,⟨(R u100 Z2276 100),(R Z6400 u55 55),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3505,Z7048,Z3505,Z3505⟩⟩,⟨⟨Z771,(R (R Z4949 u26 26) u90 90),Z771,Z771⟩,⟨Z1765,(R Z5717 u109 109),Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z6556 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z7223,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R Z7289 u55 55),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5013 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5796,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2643 116),Z6610,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z267,(R Z4154 u84 84),Z7543,Z267⟩,⟨Z1109,(R (R (R Z5200 u26 26) u90 90) u109 109),Z1109,Z1109⟩,⟨(R u71 Z2013 71),Z6092,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6765,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4607 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5366 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2197,Z6276,Z2197,Z2197⟩,⟨Z3341,Z6918,Z3341,Z3341⟩⟩,⟨⟨Z628,(R Z4854 u76 76),Z628,Z628⟩,⟨Z1606,(R Z5495 u117 117),Z1606,Z1606⟩,⟨Z2403,Z6440,Z2403,Z2403⟩,⟨Z3610,(R Z7084 u88 88),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R Z7357 u28 28),(R u65 Z32 65)⟩,⟨Z917,(R (R Z5069 u84 84) u117 117),Z917,Z917⟩,⟨Z1874,Z5964,Z1874,Z1874⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6656,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z298,(R (R Z4275 u26 26) u90 90),(R (R Z7596 u28 28) u55 55),Z298⟩,⟨(R u71 Z1169 71),Z5270,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2056 u36 36),Z6136,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6803,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z473,(R (R Z4733 u76 76) u84 84),Z473,Z473⟩,⟨(R u30 Z1453 30),(R (R Z5384 u26 26) u90 90),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2234,(R Z6328 u80 80),Z2234,Z2234⟩,⟨Z3386,Z6951,Z3386,Z3386⟩⟩,⟨⟨Z683,(R Z4883 u76 76),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5561 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6484,Z2454,Z2454⟩,⟨Z3661,(R (R Z7136 u28 28) u55 55),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R Z7431 u80 80),(R u65 Z65 65)⟩,⟨Z971,(R Z5089 u84 84),Z971,Z971⟩,⟨Z1928,Z5996,Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z6713,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4302 u26 26) u90 90),(R Z7724 u88 88),(R u71 Z324 71)⟩,⟨Z1203,(R (R Z5318 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6860,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z531,(R Z4770 u76 76),Z531,Z531⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5403 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2258,Z6368,Z2258,Z2258⟩,⟨Z3446,Z7019,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R Z4929 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1741 100),(R Z5625 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6524 u88 88),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3712,(R Z7199 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,(R Z4026 u76 76),(R Z7483 u80 80),Z141⟩,⟨Z1070,(R Z5155 u84 84),Z1070,Z1070⟩,⟨Z1971,Z6036,Z1971,Z1971⟩,⟨(R (R Z2928 u88 88) u128 128),Z6743,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4411,(R Z7759 u28 28),(R u7 Z340 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6220,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨Z561,(R (R (R Z4793 u26 26) u76 76) u90 90),Z561,Z561⟩,⟨(R u63 Z1571 63),Z5429,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u100 Z2285 100),(R Z6408 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3519,Z7055,Z3519,Z3519⟩⟩,⟨⟨Z780,Z4957,Z780,Z780⟩,⟨(R Z1788 u36 36),Z5750,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6568 u28 28) u55 55),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3754,(R Z7245 u88 88),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R (R Z7297 u28 28) u80 80),(R u65 Z20 65)⟩,⟨Z877,Z5036,Z877,Z877⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5809,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2648 116),Z6620,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z271,(R (R Z4191 u26 26) u90 90),(R Z7563 u55 55),Z271⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R Z5204 u26 26) u90 90) u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u71 Z2021 71),Z6104,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R (R Z6782 u80 80) u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4639 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R Z5370 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2206,(R Z6294 u80 80),Z2206,Z2206⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u109 109),(R Z4862 u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u30 Z1620 30),(R Z5513 u109 109),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u63 Z2413 63),(R Z6452 u88 88),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3620,Z7090,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R Z7403 u80 80),(R u1 Z36 1)⟩,⟨Z935,(R (R (R Z5075 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨Z1893,(R Z5972 u80 80),Z1893,Z1893⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6670 u55 55),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4283 u26 26) u90 90) u109 109),Z7624,(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z5282,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2062 100),Z6148,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3034 57),Z6826,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4741 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1484,(R (R Z5388 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2239,(R Z6336 u80 80),Z2239,Z2239⟩,⟨Z3413,Z6956,Z3413,Z3413⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4899 u76 76) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1700 65),(R Z5581 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R (R Z6496 u28 28) u88 88),Z2472,Z2472⟩,⟨Z3670,Z7163,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R (R Z7444 u28 28) u80 80),(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5098 u84 84) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6006,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6723,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4319,(R Z7736 u28 28),(R u71 Z328 71)⟩,⟨Z1208,(R (R Z5322 u26 26) u90 90),Z1208,Z1208⟩,⟨(R u57 Z2102 57),(R Z6192 u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3120 u128 128),Z6875,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4776 u76 76) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1553,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1553,Z1553⟩,⟨(R Z2266 u36 36),Z6378,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3471,(R Z7026 u55 55),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4941 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1750 100),(R Z5629 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2515 57),(R Z6536 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3719,(R Z7205 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4038 u76 76),Z7494,(R Z164 u36 36)⟩,⟨(R Z1075 u117 117),(R Z5163 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1975,Z6050,Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z6749 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4445,(R (R Z7765 u28 28) u55 55),(R u7 Z344 7)⟩,⟨Z1369,(R (R Z5342 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2171,(R Z6236 u80 80),Z2171,Z2171⟩,⟨Z3321,Z6896,Z3321,Z3321⟩⟩,⟨⟨Z603,(R (R (R Z4797 u26 26) u76 76) u90 90),Z603,Z603⟩,⟨Z1581,(R Z5435 u109 109),Z1581,Z1581⟩,⟨(R (R Z2318 u46 46) u61 61),Z6416,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z7063,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z4968,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1794 100),Z5759,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2590 116),Z6576,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3760,(R Z7253 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z7268,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4986,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1845 100),(R Z5784 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2613,Z6586,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4121 u84 84),(R Z7518 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1081 30),(R (R Z5179 u84 84) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1986 7),Z6068,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6756,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,(R Z4539 u117 117),(R Z7822 u55 55),Z387⟩,⟨Z1376,(R (R Z5347 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2185,(R Z6252 u88 88),Z2185,Z2185⟩,⟨Z3326,Z6904,Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z4829 u76 76),Z615,Z615⟩,⟨Z1591,Z5462,Z1591,Z1591⟩,⟨(R u126 Z2388 126),Z6426,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3551,(R (R Z7072 u28 28) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3826,Z7312,(R u65 Z25 65)⟩,⟨Z909,(R Z5052 u117 117),Z909,Z909⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5821 u109 109),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2658,Z6636,Z2658,Z2658⟩⟩,⟨⟨Z291,(R (R Z4258 u26 26) u90 90),(R Z7588 u28 28),Z291⟩,⟨(R u7 Z1132 7),(R Z5231 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,Z6118,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6789 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4667,Z440,Z440⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5376 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2222,(R (R Z6306 u80 80) u88 88),Z2222,Z2222⟩,⟨Z3375,(R (R Z6936 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z654,(R Z4869 u76 76),Z654,Z654⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z5519,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2434,Z6468,Z2434,Z2434⟩,⟨Z3641,Z7099,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R (R Z7413 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z943,(R (R (R Z5081 u26 26) u84 84) u90 90),Z943,Z943⟩,⟨(R Z1919 u109 109),Z5982,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6686 u55 55),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4288 u26 26) u90 90),Z7679,(R u7 Z316 7)⟩,⟨Z1191,Z5305,Z1191,Z1191⟩,⟨Z2071,Z6160,Z2071,Z2071⟩,⟨(R u121 Z3059 121),(R Z6840 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z497,(R Z4749 u76 76),Z497,Z497⟩,⟨(R Z1496 u94 94),(R (R (R Z5394 u26 26) u90 90) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2245,Z6352,Z2245,Z2245⟩,⟨Z3427,(R Z6986 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z4914 u84 84),Z705,Z705⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨Z2481,(R Z6508 u88 88),Z2481,Z2481⟩,⟨Z3690,(R Z7189 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3987 u26 26) u76 76) u90 90),(R (R Z7449 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R Z5120 u84 84),Z1041,Z1041⟩,⟨Z1957,Z6016,Z1957,Z1957⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6731,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4346,(R Z7745 u28 28),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),(R (R Z5329 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3205 126),Z6885,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z548,(R (R (R Z4785 u26 26) u76 76) u90 90),Z548,Z548⟩,⟨(R u63 Z1560 63),(R (R Z5415 u26 26) u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2271,Z6390,Z2271,Z2271⟩,⟨Z3498,Z7040,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4946 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,Z5640,Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R Z6548 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,Z7219,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,Z7279,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z5007,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1849 100),(R (R Z5792 u109 109) u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6602,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7527 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5197 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z6080,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6761,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4590 u109 109),Z7843,(R u1 Z404 1)⟩,⟨Z1381,(R (R Z5363 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2189,Z6268,Z2189,Z2189⟩,⟨Z3335,Z6912,Z3335,Z3335⟩⟩,⟨⟨Z623,(R (R Z4834 u76 76) u117 117),Z623,Z623⟩,⟨(R Z1603 u127 127),Z5479,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2394 126),Z6434,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3603,(R Z7078 u80 80),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7322 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5064 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1866 100),Z5958,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6650 u55 55),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z295,(R (R Z4269 u26 26) u90 90),(R Z7592 u28 28),Z295⟩,⟨(R u7 Z1143 7),Z5242,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u36 36),(R Z6128 u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3021 57),Z6798,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4714 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u30 Z1449 30),(R (R Z5380 u26 26) u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2228,(R Z6318 u80 80),Z2228,Z2228⟩,⟨Z3382,(R Z6941 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z663,(R (R Z4876 u76 76) u109 109),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5551 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6478,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3647,(R Z7106 u55 55),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R Z7419 u80 80),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5990 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2813 126),(R Z6698 u55 55),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4295 u26 26) u90 90),(R (R (R Z7696 u28 28) u55 55) u88 88),(R u71 Z320 71)⟩,⟨Z1199,(R (R Z5314 u26 26) u90 90),Z1199,Z1199⟩,⟨(R u100 Z2075 100),(R Z6176 u80 80),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6847 u28 28) u55 55),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4761 u76 76) u84 84),Z515,Z515⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2252,(R Z6360 u88 88),Z2252,Z2252⟩,⟨Z3441,(R Z6995 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),Z4923,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u36 36),Z5620,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6516 u88 88),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3707,(R Z7195 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3999 u76 76),(R (R Z7467 u55 55) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5148 u84 84),Z1049,Z1049⟩,⟨Z1965,(R Z6028 u55 55),Z1965,Z1965⟩,⟨(R u116 Z2905 116),Z6735,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4390 u109 109),(R Z7754 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R Z5333 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z6214,Z2151,Z2151⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6889,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,(R (R (R Z4790 u26 26) u76 76) u90 90),Z555,Z555⟩,⟨(R u63 Z1566 63),(R Z5423 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u100 Z2279 100),Z6402,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3506,Z7049,Z3506,Z3506⟩⟩,⟨⟨Z774,(R (R Z4950 u26 26) u90 90),Z774,Z774⟩,⟨Z1779,Z5723,Z1779,Z1779⟩,⟨(R u121 Z2548 121),(R Z6558 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z7234,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R Z7291 u55 55),(R u1 Z17 1)⟩,⟨Z859,(R Z5021 u109 109),Z859,Z859⟩,⟨(R u100 Z1853 100),Z5797,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2644 116),Z6612,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z268,(R Z4162 u84 84),Z7554,Z268⟩,⟨Z1112,(R (R Z5201 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u71 Z2016 71),(R Z6098 u55 55),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),Z6771,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4611,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R (R Z5367 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2198,Z6280,Z2198,Z2198⟩,⟨Z3351,(R Z6922 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z631,(R Z4857 u76 76),Z631,Z631⟩,⟨(R u30 Z1608 30),Z5501,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u63 Z2404 63),(R Z6446 u55 55),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3611,Z7087,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R Z7398 u80 80),(R u65 Z33 65)⟩,⟨Z921,(R Z5071 u84 84),Z921,Z921⟩,⟨Z1879,Z5966,Z1879,Z1879⟩,⟨(R u116 Z2703 116),Z6658,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4278 u26 26) u90 90),Z7608,(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2057 100),Z6138,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z484,(R Z4734 u76 76),Z484,Z484⟩,⟨(R u30 Z1455 30),(R (R Z5385 u26 26) u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2236,(R Z6330 u80 80),Z2236,Z2236⟩,⟨Z3388,Z6953,Z3388,Z3388⟩⟩,⟨⟨Z685,(R Z4884 u76 76),Z685,Z685⟩,⟨(R u65 Z1694 65),(R (R Z5562 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z6490 u55 55),Z2459,Z2459⟩,⟨Z3663,Z7146,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R (R (R Z7434 u28 28) u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z973,(R Z5091 u84 84),Z973,Z973⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R Z2821 u117 117),(R Z6716 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4303 u26 26) u90 90),(R Z7727 u88 88),(R u71 Z325 71)⟩,⟨Z1205,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z6184,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3105 116),(R Z6862 u55 55),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z535,(R Z4771 u76 76),Z535,Z535⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2261,Z6370,Z2261,Z2261⟩,⟨Z3447,Z7022,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4937 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z5626 u109 109),Z1743,Z1743⟩,⟨Z2507,(R (R Z6530 u55 55) u88 88),Z2507,Z2507⟩,⟨Z3713,(R (R Z7201 u55 55) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z155,(R Z4030 u76 76),(R (R Z7485 u55 55) u80 80),Z155⟩,⟨(R Z1072 u117 117),(R (R Z5157 u84 84) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1972,Z6040,Z1972,Z1972⟩,⟨(R u57 Z2939 57),Z6744,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4437 u109 109),(R Z7760 u28 28),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R (R Z5337 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2166,Z6222,Z2166,Z2166⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨Z564,(R (R (R Z4794 u26 26) u76 76) u90 90),Z564,Z564⟩,⟨(R u63 Z1572 63),Z5432,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2291 u76 76),(R Z6410 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3521,(R Z7058 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z782,Z4959,Z782,Z782⟩,⟨(R Z1789 u36 36),Z5754,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6570,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3756,(R Z7249 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R Z7299 u80 80),(R u65 Z21 65)⟩,⟨Z880,Z5037,Z880,Z880⟩,⟨(R u100 Z1857 100),(R Z5812 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2649 116),(R Z6626 u55 55),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z287,Z4200,(R Z7568 u28 28),Z287⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5205 u26 26) u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u71 Z2022 71),Z6108,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4643 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,(R (R Z5371 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2207,(R Z6296 u80 80),Z2207,Z2207⟩,⟨Z3357,Z6927,Z3357,Z3357⟩⟩,⟨⟨(R Z650 u109 109),(R Z4863 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5514,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2415 63),Z6460,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3632,Z7091,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7406 u80 80),(R u1 Z37 1)⟩,⟨Z938,(R (R (R Z5077 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨Z1894,Z5974,Z1894,Z1894⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6672 u55 55),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z7626 u55 55),(R u7 Z310 7)⟩,⟨(R Z1177 u88 88),Z5283,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2067 100),Z6150,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3046 121),(R (R Z6829 u28 28) u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4744 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1485,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1485,Z1485⟩,⟨Z2240,(R Z6338 u80 80),Z2240,Z2240⟩,⟨Z3415,(R Z6961 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4904 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R Z5600 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6498 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3671,Z7167,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3903 u84 84),(R (R Z7445 u28 28) u80 80),(R u65 Z70 65)⟩,⟨Z1023,(R Z5102 u84 84),Z1023,Z1023⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨(R (R Z2875 u117 117) u127 127),Z6725,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4330,(R Z7738 u28 28),(R u71 Z329 71)⟩,⟨Z1235,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R Z6194 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6878,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4777 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1554,(R (R Z5409 u26 26) u90 90),Z1554,Z1554⟩,⟨(R Z2267 u36 36),Z6380,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3472,Z7031,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4942 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1752 100),Z5632,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2516 57),(R Z6538 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3722,Z7211,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4042 u76 76),Z7497,(R Z166 u36 36)⟩,⟨Z1076,(R (R Z5166 u84 84) u109 109),Z1076,Z1076⟩,⟨Z1976,Z6052,Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z6750,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4459,(R (R Z7767 u28 28) u55 55),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5343 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2175,Z6238,Z2175,Z2175⟩,⟨Z3322,Z6897,Z3322,Z3322⟩⟩,⟨⟨Z605,(R Z4816 u76 76),Z605,Z605⟩,⟨Z1582,Z5436,Z1582,Z1582⟩,⟨(R (R Z2319 u46 46) u61 61),Z6418,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,Z7064,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),(R Z4971 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1796 100),(R Z5766 u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2599 116),Z6578,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3761,(R Z7254 u28 28),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42666 ok42666)
