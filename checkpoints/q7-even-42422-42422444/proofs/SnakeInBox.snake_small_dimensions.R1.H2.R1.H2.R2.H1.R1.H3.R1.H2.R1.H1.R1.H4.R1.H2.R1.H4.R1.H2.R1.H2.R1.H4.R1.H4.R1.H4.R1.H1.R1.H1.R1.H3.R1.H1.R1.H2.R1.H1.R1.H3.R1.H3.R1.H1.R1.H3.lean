import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s14452 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 118758262374436) (lf 155653) (lf 155653)) (lf 11879637157) (lf 14295802005) (lf 9371765730346996776988)) (node (lf 95118293082253) (lf 12953460881) (lf 129207784521898) (lf 864791190858891318)) (node (lf 117110136316053) (lf 106115691405487) (lf 3187075) (lf 128657088397396)) (node (lf 720662262378037388) (lf 972891882010476680) (lf 116557561659476) (lf 84671790792716))) (node (node (node (lf 7158066364012550996100) (lf 8781505956480817807402) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 129205167055019) (lf 14967070875) (lf 85769960849436)) (node (lf 1695889) (lf 3557179428) (lf 62129856716849) (lf 9371999931821271629878)) (node (lf 819742003734659206) (lf 9371810785588751548574) (lf 3227927) (lf 119854821326938)) (node (lf 14966579355) (lf 8634058124478159274122) (lf 8633850929201975492632) (lf 8781505939988143390732))) (node (node (node (lf 7231862348606289805445) (lf 118760812511306) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318390292621) (lf 122610177917086) (lf 981879284820557868)) (node (lf 5436219409) (lf 135802505322663) (lf 1728691) (lf 1144016568390041658)) (node (lf 972861642219094152) (lf 5033730115) (lf 3211569) (lf 139646433427558)) (node (lf 106113677893777) (lf 14966989007) (lf 9371783742546483036184) (lf 87970996813846))) (node (node (node (lf 1253513) (lf 8191327257303536304202) (lf 1253513) (lf 1253513)) (lf 11745452199) (lf 6778798116) (lf 954862085102796852)) (node (lf 14161207443) (lf 104466155389082) (lf 8121139288) (lf 105561170247744)) (node (lf 1286173) (lf 13758931139) (lf 83572212826136) (lf 111059801817096)) (node (lf 29140078338053) (lf 6107603027) (lf 139648178307096) (lf 8781650062872800903194)))) (node (node (node (node (lf 548899) (lf 8781650068370359042084) (lf 548899) (lf 548899)) (lf 1450151) (lf 8120901717) (lf 864776898415689756)) (node (lf 112711552835717) (lf 3557187619) (lf 69826572574827) (lf 116560447045686)) (node (lf 6641530511650192507012) (lf 106115691372703) (lf 3293443) (lf 116556286427220)) (node (lf 6375612447) (lf 58829979623499) (lf 983047) (lf 7969732107153134878732))) (node (node (node (lf 4630585349) (lf 122057602613296) (lf 4630585349) (lf 4630585349)) (lf 8633913990596238000266) (lf 1794253) (lf 1144000075715772444)) (node (lf 1695879) (lf 12148162724) (lf 974947) (lf 7822284280641524072506)) (node (lf 48929945346069) (lf 1581121) (lf 3244321) (lf 983140)) (node (lf 35736342749213) (lf 42336231399437) (lf 810731502655930392) (lf 7969669061156398088212))) (node (node (node (lf 581639) (lf 130855843250256) (lf 581639) (lf 581639)) (lf 96768634470540) (lf 1144036915530023070) (lf 94566053871660)) (node (lf 10805715081) (lf 1107989974220161174) (lf 8121147495) (lf 918839885153534016)) (node (lf 50031738724379) (lf 14161584323) (lf 3350935) (lf 81372987424776)) (node (lf 864779649745649808) (lf 16040714443) (lf 116558433779736) (lf 118757322850326))) (node (node (lf 614411) (lf 16040583343) (lf 1925227) (lf 12080431156)) (node (lf 1220629) (lf 35738356244535) (lf 69826908110942) (lf 981896877006602316)) (node (lf 18143888187405) (lf 12027736546106338197510) (lf 94566053412871) (lf 130851011411976)) (node (lf 12148056227) (lf 14698569923) (lf 83570937610264) (lf 108862389141536)))) (node (node (node (node (lf 1335429) (lf 8191210143922015158310) (lf 1335429) (lf 1335429)) (lf 1351817) (lf 14564368537) (lf 954848889755303964)) (node (lf 7527046286980976582794) (lf 12550840499) (lf 69826438324327) (lf 9371900852629469298742)) (node (lf 7822230220957683957892) (lf 105015911309487) (lf 3227913) (lf 1053958869091172436)) (node (lf 4228112407) (lf 129207314784459) (lf 9329115236) (lf 7969786150348663422988))) (node (node (node (lf 10000343173) (lf 118760007204926) (lf 10000343173) (lf 10000343173)) (lf 26941055131661) (lf 1679517) (lf 819749698234925100)) (node (lf 7600842271574581133446) (lf 1499191) (lf 811059) (lf 918836586618650682)) (node (lf 18143619751945) (lf 4362469408) (lf 3211559) (lf 983152)) (node (lf 10625473221738958618640) (lf 936861435992506508) (lf 6863008534118911098904) (lf 104463537258516))) (node (node (node (lf 1630343) (lf 7969876249829001691198) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 7181492323) (lf 100067638165556)) (node (lf 1543675923) (lf 34638576050203) (lf 1040503) (lf 12885721152)) (node (lf 120409073885339) (lf 15235342531) (lf 3342663) (lf 7010438362724686807048)) (node (lf 2886000675) (lf 62127843434573) (lf 9371900836136794882072) (lf 8191210135125922136086))) (node (node (lf 1663115) (lf 62126769446929) (lf 60480320782378) (lf 98964100481076)) (node (lf 46732801155093) (lf 69823350956087) (lf 140204310388959) (lf 1053954470105104460)) (node (lf 17594132365324) (lf 1712327) (lf 1144014370239397942) (lf 8191327221019652587528)) (node (lf 810742502000967812) (lf 48933972254741) (lf 774704905868115996) (lf 122056528871456)))) (node (node (node (node (lf 1597579) (lf 118758665027626) (lf 1597579) (lf 1597579)) (lf 58827831877675) (lf 51683154083914) (lf 981870488727535644)) (node (lf 81605370723245044590002182) (lf 12282388643) (lf 139654017663150) (lf 1144014369366769718)) (node (lf 6715326495144419672198) (lf 140200551866527) (lf 3162383) (lf 14630568026)) (node (lf 12819112095) (lf 129207314768067) (lf 702645112806801432) (lf 118756651761676))) (node (node (node (lf 13221601413) (lf 118760409858116) (lf 13221601413) (lf 13221601413)) (lf 26391299309580) (lf 8523604059) (lf 116559775957036)) (node (lf 3288473609) (lf 105015642841255) (lf 2023635) (lf 12483231802)) (node (lf 119307280507029) (lf 12953567392) (lf 3162411) (lf 8053981284)) (node (lf 106113677910173) (lf 5302214727) (lf 819738703118647320) (lf 8781505944386189901844))) (node (node (node (lf 1188963496369373188) (lf 8191246185913173721150) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 7449468967) (lf 15772442787) (lf 918833288083767348)) (node (lf 12013707411) (lf 105015911276699) (lf 17114783927) (lf 1144019866924908608)) (node (lf 8043492070650799079562) (lf 1613893) (lf 3252619) (lf 7969741112153366380552)) (node (lf 12013887651) (lf 14027432081) (lf 10201382936) (lf 87971265249306))) (node (node (lf 80999653353768227677749252) (lf 11879702701) (lf 129207851638955) (lf 837769593094619190)) (node (lf 99516339626131) (lf 96111964126363120197550110) (lf 140204243271870) (lf 1144026463994839116)) (node (lf 10537361557) (lf 1777861) (lf 105562445381696) (lf 82472767504396)) (node (lf 10847144912193109417990) (lf 48384216432660) (lf 9371756723147742019612) (lf 7969759141945038684196))))) (node (node (node (node (node (lf 286725) (lf 122056797306916) (lf 286725) (lf 286725)) (lf 11208532105) (lf 972894631594852500) (lf 7084387479601361141788)) (node (lf 112710479126669) (lf 1466419) (lf 1071985919098699946) (lf 864791192066850870)) (node (lf 99516339626117) (lf 106115691405471) (lf 3195139) (lf 14227996756)) (node (lf 2214846491) (lf 1663051) (lf 14630469643) (lf 87970325725196))) (node (node (node (lf 872488965) (lf 8191327239711350259754) (lf 872488965) (lf 872488965)) (lf 6862972516324592599178) (lf 122610245066907) (lf 85769960865820)) (node (lf 1302667) (lf 3557179412) (lf 7584202832) (lf 100063612108854)) (node (lf 1253401) (lf 9371810785588751483038) (lf 3293463) (lf 1053962167626055770)) (node (lf 12819095703) (lf 1679437) (lf 774702706307989528) (lf 8191327223218675843084))) (node (node (node (lf 73735) (lf 122059347443786) (lf 73735) (lf 73735)) (lf 97318390243469) (lf 139652943790238) (lf 128654404042796)) (node (lf 9731940489) (lf 135802505322647) (lf 135255098540210) (lf 1053944575440011322)) (node (lf 972865490711134344) (lf 5033746499) (lf 3244337) (lf 128650914431082)) (node (lf 106113677861009) (lf 16040730831) (lf 864774699392434200) (lf 91269531746326))) (node (node (node (lf 106507) (lf 8781650096957661364312) (lf 106507) (lf 106507)) (lf 12819226795) (lf 55531914428452) (lf 9371900851529957670964)) (node (lf 12013756563) (lf 102816283967642) (lf 991320) (lf 1144019866925072448)) (node (lf 18143888236565) (lf 14295802051) (lf 85769960259591) (lf 114358336749576)) (node (lf 55528894341157) (lf 745555) (lf 1053925882802765848) (lf 91270202834976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 114360350015526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1368201) (lf 5973385241) (lf 9371810766343270563868)) (node (lf 6346382602072256233604) (lf 3557187603) (lf 62129856929871) (lf 954863183406465078)) (node (lf 7822122132367603810436) (lf 140200686117047) (lf 3318163) (lf 1053958868151615572)) (node (lf 2080595991) (lf 113813212455107) (lf 1106040) (lf 93467883945996))) (node (node (node (lf 2483134469) (lf 130853695766576) (lf 2483134469) (lf 2483134469)) (lf 8633913991695749628042) (lf 1794205) (lf 810742498980167724)) (node (lf 1433759) (lf 12148162708) (lf 974931) (lf 864793389747929146)) (node (lf 18143619768329) (lf 35738356162593) (lf 3277089) (lf 15704342630)) (node (lf 35736342732825) (lf 44535388872717) (lf 810731503327019032) (lf 84672327663636))) (node (node (node (lf 1122439) (lf 122060286967896) (lf 1122439) (lf 1122439)) (lf 95119165653132) (lf 6913040483) (lf 94566053888044)) (node (lf 11879587985) (lf 1107986125593821334) (lf 991351) (lf 954868682172563520)) (node (lf 85232590957989897410068490) (lf 15235326147) (lf 3162439) (lf 7010429355525432049672)) (node (lf 864779649611399312) (lf 14966972615) (lf 954846690732048408) (lf 122055857782806))) (node (node (lf 1155211) (lf 1450033) (lf 61030076604459) (lf 128654940913716)) (node (lf 29139004465171) (lf 69823350956091) (lf 69826908110910) (lf 128656551526476)) (node (lf 17594132414484) (lf 13893165251) (lf 98964099989515) (lf 7969849198544423469064)) (node (lf 12148121765) (lf 14698569875) (lf 1053925883742339096) (lf 111061412429856)))) (node (node (node (node (lf 1597573) (lf 8781505954281794551846) (lf 1597573) (lf 1597573)) (lf 1450121) (lf 14564360344) (lf 954848890426392604)) (node (lf 7527046286980775231620) (lf 12148170915) (lf 140203773485263) (lf 12214796342)) (node (lf 7822230220957885309060) (lf 105015911309471) (lf 3260681) (lf 116556286525524)) (node (lf 6375596055) (lf 120410416439491) (lf 9329115238) (lf 107761535320076))) (node (node (node (lf 11074084997) (lf 130854635290686) (lf 11074084997) (lf 11074084997)) (lf 24741897609229) (lf 119860996178076) (lf 837764096744439852)) (node (lf 1140957193) (lf 34638307581975) (lf 679987) (lf 954865383100809274)) (node (lf 48929945329673) (lf 106115691323553) (lf 3227943) (lf 17046683768)) (node (lf 10625612834976808796184) (lf 5436465227) (lf 7084369463003828371480) (lf 118757188632596))) (node (node (node (lf 9739988966106397196292) (lf 8191237178713918963774) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228259887) (lf 7181459523) (lf 819754096281436212)) (node (lf 1812127763) (lf 34088820293674) (lf 8523800631) (lf 12885884992)) (node (lf 102815008776339) (lf 14161633475) (lf 3342673) (lf 7969669054559328321544)) (node (lf 11476967587) (lf 62127843418129) (lf 119856968712216) (lf 7453367393773962166294))) (node (node (lf 1155085) (lf 11215908654132681342992) (lf 58830449360938) (lf 1144013269855305780)) (node (lf 29139004465157) (lf 69823350956079) (lf 140204310388927) (lf 112158239932492)) (node (lf 88521223397525) (lf 1777863) (lf 12483387450) (lf 8781623031379431981064)) (node (lf 1368103) (lf 48384216547396) (lf 810733701679185948) (lf 130852622024736)))) (node (node (node (node (lf 1335443) (lf 122057199960106) (lf 1335443) (lf 1335443)) (lf 90067113590792198824411146) (lf 51683154083866) (lf 10469802012)) (node (lf 1187979) (lf 12550824099) (lf 131407344681134) (lf 100063612026934)) (node (lf 711652314142883974) (lf 140200551833759) (lf 3211535) (lf 128657491050586)) (node (lf 14966595743) (lf 8043708269824413548682) (lf 9371648634557661675544) (lf 122055186694156))) (node (node (node (lf 11074183301) (lf 122058944790596) (lf 11074183301) (lf 11074183301)) (lf 24741830492172) (lf 8523604047) (lf 954857686519414828)) (node (lf 5435957257) (lf 105015642841239) (lf 2023603) (lf 102262635266106)) (node (lf 88520954912905) (lf 106115624206496) (lf 3244331) (lf 139646433427556)) (node (lf 106113677910169) (lf 7449731143) (lf 9371765728147973521432) (lf 7969930269934786052116))) (node (node (node (lf 1188963496839159814) (lf 8191291221909447508030) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 11879702699) (lf 128658095751330) (lf 116560312827956)) (node (lf 14161191059) (lf 102816351084699) (lf 17047675062) (lf 105561170165824)) (node (lf 8043618172539944263818) (lf 46734412128323) (lf 3187075) (lf 7969759126551875895304)) (node (lf 15235113123) (lf 114912791199888) (lf 128653061865496) (lf 8191120065332397817882))) (node (node (lf 81000833945388945089052676) (lf 12953460911) (lf 130857656139978) (lf 837769594302578742)) (node (lf 117110136283283) (lf 96114251527134608856825886) (lf 140204243140798) (lf 119860995244116)) (node (lf 88521223348365) (lf 1613961) (lf 1144019867797536832) (lf 7231799293808627335180)) (node (lf 88859811120685952352403462) (lf 119311307530389) (lf 6863008536317934354460) (lf 96768029491236))))) (node (node (node (node (node (lf 548869) (lf 7969849213937586257956) (lf 548869) (lf 548869)) (lf 1368229) (lf 6375923735) (lf 837755300651417628)) (node (lf 112711552868493) (lf 3691421747) (lf 1957999) (lf 918834386387435574)) (node (lf 117110136348821) (lf 140200686117051) (lf 3227907) (lf 14228062292)) (node (lf 2214846487) (lf 50033081294923) (lf 14630871130) (lf 8191075021639542636556))) (node (node (node (lf 1409359877) (lf 8781650071668893925418) (lf 1409359877) (lf 1409359877)) (lf 8633859947400709554314) (lf 999919527894007962) (lf 1053928082765594652)) (node (lf 1433739) (lf 3557064724) (lf 7584202800) (lf 1144014369366868022)) (node (lf 18143619768341) (lf 9371810785588483047582) (lf 3277083) (lf 119854821408858)) (node (lf 14966841503) (lf 44535388921925) (lf 774702706844860440) (lf 82473304375316))) (node (node (node (lf 188423) (lf 118761215164496) (lf 188423) (lf 188423)) (lf 792728653582860428) (lf 1144036915530023070) (lf 11543707692)) (node (lf 10805715085) (lf 855784546461073558) (lf 2023543) (lf 102262635364410)) (node (lf 972865490711117960) (lf 13356277955) (lf 3309873) (lf 1144042956669255786)) (node (lf 725166411895472272) (lf 13893198023) (lf 9371810764144247308312) (lf 104463671476246))) (node (node (lf 221195) (lf 16040452267) (lf 6778552356) (lf 119858847760436)) (node (lf 14161240211) (lf 855786745484361882) (lf 2089087) (lf 116561923440716)) (node (lf 18143888236557) (lf 14295801989) (lf 85769960259595) (lf 118756383326216)) (node (lf 10773132750418740527108) (lf 14295916739) (lf 83570937593880) (lf 7969786161343779700768)))) (node (node (node (node (lf 1138821) (lf 118758396592166) (lf 1138821) (lf 1138821)) (lf 11879620745) (lf 8120901657) (lf 918820093944234012)) (node (lf 7526974222789667537028) (lf 3959873587) (lf 62129856929839) (lf 954863184077553718)) (node (lf 7822230220957885309074) (lf 140200686117039) (lf 3178761) (lf 116556286443604)) (node (lf 4228112411) (lf 120410282221763) (lf 1138808) (lf 7969759128750899150860))) (node (node (node (lf 4630814725) (lf 8191210149419573297200) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 1745101) (lf 7822239236948668891180)) (node (lf 1695903) (lf 99517749035156) (lf 974899) (lf 864793389882146874)) (node (lf 48930482233367) (lf 4362584112) (lf 3195173) (lf 983142)) (node (lf 35736342732817) (lf 42336164282380) (lf 810731503863889944) (lf 87970862596116))) (node (node (node (lf 1237127) (lf 130856380121176) (lf 1237127) (lf 1237127)) (lf 96768634421388) (lf 7181475939) (lf 94566053969964)) (node (lf 14027071633) (lf 1107989974220062870) (lf 8121147447) (lf 9371900858127027437632)) (node (lf 102815008792731) (lf 13624729795) (lf 3260743) (lf 7969660047360073564168)) (node (lf 2617548835) (lf 16040714439) (lf 954846691403137048) (lf 130851950936086))) (node (node (lf 1269899) (lf 62126769446959) (lf 60480320979018) (lf 12080578612)) (node (lf 29139004497941) (lf 35738356211759) (lf 69826907979838) (lf 13691191372)) (node (lf 17594132414476) (lf 113263053914246) (lf 864791193341919286) (lf 8191210127429340741640)) (node (lf 11611185285) (lf 981901281160872082) (lf 83570937692184) (lf 114359947362336)))) (node (node (node (node (lf 1204363) (lf 96768432144426) (lf 1204363) (lf 1204363)) (lf 96768164659336) (lf 1794139) (lf 954848890963263516)) (node (lf 253969) (lf 12148170899) (lf 140203773485231) (lf 100062404050998)) (node (lf 3691192343) (lf 140200551866551) (lf 3293449) (lf 1144030862041284692)) (node (lf 10805829787) (lf 129206509461699) (lf 702645111598841880) (lf 111060070252556))) (node (node (node (lf 10000375941) (lf 111063828348996) (lf 10000375941) (lf 10000375941)) (lf 26941055082509) (lf 1826911) (lf 864785694508711980)) (node (lf 3288473613) (lf 531458844581576742) (lf 64877763379250) (lf 954865383637680186)) (node (lf 48930482233353) (lf 106115624206496) (lf 3309863) (lf 8053899364)) (node (lf 10625612834976674545680) (lf 5436465223) (lf 819738701910687768) (lf 7969849205141493235732))) (node (node (node (lf 9739988966106397196292) (lf 8781532989073698357310) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243499) (lf 7181459491) (lf 837768494790950964)) (node (lf 10134659219) (lf 34088820293658) (lf 974951) (lf 139650862661696)) (node (lf 120409073901723) (lf 15235375299) (lf 3318163) (lf 87970057289736)) (node (lf 11476983971) (lf 12396716465226540220432) (lf 981868289704280088) (lf 7674728322658879438870))) (node (node (lf 42333143932933) (lf 11216124826914795126800) (lf 131407411962027) (lf 102266795671606)) (node (lf 46732801187861) (lf 69823350956063) (lf 140203773386943) (lf 1053954471044661324)) (node (lf 88521223397517) (lf 1630345) (lf 102262634921991) (lf 8781650052977196253192)) (node (lf 10846928735012479320070) (lf 48384216547348) (lf 810733702350274588) (lf 8191210140623480274976)))) (node (node (node (node (lf 1597587) (lf 130853293113386) (lf 1597587) (lf 1597587)) (lf 90068884478223274941366282) (lf 50033282596890) (lf 10469965852)) (node (lf 1302673) (lf 12550824083) (lf 1144045712696787118) (lf 1144014369366786102)) (node (lf 819738705199775878) (lf 7084410014100092207262) (lf 3293455) (lf 14630715482)) (node (lf 10671579287) (lf 8634004080183119200394) (lf 7822194189957278826520) (lf 130851279847436))) (node (node (node (lf 13221666949) (lf 118760544075846) (lf 13221666949) (lf 13221666949)) (lf 26391299260428) (lf 140202699612367) (lf 954857687056285740)) (node (lf 3288604689) (lf 100617327796375) (lf 1859795) (lf 1144016568390025274)) (node (lf 119307817394325) (lf 12953452704) (lf 3309867) (lf 128650914381926)) (node (lf 88521223381137) (lf 7449862223) (lf 7084387477402337886232) (lf 6272586621870053474326))) (node (node (node (lf 1122437) (lf 8781623061066245931070) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 55531981545509) (lf 954862083894837300)) (node (lf 10403111059) (lf 104466155454634) (lf 8121139288) (lf 1144019866924924992)) (node (lf 8043618171440365453450) (lf 55530505150531) (lf 3219847) (lf 104462731952136)) (node (lf 1351717) (lf 1728595) (lf 10201464856) (lf 118757591285786))) (node (node (lf 81000834017446539126980612) (lf 12953460909) (lf 130857656139946) (lf 7822284278442500816950)) (node (lf 99516339658901) (lf 96114251527134608588390430) (lf 140203706269886) (lf 14227898452)) (node (lf 10805813397) (lf 1712265) (lf 112159515148364) (lf 7453160222693544607756)) (node (lf 12282290339) (lf 117112149942421) (lf 7084369465202851627036) (lf 7969786163542802956324))))) (node (node (node (node (node (lf 286739) (lf 8781505953182282924068) (lf 286739) (lf 286739)) (lf 11879637129) (lf 1777753) (lf 9371783744745506291740)) (node (lf 95118293049477) (lf 3959857203) (lf 62129856929895) (lf 918834387595395126)) (node (lf 117110136283269) (lf 106115691372719) (lf 3260675) (lf 139652204838996)) (node (lf 4228128799) (lf 50032947060803) (lf 119856096542810) (lf 90169349013516))) (node (node (node (lf 2483101701) (lf 118759067680816) (lf 2483101701) (lf 2483101701)) (lf 8633913991695816810634) (lf 1794261) (lf 85769960947740)) (node (lf 1695883) (lf 99517816152213) (lf 62129789599792) (lf 1144014369366933558)) (node (lf 13745439023113) (lf 9371806279240076607646) (lf 3178785) (lf 1144034160576233562)) (node (lf 1318945) (lf 44535388921869) (lf 9371720692151699734552) (lf 7010438369321756573716))) (node (node (node (lf 319495) (lf 122059750096976) (lf 319495) (lf 319495)) (lf 96768634470564) (lf 139652943691934) (lf 139649520484396)) (node (lf 11879456909) (lf 1107989974220161190) (lf 8523817079) (lf 1144016568390189114)) (node (lf 1269787) (lf 13624713411) (lf 3244351) (lf 139646433427568)) (node (lf 864779649745649816) (lf 14966972619) (lf 918817894920978456) (lf 108861718052886))) (node (node (lf 352267) (lf 12819226791) (lf 61029808136231) (lf 981883682867068980)) (node (lf 7748434236364146507923) (lf 1564735) (lf 69826438225983) (lf 954875279242330188)) (node (lf 15944730714125) (lf 954875284410613892) (lf 85771236081692) (lf 122054918258696)) (node (lf 10773348923200854310916) (lf 14295916691) (lf 1053925882802782232) (lf 104464342564896)))) (node (node (node (node (lf 1204357) (lf 7969849215037097885734) (lf 1204357) (lf 1204357)) (lf 1450149) (lf 66526426865689) (lf 116558702215196)) (node (lf 7527046280383705464964) (lf 12282405043) (lf 69826572574823) (lf 954863184614424630)) (node (lf 7822230218758660702340) (lf 140200686117023) (lf 3211529) (lf 1053958868554301524)) (node (lf 6375596059) (lf 129206375243971) (lf 17046790270) (lf 96766418878476))) (node (node (node (lf 9463472261) (lf 8191327243009885143088) (lf 9463472261) (lf 9463472261)) (lf 26941055131685) (lf 1745053) (lf 100067101294636)) (node (lf 1695919) (lf 12148048020) (lf 811091) (lf 864793391090106426)) (node (lf 48929945346057) (lf 4362584096) (lf 3162407) (lf 15704457322)) (node (lf 87045020344130017658339344) (lf 112713566560397) (lf 9371756720948718764056) (lf 7969786154746709934100))) (node (node (node (lf 1368199) (lf 130856782774366) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 6778806339) (lf 1144008871808794668)) (node (lf 14027202705) (lf 1531963) (lf 8523800679) (lf 981890279936835648)) (node (lf 102814874558611) (lf 14161600707) (lf 3293511) (lf 82472499068936)) (node (lf 2885984291) (lf 16040845519) (lf 954846691940007960) (lf 7969849206241004863510))) (node (node (lf 1400971) (lf 62126769446957) (lf 60480320978986) (lf 139650057355316)) (node (lf 46731190542357) (lf 35738356211743) (lf 69826371108926) (lf 112158239916108)) (node (lf 15944663597068) (lf 1630405) (lf 12214951990) (lf 8781505937789120135176)) (node (lf 12148056197) (lf 48933972369477) (lf 1143997876692516888) (lf 118757993938976)))) (node (node (node (node (lf 1335435) (lf 7969786166841337839658) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 52232909840411) (lf 9371900838335818137628)) (node (lf 385055) (lf 12550856883) (lf 139654017663182) (lf 100063612010550)) (node (lf 84022336846697872777953286) (lf 140200551866543) (lf 3195149) (lf 1144030862041350228)) (node (lf 10805829783) (lf 129207314800843) (lf 702645112269930520) (lf 114358605185036))) (node (node (node (lf 11074117765) (lf 114362363281476) (lf 11074117765) (lf 11074117765)) (lf 26391299309604) (lf 6376087631) (lf 918828890037256236)) (node (lf 2214731785) (lf 531458844581576726) (lf 2023651) (lf 9371900854828492554298)) (node (lf 88520954929301) (lf 12953567408) (lf 3326247) (lf 128650914381924)) (node (lf 88521357631641) (lf 7449747535) (lf 819738702581776408) (lf 8191210134026410508308))) (node (node (node (lf 1188959098322862084) (lf 7969885257028256448574) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4228243495) (lf 15772442819) (lf 864790092555223092)) (node (lf 10403094675) (lf 105015911276715) (lf 974903) (lf 105561170149440)) (node (lf 6862900449933387776138) (lf 8338874188302428700867) (lf 3285391) (lf 91268592222216)) (node (lf 12013854883) (lf 14027448525) (lf 10201366552) (lf 7674755344256643710998))) (node (node (lf 42334217805837) (lf 11216124835161333678096) (lf 131407411765419) (lf 837769592960401462)) (node (lf 99516071190675) (lf 69823216705591) (lf 140204243271902) (lf 112158240014412)) (node (lf 10805813403) (lf 1712325) (lf 102263910498362) (lf 81373255860236)) (node (lf 10847144907794593103878) (lf 46734747664404) (lf 810733702887145500) (lf 93469494558756)))) (node (node (node (node (lf 1597603) (lf 8191210146121038413866) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 14967070923) (lf 139648446742556)) (node (lf 1433745) (lf 1482805) (lf 139654017433774) (lf 1053942376416755766)) (node (lf 819742003801809030) (lf 9371810785588751548590) (lf 3162391) (lf 119854821310554)) (node (lf 12819095707) (lf 8634058124478226456714) (lf 94568200896536) (lf 8191210129628363997196))) (node (node (node (lf 13221798021) (lf 114362765934666) (lf 13221798021) (lf 13221798021)) (lf 97318390292645) (lf 139652943790286) (lf 119858310889516)) (node (lf 5436088337) (lf 105015642742935) (lf 1859763) (lf 102262635282490)) (node (lf 720660063086346376) (lf 4765294659) (lf 3178801) (lf 8053981286)) (node (lf 106113677893785) (lf 14027448523) (lf 837753101628162072) (lf 84672461881366))) (node (node (node (lf 1187977) (lf 8781650082664010203198) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 6778798148) (lf 954862084565925940)) (node (lf 12013723795) (lf 104466155454618) (lf 991350) (lf 1053947873974894656)) (node (lf 8043618172539877081226) (lf 55531042086981) (lf 10201686040) (lf 108860778528776)) (node (lf 29140078338083) (lf 696403) (lf 10201530392) (lf 8191210137324945391642))) (node (node (lf 95117487743109) (lf 11879686289) (lf 130857655943338) (lf 864791190724673590)) (node (lf 99516071190661) (lf 106115691405495) (lf 1148553160883421374) (lf 14227914836)) (node (lf 10537312397) (lf 1777801) (lf 116556286296075) (lf 7674521151578461880332)) (node (lf 819750800901554310) (lf 14564368533) (lf 819740902141902876) (lf 114360215797796))))))
set_option maxRecDepth 524288 in
private def p14452 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x232a2c2c5850872163a2b7c9290add23ae26588ea92630d7c22f492f86be0fca496c44109f91eae3d687ab02ca1dda495c0f1054524a626684de870f0a141c34927850a0a8a1c3c0ed05450e161c2838701310ade26b82b6924b0f7c20583f4924703d4151457b889a08641c484728ae3077445e456d8af615c4175856c8af70ba417b857a92431134230491f83d6092a48ec1bf0671246e00a80a30241147e1f083f4808b147c022491989222282169c21905a507660ec81db0985245e26181db05c5033e06783da922b07340f2491381fe0aba065c0cb033602c2488c1d304450c760cc825d06660c72487c3e1083514ce226846285fb09bc196421b845e086a03dc023074e01ea02ac0b900a900fe01f802083f3073c119821a83a309540e882b303f214cc17e490d833a0374090490b85ce085c16e490985fe0a5c16e490787321092482c44b0969240e2258460920303f415548ff83d60aa2089c0d702ad0436089800f021923f624484ea91f7098c19248f987be0fda47bc29105c50ab614782ac91eb087c17148f3898e1372478c3f509561372477c26f047123b607a816e91d7102426e48e9843e11f2473c4cb09b9239610f82dc91c7074c11248e1898a137246fc27d066d2376226847291b701ac06280b08a3707ec28d80428c07066c066860291b300bc046442384be0f0c24d40e58846039246bc0e30522055a46ac0d7032a05cc0ab48b78346046a22cc459116d0d3e1a8834f0985234e14782a88ec3084c3b048d1860602c2467c10b0226036415448cd81aa0482465c02302ca014a45cc3cb00a1220e14382d291030a3416a487f84d2127a43cc31d04d213da437c33f03f515760d180d50099156600d811a8aaf006c06f82ab03e114060c18163004a014a0d7c231049e019c2808003035d154e033822f039e06ba2a4c0cd03890d2e1a583490985034e02a851f01a5150614282a0859b035408d42c5858a12ec16643a3845a0e8c047452d822e147645c81fa835f093c0d7450180c6150217cc04705f10126024850086d310bc43c4007830a001a02bc3b50a39010e021805680b3010c02c40558086015203ec06300f9052e032814a83f701241b441f9808e07ea08bc04703f10116022811680f7018c03d45038ab2140a295c5490aa514262ab852a831715740c545078aba14b2005c50900151416283800a8a071414005418b8a06002a029c0b70086014a069c0d3008a062a432c06f110514e6037887e873b01bc440439b80e20e6a049c06b0125023e035808e83ff01c41ce404f809e07fa115c06f0455088e0378222844b01bc112422780de089a114c06f10dd04660378228809b013408c4121809a0482046c06b0119022e035808a812301ac048411b809a046a072c06d01c90566036815882af01b40ab415d80da057210ec04f10c906be29c821c80a706bc02948b5832e013409b88b4916f115c01048ab81aa0476026811c86db065c08fc04d023d0146028836c85a321dc223425784ae011c0c682d1115614ce29985590a8d01e603180b5046a00ac03c48b389a213aa0fbc04703ed1a9624386a488330f8c20c48a7819e180e1e080b08bf717ec17886028aab09ec058451b8a3614322a8c06f04b602c21cfc071073d152e06581c48a7b0afc19343a180e20e8229ac4d70969148e1d9804306860da228ec04306d1142e095850a85f314740fb42d185a20be228cc5110a85016e021805a800f04ac05b8251000d07d6021854a800f010c28c85550a6a07d400380031165146602185150a4622da04cc00b0132146428145298aaa14f2290c5490aa106be45381ae8437019c10d450b808602dc0c281af022e1484294424380d6031c121850a8a7f0a1c15145398a7214fc13948c984020b1a463c20f066d23162ad833c91870a3417b82d48ab703142ad48c1850e0b5245fc3e1096922f614382a09177156429948a78a5214462ac85108a5f02b419345178aba145a285c0370115140629785350a02142c286854f114e015a45cc5350aaa153a45bc0530002045a2a0c07904e6145c2ae8540915301c41df80b08a43156429045458a161512453c00506d1156e035817b114d152e029809911521432292c5570a49062e0c581168a4f156c297451b8ab6152a28cc55d0a35056e036815a8363026428c85010a4e06c245ac0d5023122ce08b80530a3f147c2ad850c9163142c29a48af889a11b2456c0bf035d147629a80990a161472455c1d103e922a62ad8518914f00d404548a5813e0c9a451c4c709d5228626784ea82bf01b40af4321898e137a18fc32101560c7a44fc1c3113b0a0419e489b829205aa44cc4c709d9225e135832c912b0f7c1fa4893851e0aaa448c4d309d9223e07e888d85220aaa445c2911113040415542b7822a0ada443c0cd0679221600d801d08b5220e0ed826504492206131822290ff098411242b589a60bc415a487d85be0b8c03781d304c6089243dc30505bd21e60e381c503320cda29fc55b0a7d21de05080ad038921d614882a88153029c054802087db036c1f64873833611020e5c0d50215071e0e5809d038d21c605581c88887097c24f443f888602b421f441987121062437c1d5044521b61c4841c81cb03940ac486b88121c0a270c4cd09c121a61f283e70041219e14682e905a521960ea826103fd) (q (ReplayFast.packedGroup 6 0xe244da47f780da01bc171477f902a1dfc3fb415f82be088a3c8c819104e08c43cc478d834a0b7a3c4c789102e1e4411987fc8f131e2411782350f191e263c482310ff1282612d8222833b067408d4a07833a037402648b7859622dc16349ff88721c724fac9f50c9d278636382e90d4d266643289e08f6b0bac35840078f921d94413880d000e1fba354c6a90f6923ae475899881c30b2c07084c293eb1d1410c86c693a703e401049b985260a5401049998d5e0bdc341495f820a0aba3e7c0fd055d1aa635487ce865720c4413832b0fdd170617485c08f631d743d881310fcd1bee21c86fa8d53049c3b545d38872174a33ec6a905ee19f2475c2f105d619ea468c0d901b6130a0dec1bd133122fe17589828e030c0446846fd91c625f2335c09f013a0c92328c2ff0671190e08a87c88c7f0974192462f940a0aa229cc4870dc9131e18b89d305b90eb620685d6854310bc50482a10e520d5620486fc85430a84141829106aa19ac4fa864286ab10bc1d68a0706aa0a8414b842b098e18e4317863f099a0f844af44c7937227fa1d6c355089a0a8414b82910506194432d84cd085622fc33242a1885e0a841aa88eb0e010a86263853906aa10ac50383ad081218e437d843905410eb638383ad0c8d281e2718354898f10bc506865b140e10242634a0d9202281c2638409081a1722263c4c711e6281a505c40d0bc1131e2178a09140e14e4383866f081e24042f042a1898e078c27682e705be0a840a384b3083528264738a07885e0d52502c1e903de00821aac3550e51280e24486e486ab1c14215843106a914e629c8a0311d61bf2501c5390e511b9649084a5045e0f6229cc6e5140223ac397866d140614e43494a0387be113429a4a0191ba1c124dcc1e30a660fc41524539862a136429c48dd8996137a372c42b0dca10c447583558e5e1c7432283550dd91b9621582910e021bec1f184310dca0e2420e89b911b927fe4aa86888a6b0a1429a435587120d524fec11b040a0b2a4c8c991054527ee0ee82a8922f245c4e149f9854227de258846087b3113423743d787ae0f624fac1e3054127ce1a780508a370d7c28d49f185ce25f24f7c0af04ca24b24f6c0ad07b50efe1df839e93d709bc25348fb85c623ec16f49e9874e129a4bcc38912f11a2e26684c90d15279e38e83e10e09279626e89e3898e1334264869c93c3046c16249df84220502228c451090e11ba4eec06d00de0b824edc3cf10e5276614d829d0041275e4d3897293ab0c1419c49d384ca13e223ac2dd08ea130a4b9c30509f520ee421883b07521e6a4b7c43912dd14e614b82dd0a7225ca4e8c4891165273e244846d095213aa4e6c297062a0b7a4e5c297062a0b724e4c26f0949271e0b98158938b00d4063808a93870b8c16f82630449270625f82dc86230a5c18882dc937f0bc419649bd864a0b724ddc29705c9257e226895f0c5d26e60a3821705c526de1af83f68b5f03bc2d7496b83c6098244bc2e7112d00de01b809292ab078c2a043ad83c6255427183f10a650d561af88dd075a08cc4b5435386a60d524dac451092211b24d9c29705fe0b7a11dc077047526c601b808c935f09ac12349ad889a24c24d5c9270d2526a60a388ec934f12ec43d49a5862a136427d497f92fe0fda47cc0f511f10fe61af83f893470f7c497497592ea13ea4d0c2dd033e05624cfc1ab0bad2676268843909d9266e056832482bf006c0af43d987b202c2269c4d305e213aa4ccc1b70161265e07a853e92f325e423949958592264e0ce80dd02b1264625983f4931f04543e6459b81ea03c42cd494f8912253a4c6c27d0499262e24488a2931303d4493498789620a8a4c2c62701ea1c4a4c1c48f114126060ca80b084c303d415241d583aa0984115497f89660a8a2abc2650939074606a8556835f06440e8418f816a06ba03ec02b00f9052e0c7814a922b009c48a45018262140209bc197026d14f60d1853c92fb0a4416e486581fa224a072c1a101c911d623a886484530984114497b806e07c2001c467000525e6257841c92ef0f3c13280b092eb12ec16e4973852e0b1a4b8c0f1124925be26884e892830c2c4a0496d85220b7a024c3c904ca11dc24d40038006012227ac3cf034a13d42224111807604424b5c35f0a6525a626a84cb09a21d02378c90308c2113437849678e1a0d7c37948d98186236229cc1d50a71126622b838f08f501560128054892f125c057849892cb087c12349638816103438249618992137a4afc2850969250e233894282eb05d4046495d909e210c235881a92b709bc1984959830a014a03ec23500f9255e24782f1114125560f182a492a705444a34951880e239a4a7c4c709d107de0e681f68a370f841f940038012000c28d494d89a213b2267c4cf091e13a2096c765025a1d3a092c1250e9d1eb63d6812b02621e923d6c7ad024e1f024a5c12b0fe12526178889085f30c1419d41f784a20be2024c04903ed251e14b82de928b07344a1c25903ed14f6133853c9283136427c414b882e052a1aac355098504de09b811a927f01dc0b8493d889a117a49dc4ab07e924e626c830b09f524de225845e926b121c228846c92670cdc465c26b09491f560f582ae8f170a3417b82d28eff08d43c5456f8ade16323bdc7d50efe0e943bd47d5874e0ea43ea458f8306) (ReplayFast.packedGroup 6 0x128441345cb8ef6172c3be83ab0fad112627c844887fb0ff41f645ad8b5e0f2447445ab90d61cc2263c21f04910b66037897682af067c16c8156800702cc0014317898e0c5c303459b887219ba2ccc3a508d9165e18282dc8097012c01887808aaf12dc23e45438c9a193c29bc9830c95113e2fa859701ea16aa0c5c4f9089e13ea002c84d1002211441e8005101901e60c580788a5724e4185865c8a4f14fc302452382920e8a290c149118514363a5812f0f4d0916035824489af166c2e8861701da198a263c5fb062f0c5c30582f70bf90ebe1d7861501de03b433043af8b9e166407a85ac87470ba4440431785d60ba430042bd850e24aa13ac6770cf107ce17588c083a312ec260869881bf037c34040e381c605720e6c4d109ae1a9a017c0ab005d05ee1e4855682eb13944b440c382f61d2202bc1730ee100e618b84c6805f0c344f7402b801e0742004c0c502e9001600480050f3100260e689430a4e143401580430eca00241098826800b07344a185370a42119c15e88391176150c12c81dd03e600e442083af000a209c10a80c1094209d40174039839a250c29b852108ce0af441c80391176150c29582590686148c02b8765104e030c1d1400588ce2514293850d00ae0014021864280af119c4a285370a42015c321c2130ec90eee12c83ba851b0ba414642d18502070419e42b783360b42146c28d056d14c626c89cd052e0c544ca452d881a190a248c0ef127d08d607a816a846320743ce82311055062e0c5873f09221d0a0c5c489091e1cf203cc7410e8e121c3a240478f8a1d72004c1cd008e08d401580630a62002428b8507031601e414581e487770eec233852c926302c421e84930d3923ae03b823c86371364163831b0595232e240847b04ca127a133c21504ce013a464c19f064921e60d5889a8fa7112c498465f8616197a309c65d09f513d6182865d12e5116e1f784b4825710ac27a410982562562008c61308b6221400881088cbb0ce419b844f09f1172e3bd87d28b5301cc118877e8b2b16542e580ef01ea16a22e5c5cb01da1972437c0c501211ff643c84fa8f8302b404e83da8137026c05181c88f57086422847a581ae05623b8c0d7032a05623a4c0c5006a023237fc9ff0e651b6600f82230232099424c46c1843e092a35ec8d30076224a019c03b00660502355c1eb11a5197e14788d311920cda309c01d002604222fac61301de03c42fa46138c2603b432f45c993c21bfa2e0c5c10bbd049e09385c90f4a04cc3a745c9825e04a43a445c188121722273c7710ee6139c3b5412d825a1f022dec4851195111e0d284468b5f087c240415f832a057c44680d7138d0ed62d785c105e20bdc2de43a1892e127c1e4848084eb08b413a42bd876a21ba0ebc1d7057a013a0ffc3a1085207fa34ec4f7096e11ea34cc1d9045501461e680508d03068c090403f869600fa021c0bb00850f5606083b784b2000a1d1c0c1076e12841ea83a304e901f603e87aa8cff1a0436082e90d3919e634c86d905d21af233bc6770cfe0bdc355467785e20bac33b45c58d020bc417586788b8316bc2e085c48b5f16bc2dd47c18fde1d5409787c08d9b23ac3fe46118d96182407a86568ba3166c2e845f992ce1cd22f9c15512d916c6171819f05b916562ca861101e217ca2d7c5b10b65166e2cd85af0bf119d617582f10ce9055e07181568d6f1a4435b82e90d99247e035806f123d28be24f847e8f8b1f9c09587c4945b01c4037848091ef01bc03688f684bb07ac3e7424184820974171819f016128ae10f89651453092c063808c85170a2c07582a2944f087c484461f84f60cda190c3210c3d283e30e80f50e09278620785d88c2b185407885f68bc3103c2ee45d3837e051223ac5d30bc10b6e0cd819513ad039616d80e508e926be1748867065a085c4d7478d91ba177a1ecc26b07b10c6e18d811a8f03234401040e1858e0b2c0d180e102351b7618283368d5b24f42ed449d806a024a22fc0c90389113e1e78a0e834306843c6435d85120a8a017c02f13c1079e244846e80fb1ab424e8780801308d400480050a62145c283807d03ce113c1ae845e8d5b05a43c0440b8bd2102c38646818dba1ab417b868080070eec00147d984ca08aa3c0c78302c61e0224ec1670fb104d6134849c825b04b409a812b0f9111ae0ec8222877310540ac41fb86860ee40fd418f88d6063a0cec0dd0339043e018810e878b0f141a680508dab1b5430f81ab0bc11546380897d0aa20cda512c101055d288e4dc802101ee0aaa254c4dd09521182307c3c707350c86190861c8a0b102430743d9889a0f642304227868200b428241db844e088c0ed847a8aaf11dc2ab42b3901a0acc4184a218172010a4a5c0e90a7d1f2e3e5894b0ecd14761dd81cd0a39287e0f18902943712fc25b82ca8b17162c2658a1a943b0a1c25a4a1b89be162a50cc75708ce1d7a1ecc3d903ba085c12340b591d2087c4e0407d816a01f209bc0d5026d0e1603483848a3b119c28e8942942f048450ac2950555131e27c8265098e0b84071815894270f84508c0ef07e9283e12f80ca941b0c3c18680b0824f1ecc3b281270f911016202883c93c3030c04749b59236050a40bc4bf096e0b2240ac181121a04fa2d8c2eb0b611ff64f086e28f5b066447d41258f5a1d5409287488ff3))) (q (ReplayFast.packedGroup 6 0xa0415484bf09761304469856f055e233c3d383650e4a18541b5861706ad1c9646982af119e075443a842706720c9c17383ff025a11d439285df1132282a392c8e70bbe1bfc3e5469f8d3e263c2f544cd881e01e425284cd0a3e1c92375c3a50dd51d1639a89190e751486310871f0d76148434b45cb8b961a7a163c2c704020cd22d0c5a10b49174e0be833c8b4f16fc3c585ee8b4703f42e940df837e03f406f41d98b46076448b883f0f49015e02b896c8b470a444e188410f4916862d085a31316169a391c91109011c664d982ff033a0b12361c3b10e31172e3a286250d86148439142198b96183435886370dd208640a487bc8ea70e9437a4551844a046404f80ab015e1542121c24311891c661d286868e2b109c216839f0c8721dc19e45f58f4e17d2201c64308051b46038838f07cd04be380839d0901000e3688715025e1f1c3bc80030f991c563cc883d00062132368c80d025e1f0a35ec3a108f91ade132822288ff11f423f807108b11a562dc88f30b75037e06f833887270e4c212469185520a4c1334141912605022f3c26706661a022e6c5cd0bcd050650b81408d1b1a0419c467d91261af43ca89b28cef233c15741af8eb61d643a9876b09ce06ba33ac09f0156071231dc8f705220faa0a2c2ab028a050414a81bb0241037e15580df027d18e601280230eed099e13383368c5b0cf43c983368c37156c44e808a8beb1f6c15545e38bbe0454349452f815e14ba193c1a5088e02bc19341cb85520aac01d81ca84bf097c24d45cd9206178a26fc8950e21116e4f184de889f116c26e411391ae044a0e8c4bb0fb2074427c4181889e17d42e6411f823e2434455809d032e06022f9c7ef07fb186c4cf86d086930a4433b42d7806617ca0e6c4cb03990aee1a483fc83a30b5c0e840df8576037a120c06b0481154647b8550807302ac01c45a984d616a2205c5c90815089e03482268b3b03f4359452d8c5a14b42ce41d59156285408e413b91fe1f543bd81eb04fa091c0ea81d1042a04ec19a42798b6226f2115c24d049609e4115462f8d6e19d433e460190d6239a266c63b0d190c8e0528322807b07bc01e82ae89571f6c31c82ae881f23cc26e84ab099a16ec348840f0c010f9e3d3869487cb13041f383e50c5d1ace21886b28e1f1dec15046b3837e205444f808e8d2b1efc00d862e8c771c3c38a863b0f161aca340c1430d2a1a0233bc67711191a260f7891288131024344465b8812196a2e8c3c10786174234ac14501aa050a345c21d048d1a1620487068cff055440745c58b8a19fa264c4dd09561334264868b0d0a24bc34a443988721c620cfc157033e044e08982aa86cb0d941b187a690af040c0f781e90cc9040e15482af02061e9a332c6650f4e0aaa428c061020210440a28141032e0722422c29110ea2114464887c908b0a4443a88e305b921060558225107f0c0c4be40ef80ee03ba124c249048d03be07787768dfb02ac18186fc907304f419c470391a2042a2f0c5e10e0520de04f80af07b520d6067888707b520ae23a884a849326c412441318eca1ecc09887ee903b028405681c8901f0fa421241db83b611fa020c36500811f6e08387da8107020c058480581de24ea400c0d702b91ff649c83cf1281177620685dc8fb703ec01047978c72234a3cac0d70215128625088448f27066445281c4867f2174428880f100a0cfc42b44fb88821ff2072c30509b224e44a080e512110eae1c483e30292107216cc09f10e107060e081b910e60b640a882e085f309f417c418b8666062a1d2c4fb07560e9c1d28792875720d41d5879489f71e5c41f83a9106d096e185856f0f8908fe27d89db09f1074e082888c836f05140a081b7024106ce0828892806706cc18289dd052214ac330896d0552243436e89d5111a08fc01981d304b606ec0e180f700ae008411283990fb517ce182858b0dba27542f982810389155614085548b170c144b6866105221b744ea88ff04f6057a048c0c701210b662c582d88bf7162c2fd46158b1618521f5c58b07d50fa62c583e889eb162c27a418b8b16062a3edc58b1261184e2c586128faf162c454403f8b1600fa120c58b048115562c585548f8b162c50645518b1615423dfc58b144506f62c581bc8e03162c38047a78b1626e21ebc58b07ad1e762c589d88197162c06547878b16236a301c58b0c051e062c588a68163162c05840218b1600823bec58b10d10f6624383d88ef70a4447f477188b223a23a5c30b1239103e2078a108cbf136432f43d987b21292295c58b09b214aa3a4c1150f7d1a6610f89c10b5d19e626184598b16116233bc0f70c5f162c317466f8b1607a4502845707d519962c5810313a51476209812c84b3083c469400384b2000a19fc33f0a39198e4b484dc836b20f44068467109906ce446813d13a902560da80950365198614885968cbb10bc2094415882a0e6a0c0c08f03010ace15987c88c87130415544f5860a277427a46398b162812235c41108d5185e1e383c909ed1856506861288d7040415788891126231c06f89de84c711ec240826508d5074613181d08c1725442014607890e166425145fd881218e22fdc06d1301166e2cd8664845f08bc3c345d189ee0c9a033c06700ca1f6a191c0a311ee0c8a2e0c9630b810fae26183e987d60fa401044a1909a) (q (ReplayFast.packedGroup 6 0xde41ab838311ce01e408184de8107020c43a888d025e0bfc164412f810623dc024834908ae007c344812f09b618ea097c12f0106223443a88f700920d24447877b08d601840af868106060c040e18701072a10cc110c3610485057e14882dd05be0884486815f028504be041888d009204f419e8083041e21d2041c0490106224c07b88d303d21a24097802100de02940548a2c825f020c46981e911261aac097839d059104be024812f00c2051622b852d09021af41a68347106e0e02097c0490106224c09e833d04b2020e024868900c2020c12e859c810701240308083028a101c041804908d615bc15787d50d120f9c23c86d108f20e640ee88e70e5a015c481852081070124344856f07ce115c00f8061010607ac44f820f066e0cf41ce852f027a14b441a812f069a0d1c1c0408380920184041823184fa1a2c10a4083855212ec26080490d1215bc1f3845700c2227c041827b04621a340dd80b1072a098a118c0490d1215bc1f382a90982101c41c82e7064e067c48388e703731bfc0d7c94d0e65063e11186bc820b1bdc38984910c4d03e620581b881b708c42a1408391a61a42024c04905560a5401e81eb112607bc44681e903aa020c173839d0a5e21fc06d847f085e17042098211024e168433185b90b4e17aa06dc049111a224c2734083918e00f202bc7270df21cec28d87168093036c01e804901f2020c17f8953035e015c10089988107036c02481050b82104c07c803d03d607a4164839d0596125c0418161065201ac03880a7088e10ac1078585031d020e01e80e901b6012407c8105082617041648309059607ac18382e70f2e020c19a8049020a1704331408386c20f5c16383c506d6020c1d842cb83d607a41ce830703de02a40f581e9073a0c1c35e42c784220e02054c45708fe02a424f404981b600f415380e903d607a4024867d0396104c2e082c705ce0c1c1ce8205059612dc26286bd0742100421485cc8803137419ac4cd00f2150c26f86e50e890b1e19a803c8093036c02482ff0bb1012621680fb01b600f40f781eb03d2024c16384b70ba617641848307073a100435e83a1084e10fc01e81eb03ba083c38a833d0a92108c02445d9859200f22e9c0db01f60ffc01e81eb058e131425b81e905920c1c1ce84270d7a0e842e6c4dd087e167e37f807910c514b61c78480858f0b1c01e42c985920cd610282c4859304dc1078334858f0a9c163830913f90b1e16381370591063e41788610f46218c0c7882281b7036c0ffc1ff0ba5120e22b848288f3115c23d848104ca1c8a1f5c7050dda1ca43e9872c83b3240c2f240db83fe15bc01e82a703d207bc0ec810b01b6035c26d852d07d618b444282e308f2109415b833c8a5b00f415381ff03de076408580d70b8207ac0ee84e700ae0b8c17382170a3e08ee11d85428a3f17044f2424387ae090c1d844e783fe18b2255c211025907660ff856f007a0a9c0f481eb07ca03ec255842709b618b4261845703b1015e02b833484771cc411d842909ce1c9c31485ef14261c5a11dc23b0e821cec38b87d30df1139e4c186230bd21c3450987208477260c11d44cd8dee1ce439f87d30e2508ee379823b0c450efe2f085ec846301e411841ff841e00f20d7c14d035d06e6390851f0e1906be181896c8317148439d404988ea25742e6403d855e0aa425d88d30ade00f402f818b0092185419e817d0c85012e1b0838b06ad01260d7818b055e0aa425d84bf0526234c2b7803d0096130443a837f04160df41bd837506ae18b421785c1048e012400241af835e10bc15484bb11a607542b7818b055e12fc149803d0096017402f88750416170420981b9073a1b6415984c90d2506e60748431009f1704209808f0f12013c32241af8316234c43a862c8317084c01e41578b96040e4578728807b0aa44698293007a099a027c8950a5900f615484bb11a615bc13d8281007a10bc08181d508261704027836b0c2a02c40dc812d085610fc415404f807a10bc15484bb0b82104c46981d504f615bc43a829304fa088c0818281097e13040278613061e18540c581ff025a055c1ab8361099217ac2f285c7135a173a0abc3470fae0e02027c5c1082609ec13e804f050212fc26081af092e055c1ab83770009055e1a3843102ad06be111872482af12fc260838106ae1f043eb40cb8c9a1d0c36286a30f161d1a01ec87505520a4c13d827d044612ec469856f097e130415789c5007a21dc45a88d50666062c065804f08861af40ab81af078a0dbc1b88425077e108c23a859f099a01e434f85e50dca17b2266c5dd1416133c2ec442387620e9420680790dea18dc37786e50ded0efe15988e70d8506be15484bb007a21d415788d30ade062c13d88770196110c26084bf04fa0a4c11188b50d7a055c0278333052a06bc2e084ab06ca109c2168357077e0e020d7c27d055e271443a82a9052609ec11188d306520acc0d780030d2906be3b984e7035e1a94350415784d6101c4738731094a1ccc028c48f0e5900f613e82af10ea0aa4149827b04460a04469856f097603a410481d50c2e004c083803d082604b40ab8613061e18540ff805109ee22e43c0838080a30144211838083ff12fc25d849309ee0f1c24141578b82104c13584c10e4a1a541598157064e14bc0ff842509991c9625f86bc8c2f) (ReplayFast.packedGroup 6 0x125c40388210f4227d411985368127237401986cd00520aa425f84bb09820abc07f831f01c6059c049843f0dfe25343cf86470df201dc31441539252102208ac2a900520abc07f80e900fa101c09e84bf09760a0c260803311ce1b3408a80e302a5045601986cd063e024c08a819f02ce054e44a8152833f1bfc21f879f129a1fd40b2862882cf098c038839907cd054e10c863c822b0b5435c40e38da2098a03ec033063e00a40808a2505562374366842d084e00dc071804d8dfe10fc3ef87b70f3e059c314899d0c31011e0d586d2805304540f781eb03ba00a40198211008e0a4444682430092042c0a982df05c60b9c10b804d044201f40cf83bf03aa260c4948732833f071c11d84a90be501f6203823b11e6067a026c1c70a39011e0ee8047009a01f448181d58b9217a203ec461081e112c2f4404d876a0752023c31f038e011c1558125052a281c026809d01161ec40e3807d062d011e0e380e9054e072c0968407008d0456014867700ba00cc13381150a3e097a08ac2af038e0452133c0290825075618f81c703a9097e2f485b90b8617bc4ab85ec808f0c7c02386cd11e218ba0fac4bd145a1df20eac3fd0fcd067e27085ba8053097c10881d504be07bc0f581e9006607d415580fb005223dc3be8427009602ac422845909b6130a014c0fb038e0c7c0cf87db06c6109c400811d087e04b41da847510a61f7c3fa876d0fa21b5405b80291122034a0fac291054e067c1b2840283ab07541ff82aa83ab097c0f5803305220a5408e82a7038e101c1bf81f5024a075212fc2af006621d418f84271156097c46e843f0dfe178c3e8425f91ba1b320cfc31f033d090e148888d0f2a23ea110c5b70b6a260c2dd42198e220b4c35a41ff8d9a01e441941f589c61b3209ac1350c19075627185ed0b860bf42d2419f9236071c2af80470ada15ca0abc12d0bbd04d635886e910f21b2208ac8ab025900ae015811c81bf0cac15985b28097056447d4049940e157416f40338092197c019403f9242240c39e403d8bd617542df85e50b8e15ec2d24033807a018406f803d009200cc344856f07ce227c2358157009607ac045803f06c2045425d82ab026a02bc11041358f8a0cdc13d81f4822b184c30a830d061e17441c583b0807f11ac0248033113e1a241f3804b003e10cc1f48115015a044c01f4115913e1f14463404b80920aa426084bb097e184c30a819f06d600fc0258432807f10f41c9403d8ade00f40f481ef007e04542fa85c1098a077426e8134822b00fc08a84bb03fe0aaa08ac01d009200fc0ea84bb0556131401e81eb02ae07a42a8866103de186c0858363085a109c0ae842703ba083c3218715106a090c36187530432248408a85e4848713741d6840d1242176a110c0ad071608820fac7c50162097c19c819b09f900fe01e815703d207bc2b7803f004217d433287a705562214381403f809215bc309830f061a00f40f5815703d21544330801d03ea10bc16884130c2a0dac2e882c706c200fc153803d085e075420985c10422049c26485de83eb01242b78613061e0c3401e824303ea104c133836107ae0e041a6836b041e0ec43c3833c84cf00f40f781f503aa01242b781eb02ae090c309830d03ba083c32180930826007408581270866126c41a84f7083e099c1ac86ad0bad099e37589210bad07d6024856f007a055c309830f061a109c10786430882126c27b41578ade01240ab86890066227c1f38267097623fc15488c7003e07d2133c4570c2a0966249839508f5090e02f820d0c861f1419b4157807a07ac0f4856f0092055c121885704b210ac2c5425985a2231c0fac4f3073a07d43e2424382ae012401e81eb03d20b5c46384f3073a155a0fac3950905041632681050bd9055e01e8157031b077409a415782ae170447341578ade00f40f481ef0bea0f941b1845709860a9c30541358e5a240c394408389a223f439740678b561c4c39c83f90ded012646e808300ce1c3c024877b11ee0d2443a888d0dfa0074148887d02b204d4235887503ba036e06d8728826b0e3411083010c3d019e02480670d56234c09a842901062374235813b83ba040e08184cc826b237437f843f0106125c097c079109d019e033827d03d604ea033c0490106019c214846b025e077422d8103019504be024808308d604ec135813504d61804473868506aa17f4501812e827715bc024868907ce007c0308266825f1294247872a8207036c32286bb0e6a1eac39b40db92421194378890306be1c2a033c04901b611ac03085a30106019c0ee81eb025e132c26e85ab06aa27dc081406781b60124344856f07ce007c03085e70092020c09d804900c2020c344856f07ce036c154828308d6168c091843f003e046424b801d02ba090c2d581030dfe01e4033880902ae128c412885f0fc21dd41d98255031a009c05d81f482071a141aa84cb0bfa280c081871b08721bec1f08904848710fc24b88e70b3d04d606580790949040e4a784cf0e55036e02486890ade0f9c00f8083080e090c08181eb02320964214803711ce0b24173852f026a083c06d42c98106040c0f5840711ce032c03c89328487012408181eb0486096634480610b39090e041810303ba101c473812f8b96248439441038092101c344856f07ce020c23582af055203a426084bf06e6)))) (q (q (ReplayFast.packedGroup 6 0x72c0e385c10826177c0548141025a09bc10687e48197109c15580e90196237439480f913f6240a065c2ab01d2237401980fb020e047c08d80ca823f0aac47f803311ba0466074811900b205942ef4105820a17b2077c03703ba00cc46e80ef0e62047c0d5c1d90bd103be07785c2833f05142f2418b803a0fe40bdc68f051a1ad20bcc46500f105ce2e389a30b9d059e2e385e90b9e1f4c2f24083810618c20b2c13502ba02a449f401d803a1ac20afc6090d921abc36783ab0dbd041631381ab020903be31a86090d9203bc365411f823e06ac0aec5ff051a181204dc09b0dad05164928708809f1b8436b804f0db5026e38f86210d76148c34b40498136113449e85f90c0e18343738805009101e603c86d682871b4c35c89af0d25016602c8634828318dc325863d0fa6192209ec9c90c8904e636285ed0dc20a3435140af84460e7405580af092a112427f411382261b5a08fc32f12b618cc17486308237159c2b085770af221e42c340598c121b2402c893e823318d431985a50be221e432041138db61b243e986ca81c713c4307847a81bf136418d888501c1036e0518323145a046c40b40d3803e0f9a067c459019e130c00f83ec819f1164010835308f6120424a82228197136422c84c301c207f43be40b388220404019806110a202740a040a983561872049c6b90d26219c36940838c660a342d240798bca1a5c14686ba808f011c30e405d8e6e1bbc39a873b0ff21c7a02cc5c3008e182202bc21708a1013e36f85390c69012e03b82388093137435885c70d92007614686868033282410a4015815e266a006c00d10ea0814108820f00320a4447f82a111ee215c00a8499111a24040e980330826170426d834b069e0e0441b801d0cd627b4192401d80920b7c0b9812d01bd00560068019111a0a44019801502f20b7a00ac87f04d2266a006c0190066012c00e885700de003400a842f0862247c23f88dd001a01bc18f80790d9a0d9c2c888551042259c45089f4805324dc49e873c803b00642188019003a0d142178351009e012c019831f06e611ec46e86cd00f2215442e870507e2170407e87b8803b00cc00e88dd00960c7c0ff401d8096115c23d8019068e10bc1ca801d03d61f540bf824d0426033c1c0840711ce0faa00ec019068e012c217839900660c7c02b801d12021f3c0308283041e08141638407005210fc4f286ff10b22044416885f0eda0f5442d401d8032012c02b8347085e00cc18f801d058e0e04154820b05061704014833e80af115c00f8837031d012e00c804b00ae215c05283cd093d015e24b804b06a2006402783cd1195013e038834d10ad012e02584310031012e00c804f009624043e7829501fa08440db404b8032013c48084bf0982012c1bc849706ae28b442b404f8096006424b804f00ba0dec10882a9098212fc1498357145a1992027c01d009e0d640198019085e0c7c2e080591061013e1c083c30105012e00c804b0f9e01c442b83470792013c04182c6809f00640258901050601c442b842f0066101c2428497073200a426488b300ad012e02580190faa07ac0bd817f0495012e00c807110ae007c02583c9003a013c041c837093d013e00c807110ae004c08f8347085e0b1c1c082af00be084c074804e809711dc08c4029810609d200ec65d0033006447b8029069202a43bd8033003a126442280ab01a500760548429006600a400c88f70692024c148801d079a012c055849e812702cc054801911ee00a41a4801f10ea1dec14886890066034c05581a10cfe032c049884481a7007414884290095032e00c8029016602a447b83490ef600cc055884508ae032c25c836106ad032e00c88f700520d243bd80330156211422b888b0522223420380e909860f7447383f50e0902ce054801911ee00a41a4801d0ef60a4434480330da20e3442280ab009502a6014801911161a2443a81dd11ee0d2400e82910152136c33788dd01b502a64458432812708440af81990d01016613a89370b89009e5148246803300a43448019004e247c1f388ff03d608b4019831f02460a7c03083610126237424b86cd00f2201c42a876f005a0162049c361097e1304368835706d6232a013c029003207ac1168033063e048c14f809311ba1b340308079092e201c3b7802700b30164287850703ca24540e78813043a2082049c0290d12006448f83e703d6289447f84bf098210cc1cc847b119602b41e781130849022e35d87390dae1cec45f873481071b342e2862f13c6112c227893680fb130425d8166803300cc18f808b03d2006404188dd02321b34214807c81070064014808b03de07a43688093097e115c15587bf01ee01bc05280a8803300cc00c88dd0d9a032c041873281371c444d186f480fb1bfc21f881f129a27d200cc08b006e01f4014806103de07a40ee8033063e116c3668019013601840a1818b009b1194011c90312cd00660718123003a00640ae86ff087e01343ef876d0f3e04f409c80b300461fd43e881650b1e034c4a486288287115c1cc814508f609940c7401988ae00641cc83e909b6098a04dc7bf013626d208ac9030a661cf2071c58d0f7d024e24086b708f5022e01482af055203fc08a808b00660c7c46e80930d9a038c065408b80c227142ad808b042a050c04f81d681c70aa4149811900f2) (q (ReplayFast.packedGroup 6 0x14ac00082130022104c2e087b3066e1704209801f08560b9c1d784d7019e228a00fc43f109611d42cd80f10df61c1a008c52b0002017c2178427000e081c38c88dd002202ba003c3690679000629583290562001c13e801f007617042098765004a04340b080c106120ccc16687ef00021f22012c5c108261d9438c83290f66009402083330fde04c406d805302c2138c1d74041901a0ac41628831033a1f7412b850110321fbc50481970ab100ee00f8719085e010421380a911ba004200fc209000d004601d842d003d001e15883370612004402a85c108260114166810d02fa001a022c765104e0bfc1838329008a1ecc1618025011e288428c80d280ab0cdc020c42705ce0102008c33705fe0ca4158853d0022170420987650f920114086816102fa00043f740458eca209c05c87c9008a049c04b819300b6212c28a844707820f3c2a284a104ed0046008833c808323740dc4011866e0b0415c81fd05fe0c240208011085a030c02a403b892e10fc37f812e8023109c1948229007610bc43b81c513e60334063807d0022130a063c3fb05760e0203ec43f08d201f446e86fe80830cdc16082b903fa0bfc1848307085e0ca443b82b70f0e010402ac20513190106114853d040a109c43f804102b61df4065842d073e237437f80c6808b1f243b282b1024e1ecc02a80d10089036e0c281830f9206743ee40d3901a209c1288765042a02e4139822d122225ec3c840cf8302135c24785948197039c33c40c78ece20a405c80ca80fb20a403e80c681972574063c8291036154c40140018a16000408440ad815a0ce2060c2c5026e0ce2059c63d01ea17c2056c54b066d02ae0a48666803f0c2446f80ad0156127c0ed839b003e115c0c740af815e1bfc05482e7035d02be3fe8441127102a619b833910ee1552050c29711c9026e14b831511c900ee01d81f0812701bc122408f80360a640fe88b68117084c3ae4021871e0082041c4c7041e1b0203ec0c101721d8a02ec28303ba017203cc21f04f1019e030823080bb239444b896480b3078c11b404f887a0e5c34e404d850209ec2b780b08093115c12c403f879e070201ec0e5136500de06382408067087c515800f0026109c01984bf134223d2019c5af0b5a0e6a018c21f0d7900ae1ef8a1c805306fc19e402793aa13d40bb89a680471b9c03b863c803b125424980b080331ca4397893d002f1c141af86ec801b003414888dd031a0aa2006c00d086223740c688d3001a10a446e80330d721874369871d02920e8c349400d802e003446e81d307d5003600b80190faa23fc14981eb001a05fc1154019801a005c46e8019036604ec46940198032077446e800d002e10bc081401991ba005c4af82af01d21f3c01f400d91ba00cc00c801d001a224c46981dd01d200c200ec019002e2374019801d0d561f5412e8026803b006400b88dd003a219444988d301d20774011401d8032005c46e8033003a240407e8689097612fc149829500c2012442b842b04b20284057808f08fe12540de8814803b006446e8033003a009e0748036803b006446e8033055e077436985df00f200740bd835f02f1008e01185f90356240c0a24023809a067a00cc42f002f005c46e83ea802f109c21988dd002e0a4447f8033111a03a444581c70bbe006400b8875052223fc446803311ba222c2ef81c707fe14c401584aa803310fc37f805901521fc200bc0230066005c00688dd003203a4213804f11a5008e00b803d004e2374014805d03ba008c033403d91ba00a400b800d0d56006424e80e90066040401e86ff087e071c02c80a90c3a1e14399864500ee05d427687b50d91019e08a805c809f0774018c04f011500a621988dd002e0034355828f0032040408380fb0066036c22c8029098a127407486ff087e071c39985df00b202a43c2864509da187417580770d61006600b80188053038426181fd03e9009e00b88d300190066449800c802f005c014803101fe00640f588ff05260744013401991ba005c01980290062040407486d300ce1cb409e84870e5d005e014803111ba005c0f580ff004e085c35580330125005e00b802900622374394872d1206077407b80ff11ba0404024845900fa0aa200bc0290062040446e80f701fe005c14784d90092033a00bc02900c200c408080ff01ee237401980e90da6026c0338083120604f4242801703ba11fc10e8018802f03fc00b80d281071afc31187210a461a6a027c023009b118c257844b07ee1c32024c5810b2615f43e98590806323740188729055e07740264031816600a60148031051e109c07c40318062013c2e088dd006604e40b3804900f1013e213802991ba00c401486ab010603a4019803d009e02a430e864502e201dc37b86f30d621eac37a408380520a3c01880cb055900fe01980378b8201e4369818b02e500a601b803101d200cc46e80790bbe04e409a8029007e117439686070e5d00de01887d50066071c46e815f010600f40ae80a9003a01dc15780370f05032e10280de806303bc0658295020a042c018828f023a237401981c70826055a077c7d5020a032c14780ef055d041621381048143027405084fa820b032c08282a7022600cc46e828f0285044e082803311ba032c1478118820b23740c682ae8197032c07cc8ff11ba00cc08981050552) (ReplayFast.packedGroup 6 0x17fa01fc8dd0e5d00ee21d80948073033c29d400380060be2017c42b0195009e21380ca80470ef4068401f8852032a00ec3410131006e4ab8062800f087c00d824b098e09fc0f68007007601c40324007843e006c12581ed098e09fc0368006803701ac040808700ca001e0a7814d01610016003800511c1001e0038429000a280437689a30e51006600189d4800f001c4f3800514021bb41f9835f0e51001e5008431016e136434989890c39001650080050e521cb449b80050e52003404584d90d260a1439684c507de2412002c4d902a5000e46e80050006109c00c4005860a00140e181bf05b6000c00384bb0b2e21ec01781590036237c1124007860a27744b984f9007201f2002c005085e21dc0018005084e0c14063823e800b00144eb8177060a001427e897504ca000c43b849a800b0c144ee800d000210d446e8305000a00fc27c84bb085621ec4f381470836032a002c36d11ba177c4b18413060a277416d82cf001a1394194854b01720714034810d075e031400f87a90f5e1d343dd819104a618e417d85470a22010a001c01d000600342158427021a014a001c00309b20c2c11f400391ba007400685df0046009c06581a706da000c002812701d22354024817d0a4e17da002c4930426032412d8336800700741b688dd0bbe008c00180c3024e08441be837504162364002842f12c5000e00e836d11ba00342ef872d0046009c0038003078a0dd41b8836f074a049c32c894b0d61001e46e8205041208744c680c10c89000e1b688dd0bbe008c0da800312c6023c10980c9000d008e0118412804f0c1416d802701590126024865301221d22024c0ed11360e1c33d401d91ba070c0dd80490b1a0072024c00d0092077410786dd015101264a0806111ba019c32281bf10de25040dd8049009e013436e80d2809306fc43789410376012404b831d01a7035410a4049860a277427a80d3009213f206ac22901831dfc060822f0f1d025e27c84fd125a01260248096801f003c01440d381a60b6c4ea40d38aaa1b7205fc1990c7d00ae26a802a80230b6440e85fb0392004418982de812b02fc068406380c60252068c0630361026603180988017018c00540cf80c6140a066c125027e177a054c0a900b1032e46e871c818f12ec2cb802f060a126c27e81a1125903063bf85a904661fea029c00d0826014a05dc6270c4a122431440af83ce242c47e405d9246017413040a7847227a423840698cea180a031c8dd00c5019647a821f053a0b8418c80b080c7018c2c183e300ca01a420e4063801a018c215856480c715ac0328063084e23b42bf40a5815e0162037c06f00e202940538a2e815726ac02c409181561952010c0710041014e029809080fb066c03e40b98336117a05bc00d00b102be29f803c815322f401e40a3849e073c10d409585e226fc1978271012901ee06c807a812f12dc0714095850a134c4a48541056a0ef40c481f680b30164334405780ae0b7202cc9610cd9011e0f1826f047a0a940b4895a807b237435c40238e3a008c00680950cda10bc0514023801a19b404a8731015e191401e80970d26008c05481e30e51008e322802313961b4c10b826f00b21ca201ec0470c3a03b41c3853f0d2600f435c40af812a069c057842f05f2011a058c01d0ee102be04a86b9050e0a8c076842f0c3902a645e86b881471874076889b02d60e1c35c8147139a1a4a04bc9550e5102564a884110bbd02462e087b2811f28643b4408b8cb619b203ec3cf016101ee1538110804b0bac012405f930a19c202dc98708dd015617f88de80a723741d740458bfe03d4347400f8502003c1e08044801f003c02981bf04261d52007c053001e084c3af83cb00aa028c2b7874b08561112007c05b00a6048c0b0832900be01ec0fd800f0a9a153c28488b100fa22b40c3808a80f7084c3b4846704121d5a007c1a500b6017c1a180530246058413e832903f615342a78509116201ec03e88ad030a084c007874e80fb1d8c4248207041a202c4a287fe80f7048c158807b115a1d8c42482070776202a03dc2b1012e061408b82130e9e0afc3ab405f8256247202ac1bf0796015202dc05300be1d82029c123037e01f402d85130a120ca40b08095037e017c3f58123037e014c03e805b0a1e145c0b0808f00f6024405483cf0aaa01ac3c140a9837e1fca048c161024606fc029807d00b6143c28b808f00f602443f48783079601ac2aa4091837e0edc10487e2801f0484466800f0d65023e0df87ec80a706fc029407d816e02ec3f6405f837e01c41e380558aaa014e0d283388047008c150404588620f6a011c2ff0672008c14b87f7001a06fc000402385fe0cdc14b87f70a56015451389b305fe008c46e804500a6210c048879b00be20ec1d38377108d017e37986f7099e1be2022c2970fee14ac02289b28047194446e802280a710a40294023852e26cc0d387f70a5600340a38a270dfe109c214832102da008c02f82350cb1017e0b58077016618aa02ac05505fe0cdc48e82090e31015617f833913660cdc14b87f7032a15541cb8053932608241624045884210fa020c5050c3900ee47a84bf0b5d009624489cf09de105c0f9401f8d52143409981290ea100463d682de8003000400885c10826007c087810d01aa14ac3e4842b087e212c1ba8404803f))) (q (ReplayFast.packedGroup 6 0x3408383f7002a041c01f800b01b2003407d80df052e0c54130828b06ba008c016894705ba051c10b823508de11cc0d4848b091a0072005c03f020e2804005800d0162039400b853f01b5005e040801901d1002e08380171402006c05b803f003e0084244800a8043265c03e400b81ea0a9401082eb05e6019c49188f905160d7402d84b1005a11b41a082270016149429481f9095a23b40a584e8804709c40d68330804313ac2568922803f00fc026804f018a009400f401b9402041c004800d0036013407180b9017601244f5802312e213444ad82f505e600ec274401b801a0024500803f01d2016400c8047011d00661ef844d09a212d414180ae802f280401f8107002e122400c801b00ce013c00680ad124601a413088f9051612cc144803100b600b41ad80cf094e14ec051401b820e005c01f89d1004200fc08380170912134c00c82f505e6003402c80090036051c1ef8107005e27ac1e983d112b600c407a80f101c60342018c3f7054612c42cc402f820e038405c80b311da0a941fb828b06ba016c03a81f906b600e200dc2e7020e002400d80b300c604344dd401b85ce09bc053821713760b9400d82831245008608383df001a03940814019820e005c00c8053132e035200cc03f05d6274200bc04d002e01f44cb80b6802f0204004808f04de01dc0258217002e01b44c482fd13e2019200bc29705fa0b9c4be82e51352019200ac0ed0149004e3c68a0101e217044c84003800603a40738027002d000e001800d00b20a1c07384d507c624140744003800600f40178019018e022c04a80c301b201dc47782171396004c01e802f004e0052009c00d004200f4009802f009100860098003021602e40738a1f01d1004e045803d00620c54009800d0006031c06c809500b2037c03b826f07c608e419688eb042e073c12a81e1051626ec07e814703520082018c0b7010e004c00680030116031c06c809501be02ac17e826f0a820bbc1f180f301d60bb419881df02c600860d683850839004e00c803c8007004c01e8003001a016401f8021006200d44e5821700b604140734035801a0164030800d00b2249c0698027071224d40734033924e02a2018c021007e00c40458007018e00cc01383e310da058c0614033800e003402c80c701be03640618087065e0cc4079828b05da0bbc1388027021210642298455086e0262018c03f1396085c0188033019100c601f89cb042e27340a3802112f2009a010c007001a00fc01089cb042e00c402f803388a2039a018c9cb042e27340a38007001a016406382a3140212c44bf8473075223b40614021800e005600680fa802700f4017800d0136016407489f903ba00cc008c0ed124e021a004c0c10012131c10f801306221b0400880310402286a008c0c100121b04009829711ea03740f6801480130304009821f0142001c039802111260024044807f01de092413580bc8013001c060801300420a5c47a821f0622005406e86bd1436002404280350022033201ac20704062592004c8d90012033200ac21f062201bc00a4021852e23d410f831100de035c01a801588b21af2009c1cd018203a4009896503ba03da009c021002600541738007018201e410f800d006e016425f847d090a006c275804300d500860098007018201e410f86c1098e02fc31f85b10346083403d80cc8027001c0608083043e0b7414d829d016a1a641e482e100de027404f8101002602240104013811a004c20a409f843e0b7414e80b50d320f2417083b90886032c124409d843e0b7414e82e1013a1a6203cc21f00de01e425f829d0902043c1708083013e027604e807f077203fc3ce410f8cd6020c04fc42d01dd01e610f807911ca16c404f863f085a0922060c08b007e03a41ec80e6808703d4493806c8037030402680430036014a086c21700b501a602780f500d1041e2178a01020e039c3e980e8821700bc01e41078862031a00bc017126d03f606c895b0115035600680b0805f001c073800d01d2025450f8058800f041c003802f139a272c0a380fd042e10c421789a5086a0352017c007001a016401780e9089a04261f18535010d0356487897901a9001e0838007007d041e017807100a3022c028896e820b121c0454103936e03a2030c92700c1032e1c880ca8203055406540ff8732032a07ec151019502fe19980be81f702ac0768058812f01ac04b82f700d103e607481e3012903de48180e681df26c401940bd85ce0a5c171832d028e014c072816e80471344196832f09da25c427580bd04da062401140ed91ba283a074c8dd0e51014646e8050819b237406640bb91ba02ea055c8dd0155011646e804480bf237402f40e791ba1cb2059c8dd0165005e46e801681cb237430840e391ba158a070c8dd0ad1037e46e858881b7237435740d991ba1b4a06ac8dd0dcd034e46e86868193237437b40c791ba1bb2062c8dd0c19030e46e861c8183237431340b991ba17c2058c8dd0cad02b646e865481532374341409791ba1a3a04ac8dd0c89024646e8634811f2374327408b91ba1cc2043c8dd0d25020646e86e280fb2374363407191ba1cca036c8dd0d4d01ae46e871680d3237435a406791ba15d2032c8dd0ce5018e46e863080c32374351405391ba1822027c8dd0c09013646e8628809323742fb404391ba) (q (ReplayFast.packedGroup 3 0x605b80050012001c02a80010021001e04a800703c603a2003ca01000209840614005807a0a1c15180ed0003022c0048001000a004c00780290b7a13da000c00b000e00f42b8800b001209f40498007053e091c10b888305ce0cec0df878d057a000404b400b81f20052004c08b001a002404880b7020e014c500896b01d1002605b829f020e0034072800b0a7e036c004809b006500564fc80e8801b003408380c2801b002c05b8a01020e0a7c0748047012a017400a400b801a016401f800b089a03a2005ca0107be041c00b80f50a6a0114005804f0056039a005c00b062a0a5c01f805701cd005e08383f50082) (ReplayFast.packedGroup 0 0x60144013800080070004216800300e1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14452 : (runProg 6 (evenMask 217) (s14452,get4 s14452 0) p14452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h61 h64 h84 h92 h94 h100 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s14452 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7527 u28 28) u92 92),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z997 84),(R u110 Z2180 110),Z4965⟩,⟨Z287,(R u84 Z1225 84),(R (R Z2770 u118 118) u125 125),(R Z5438 u115 115)⟩,⟨Z482,Z1581,Z3318,(R (R Z5770 u48 48) u112 112)⟩,⟨(R Z699 u94 94),(R u100 Z1866 100),(R Z4584 u124 124),(R (R Z6922 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7659,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1064,(R u110 Z2325 110),(R (R Z5045 u114 114) u124 124)⟩,⟨(R u71 Z322 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2888,Z5505⟩,⟨(R Z545 u107 107),Z1602,Z3425,(R (R Z5830 u115 115) u124 124)⟩,⟨(R u71 Z746 71),Z1923,Z4780,Z7008⟩⟩,⟨⟨⟨Z87,(R (R Z7755 u28 28) u92 92),Z87,Z87⟩,Z1105,(R (R Z2449 u107 107) u112 112),(R Z5290 u124 124)⟩,⟨(R u7 Z344 7),Z1385,(R u121 Z2963 121),(R Z5580 u115 115)⟩,⟨(R Z596 u92 92),(R u1 Z1666 1),Z3546,(R (R Z5868 u115 115) u124 124)⟩,⟨Z798,(R u71 Z2012 71),Z4825,(R (R Z7192 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z7837,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u71 Z1167 71),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z5380 u124 124)⟩,⟨(R u65 Z428 65),(R (R Z1497 u94 94) u125 125),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5650 u120 120) u124 124)⟩,⟨Z652,(R u100 Z1739 100),(R Z4044 u124 124),(R (R Z6842 u28 28) u92 92)⟩,⟨Z881,(R u57 Z2089 57),(R (R Z4888 u48 48) u112 112),Z7396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7565,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u116 (R u84 Z1003 84) 116),(R u43 Z2245 43),(R Z4989 u124 124)⟩,⟨Z292,(R u57 Z1244 57),Z2827,(R (R Z5466 u48 48) u112 112)⟩,⟨Z487,Z1585,Z3325,(R (R Z5777 u114 114) u124 124)⟩,⟨(R u7 Z714 7),Z1879,(R (R (R Z4665 u48 48) u112 112) u124 124),Z6955⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7694 u28 28) u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1074,(R u126 (R u110 Z2382 110) 126),(R Z5056 u124 124)⟩,⟨(R u71 Z329 71),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z2939 57),Z5511⟩,⟨Z550,Z1606,Z3471,(R (R (R (R Z5841 u48 48) u112 112) u114 114) u124 124)⟩,⟨Z761,Z1931,(R Z4794 u115 115),Z7049⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7762 u28 28) u92 92),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1126 u94 94) u118 118),(R Z2453 u107 107),(R (R Z5301 u114 114) u124 124)⟩,⟨(R u71 Z365 71),(R Z1390 u92 92),(R u57 Z3020 57),(R Z5606 u124 124)⟩,⟨Z609,(R u65 Z1694 65),Z3613,(R (R Z6738 u28 28) u92 92)⟩,⟨(R Z808 u112 112),(R u71 Z2019 71),(R (R Z4861 u48 48) u112 112),(R (R Z7253 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u71 Z1175 71),Z2719,(R (R (R Z5398 u48 48) u112 112) u115 115)⟩,⟨Z440,Z1554,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5730 u124 124)⟩,⟨Z663,(R Z1788 u36 36),(R Z4245 u124 124),(R (R Z6847 u28 28) u92 92)⟩,⟨(R u84 Z892 84),(R u121 Z2126 121),(R (R Z4896 u115 115) u124 124),(R (R Z7446 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7602,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 (R u84 Z1012 84) 116),(R u100 Z2283 100),(R Z5016 u115 115)⟩,⟨Z297,(R u121 Z1268 121),Z2836,Z5472⟩,⟨Z491,Z1590,Z3353,(R Z5784 u124 124)⟩,⟨(R u7 Z722 7),Z1905,(R (R Z4688 u114 114) u124 124),Z6988⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7737 u28 28) u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1079,(R u126 (R u110 Z2394 110) 126),(R Z5220 u124 124)⟩,⟨(R u71 Z333 71),Z1341,(R u57 Z2946 57),(R Z5540 u124 124)⟩,⟨Z557,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3500,(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124)⟩,⟨(R Z780 u48 48),(R Z1973 u118 118),Z4799,(R (R Z7128 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7772,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1135 7),(R u57 Z2518 57),(R (R Z5320 u48 48) u112 112)⟩,⟨(R u1 Z389 1),Z1461,(R u57 (R u43 Z3030 43) 57),(R (R (R Z5632 u48 48) u112 112) u114 114)⟩,⟨Z635,(R u65 Z1701 65),Z3651,Z6755⟩,⟨(R u1 Z823 1),Z2033,Z4867,Z7262⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1202,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z5415 u120 120) u124 124)⟩,⟨Z456,Z1560,Z3254,(R Z5743 u115 115)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u116 (R u100 Z1850 100) 116),Z4368,Z6878⟩,⟨(R Z915 u114 114),Z2151,(R Z4935 u124 124),(R (R Z7450 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7648 u28 28) u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1032,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5034 u124 124)⟩,⟨(R u7 Z317 7),(R u121 Z1276 121),(R (R Z2873 u115 115) u120 120),(R Z5498 u114 114)⟩,⟨Z540,Z1595,Z3382,(R (R (R Z5818 u48 48) u112 112) u115 115)⟩,⟨(R u71 Z739 71),Z1914,(R Z4749 u124 124),(R (R Z6997 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7744 u28 28) u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R u43 Z2413 43),(R (R Z5270 u48 48) u112 112)⟩,⟨(R u7 Z340 7),Z1378,(R u121 Z2956 121),(R (R (R Z5570 u48 48) u112 112) u124 124)⟩,⟨Z576,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3517,(R (R (R Z5860 u114 114) u120 120) u124 124)⟩,⟨Z787,(R u7 Z1990 7),(R Z4811 u124 124),Z7144⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z7779,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u7 Z1148 7),(R u121 Z2551 121),(R Z5371 u124 124)⟩,⟨(R u65 Z421 65),Z1485,(R u121 Z3057 121),(R Z5642 u114 114)⟩,⟨Z647,Z1712,Z3854,Z6814⟩,⟨(R u65 Z854 65),(R u100 Z2069 100),(R (R (R Z4884 u48 48) u112 112) u115 115),(R (R Z7297 u28 28) u92 92)⟩⟩,⟨⟨Z268,(R u84 Z1209 84),Z2764,(R Z5426 u115 115)⟩,⟨Z472,Z1574,(R (R Z3259 u125 125) u128 128),(R Z5752 u124 124)⟩,⟨(R u110 Z685 110),(R u116 (R u100 Z1858 100) 116),(R Z4464 u124 124),(R (R Z6907 u28 28) u92 92)⟩,⟨(R Z942 u20 20),(R (R (R Z2162 u46 46) u58 58) u170 170),Z4951,Z7508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7528 u28 28) u92 92),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z999 84),(R Z2186 u122 122),Z4966⟩,⟨Z288,Z1235,(R Z2771 u125 125),(R Z5441 u124 124)⟩,⟨Z483,Z1582,Z3319,(R (R (R Z5771 u48 48) u112 112) u120 120)⟩,⟨(R u7 Z707 7),Z1871,(R (R Z4623 u48 48) u112 112),(R (R Z6936 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7682,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1070,Z2334,(R (R Z5049 u115 115) u124 124)⟩,⟨(R u71 Z324 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z5506 u120 120) u124 124)⟩,⟨Z546,Z1603,Z3428,(R Z5833 u124 124)⟩,⟨(R u71 Z748 71),Z1924,(R Z4781 u120 120),Z7031⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z7756 u28 28) u92 92),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1114,(R (R Z2450 u107 107) u112 112),(R (R Z5294 u48 48) u112 112)⟩,⟨(R u71 Z361 71),Z1386,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5582 u124 124)⟩,⟨(R Z597 u92 92),(R u1 Z1672 1),Z3547,(R (R Z5869 u120 120) u124 124)⟩,⟨Z801,(R u71 Z2013 71),(R Z4836 u124 124),(R (R Z7217 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7850,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1169 71),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5381⟩,⟨(R u65 Z430 65),(R (R Z1498 u94 94) u125 125),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5652 u124 124)⟩,⟨Z653,(R u100 Z1740 100),(R Z4113 u124 124),(R (R Z6843 u28 28) u92 92)⟩,⟨Z882,(R u57 (R u43 Z2095 43) 57),(R Z4890 u114 114),(R (R Z7413 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7592 u28 28) u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u116 (R u84 Z1006 84) 116),(R u43 Z2246 43),Z4990⟩,⟨Z294,(R u57 Z1245 57),Z2828,(R Z5468 u115 115)⟩,⟨Z488,Z1586,Z3326,(R Z5779 u115 115)⟩,⟨(R u7 Z716 7),Z1898,(R (R (R Z4666 u48 48) u112 112) u124 124),(R (R Z6972 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7696 u28 28) u92 92),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1075,(R u126 (R u110 Z2384 110) 126),(R Z5206 u124 124)⟩,⟨(R u71 Z330 71),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2940 57),(R Z5515 u114 114)⟩,⟨Z551,Z1614,Z3472,(R (R (R Z5843 u48 48) u112 112) u115 115)⟩,⟨Z770,Z1937,(R Z4796 u120 120),(R (R Z7058 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7763 u28 28) u92 92),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1127 u94 94) u118 118),(R u57 Z2509 57),(R (R Z5305 u115 115) u124 124)⟩,⟨(R u71 Z368 71),(R Z1391 u92 92),(R u57 (R u43 Z3021 43) 57),(R Z5615 u124 124)⟩,⟨Z625,(R u65 Z1695 65),Z3642,Z6739⟩,⟨(R Z810 u112 112),(R u71 Z2021 71),(R Z4863 u115 115),(R (R Z7254 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1182,Z2735,(R (R Z5399 u48 48) u112 112)⟩,⟨Z446,Z1557,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5734 u48 48) u112 112)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u100 Z1792 100),(R Z4307 u124 124),Z6852⟩,⟨(R u84 Z901 84),(R u121 Z2128 121),(R Z4899 u124 124),(R (R Z7447 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7604,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 (R u84 Z1015 84) 116),(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z5018 u120 120)⟩,⟨Z298,(R u121 Z1270 121),Z2865,(R (R (R Z5492 u48 48) u112 112) u124 124)⟩,⟨Z492,Z1591,Z3355,(R (R Z5786 u120 120) u124 124)⟩,⟨(R u7 Z723 7),Z1908,(R (R Z4704 u115 115) u124 124),(R (R Z6993 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7740 u28 28) u92 92),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1082,(R (R u110 Z2396 110) u112 112),(R Z5233 u124 124)⟩,⟨(R u7 Z335 7),Z1358,(R u57 Z2947 57),(R Z5548 u120 120)⟩,⟨Z561,Z1640,Z3501,(R (R (R Z5852 u48 48) u112 112) u124 124)⟩,⟨(R Z781 u48 48),(R u7 Z1981 7),Z4800,(R (R Z7133 u28 28) u92 92)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z7773,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1137 7),(R u57 Z2524 57),(R Z5325 u124 124)⟩,⟨(R u1 Z398 1),(R (R (R Z1469 u30 30) u61 61) u157 157),(R u57 Z3031 57),(R (R (R Z5636 u48 48) u112 112) u124 124)⟩,⟨Z637,(R u65 Z1703 65),Z3696,Z6760⟩,⟨(R u65 Z843 65),Z2046,(R (R Z4876 u48 48) u112 112),Z7266⟩⟩,⟨⟨Z247,(R Z1203 u20 20),(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5417 u124 124)⟩,⟨Z457,Z1562,Z3255,(R (R Z5745 u115 115) u124 124)⟩,⟨Z679,(R u116 (R u100 Z1852 100) 116),(R (R Z4396 u48 48) u112 112),Z6880⟩,⟨Z917,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4947 u115 115),(R (R Z7452 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7649 u28 28) u92 92),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1044,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z5036 u48 48) u112 112) u114 114)⟩,⟨(R u71 Z318 71),(R u121 Z1279 121),(R (R Z2874 u115 115) u120 120),(R (R Z5501 u115 115) u124 124)⟩,⟨(R Z541 u107 107),Z1598,Z3384,(R (R Z5819 u48 48) u112 112)⟩,⟨(R u71 Z740 71),Z1919,Z4750,(R (R Z6998 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7745 u28 28) u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u43 Z2418 43),(R Z5274 u120 120)⟩,⟨(R u7 Z341 7),Z1379,(R u121 Z2957 121),(R (R Z5575 u114 114) u124 124)⟩,⟨Z583,(R (R Z1656 u94 94) u128 128),Z3521,(R (R Z5862 u114 114) u124 124)⟩,⟨Z790,(R u7 Z1996 7),Z4812,Z7163⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z7788,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R u71 Z1158 71),(R (R Z2556 u114 114) u115 115),(R (R Z5375 u48 48) u112 112)⟩,⟨(R u65 Z422 65),Z1490,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R Z5645 u115 115) u124 124)⟩,⟨Z649,Z1717,Z3866,Z6825⟩,⟨(R u65 Z856 65),(R (R Z2080 u112 112) u120 120),(R (R Z4885 u48 48) u112 112),Z7340⟩⟩,⟨⟨Z269,(R u84 Z1213 84),(R (R Z2766 u118 118) u125 125),(R Z5429 u124 124)⟩,⟨Z476,Z1577,(R (R Z3260 u125 125) u128 128),(R (R Z5761 u48 48) u112 112)⟩,⟨Z689,(R u116 (R u100 Z1860 100) 116),Z4468,Z6909⟩,⟨Z943,Z2166,Z4952,(R (R Z7512 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7535,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u116 (R u84 Z1000 84) 116),(R u43 Z2207 43),(R Z4977 u124 124)⟩,⟨Z289,(R u57 Z1239 57),Z2825,(R Z5459 u115 115)⟩,⟨Z485,Z1583,Z3321,(R (R (R Z5772 u48 48) u112 112) u124 124)⟩,⟨(R u7 Z710 7),Z1873,(R (R Z4624 u48 48) u112 112),Z6943⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7686,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1072,(R Z2347 u125 125),(R Z5052 u124 124)⟩,⟨(R u71 Z325 71),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5507 u120 120)⟩,⟨Z547,Z1604,Z3446,(R (R Z5835 u120 120) u124 124)⟩,⟨(R u71 Z751 71),Z1925,(R Z4782 u124 124),(R (R Z7043 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7759 u28 28) u92 92),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1123 u94 94),(R Z2451 u112 112),(R (R (R Z5296 u48 48) u112 112) u124 124)⟩,⟨(R u71 Z362 71),(R Z1388 u92 92),Z3018,(R (R Z5584 u120 120) u124 124)⟩,⟨(R Z598 u92 92),(R u65 Z1689 65),Z3550,(R Z5871 u124 124)⟩,⟨(R Z806 u112 112),(R u71 Z2016 71),Z4837,(R (R Z7248 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u71 Z1171 71),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z5390 u48 48) u112 112)⟩,⟨(R u65 Z431 65),(R Z1499 u125 125),Z3211,(R (R Z5710 u48 48) u112 112)⟩,⟨Z654,(R u100 Z1753 100),(R Z4115 u124 124),(R (R Z6844 u28 28) u92 92)⟩,⟨(R Z885 u20 20),(R u121 Z2117 121),(R (R Z4892 u114 114) u124 124),Z7440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7593 u28 28) u92 92),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u84 Z1008 84),(R u43 Z2252 43),(R Z5010 u124 124)⟩,⟨Z295,(R u57 Z1248 57),Z2829,(R Z5470 u120 120)⟩,⟨Z489,Z1588,Z3351,(R (R Z5781 u115 115) u124 124)⟩,⟨(R u7 Z719 7),Z1902,(R (R (R Z4668 u48 48) u112 112) u124 124),Z6978⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7702,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u126 (R u110 Z2391 110) 126),Z5212⟩,⟨(R u71 Z331 71),(R (R Z1338 u92 92) u122 122),(R u57 Z2941 57),(R Z5516 u115 115)⟩,⟨Z553,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3489,(R (R (R (R Z5845 u48 48) u112 112) u115 115) u124 124)⟩,⟨Z772,(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z4797 u124 124),(R (R Z7072 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7765 u28 28) u92 92),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1128 u94 94) u118 118),(R u57 Z2512 57),(R (R Z5310 u120 120) u124 124)⟩,⟨(R u71 Z369 71),(R Z1392 u92 92),(R u57 Z3022 57),Z5616⟩,⟨Z628,(R u65 Z1698 65),Z3647,Z6744⟩,⟨(R u1 Z814 1),(R u71 Z2022 71),(R Z4865 u120 120),(R (R Z7256 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1191,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z5401 u48 48) u112 112) u124 124)⟩,⟨Z452,Z1558,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z5736 u48 48) u112 112) u124 124)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z1817 u107 107) u115 115),Z4320,Z6853⟩,⟨(R u84 Z902 84),(R Z2131 u107 107),(R (R Z4901 u120 120) u124 124),(R (R Z7448 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7633 u28 28) u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u84 Z1017 84) u92 92),Z2295,(R Z5019 u124 124)⟩,⟨(R u7 Z304 7),(R u121 Z1271 121),Z2866,(R (R Z5494 u114 114) u115 115)⟩,⟨(R u43 Z503 43),Z1592,Z3357,(R Z5787 u120 120)⟩,⟨(R u71 Z733 71),Z1909,(R Z4746 u115 115),(R (R Z6995 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7742 u28 28) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1088,Z2401,(R Z5245 u124 124)⟩,⟨(R u7 Z337 7),(R (R Z1363 u28 28) u155 155),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5549 u124 124)⟩,⟨Z564,(R (R Z1653 u92 92) u94 94),Z3505,(R (R (R Z5855 u114 114) u115 115) u124 124)⟩,⟨(R Z784 u48 48),(R u7 Z1984 7),(R Z4808 u115 115),Z7141⟩⟩,⟨⟨⟨(R Z163 u36 36),Z7775,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u7 Z1143 7),(R u57 Z2525 57),(R Z5338 u124 124)⟩,⟨(R u65 Z415 65),(R (R (R Z1470 u30 30) u61 61) u157 157),(R u57 (R u43 Z3032 43) 57),(R (R Z5637 u48 48) u112 112)⟩,⟨Z641,(R u65 Z1704 65),Z3756,(R (R Z6783 u28 28) u92 92)⟩,⟨(R u65 Z849 65),(R Z2054 u48 48),(R Z4881 u124 124),Z7267⟩⟩,⟨⟨Z265,(R Z1205 u20 20),Z2758,(R (R Z5424 u48 48) u112 112)⟩,⟨Z459,Z1563,Z3257,(R Z5748 u124 124)⟩,⟨Z680,(R u116 (R u100 Z1854 100) 116),(R Z4413 u124 124),Z6882⟩,⟨(R Z938 u20 20),(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4949 u120 120),Z7458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7651 u28 28) u92 92),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1046,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z5040 u48 48) u112 112) u124 124)⟩,⟨(R u71 Z320 71),(R u121 Z1280 121),(R Z2875 u120 120),(R Z5502 u115 115)⟩,⟨(R Z543 u107 107),Z1600,Z3388,(R (R (R Z5821 u48 48) u112 112) u124 124)⟩,⟨(R u71 Z742 71),Z1920,Z4774,(R (R Z7000 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7750 u28 28) u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),Z2441,(R Z5275 u124 124)⟩,⟨(R u7 Z342 7),Z1381,(R u121 Z2961 121),(R Z5576 u114 114)⟩,⟨Z585,(R (R (R Z1658 u92 92) u94 94) u128 128),Z3524,(R (R Z5864 u115 115) u124 124)⟩,⟨Z795,(R u7 Z1997 7),Z4813,Z7176⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z7793,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u71 Z1163 71),Z2570,(R Z5377 u115 115)⟩,⟨(R u65 Z424 65),(R (R Z1495 u94 94) u125 125),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z5646 u115 115)⟩,⟨Z650,Z1718,Z3868,(R (R Z6839 u28 28) u92 92)⟩,⟨Z864,Z2083,(R (R (R Z4886 u48 48) u112 112) u120 120),(R (R Z7358 u28 28) u92 92)⟩⟩,⟨⟨Z270,(R u84 Z1219 84),(R (R Z2767 u118 118) u125 125),Z5433⟩,⟨Z478,Z1578,(R (R Z3261 u125 125) u128 128),(R (R (R Z5768 u48 48) u112 112) u114 114)⟩,⟨(R u110 Z691 110),(R u116 (R u100 Z1863 100) 116),(R Z4548 u124 124),Z6911⟩,⟨(R u84 Z945 84),Z2171,Z4953,Z7518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7538,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1002 84),Z2242,Z4978⟩,⟨Z290,(R u57 Z1242 57),Z2826,(R Z5462 u124 124)⟩,⟨Z486,Z1584,Z3323,(R (R Z5773 u48 48) u112 112)⟩,⟨(R u7 Z713 7),Z1876,(R Z4644 u124 124),(R (R Z6949 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7693 u28 28) u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1073,(R u126 (R u110 Z2380 110) 126),(R (R Z5054 u120 120) u124 124)⟩,⟨(R u71 Z326 71),Z1322,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5508 u124 124)⟩,⟨Z548,Z1605,Z3469,(R Z5837 u124 124)⟩,⟨Z758,Z1928,Z4783,Z7044⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7760 u28 28) u92 92),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1124 u94 94) u118 118),(R (R Z2452 u107 107) u112 112),(R (R Z5297 u48 48) u112 112)⟩,⟨(R u71 Z363 71),(R Z1389 u92 92),(R u57 Z3019 57),(R Z5586 u124 124)⟩,⟨Z599,(R u65 Z1692 65),Z3609,(R (R Z5872 u120 120) u124 124)⟩,⟨(R Z807 u112 112),(R u71 Z2018 71),(R Z4857 u124 124),(R (R Z7250 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u71 Z1172 71),Z2632,(R Z5395 u124 124)⟩,⟨Z436,Z1553,Z3231,(R Z5715 u124 124)⟩,⟨Z657,(R Z1763 u114 114),(R Z4116 u124 124),(R (R Z6845 u28 28) u92 92)⟩,⟨(R Z887 u20 20),(R u121 Z2119 121),(R Z4894 u115 115),(R (R Z7444 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7601,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 (R u84 Z1009 84) 116),Z2258,(R (R Z5014 u48 48) u112 112)⟩,⟨Z296,(R u121 Z1265 121),Z2830,(R Z5471 u124 124)⟩,⟨Z490,Z1589,Z3352,(R Z5783 u120 120)⟩,⟨(R u7 Z720 7),Z1903,(R (R Z4672 u48 48) u112 112),(R (R Z6982 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7727,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1077,(R u126 (R u110 Z2393 110) 126),(R (R Z5215 u48 48) u112 112)⟩,⟨(R u71 Z332 71),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2945 57),(R Z5519 u124 124)⟩,⟨Z555,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3498,(R (R (R Z5848 u48 48) u112 112) u124 124)⟩,⟨Z779,Z1957,Z4798,Z7124⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7767 u28 28) u92 92),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1132 7),(R u57 Z2515 57),(R Z5312 u124 124)⟩,⟨(R u71 Z370 71),Z1447,(R u57 Z3029 57),(R Z5630 u124 124)⟩,⟨Z631,(R u65 Z1700 65),Z3649,(R (R Z6754 u28 28) u92 92)⟩,⟨(R u1 Z817 1),(R u71 Z2023 71),(R Z4866 u124 124),Z7261⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1197,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z5402 u48 48) u112 112)⟩,⟨Z453,Z1559,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5741 u114 114) u124 124)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u116 (R u100 Z1847 100) 116),(R (R Z4344 u48 48) u112 112),Z6855⟩,⟨(R u84 Z904 84),Z2138,(R Z4903 u124 124),(R (R Z7449 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7639,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,Z2310,Z5020⟩,⟨(R u7 Z314 7),(R u121 Z1274 121),(R (R Z2872 u115 115) u120 120),(R (R Z5497 u114 114) u124 124)⟩,⟨Z514,Z1594,Z3373,(R Z5788 u124 124)⟩,⟨(R u71 Z736 71),Z1911,(R Z4748 u120 120),(R (R Z6996 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7743 u28 28) u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R u43 Z2412 43),(R Z5266 u124 124)⟩,⟨(R u7 Z339 7),(R (R Z1364 u28 28) u155 155),(R u121 Z2955 121),Z5550⟩,⟨Z573,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3506,(R (R Z5858 u114 114) u124 124)⟩,⟨Z785,(R u7 Z1987 7),(R Z4810 u120 120),Z7142⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z7778,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u7 Z1146 7),(R u121 Z2550 121),(R Z5350 u124 124)⟩,⟨(R u65 Z418 65),Z1484,(R u57 (R u43 Z3034 43) 57),(R (R Z5641 u114 114) u124 124)⟩,⟨Z646,Z1706,Z3823,(R (R Z6808 u28 28) u92 92)⟩,⟨(R u65 Z851 65),(R u100 Z2057 100),(R (R (R Z4883 u48 48) u112 112) u114 114),Z7278⟩⟩,⟨⟨Z267,(R Z1207 u20 20),Z2761,(R Z5425 u114 114)⟩,⟨Z469,Z1566,(R (R Z3258 u125 125) u128 128),(R (R Z5750 u120 120) u124 124)⟩,⟨(R u110 Z682 110),(R u116 (R u100 Z1856 100) 116),(R Z4416 u124 124),(R (R Z6891 u28 28) u92 92)⟩,⟨(R Z940 u20 20),(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4950 u124 124),(R (R Z7502 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7657,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1058,(R u110 Z2323 110),(R (R Z5041 u48 48) u112 112)⟩,⟨(R u71 Z321 71),Z1288,(R (R Z2876 u115 115) u120 120),(R Z5504 u124 124)⟩,⟨(R Z544 u107 107),Z1601,Z3422,(R (R Z5826 u114 114) u124 124)⟩,⟨(R u71 Z745 71),Z1921,(R (R Z4777 u48 48) u112 112),Z7006⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7754 u28 28) u92 92),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1103,(R (R Z2448 u107 107) u112 112),(R (R Z5285 u48 48) u112 112)⟩,⟨(R u7 Z343 7),Z1384,(R u121 Z2962 121),(R (R Z5579 u115 115) u124 124)⟩,⟨(R Z593 u92 92),(R u1 Z1663 1),Z3545,(R (R (R Z5866 u115 115) u120 120) u124 124)⟩,⟨Z796,(R u71 Z2007 71),(R Z4824 u124 124),(R (R Z7178 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z7795,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u71 Z1165 71),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z5379 u120 120)⟩,⟨(R u65 Z427 65),(R (R Z1496 u94 94) u125 125),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5648 u124 124)⟩,⟨Z651,Z1729,(R (R Z4024 u48 48) u112 112),(R (R Z6841 u28 28) u92 92)⟩,⟨Z869,(R u57 (R u43 Z2086 43) 57),(R (R (R Z4887 u48 48) u112 112) u124 124),Z7367⟩⟩,⟨⟨Z285,(R u84 Z1220 84),(R (R Z2769 u118 118) u125 125),(R Z5437 u114 114)⟩,⟨Z480,Z1580,(R Z3263 u125 125),(R (R (R Z5769 u48 48) u112 112) u115 115)⟩,⟨(R u110 Z696 110),(R u116 (R u100 Z1864 100) 116),(R Z4583 u124 124),Z6912⟩,⟨(R Z969 u115 115),(R u110 Z2175 110),(R Z4964 u124 124),(R (R Z7526 u28 28) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14452 ok14452)
