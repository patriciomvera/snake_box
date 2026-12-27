import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s21514 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9329164408) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 954863185017077814) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 93468420816916) (lf 6376005711) (lf 6376005711)) (lf 3211535)) (node (node (lf 1663115) (lf 1035911485635477528) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 8412616123096857378880) (lf 1450033) (lf 1450033)) (node (lf 117112082825364) (lf 122056931524646) (lf 117112082825364) (lf 117112082825364)) (lf 3539285)) (node (node (lf 5704687637) (lf 963864886311043116) (lf 5704687637) (lf 5704687637)) (node (lf 35738356244535) (lf 1026930674257133640) (lf 35738356244535) (lf 35738356244535)) (lf 123710025212113) (lf 918828891043889196)) (node (node (lf 2214846487) (lf 8265096207105371308084) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 1026940569861783642) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438324271) (lf 1008911878976176192))) (node (node (node (lf 1597579) (lf 8412535036313332006936) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 918839882200645690) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 93468555034646) (lf 16040714439) (lf 16040714439)) (lf 3522845)) (node (node (lf 1433739) (lf 819749694074175532) (lf 1433739) (lf 1433739)) (node (lf 1450129) (lf 954868682172563520) (lf 1450129) (lf 1450129)) (node (lf 1108003719927611542) (lf 130853695766576) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3539297)) (node (node (lf 47832447000599) (lf 94566456688684) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565935550638) (lf 1008918473831350348) (lf 105565935550638) (lf 105565935550638)) (lf 15504007363) (lf 864790093830291508)) (node (node (lf 35736342700049) (lf 981883683269722164) (lf 35736342700049) (lf 35736342700049)) (node (lf 40136939708425) (lf 1035953267077333092) (lf 40136939708425) (lf 40136939708425)) (lf 1666396739890462770) (lf 1035937872303685643))) (node (node (node (lf 11074117765) (lf 7896107267041817853976) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 954875276826345530) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 96767358402586) (lf 14027432081) (lf 14027432081)) (lf 3309873)) (node (node (lf 5436219409) (lf 94566456180780) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856916) (lf 8486529200181396406336) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101305051) (lf 122059347443786) (lf 15101305051) (lf 15101305051)) (lf 3187075)) (node (node (lf 18143619751945) (lf 1008905279020417076) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 8265123246295321624660) (lf 5033746499) (lf 5033746499)) (lf 7449927751) (lf 98965375664180)) (node (node (lf 11208532131) (lf 864791188308705334) (lf 11208532131) (lf 11208532131)) (node (lf 114362699776136) (lf 107761266884616) (lf 114362699776136) (lf 114362699776136)) (lf 7986798679) (lf 116557561544788))) (node (node (node (lf 9739988966106397196292) (lf 954846692342661144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 1026943867054456890) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 93469226123296) (lf 14295916691) (lf 14295916691)) (lf 3309887)) (node (node (lf 12013707411) (lf 900814491930394668) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 8412670170690432434248) (lf 135802505322663) (lf 135802505322663)) (lf 69825364451407) (lf 918817895927611416)) (node (node (lf 6107160603) (lf 7896107282434980642868) (lf 6107160603) (lf 6107160603)) (node (lf 125908377182403) (lf 981902374564741206) (lf 125908377182403) (lf 125908377182403)) (lf 8121016393) (lf 126450682773515)) (node (node (lf 15369281699) (lf 8486367065097252634678) (lf 15369281699) (lf 15369281699)) (node (lf 5436448837) (lf 93467883945996) (lf 5436448837) (lf 5436448837)) (lf 3252619) (lf 123154631426144)))) (node (node (node (node (lf 548883) (lf 8486276976612030644248) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 981884782781349942) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 1212436) (lf 7449731147) (lf 7449731147)) (lf 3162391)) (node (node (lf 112711552868493) (lf 810742494819418156) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369121227842879504) (lf 7822338327135587500096) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641470487) (lf 107763548586026) (lf 52232641470487) (lf 52232641470487)) (lf 3391835)) (node (node (lf 117110136283283) (lf 8486511174787770613804) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356211759) (lf 109959216709704) (lf 35738356211759) (lf 35738356211759)) (lf 123709958095008) (lf 981879286095626284)) (node (node (lf 6375596059) (lf 954862085505450036) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 119855224012890) (lf 127007486189767) (lf 127007486189767)) (lf 16040911055) (lf 1026926277485690944))) (node (node (node (lf 7158066364012550996100) (lf 954846689523875864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 105560230330426) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395977) (lf 122055857782806) (lf 53331750395977) (lf 53331750395977)) (lf 3211559)) (node (node (lf 1695919) (lf 8412535047308448284716) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 963875880487796800) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 1605700) (lf 52232909840411) (lf 52232909840411)) (lf 3342703)) (node (node (lf 84023517546408279781031942) (lf 7822239241346715402292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 1026932872340865100) (lf 1581121) (lf 1581121)) (lf 6778806309) (lf 963869285364187188)) (node (node (lf 106113677861009) (lf 1008905280631341108) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120437257) (lf 126451891126374) (lf 44535120437257) (lf 44535120437257)) (lf 1859795) (lf 109960223457352))) (node (node (node (lf 13221798021) (lf 8486403077401597247512) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 112158239719482) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206673) (lf 122056126218266) (lf 15101206673) (lf 15101206673)) (lf 3506485)) (node (node (lf 14026940557) (lf 8412580083304722071596) (lf 14026940557) (lf 14026940557)) (node (lf 103366241173668) (lf 1035933474525855808) (lf 103366241173668) (lf 103366241173668)) (lf 15101305037) (lf 3383707)) (node (node (lf 88520954929301) (lf 98964100038708) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235326147) (lf 8486511196778003169364) (lf 15235326147) (lf 15235326147)) (lf 131407143526567) (lf 963870384875814966)) (node (node (lf 11476983971) (lf 981884780365168694) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 6272559594774731063308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 135805122822326) (lf 1026938369496236043))) (node (node (node (lf 10268778629) (lf 8412697165899917639704) (lf 10268778629) (lf 10268778629)) (node (lf 4228243499) (lf 1035953265466703930) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 104464342564896) (lf 14698569923) (lf 14698569923)) (lf 3440961)) (node (node (lf 12013756563) (lf 8265060173910305767468) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 8043744296414825070664) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025162959) (lf 1026904286984699928)) (node (node (lf 119857170497674) (lf 8486403092794760036404) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111478853765) (lf 8486529212276024311894) (lf 117111478853765) (lf 117111478853765)) (lf 7181459531) (lf 8053538827)) (node (node (lf 11611185285) (lf 8412616117599299239990) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082885) (lf 122055186694156) (lf 114912724082885) (lf 114912724082885)) (lf 3449251) (lf 125353654567012)))) (node (node (node (node (lf 1204357) (lf 7379508360984463310872) (lf 1204357) (lf 1204357)) (node (lf 11879637129) (lf 8486529194683838267446) (lf 11879637129) (lf 11879637129)) (node (lf 14027448523) (lf 111060607123476) (lf 14027448523) (lf 14027448523)) (lf 3293463)) (node (node (lf 7527046280383705464964) (lf 7822230229749414133804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 8486421113790339317824) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419007622332438) (lf 111062083518506) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277151)) (node (node (lf 117110136283269) (lf 1026915280154820652) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956063) (lf 954875278302806092) (lf 69823350956063) (lf 69823350956063)) (lf 1859683) (lf 1035922479140667403)) (node (node (lf 1318945) (lf 8486466143189543338036) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1026943868396666976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1949904) (lf 105562176946240))) (node (node (node (lf 4630618117) (lf 83571339903000) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 954873077803057210) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448525) (lf 6272613645666841002010) (lf 14027448525) (lf 14027448525)) (lf 3195179)) (node (node (lf 2214731789) (lf 819749698637578284) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 8486484164185122619456) (lf 12282405043) (lf 12282405043)) (node (lf 1558295504352788506) (lf 1818718) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3539315)) (node (node (lf 118209782145171) (lf 819754095341912116) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047604256) (lf 1035940072937799756) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 6778560549) (lf 1026919677798285323)) (node (node (lf 123156108083344) (lf 1026919679140855860) (lf 123156108083344) (lf 123156108083344)) (node (lf 110514274869385) (lf 82472499068936) (lf 110514274869385) (lf 110514274869385)) (lf 2023543) (lf 109960491941960))) (node (node (node (lf 319495) (lf 8412634115505134338072) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1035944469373550650) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 111061009776666) (lf 6107603027) (lf 6107603027)) (lf 3522871)) (node (node (lf 11879587985) (lf 7527172396562072010796) (lf 11879587985) (lf 11879587985)) (node (lf 103366241058964) (lf 105561572966464) (lf 103366241058964) (lf 103366241058964)) (lf 53332690034767) (lf 3539327)) (node (node (lf 720660063086346376) (lf 7822284277342989189172) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235375299) (lf 1026937270387376212) (lf 15235375299) (lf 15235375299)) (lf 131407143297191) (lf 105562176487482)) (node (node (lf 15235113123) (lf 100062672142390) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 6272586616372495335436) (lf 927853687049044106) (lf 927853687049044106)) (lf 69826438225983) (lf 1035947767908483083))) (node (node (node (lf 7379382255801213173892) (lf 8412724187497681911832) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 126450951569466) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647124) (lf 122056528871456) (lf 186922681647124) (lf 186922681647124)) (lf 3162439)) (node (node (lf 1677893651) (lf 918828890037256236) (lf 1677893651) (lf 1677893651)) (node (lf 1414164371814629418) (lf 8265123239698251857992) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123160269340878) (lf 810742500255236140)) (node (node (lf 2214813709) (lf 8265060178308352278580) (lf 2214813709) (lf 2214813709)) (node (lf 125907840311429) (lf 1035945570495938646) (lf 125907840311429) (lf 125907840311429)) (lf 876645) (lf 8456192011)) (node (node (lf 15369281669) (lf 8265060179407863906358) (lf 15369281669) (lf 15369281669)) (node (lf 114912724033677) (lf 7453178241490100633620) (lf 114912724033677) (lf 114912724033677)) (lf 3178761) (lf 126450951569419)))) (node (node (node (node (lf 1335431) (lf 8412526029114077249560) (lf 1335431) (lf 1335431)) (node (lf 96768164659336) (lf 1035927978309894198) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893198023) (lf 84672461881366) (lf 13893198023) (lf 13893198023)) (lf 3375389)) (node (node (lf 1187979) (lf 8486313016404165951532) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 8265096213702441074752) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 104465416306736) (lf 122609976533143) (lf 122609976533143)) (lf 3408225)) (node (node (lf 7822230218758660702340) (lf 1035922480349102124) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823216705567) (lf 981896876067078220) (lf 69823216705567) (lf 69823216705567)) (lf 6913024035) (lf 94567329103916)) (node (node (lf 4362346521) (lf 8412697181293080428596) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 123153758896224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1704112) (lf 1008916276754251848))) (node (node (node (lf 10000343173) (lf 8412580072309605793816) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1035937872303685690) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 90170288537626) (lf 123709085556937) (lf 123709085556937)) (lf 3178801)) (node (node (lf 3288473609) (lf 963864884029112364) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 8486511185782886891584) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867210) (lf 108864805060676) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424633)) (node (node (lf 1253401) (lf 900818886352912436) (lf 1253401) (lf 1253401)) (node (lf 869299194305052832) (lf 8043744303011894837332) (lf 869299194305052832) (lf 869299194305052832)) (lf 125909249589412) (lf 98965375500340)) (node (node (lf 2617548835) (lf 1035926878798266420) (lf 2617548835) (lf 2617548835)) (node (lf 936859236700815496) (lf 104462731952136) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121147447) (lf 1035940071326973963))) (node (node (node (lf 1368199) (lf 8412670144302153367576) (lf 1368199) (lf 1368199)) (node (lf 846771849111306380) (lf 1026938369496236090) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586627) (lf 130852219371546) (lf 6107586627) (lf 6107586627)) (lf 3506491)) (node (node (lf 1812111379) (lf 8265042159511796252716) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 8486421118188385828936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825498701903) (lf 810731505138958360)) (node (node (lf 87971199107208) (lf 8486367063997741006900) (lf 87971199107208) (lf 87971199107208)) (node (lf 117111478853827) (lf 1035944470984310868) (lf 117111478853827) (lf 117111478853827)) (lf 1071983720075411622) (lf 117656804573242)) (node (node (lf 55528894275589) (lf 7527136373262611120182) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 87970325725196) (lf 1679437) (lf 1679437)) (lf 1720444884026638398) (lf 119856096542810))) (node (node (node (lf 614411) (lf 8486529178191163850776) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 7822320312737077985344) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 111061680865316) (lf 117112149942421) (lf 117112149942421)) (lf 3375445)) (node (node (lf 3556974613) (lf 954857686116761644) (lf 3556974613) (lf 3556974613)) (node (lf 12953559213) (lf 8486511190180933402696) (lf 12953559213) (lf 12953559213)) (lf 193520556818464) (lf 900814488306286599)) (node (node (lf 156132798840844) (lf 918833288083767348) (lf 156132798840844) (lf 156132798840844)) (node (lf 8412670170696942895236) (lf 1008926170412744794) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 827437) (lf 954868679756480519)) (node (node (lf 10846928735012479320070) (lf 8265096208204882935862) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990904631520952460) (lf 7453205263087864905748) (lf 990904631520952460) (lf 990904631520952460)) (lf 3178765) (lf 126452293746695))))) (node (node (node (node (node (lf 286725) (lf 7379472332187444281368) (lf 286725) (lf 286725)) (node (lf 12282355879) (lf 8412679167994082541622) (lf 12282355879) (lf 12282355879)) (node (lf 7449747535) (lf 93468420816916) (lf 7449747535) (lf 7449747535)) (lf 3244303)) (node (node (lf 1155085) (lf 83570937643032) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 8486403099391829803072) (lf 35737416622125) (lf 35737416622125)) (node (lf 990909030104334484) (lf 104464745218086) (lf 990909030104334484) (lf 990909030104334484)) (lf 3359063)) (node (node (lf 46732801122309) (lf 981879284820557868) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356244527) (lf 1026930674659786824) (lf 35738356244527) (lf 35738356244527)) (lf 123710025113761) (lf 918828887084204043)) (node (node (lf 6375612447) (lf 8412670159695316156468) (lf 6375612447) (lf 6375612447)) (node (lf 118210990497987) (lf 1026940570264436826) (lf 118210990497987) (lf 118210990497987)) (lf 69826438291535) (lf 1026926274868150279))) (node (node (node (lf 1335443) (lf 819738702179123224) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 954868679756480570) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 96767089967126) (lf 16040845519) (lf 16040845519)) (lf 3277089)) (node (node (lf 1695883) (lf 7084369473998944649260) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 954868682575216704) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568553853078) (lf 108864402407486) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162479)) (node (node (lf 84022336846697872777953286) (lf 819754092120686644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12886466742) (lf 1008918474770874444) (lf 12886466742) (lf 12886466742)) (lf 15504007331) (lf 918833289090400308)) (node (node (lf 53330676293657) (lf 8412724202890844700724) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416071) (lf 125352379498596) (lf 5436416071) (lf 5436416071)) (lf 2023651) (lf 109958276907015))) (node (node (node (lf 13221601413) (lf 8043681219631762702360) (lf 13221601413) (lf 13221601413)) (node (lf 3288703013) (lf 1008918473160097850) (lf 3288703013) (lf 3288703013)) (node (lf 15101206729) (lf 96767358402586) (lf 15101206729) (lf 15101206729)) (lf 3375413)) (node (node (lf 9731940489) (lf 7379562415175108132908) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 1026926275271098432) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853205) (lf 130856782774366) (lf 14832853205) (lf 14832853205)) (lf 3219847)) (node (node (lf 1261025489527685140) (lf 1026919677798334516) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 13356277955) (lf 981901275053113428) (lf 13356277955) (lf 13356277955)) (lf 7449927719) (lf 100064618299446)) (node (node (lf 11476967587) (lf 900819985864540214) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 108860778528776) (lf 1663051) (lf 1663051)) (lf 16577781975) (lf 116557293273172))) (node (node (node (lf 9740205138888510980100) (lf 8412679151501408124952) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 1035951066443415610) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 108862389141536) (lf 14698602707) (lf 14698602707)) (lf 3350935)) (node (node (lf 14161191059) (lf 7822338316140471222316) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 8486457146985404858440) (lf 855784546461073558) (lf 855784546461073558)) (lf 69825364418639) (lf 954846692946640920)) (node (node (lf 3959644179) (lf 8043681235024925491252) (lf 3959644179) (lf 3959644179)) (node (lf 117111747322053) (lf 981902374967394390) (lf 117111747322053) (lf 117111747322053)) (lf 8121000009) (lf 9329000506)) (node (node (lf 99517413499043) (lf 864791191127326774) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 96766418878476) (lf 44535388872717) (lf 44535388872717)) (lf 3260675) (lf 1035953265466703879)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774702706844860440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8412724203990356328502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 104463537258516) (lf 6375989319) (lf 6375989319)) (lf 3211543)) (node (node (lf 112711552835717) (lf 7084360466799689891884) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 8043699256020504772672) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 111062083518506) (lf 52232641372183) (lf 52232641372183)) (lf 3440987)) (node (node (lf 99516071190661) (lf 1008900881645305900) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738356211743) (lf 109959619362888) (lf 35738356211743) (lf 35738356211743)) (lf 1013431976714698912) (lf 1008900883591462956)) (node (node (lf 4228112407) (lf 8043744285419708792884) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 119855224127578) (lf 127008023060679) (lf 127008023060679)) (lf 16040911023) (lf 1035933474257108999))) (node (node (node (lf 872488965) (lf 1026904284635545624) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 105561169854522) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 104463671476246) (lf 53331750363153) (lf 53331750363153)) (lf 3227943)) (node (node (lf 927837190414745734) (lf 8486322023603420708908) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3557187619) (lf 963875881829974080) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224275530) (lf 1622086) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359091)) (node (node (lf 100615582834835) (lf 8043600170231632674868) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356162593) (lf 1026932873280389196) (lf 35738356162593) (lf 35738356162593)) (lf 827461) (lf 1008905281906409524)) (node (node (lf 123705863905425) (lf 1008905281033994292) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899512329) (lf 126452293894246) (lf 4899512329) (lf 4899512329)) (lf 1859763) (lf 109960491892808))) (node (node (node (lf 1105927) (lf 900803495471939608) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 112158642372666) (lf 103915460059277) (lf 103915460059277)) (node (lf 8265082710607389065360) (lf 104463939911706) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3522869)) (node (node (lf 10805715081) (lf 8486367059599694495788) (lf 10805715081) (lf 10805715081)) (node (lf 103366241173652) (lf 1035933475868033088) (lf 103366241173652) (lf 103366241173652)) (lf 14832804045) (lf 3408255)) (node (node (lf 84122774184073) (lf 98964502691892) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624729795) (lf 1008922872817385556) (lf 13624729795) (lf 13624729795)) (lf 127008828350631) (lf 100064887128118)) (node (node (lf 12013854883) (lf 1008906378532044854) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 81373255860236) (lf 120410416455883) (lf 120410416455883)) (lf 25233924214) (lf 117656804851798))) (node (node (node (lf 10268844169) (lf 981868288764755992) (lf 10268844169) (lf 10268844169)) (node (lf 7449468971) (lf 125351439925306) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 107762877497376) (lf 14698569875) (lf 14698569875)) (lf 3506497)) (node (node (lf 14161240211) (lf 8412634126500250615852) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 8265105225299742343240) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 122610245099727) (lf 1026904284635267083)) (node (node (lf 14631002250) (lf 900818888634728500) (lf 14631002250) (lf 14631002250)) (node (lf 125907571875973) (lf 1026938369899003990) (lf 125907571875973) (lf 125907571875973)) (lf 7181459499) (lf 9329115194)) (node (node (lf 15369347237) (lf 900819988146356278) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 82473304375316) (lf 114912724082829) (lf 114912724082829)) (lf 3514795) (lf 125352782102535)))) (node (node (node (node (lf 1335429) (lf 7822230218754297856024) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 1026920777712959542) (lf 11879620745) (lf 11879620745)) (node (lf 14027448519) (lf 114359142055956) (lf 14027448519) (lf 14027448519)) (lf 3326231)) (node (node (lf 918828891648401546) (lf 8043591158634331406380) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460909) (lf 918839884214009920) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631495) (lf 122057199960106) (lf 122609976631495) (lf 122609976631495)) (lf 3318163)) (node (node (lf 810731505810817156) (lf 1026915281094344748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576148527) (lf 954875279242330188) (lf 34638576148527) (lf 34638576148527)) (lf 6913040483) (lf 1035922481624170540)) (node (node (lf 2214846489) (lf 963869283418030132) (lf 2214846489) (lf 2214846489)) (node (lf 8486430125394151096454) (lf 1026943868799320160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1949872) (lf 105562176995392))) (node (node (node (lf 2483200005) (lf 7379562404179991855128) (lf 2483200005) (lf 2483200005)) (node (lf 94569476931722) (lf 981894675969933370) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573321) (lf 87971265249306) (lf 123709085573321) (lf 123709085573321)) (lf 3244331)) (node (node (lf 3288473613) (lf 864785690750566444) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 981890279936835648) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350171) (lf 1949806) (lf 122610379350171) (lf 122610379350171)) (lf 3252619)) (node (node (lf 819738705199775878) (lf 819754096281436212) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 175926222913568) (lf 112158239965260) (lf 175926222913568) (lf 175926222913568)) (lf 125909316706469) (lf 1026919680415924276)) (node (node (lf 123158188531864) (lf 1026919679543509044) (lf 123158188531864) (lf 123158188531864)) (node (lf 114912455614601) (lf 84671522357256) (lf 114912455614601) (lf 114912455614601)) (lf 8523817079) (lf 963882479503720524))) (node (node (node (lf 581639) (lf 8486421091800106762264) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 116555346772026) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107619411) (lf 8191264180520473935898) (lf 6107619411) (lf 6107619411)) (lf 3359035)) (node (node (lf 14027071633) (lf 7822320301741961707564) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 7896125307828606435400) (lf 1499191) (lf 1499191)) (lf 69825498701915) (lf 83571943604235)) (node (node (lf 720660063086346376) (lf 8043645206227906461748) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 1026937271326900308) (lf 1613893) (lf 1613893)) (lf 135805189808295) (lf 105562444922938)) (node (node (lf 1351717) (lf 100063611666486) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 7453178237092054122508) (lf 981897982156300426) (lf 981897982156300426)) (lf 1720444884563640414) (lf 1035947770391609434))) (node (node (node (lf 106507) (lf 8486511163792654336024) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 8053932090) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 130852622024736) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3342667)) (node (node (lf 3556941843) (lf 918828890439909420) (lf 3556941843) (lf 3556941843)) (node (lf 1414164371814629402) (lf 8412697192288196706376) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 122610177982670) (lf 819749699509993516)) (node (node (lf 1812111373) (lf 8412634130898297126964) (lf 1812111373) (lf 1812111373)) (node (lf 125908377182341) (lf 117655798104150) (lf 125908377182341) (lf 125908377182341)) (lf 876621) (lf 9329164346)) (node (node (lf 8412526040113556504708) (lf 8412634131997808754742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 990906280989769924) (lf 84672327663636) (lf 990906280989769924) (lf 990906280989769924)) (lf 3211529) (lf 126453166194790)))) (node (node (node (node (lf 1597575) (lf 8486313005409049673752) (lf 1597575) (lf 1597575)) (node (lf 11141415048) (lf 100063612059702) (lf 11141415048) (lf 11141415048)) (node (lf 14966972619) (lf 87970996813846) (lf 14966972619) (lf 14966972619)) (lf 3391773)) (node (node (lf 1187975) (lf 810742498040643628) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 8412670166292385923136) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553951430) (lf 107763951239216) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3440993)) (node (node (lf 954862087049461892) (lf 1035922480751755308) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 96114251527134608588390430) (lf 981896877409255500) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15504023779) (lf 98965106671668)) (node (node (lf 6509830169) (lf 8486484157588052852788) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 123153759010912) (lf 1646665) (lf 1646665)) (lf 974931) (lf 1008916274136809483))) (node (node (node (lf 11074084997) (lf 8486367048604578218008) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 109958276907066) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432137) (lf 91269800181786) (lf 14027432137) (lf 14027432137)) (lf 3211569)) (node (node (lf 5435957257) (lf 1026915279751823404) (lf 5435957257) (lf 5435957257)) (node (lf 819754100241744018) (lf 1008911876761583680) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 999920078253867162) (lf 114362363281476) (lf 999920078253867162) (lf 999920078253867162)) (lf 3449251)) (node (node (lf 18143619768341) (lf 918833285130829876) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115624206496) (lf 8265105231896812109908) (lf 106115624206496) (lf 106115624206496)) (lf 15369535652) (lf 98965107179572)) (node (node (lf 2885984291) (lf 98964100431924) (lf 2885984291) (lf 2885984291)) (node (lf 936859236700815496) (lf 1114120) (lf 936859236700815496) (lf 936859236700815496)) (lf 8523800679) (lf 112159515033676))) (node (node (node (lf 1630343) (lf 8486457120597125791768) (lf 1630343) (lf 1630343)) (node (lf 846773498580074636) (lf 1035945568885194810) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150867) (lf 90170691190816) (lf 14430150867) (lf 14430150867)) (lf 3522875)) (node (node (lf 1812127763) (lf 8412616112101741101100) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 918844282260521032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825498701855) (lf 819738704125280280)) (node (node (lf 87971199090824) (lf 864790091615698996) (lf 87971199090824) (lf 87971199090824)) (node (lf 125907571876035) (lf 116556286476372) (lf 125907571876035) (lf 125907571876035)) (lf 1108012517094375590) (lf 125351036928007)) (node (node (lf 10773348923200854310916) (lf 7822284278442500816950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436448843) (lf 7453205258689818394636) (lf 5436448843) (lf 5436448843)) (lf 3187075) (lf 119855828156506))) (node (node (node (lf 1155211) (lf 1026904285038542872) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 7896107289032050409536) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 122056797306916) (lf 121510330671253) (lf 121510330671253)) (lf 3391829)) (node (node (lf 5704458261) (lf 954857687056285740) (lf 5704458261) (lf 5704458261)) (node (lf 12685058221) (lf 1008916274808094792) (lf 12685058221) (lf 12685058221)) (lf 1585320401457250336) (lf 900814488306286603)) (node (node (lf 156132396138508) (lf 918833288486420532) (lf 156132396138508) (lf 156132396138508)) (node (lf 8412670172895966150788) (lf 1008926171352268890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 630829) (lf 954868679756480523)) (node (node (lf 10847144907794593103878) (lf 8412670160794827784246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989720716) (lf 87970862596116) (lf 990906280989720716) (lf 990906280989720716)) (lf 3195149) (lf 126452293746699))))) (node (node (node (node (node (lf 286727) (lf 7527046284777389129752) (lf 286727) (lf 286727)) (node (lf 15503646887) (lf 963870384271835190) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 96766955749396) (lf 5302214727) (lf 5302214727)) (lf 3260687)) (node (node (lf 5167751181) (lf 83571340410904) (lf 5167751181) (lf 5167751181)) (node (lf 35737416605713) (lf 900825485704495168) (lf 35737416605713) (lf 35737416605713)) (node (lf 120960574849172) (lf 122056931524646) (lf 120960574849172) (lf 120960574849172)) (lf 3490135)) (node (node (lf 99516071190675) (lf 981879285223211052) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738356244511) (lf 1035937872572366920) (lf 35738356244511) (lf 35738356244511)) (lf 123709890896033) (lf 918828891312324652)) (node (node (lf 2080595991) (lf 954862084163272756) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 1035947769519194202) (lf 127007083520195) (lf 127007083520195)) (lf 69826438291503) (lf 1026926277217255488))) (node (node (node (lf 1597587) (lf 864774695634288664) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 1026926274868150330) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 104463671476246) (lf 1712209) (lf 1712209)) (lf 3227941)) (node (node (lf 1433735) (lf 7527091331768779194412) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 8412679173491640680512) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1556542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244399)) (node (node (lf 84023517438318590189256710) (lf 7084369478396991160372) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886466734) (lf 1008918475173527628) (lf 12886466734) (lf 12886466734)) (lf 1035953273856082082) (lf 954862086109429812)) (node (node (lf 53330676293649) (lf 8486511179185817124916) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120453641) (lf 125352782151780) (lf 44535120453641) (lf 44535120453641)) (lf 2023635) (lf 109958276907019))) (node (node (node (lf 11074183301) (lf 8265042148516679974936) (lf 11074183301) (lf 11074183301)) (node (lf 3288702989) (lf 1026932871938015290) (lf 3288702989) (lf 3288702989)) (node (lf 123709085524113) (lf 104463939911706) (lf 123709085524113) (lf 123709085524113)) (lf 3391797)) (node (node (lf 10805715085) (lf 7527136367765052981292) (lf 10805715085) (lf 10805715085)) (node (lf 169328347742228) (lf 1026926276210622528) (lf 169328347742228) (lf 169328347742228)) (lf 14832853197) (lf 3416479)) (node (node (lf 1261025489527685128) (lf 1035926877187293236) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 13624713411) (lf 981901275455766612) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 864791193073483830)) (node (node (lf 12013838499) (lf 918834384642457654) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 114358336749576) (lf 50032947060803) (lf 50032947060803)) (lf 16577781943) (lf 1026938369496236039))) (node (node (node (lf 9740205143287027277830) (lf 8486466127796380549144) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449485359) (lf 123152416636986) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1310752) (lf 14430134467) (lf 14430134467)) (lf 3375425)) (node (node (lf 10403111059) (lf 7896125292435443646508) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 954873079279550536) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 105784551419033653416149022) (lf 954846693215076376)) (node (node (lf 6107389979) (lf 8265042163909842763828) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 8412724221582542372950) (lf 125907840344261) (lf 125907840344261)) (lf 7449960547) (lf 8053538823)) (node (node (lf 125905692565667) (lf 864791192066850870) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436448781) (lf 104463000387596) (lf 5436448781) (lf 5436448781)) (lf 3293443) (lf 1035953265466703883)))) (node (node (node (node (lf 1106053) (lf 810731499703140376) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 1008906379203444790) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 107762072190996) (lf 7449731143) (lf 7449731143)) (lf 3227927)) (node (node (lf 774698310208405636) (lf 7379508371979579588652) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 8265060184905422045248) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 1392682) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490139)) (node (node (lf 117108257235077) (lf 1008900882584829996) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956087) (lf 8412670172889455689804) (lf 69823350956087) (lf 69823350956087)) (lf 123709957996704) (lf 1026915282100977708)) (node (node (lf 6375596055) (lf 8265105214304626065460) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 8486529217773582450784) (lf 127008023044291) (lf 127008023044291)) (lf 131407076245678) (lf 1035933476472012864))) (node (node (node (lf 2483101701) (lf 83569997725720) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 105561572507706) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396576851988690042896) (lf 111060741341206) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260711)) (node (node (lf 1187857) (lf 819749697295401004) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 8265123235300205346880) (lf 3557187603) (lf 3557187603)) (node (lf 1558297154224275482) (lf 1654858) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391859)) (node (node (lf 118207768879251) (lf 8264961099116549947444) (lf 118207768879251) (lf 118207768879251)) (node (lf 175926223028272) (lf 1026932873683042380) (lf 175926223028272) (lf 175926223028272)) (lf 827429) (lf 1026919677798285319)) (node (node (lf 123708011454617) (lf 8486529193584326639668) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436416009) (lf 8456700010) (lf 5436416009) (lf 5436416009)) (lf 1728691) (lf 109959619084295))) (node (node (node (lf 73735) (lf 900803496814116888) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1008922871206674490) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 107762474844186) (lf 1728595) (lf 1728595)) (lf 3359031)) (node (node (lf 11879456905) (lf 864785693569187884) (lf 11879456905) (lf 11879456905)) (node (lf 99517749035156) (lf 105561170198592) (lf 99517749035156) (lf 99517749035156)) (lf 1826911) (lf 3441023)) (node (node (lf 88520954929289) (lf 7379562419573154644020) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161600707) (lf 1008922873220038740) (lf 14161600707) (lf 14161600707)) (lf 135805726941383) (lf 100064618807350)) (node (node (lf 15235080355) (lf 1026920777309962294) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 7453151215494289850380) (lf 120410282221763) (lf 120410282221763)) (lf 1810621) (lf 117656804900950))) (node (node (node (lf 13490069641) (lf 981868289704280088) (lf 13490069641) (lf 13490069641)) (node (lf 4228243495) (lf 125352379449402) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 108862389141536) (lf 1744981) (lf 1744981)) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 8486421102795223040044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8412679177889687191624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123160269373654) (lf 83571944390680)) (node (node (lf 119857170497674) (lf 900818889976905780) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377247941) (lf 1026938370838528086) (lf 125908377247941) (lf 125908377247941)) (lf 7181262891) (lf 8456192007)) (node (node (lf 12148056197) (lf 900819989488533558) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 6272586620770541846548) (lf 112713566560397) (lf 112713566560397)) (lf 3547567) (lf 125352782102539)))) (node (node (node (node (lf 1597573) (lf 8043591147639215128600) (lf 1597573) (lf 1597573)) (node (lf 96768164659336) (lf 1026920779055136822) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966989007) (lf 130851816718356) (lf 14966989007) (lf 14966989007)) (lf 3424537)) (node (node (lf 918828891447050372) (lf 8264952087519248678956) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 918839885153534016) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 1441840) (lf 118211661586583) (lf 118211661586583)) (lf 3342687)) (node (node (lf 954846693886673028) (lf 1026915281496997932) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 954875279644983372) (lf 69823216705591) (lf 69823216705591)) (lf 7181475939) (lf 94567060553772)) (node (node (lf 4362346527) (lf 963869284760207412) (lf 4362346527) (lf 4362346527)) (node (lf 8486466154191170060422) (lf 1035951068054077536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15973613744) (lf 981894679258415176))) (node (node (node (lf 4630814725) (lf 7527136356769936703512) (lf 4630814725) (lf 4630814725)) (node (lf 95668988559498) (lf 1008916274136809530) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448521) (lf 7453205266386399789082) (lf 14027448521) (lf 14027448521)) (lf 3309867)) (node (node (lf 5435957261) (lf 900814488306401324) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 981890280339488832) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 111063425695806) (lf 122610245066907) (lf 122610245066907)) (lf 3375481)) (node (node (lf 963853893275631750) (lf 819754096684089396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115691323553) (lf 112158642618444) (lf 106115691323553) (lf 106115691323553)) (lf 15369781444) (lf 1035926877187244043)) (node (node (lf 123158188531856) (lf 1035926877456089140) (lf 123158188531856) (lf 123158188531856)) (node (lf 114912455598217) (lf 87970057289736) (lf 114912455598217) (lf 114912455598217)) (lf 8121147495) (lf 981896878281670732))) (node (node (node (lf 1122439) (lf 918817894920978456) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 116556286296122) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151171) (lf 114359544709146) (lf 5839151171) (lf 5839151171)) (lf 3391803)) (node (node (lf 1204243) (lf 7896107278036934131756) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8265060189303468556360) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034719) (lf 117656804573195)) (node (node (lf 87971199107220) (lf 8265006135112823734324) (lf 87971199107220) (lf 87971199107220)) (node (lf 46734412161093) (lf 1026937271729553492) (lf 46734412161093) (lf 46734412161093)) (lf 1108016365720846534) (lf 109960223064122)) (node (node (lf 55528894275619) (lf 100064014319670) (lf 55528894275619) (lf 55528894275619)) (node (lf 981896882577490058) (lf 84671790792716) (lf 981896882577490058) (lf 981896882577490058)) (lf 1720444884563640382) (lf 119856096428122))) (node (node (node (lf 221195) (lf 1008889887468552216) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 8456699962) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 93469494558756) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3391821)) (node (node (lf 5704425491) (lf 8412670155297269645356) (lf 5704425491) (lf 5704425491)) (node (lf 1414162721943142426) (lf 981894678385999944) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1843297) (lf 94567328596012)) (node (node (lf 2214764557) (lf 8486421107193269551156) (lf 2214764557) (lf 2214764557)) (node (lf 7822338331541218279556) (lf 117656200872022) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 876589) (lf 900825487650652224)) (node (node (lf 1368103) (lf 918834387998048310) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 6272613642368306118676) (lf 936861435992506508) (lf 936861435992506508)) (lf 3260681) (lf 126452897874022)))) (node (node (node (node (lf 1204363) (lf 810731502924365848) (lf 1204363) (lf 1204363)) (node (lf 11812520072) (lf 100064014827574) (lf 11812520072) (lf 11812520072)) (node (lf 16040714443) (lf 87970996813846) (lf 16040714443) (lf 16040714443)) (lf 3440925)) (node (node (lf 1433745) (lf 810742498980167724) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 8486457142587358347328) (lf 12953460881) (lf 12953460881)) (node (lf 999917328870719638) (lf 111062486171696) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490145)) (node (node (lf 954862087250813060) (lf 94566053920812) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 96114251522628260181950494) (lf 8412724216084984234060) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15369789635) (lf 98965375107124)) (node (node (lf 6509830161) (lf 981883681927544884) (lf 6509830161) (lf 6509830161)) (node (lf 44535120453701) (lf 1035953265735155812) (lf 44535120453701) (lf 44535120453701)) (lf 974899) (lf 1008916277022687304))) (node (node (node (lf 13221568645) (lf 864774699795087384) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 109959216431162) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 93468823470106) (lf 15101206733) (lf 15101206733)) (lf 3244337)) (node (node (lf 3288604689) (lf 1035922479140782124) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1008911877701107776) (lf 1482805) (lf 1482805)) (node (lf 999920078253801626) (lf 114362497499206) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506553)) (node (node (lf 13745439023113) (lf 954862082686664756) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115489988768) (lf 8412679184486756958292) (lf 106115489988768) (lf 106115489988768)) (lf 1892455) (lf 98965107228724)) (node (node (lf 2886000675) (lf 98964503085108) (lf 2886000675) (lf 2886000675)) (node (lf 110514207752328) (lf 122054918258696) (lf 110514207752328) (lf 110514207752328)) (lf 8523800663) (lf 112159515148364))) (node (node (node (lf 1122313) (lf 954846691000483864) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 119854821228602) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 91270202834976) (lf 14698586323) (lf 14698586323)) (lf 3244351)) (node (node (lf 10134659219) (lf 8486403088396713525292) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8043735289215570313288) (lf 100617327796375) (lf 100617327796375)) (lf 52232909938767) (lf 864774700399067160)) (node (node (lf 1269787) (lf 864790092555223092) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 116556689129556) (lf 117111747289283) (lf 117111747289283)) (lf 1108016365720617126) (lf 125351036928011)) (node (node (lf 11611185315) (lf 8265006136212335362102) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 87970325725196) (lf 42336231399437) (lf 42336231399437)) (lf 3195139) (lf 119856096591962))) (node (node (node (lf 1269899) (lf 1026904285978066968) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 8043681241621995257920) (lf 16040452263) (lf 16040452263)) (node (lf 120960574963908) (lf 104464745218086) (lf 120960574963908) (lf 120960574963908)) (lf 3424597)) (node (node (lf 46732801155093) (lf 8412679162496524402732) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565801316524) (lf 1008916276150272072) (lf 105565801316524) (lf 105565801316524)) (lf 1585320401457250336) (lf 900814492802809900)) (node (node (lf 156132798791692) (lf 7896161325630509187124) (lf 156132798791692) (lf 156132798791692)) (node (lf 1630279) (lf 1008926171754922074) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 963875882433953856)) (node (node (lf 10847144912193109417990) (lf 954863183674900534) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 90169885884436) (lf 5436465227) (lf 5436465227)) (lf 3244301) (lf 9329115242))))) (node (node (node (node (node (lf 286739) (lf 8412490000317058220056) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 981884782378696758) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 104463537258516) (lf 6375989323) (lf 6375989323)) (lf 3293455)) (node (node (lf 81000834017446539126980612) (lf 6715425585324827770924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 900825487046672448) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 96768432144426) (lf 1761367) (lf 1761367)) (lf 3359067)) (node (node (lf 117108257235091) (lf 8412724198492798189612) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956091) (lf 1035937873914544200) (lf 69823350956091) (lf 69823350956091)) (lf 123709958095056) (lf 954857688331354156)) (node (node (lf 4228112411) (lf 954862085102796852) (lf 4228112411) (lf 4228112411)) (node (lf 118211393167559) (lf 119854821359706) (lf 118211393167559) (lf 118211393167559)) (lf 13503516619794991923246) (lf 1026926274868150283))) (node (node (node (lf 1597603) (lf 900803493190123544) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 1035933474257109050) (lf 58827831861283) (lf 58827831861283)) (node (lf 53331750412361) (lf 1228822) (lf 53331750412361) (lf 53331750412361)) (lf 3162407)) (node (node (lf 1695879) (lf 7822239236948668891180) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 8486466149786613104704) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 122058542137406) (lf 1794139) (lf 1794139)) (lf 3285391)) (node (node (lf 84023517546408279848181766) (lf 7527091336166825705524) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819284142) (lf 8486529206778466173004) (lf 12819284142) (lf 12819284142)) (lf 827491) (lf 954862086377865268)) (node (node (lf 87046201075363972919787536) (lf 1008905279691817012) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4899528713) (lf 125352782266468) (lf 4899528713) (lf 4899528713)) (lf 2023603) (lf 109960491778120))) (node (node (node (lf 13221666949) (lf 8412616101106624823320) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 112157300195386) (lf 3020201997) (lf 3020201997)) (node (lf 14027399313) (lf 1261594) (lf 14027399313) (lf 14027399313)) (lf 3424565)) (node (node (lf 11879456909) (lf 7822284272944942678060) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 1026926276613275712) (lf 99517816152213) (lf 99517816152213)) (lf 15101305045) (lf 3359103)) (node (node (lf 1261025489527668744) (lf 98963160514612) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14161584323) (lf 8412724220483030745172) (lf 14161584323) (lf 14161584323)) (lf 131407143526599) (lf 900819990092513334)) (node (node (lf 15235063971) (lf 954863182198292534) (lf 15235063971) (lf 15235063971)) (node (lf 50033081278531) (lf 122054918258696) (lf 50033081278531) (lf 50033081278531)) (lf 16577650871) (lf 1026938371845161046))) (node (node (node (lf 9731907717) (lf 963853891597418520) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 123153356161082) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 122056528871456) (lf 14430134419) (lf 14430134419)) (lf 3408193)) (node (node (lf 14161207443) (lf 8043699245025388494892) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 954873080621727816) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025195735) (lf 963853892201398296)) (node (node (lf 10403070090) (lf 8412616116499787612212) (lf 10403070090) (lf 10403070090)) (node (lf 125908377215173) (lf 1008923972329013334) (lf 125908377215173) (lf 125908377215173)) (lf 7449960491) (lf 9060679738)) (node (node (lf 12148121765) (lf 864791192469504054) (lf 12148121765) (lf 12148121765)) (node (lf 12248998395249496195084) (lf 1146892) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3318163) (lf 125353386131556)))) (node (node (node (node (lf 1138821) (lf 7084360455804573614104) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 1008906380142968886) (lf 11208532105) (lf 11208532105)) (node (lf 7449862223) (lf 108861583835156) (lf 7449862223) (lf 7449862223)) (lf 3277079)) (node (node (lf 918813498284261508) (lf 7527082324569524437036) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450159) (lf 8412634137495366893632) (lf 1450159) (lf 1450159)) (node (lf 12618104422856248672278) (lf 104465013653546) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244383)) (node (node (lf 117110136316053) (lf 8486529189186280128556) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956079) (lf 8486457149184428113996) (lf 69823350956079) (lf 69823350956079)) (lf 123709823778976) (lf 1026915282369413164)) (node (node (lf 6375858207) (lf 8412679166894570913844) (lf 6375858207) (lf 6375858207)) (node (lf 127008023109831) (lf 1026943867457142880) (lf 127008023109831) (lf 127008023109831)) (lf 16040730801) (lf 105562176831552))) (node (node (node (lf 2483134469) (lf 83570937249816) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664867) (lf 918844280247222330) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085573325) (lf 122055857782806) (lf 123709085573325) (lf 123709085573325)) (lf 3309863)) (node (node (lf 1140957193) (lf 819749698234925100) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 8412697187890150195264) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 1704016) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506547)) (node (node (lf 118209782161559) (lf 8412535051706494795828) (lf 118209782161559) (lf 118209782161559)) (node (lf 175926223028256) (lf 1035940071595622476) (lf 175926223028256) (lf 175926223028256)) (lf 6778560549) (lf 1026919680147488820)) (node (node (lf 105563922038928) (lf 1026919678201331764) (lf 105563922038928) (lf 105563922038928)) (node (lf 114912455614661) (lf 81372987424776) (lf 114912455614661) (lf 114912455614661)) (lf 135255098540210) (lf 109959619084299))) (node (node (node (lf 188423) (lf 7822338305145354944536) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 1026937269984591930) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 108861986488346) (lf 5839167571) (lf 5839167571)) (lf 3424567)) (node (node (lf 14026940553) (lf 864785694911365164) (lf 14026940553) (lf 14026940553)) (node (lf 846776247694688404) (lf 105561572851776) (lf 846776247694688404) (lf 846776247694688404)) (lf 53332690034775) (lf 3506559)) (node (node (lf 88520954912905) (lf 7527136372163099492404) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235342531) (lf 8486529211176512684116) (lf 15235342531) (lf 15235342531)) (lf 135805726941351) (lf 100064618856502)) (node (node (lf 12013887651) (lf 1035927976698921014) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 81373255860236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1802428) (lf 1026940571136852058))) (node (node (node (lf 13490135177) (lf 981868290106933272) (lf 13490135177) (lf 13490135177)) (node (lf 7449468967) (lf 125352782102586) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647172) (lf 111061412429856) (lf 186922681647172) (lf 186922681647172)) (lf 3547567)) (node (node (lf 1220629) (lf 918828889097732140) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 963880279876485192) (lf 34638576050203) (lf 34638576050203)) (lf 123160269373646) (lf 83571944439832)) (node (node (lf 2214813717) (lf 7822338320538517733428) (lf 2214813717) (lf 2214813717)) (node (lf 117111747289221) (lf 1026938371241181270) (lf 117111747289221) (lf 117111747289221)) (lf 61030076604459) (lf 9060728890)) (node (node (lf 15369412773) (lf 7822338321638029361206) (lf 15369412773) (lf 15369412773)) (node (lf 121510062301381) (lf 84672327663636) (lf 121510062301381) (lf 121510062301381)) (lf 3383707) (lf 125353654730852)))) (node (node (node (node (lf 1204359) (lf 8264952076524132401176) (lf 1204359) (lf 1204359)) (node (lf 11812520100) (lf 1035927976967716918) (lf 11812520100) (lf 11812520100)) (node (lf 16040730831) (lf 84672461881366) (lf 16040730831) (lf 16040730831)) (lf 3490073)) (node (node (lf 81605370723245044590002182) (lf 8412526040109193527340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450157) (lf 8043735284817523802176) (lf 1450157) (lf 1450157)) (node (lf 135804653068487) (lf 122057602613296) (lf 135804653068487) (lf 135804653068487)) (lf 3375457)) (node (node (lf 954862087250813074) (lf 1035922479409578028) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823216705583) (lf 8043744298613848326220) (lf 69823216705583) (lf 69823216705583)) (lf 6913024067) (lf 94567328989228)) (node (node (lf 6509830175) (lf 8265123228703135580212) (lf 6509830175) (lf 6509830175)) (node (lf 8486466157489772093574) (lf 123153356243040) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15973613744) (lf 1008916274136809479))) (node (node (node (lf 9463472261) (lf 7822284261949826400280) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1026930672914726970) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 87971265249306) (lf 15101206735) (lf 15101206735)) (lf 3326251)) (node (node (lf 2214731785) (lf 918828887084318764) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 8412724209487914467392) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 122058542137406) (lf 122610245001371) (lf 122610245001371)) (lf 3408249)) (node (node (lf 963870385950048390) (lf 864790088797077556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115624304816) (lf 112158642733132) (lf 106115624304816) (lf 106115624304816)) (lf 15369781412) (lf 98965107064884)) (node (node (lf 1008911880453030032) (lf 1035926878395613236) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114362699792580) (lf 87970057289736) (lf 114362699792580) (lf 114362699792580)) (lf 8121147479) (lf 1008918475777507404))) (node (node (node (lf 1237127) (lf 8043735262827291246616) (lf 1237127) (lf 1237127)) (node (lf 846773498580123788) (lf 116556688949306) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839151123) (lf 122056126218266) (lf 5839151123) (lf 5839151123)) (lf 3440955)) (node (node (lf 1543675923) (lf 8043681230626878980140) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 8412634141893413404744) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825498701911) (lf 810731504870522904)) (node (node (lf 84122707067016) (lf 8412580087702768582708) (lf 84122707067016) (lf 84122707067016)) (node (lf 55531042086981) (lf 1035944469642133588) (lf 55531042086981) (lf 55531042086981)) (lf 1108016365720846502) (lf 109960491499578)) (node (node (lf 55528894341157) (lf 7379562420672666271798) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 6272613637970259607564) (lf 981897982089117834) (lf 981897982089117834)) (lf 1720444884563509310) (lf 119855828107354))) (node (node (node (lf 352267) (lf 1008889887871205400) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 7527172407557188288576) (lf 12819226795) (lf 12819226795)) (node (lf 186922681532436) (lf 96768029491236) (lf 186922681532436) (lf 186922681532436)) (lf 3178833)) (node (node (lf 46732801122323) (lf 8486457131592242069548) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559221) (lf 8412724213885960978504) (lf 12953559221) (lf 12953559221)) (lf 193520556818512) (lf 864785695515344940)) (node (node (lf 156132798840852) (lf 918833287144243252) (lf 156132798840852) (lf 156132798840852)) (node (lf 8412634141899923931268) (lf 8412724223781565628506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 827469) (lf 918839886160166976)) (node (node (lf 56628540203047) (lf 8043735279319965663286) (lf 56628540203047) (lf 56628540203047)) (node (lf 990906280989769868) (lf 87970862596116) (lf 990906280989769868) (lf 990906280989769868)) (lf 3293449) (lf 126451891093515)))) (node (node (node (node (lf 1335435) (lf 810731504266543128) (lf 1335435) (lf 1335435)) (node (lf 11812503688) (lf 900825483422728250) (lf 11812503688) (lf 11812503688)) (node (lf 14966972615) (lf 90170020102166) (lf 14966972615) (lf 14966972615)) (lf 3490077)) (node (node (lf 1695889) (lf 810742499382820908) (lf 1695889) (lf 1695889)) (node (lf 1581233) (lf 954868681233039424) (lf 1581233) (lf 1581233)) (node (lf 1108007568553951382) (lf 122057602613296) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3514795)) (node (node (lf 1237015) (lf 94566456573996) (lf 1237015) (lf 1237015)) (node (lf 106115691372719) (lf 8486511192379956658252) (lf 106115691372719) (lf 106115691372719)) (lf 15369789603) (lf 864790093561856052)) (node (node (lf 6510092321) (lf 981883682867068980) (lf 6510092321) (lf 6510092321)) (node (lf 4899528773) (lf 1035953266674679908) (lf 4899528773) (lf 4899528773)) (lf 679987) (lf 1026930672914726923))) (node (node (node (lf 10000375941) (lf 7822320290746845429784) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 109959619084346) (lf 3020251173) (lf 3020251173)) (node (lf 123709085556881) (lf 8191120065332397817882) (lf 123709085556881) (lf 123709085556881)) (lf 3260721)) (node (node (lf 5436088337) (lf 94566053527596) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856932) (lf 1008911878103760960) (lf 169328347856932) (lf 169328347856932)) (node (lf 990912328639266970) (lf 122059079008326) (lf 990912328639266970) (lf 990912328639266970)) (lf 3539321)) (node (node (lf 18143619768329) (lf 981883680853540916) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 963886876946251860) (lf 5033730115) (lf 5033730115)) (lf 6913024071) (lf 98964502642699)) (node (node (lf 3422871587) (lf 98964503199796) (lf 3422871587) (lf 3422871587)) (node (lf 114362699792520) (lf 104462731952136) (lf 114362699792520) (lf 114362699792520)) (lf 8523800631) (lf 1035944469373550603))) (node (node (node (lf 40133852209157) (lf 954846691940007960) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719403) (lf 119855223881786) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 91270202834976) (lf 14295916739) (lf 14295916739)) (lf 3277119)) (node (node (lf 10403094675) (lf 900814490588217388) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8265096218100487585864) (lf 105015642742935) (lf 105015642742935)) (lf 69825364451415) (lf 900803497418096664)) (node (node (lf 3959676955) (lf 864790092957876276) (lf 3959676955) (lf 3959676955)) (node (lf 125907840311491) (lf 116556689244244) (lf 125907840311491) (lf 125907840311491)) (lf 8121016421) (lf 125353654517818)) (node (node (lf 12148056227) (lf 8412580088802280210486) (lf 12148056227) (lf 12148056227)) (node (lf 5167996941) (lf 90169349013516) (lf 5167996941) (lf 5167996941)) (lf 3227907) (lf 1035951066443415563))) (node (node (node (lf 1400971) (lf 1026904286380720152) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 8265042170506912530496) (lf 16040583343) (lf 16040583343)) (node (lf 120960574963860) (lf 1359910) (lf 120960574963860) (lf 120960574963860)) (lf 3490133)) (node (node (lf 3556941829) (lf 8486466138791496826924) (lf 3556941829) (lf 3556941829)) (node (lf 1564735) (lf 1026930673317609544) (lf 1564735) (lf 1564735)) (lf 193520556703776) (lf 918828887084204039)) (node (node (lf 2214846491) (lf 8043735278220454035508) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 8486529214475047567450) (lf 56630687883331) (lf 56630687883331)) (lf 69826438324327) (lf 1008911876090232839)) (node (node (lf 12282290339) (lf 954863184614424630) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 91269397528596) (lf 5436465223) (lf 5436465223)) (lf 3162383) (lf 9060728952))))))
set_option maxRecDepth 524288 in
private def p21514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fe34f867e8c3f1a7c30f45e38d92178a331c6630d511a5633186948d231a9c34846238d4e188a2eec6c30bb9168635885a08d571abc2d045e38d561682005c5e30015177e2ef800a8bbb17740054bcd80a235f2330c0db009e362a118c07f04610f3e04083ce812b01ec04a409180f602421e8c08107a10f5604083d484170164105423580fe08d21c9c05b072504de02b813680e30154038408f80f6023a046c07b0119024e03d8092826b015c09a40eb80fa03aa0b3c07d02cd0e5602d8394872f016c1cb439180b60e4232fc34b19e918ee02c8cc48267015c0a481328c6336f44a344e189c205c40b78bcc89c32f6c0b98bf889bb18ec318431d89ba366c09484e10c22198418e44dd89be137432f831c8733016c1cc4de589de13c4349c463097d198634986609bc7173419b46738cc619ca317c43b07e5179600585e50c5d378606b813b02450dee012837a9b3f0e2c250422d9b3e08b266cc03d19b1181613c858c83f701440fd40978c0a025a6efc415015536566ca80868bff110c2cc442d812e10b42ff4ddd851e02aa6edc1af0a1107f60fe80969afb099c6be43d381020f4a6ecc0d101550a6e14d80aa8c83025c320812487af02041eb4dd7884a16626eac43d0b31374e01580869ba30b7c10e4dcf812e17fc36085f100c53636026813f0249361e2ff80969aff0bbc45946ad9afe07ea32fc65f012d180e2be859280cb1b1435685a0800f01340324003827e02dc130804d0c061a4c31781f9000e000c6c34603809a17dc3088d8c83fb180c0fe465f8c0a1a9c32f46018016025c30085dc8c6b1a4c31a4dcd84e61632119c1c3046536566ca80969b9709cc2c8427580fe09d2124cdc1066508ce03f8249046508a617782289b93114c26784ac9b8f09c41924dc580ee08a26e1c30706591956365862d8d8a1952126c07b018e09343164dc18d7219a213ac1c904ea08d26dfcdbd103a03ec4c24dbd81f2040442e45e58d2617926ddc4511ae517ae2f5867e9b73344427c4d378d961a2636286888ca734dc32946b98d761ae2303c607012d36de342869f0d9d19ee362867a9b6b0aa41604dab9b560c926a0cd410ca536ce10682e49aaf355c15f4db18b7a135c2eb4daf85520afa6d6c29f066d36ae13f82710b2536a6157831505e5369e20b80aa9b4b108c2774d938186364a6d1c2810b251a9615486a49b4308ac6cfc0970c0218c26cdc04f012e190409446a5857e34bc179462b8d92194a2f0c62b0bc21a942c345fb9b3617ea6cec6311b3718ec1444cf9807233e26ccc0bd0bb51b1e36185fa8bdf17bc36385d69b2f1b0c31846038c0618aa6c8c0511b2136562ff86c10bf1364e03d80370119179e2f382889b2306f40fd45db812e17fc2ed8d8f8c720a226c6c0610002048a31dc6c30c751836359860c8c831834301c6b30c05179e2f386408c131b043044d7b80c2025c6bd85f09b1706140914d8984f60ba2338c6c10ce1180636186008c5b0104046413381ba04ca307c60f0d4e18b26c3c12300c2361630486c10be1360e14f833c9b03179c3174d7f8c5e025c2f3860682d701f40b54d7d837a07e26bdc6c10bfd35e604e83269a0b07bc682416d80fa05b26bbc31f053e164c2cc84170b1935d61b18651899611f22f6c5ed0ca134be69786528397072c0e685ae9ae711c46b8c67f0b9617ae2f586bc9adf354469d4d6d9ad213da6b5c5b31ab235466a886c69ad310946b3c29f0b31359603581589a6b066c27c46879a6a17bc32986871ac70bcc2cf84ac9ac304bc1744d5f82ca05da6aec67f055217ac32482c09ab703bc0a94d598b66175a690cd210ca5355e35b86458d8a19126aac6b70b95354e22380aa8d071a0c6a8c5ef0d6a172a33bc281065910b62ed86770859353e06981b49a9b113c2384d4b85620b2a6a4c6c70bde190c1604d478b3e0b026a2c5b30b95350e0e280289a8317bc3324d3f8cfa11c269ec451095934ee2df85d69a73068c1974d378bde34d6332832e8c9b1b243264d338cf61b1434c4647833e0cba2f4c647065e17a43344d318d8e34be36486429a5b10942c84d2b854e0b02694c06f077d349e30e867d8d7619f230bc5eb0c2d349633c8d238d921a1a690c6c90d69347e2f4864f05b1347636486829a3734542d74d198c3a345e35d864685230a8c14880aa9a2b008c0128524846309dc1184d1389ee344635c86bb0d35343e2df830d05ad3436227846e9a17004401283749a13126424980ec9a0f020420c834b07ad341617b82c89a070524680c0dd022533fe5e283a31785189e14486270d8218e267ec2f90b9d33ee04f81b099f30154065814f00e133de353860e838f028c0538028838b07140e385ae893b170c24e805b08320e4a67ac05b08320e42679c0cb029a06ba678c423015533be26483f699db168c2d4849e99d70524674c0dd0229339e26483fa99cb026c0da41e3820a078c01444a38946169424e4ce38a0a173a670c1ef0a75337e24f849d0b86337266bc081068a335a66ec41300b60ebc1a1839299b7140c20a84ee99b3015406783b500e1335e1f48411079d335626485ce888b16b42d2820505d110ce21984450155334e2ea8cd18d6a333e36486c682d316dc2e540eb81d605a2666c5b90b95332e22f8461005133262e5859d057d331e157830105e133160e482750415) (ReplayFast.packedGroup 6 0xfbc38c85750ff92f861208be097970d043004bc989922f223a5c1ad06791aae355867f08dd15a62bd8e8287df0fbc2b48579010201ec2bd85751d061fa43e084cb06da0fe21f7c56907de15d473f46f38afa17521f7c6f30cfe11b403d801d001e0fbc15e8101023611c42cd85cb1796091c35b43ef8af61bc4741829f05ee33842e783ef0b311bce35e8ccd0e9515a63798e9b0ad11c260f785368ad31c1c15785b90ad105c65fb8bef02e22f2a2b4c08100fe172c35b8e8d0e0a1c2403287170ad215ac6454709810201f422684511bea1c2274dc6e50e1201f474cc165188d3a5e74687049d2b03f4749c2c11d23192c35f85ca9d1f387c27c4e8d8ae61c5a6cfc1eb04a92fd62e18d9e8ec715d43b14bd78582192c35f8ccc97a31adc3228dae9793020403d843d07ed05ce03f8bd1179205c40b98bf497932f4403d807f179205bc5eb4e838aea1eea393c45108e11b96040807d09863a0a36cc7270db20404372472781f603e43934e8b8c9219fc6a64e8988e20b04743c64b0d013a1603d807f04ad3a0e22e84be9cfb01ec03f82589a3f13342564c3185f6347a5f6c2f91cf92f4603d807f00fa2f44618817517d939f603d807f1cf93a063ea87f38aea1c22378c6f10aea1ce2389c7f30aea1c4a73fc5790fd139f614982569a3f079c12c45ed9a3e1b3216cc5ed05b139de73b8bf29cf716e416c85cb0bdb17b435f4e7984260cf273bcc3702ea2f523a5c5750e9539d626984ac9ce70be47094e7197ce39be0b88c649cdb04cc7354c4582e62f72603cc4517ca05cc6034e6b9812311c0b98be6848f191412382c4839f073c0e885ae9cd31a2434c84f88c0f01dc12f86069ccf036c3204e65898a0472731c5bb0ba90e5e21083969cc30cbc664c6670cd2191435c8cc89cbf00ec0384e5d80ae3972707ce0f199934de69b84ac9cbb016c25146638cc618da72dc09d035d17ce2ee85f28c83013c3204e59809200a272bc5211cab17142d744dd84be0a1c26e8dc48bf717ec04347df88321f7a729cd170cd135be18a8d6e9c47113c7114e5189ae36c4715c4f91c4b1a743674e239b6211c433e86cc9c270a4c19e4e0b83ce0b22704c10f0595381626385ce8ff7131c23e411d88c612ea08bc11d0022045a3fbc3650a691fc62d485348fcb11746ba47df86960e4a3e8c04307da1efe1a283748f73168c29b47a18d1619f423743e787ce1fda39ac4d309f11c46261845d08fd0f9e1f387e48ceb113c33d846e87cf388c35b868907ce1f7c70485cf1c461adc3168e0487cf01e471186b70d1201d4712867507ce1efc6fc87d10c5a382c3dc84c50fe215d438887350b9d0f9e3fd807500f201cc7098e2b0fa2130c241835306ce0db43d087b908520f9a727c36d090539362e384a49c97171c1734e49853e164a723c45b09013916221850e9c870a9c18682d8868f16a429b853500920d1c1ba4e41898e38fe22d847e9c7b0bdc2e74e3b85620b3271cc36d0a71195e32b8d171b6938de2e3812f05cd38d626684ba9c0b1cd47024e338d3213da718c5c7025e127a688cd110b9538be1b385349c5b147c0144e2b89a612ba709c07500f2113422e8e129c5301bc1e04e2788a234fe69f868a9c4b03bc03a80731c461adc30d817a9c4735143fd4e2184ee0c9270fc6990d3619ec35c84710b36172a70ece190581386e28f851d005138662ce85ca9c2f117425c473580ea01dc17d87349c2b10f42c8429b851a0a6a709c4b10fa138462db85cb1c1f37041974e0d887a141a705c5730fe1382603a80790982131c3e88df90f7d380e14c83388fcb380c3f24e078c561862702c7110aea1fc2701c5710fe11d8614c85968e6b1d8439a8e0185520bd26ffc07500e605e60cf81789bfb195c6fdc6b90b9537e622884b09bef01ec06280aa9beb131425f4ddf8086023a1e9c3d307ae0d146734bf981a62fe22fcc0d31bbd0f7630485f880630f7401886ae9be700dc0474df189d6118c25c44b581ca059a075c4b501d537be23184c109ce12e2308c0df02cd179e2f386108a9b151c2a685ae9bdb14942d7434d869e0d342d7422d80ee09a4177822c9bd7104c1c946a985aa1aa26c0c45b08f92f3615882c88bc317846c846a980a21aa43088d81179937a602b80aa9bcf02a422546b3837608ac35981da9bc3116c6ba4dd380920dd26cec6c106f133c613f8cf09b2b0aa41784d8d899611fa6c5c4130721361e1a183749b0b009c1bb454384c2150c31381fa9afb0d0c1cc4cf58996173a662c1c503e52fe628181b497b7104c1cc46c988761662362c27f015517de2f385f68d87034c0d846c186920d1c2d7466180c2361433046bb84be08e40dd8d9d04551ace31286328d631a7427b42eb81a6112a171c2e30b4e0baa18ec18f06391abe0398d948d5b014435641fd80a207f224ec49d093d078e08581e2845301dc11446a983023782353c1811b19000e0c080028d4701cc6e94063809a018a030c04d00c107e602881f8810f01cc043422b80ee08aa1c0c053070104a60278128824b013c0924127809e049a091c04f02450f2603c83c88c9f1aec32746158d76185233ac6c50ce9186e362861a8bbf1acc2ef46258d66189234fc6c11b0d19be36086a28cdb19bc336465b8cde196a325c66f0c95188633786208d3b1a7c34e468d8d3e1a32342c69f0d09)) (q (ReplayFast.packedGroup 6 0x15f47e34ff3852e17fa730c1911cc116ee2bf85bb0ba53fc615380651aa9240e2ba89029fdf03f47954fed9f3a2eb27f5c19f0bd13fa62bc891e9fcf15d448a4fe581f6207a7cbcdcb1f2d3cee0e983531e753f8e2bc889a9f730a842cc4e2d8a7614dc1b88e2c9ecf3d9c7dc857916a13d9e47a857111f1372e6e585989b9b16446e685988d0b1a74342867f0b7a113c26b8f6692432eb42ba89209fc317141744fdf83a614da7b6c44f1eda34aa445c88b0aea256a7eec4631d193f6e3ef8e8c8c6b035c31a4fd983ae3e4e7c98ccc9faf0a9c6ab85ca9fab0a840554fd39f3a3f2a7e8c575120d3f2e7e5889b0af226ba6eec2a11bb93f3e2e1838b09353f3621d85909f9715c42ba8896912322442ba89849f9315f42c84fc7850216527e2c2a7057d3f0e2e6811c9f8315cc2ba88f09f7f3b742ac820d0b293ef62ba8573111d1bce37985909f77110c2c84fb98ae215d447a4fb58502375a594c41d015524467da89110af215dc4774911922215ec5944fb7923a15ec5994fb58ae615c42ba88ea9f67226c7d8c57b12ed3ebe020808e9f2b0a5c7ca45e9861a17a27cdcf9b17453eb62b98571165525be2b9896e9d130404744855c9f57087c7d4cdf304b53e9e0ae811c9f4b3d5c1e84fa3833e09227d0c41107a13e7e6a384749f3b04047954f9b8aee2cca795ce891e553e661a5841907a13e5e20e858c9f2b07ac1294f93854e355a2cbc27f0b2d3e4614c85989f1f132c1f4841108fa117c22e83d69f1b0a4c10b455d8aba172a7c1c4cb1f053e2e08380289f130f5c21883fa9f0f16cc6fd4f858602383a7c1c36d08f91ea676b87a88eeb3b5c3ba4f81833e3dfe1868e0e9dfb3bf41994e338d1238ca7bec4650051092612485ca9ef703f46dd4f798ae22e0a7bbc57117013dd62df830d0ba938362648e0c9eaf0d441a2853483a307447ab4f73883a16427b8c12f09453dbe1b28e9a9e57172c35b86450cf63caa7b6ce8708e117a62f48d2a9ed7067c0be4f698ae226ca59cc4d309ae2ce22aec55d0d6d3d9e237848d073a13da7b2c4670b5d1e8622887a11bf13d867b08b969ec7394c1994f6189a62e1a7a8c44f1ea13d7e2b88ab69ebb348c34b4f5b81f636ea7acc431083a165a6b9c44f1ae53d5e0e185369eab0c1c5364f53820235326e2c101033e37146a64f51820235ca7a7c4410b3135ce2db8d729dbf3b7c6664f4d833e383a7a5c43b06ca0eea7a4c5b31bf93d1e14b86c89e8b15845c64f4383d614e27a0c3070d493cfe0f5853a9e7b07ac29b4f3b8daa11da79cc19f02ed3cde54d8571153d3cd603781529e6704040cf8bfa9e63037c08d4f2f852e1662796c9a30ae2269a32ac3151b5219542ea4f2b9a8e11c2794c95b0ae2255a2f0c25f0bc135be2df8d6e845b061c1164f2788c638c2771c5b71dc53ba60178ee887570e9c1d54f2584e23762114c2690451382617b8e089e470c3469d4f218192023a351c0af0d4517ae2f581689e3f0374008802506f23b641bb4f1d8b5a0ba278dc0c901253c06022811a9dc7113c2484c459e02311461b4bab898e11fa2e0c5c10b6e16f45d54cff9dc633fa78cc96702022b820fcc1b904da07e26f9c0c31be53c5e01c80dd0296045278ac4c11e27117425d40b5816a100c3574f118b5e1b04787c5230051362e1a18d8a9e1b073c11a4f0b883612dc2774f098382082a783c0430119189667e81ae83b717f431281da9e0b132c2414f0388a211ba6e2c67b0d3213fa6a8cd510ba5190625b816c8c6b060405e86408c0f371431a86069e0305d40b78bd49dff064427f4efd8d3a19aa77dc09b035d3be602b8c269def063424581249deb13141fb46838b6e1a0c2464ef38b8e0bb2778ce5d0f953bbe29a8eed8b52120a775c2d500053ba612080869dcf139434a861288e719ec23946d58d02192c162404b8816012c0c6848b0daa000605c82610d3e19042f8800100c13b8e65583a5195d3b5e76b8ee29dcb005c00682fb02251ab60de86ac9b23099c6c8466180561982771c05517753b8612085da9d233a446da43ab875632e276fc6b70c8a34aa76ec51b0a6d3b6e2d485a30941157632282c48ab315742d185589db3132c71f4ed780b60e9c6554ed5827e2faa727c45b0996393a769c5b30ba5399e0c28e669da317a46da4ecf83220542766c4c51c793b16053805b00ae13c476284ee9d970bfc1764ec980b6015c763c45b09413b1623184a08d631ac43674ec3861a34ec1968ec18cda1b4275fc64505813a9e0e9828104311c963928ea69d7b016402b82b105d13aee02d80591d73146c2ad4eb781fa353275ac5c706993ace0dc826f03f53ac601b80c300e1006e00a801b0042009c66584809d5f10841c94ead868a0f3a6f8c18501b604a21e5c4c5079637c22f0c5450ade1782752c41d06a20f4232ccea50cb13aa67548eab81f2040442c4ea9903203ec4c14ea78dc6040436b472581f603e43924ea58d1a12b2751c45b1d43171c2d74bdb877a2f6c1e04e9f8b8e127a744c59b0b3a3a22252c46309721f7c2524e9d8c221c4274dc51b0a691efe29b853500921efa746c5c709353a0e0148ccb08fe041c0d7435b86b60dac0144e7f80de055a1bdc01106f5322e186832e97df010c04a476387de01ec03f829303ce095237ac1e705a10fbe1f787630de91c6607d8d4c87df) (q (ReplayFast.packedGroup 6 0x2c843be46dd8dba16c438590e70b951b7638590db0b621b74875c5cb0d7a43a634e8b20a1cf1af434e8d34a1cb0bfc6b550e38c5a1f1a696c69d1a5a13da374c1011a551b8637083670aee1ba2870c2a7216d1f1e15482f28f670d9c3d985770f8d437e0b384ba8feb10941dc45458b62175c2e982d50a8a1d342e287f48e5f1ffc26b87ca8e471c8c2bb872e8f6f06448014799820211da385c05900aa087414b870b1dae1e6402d8055077e10ec2bd87b6a1bb016402b85ab0b460ba286dc05900aa0a7c10e50d9866a087286bc4c30b9d17ce2f98062a1ab0abc18082d6a1a70a642c946758cea1ada868cb670b560bb22f2c2fb1a9507e60dc85e503f1060609d8180a11f0bdc6c1462f899618ba774c0b31dd14046260908e863b013c18e41818302035a733c0751ccd3d8e01d8d42848f3d8c6da4245848a091c80850cf852e079c10f50cd898e143a865c1991a4d432607c8db49c170bec70550c78a6a3ffc1ad50c5820236d2861c2fb0b9d43060238374826f04dc15a82caa17f01ac0554da781a6369a85ecd5f1a3334646da50bb81de2eaa85cc2a9216f03e47494d2788a203ec2388d271abd09ce1398dd89ca7394c83d47098a361c2285ac06f025e055a859c4d31a7542c603d808107f141de03e8081097d0eae1d59077178142be09884a120fe127a856c2a1042d42ae2e2820502620ba2854ccbf074e2f1a853ccb1091632aa6bfcc671afd429609582e8a14704bc71885ad1c95428610782e8a13f0a3c2c58594a13b0dc480f509b8b8a081480a40918186024284cc51d06c214d284bc2231b2942561b9901ea12716ac2d182e6a1230ba4173907d84060c92816c5c7025e12826c3cedd0a3608145b381f11b0d2d9e2e2855a967709d459d855683a3074411a4b3b8b1608d2225cb6716762dea119d07d15a102a61198235013a02a413c844b0b292dc62e3902c8b8317045b8428d84b2096c1468234a11f139c08e508d937215844b6508b84720cb2688c4e70a1131d62bd8575148d2f8e11c8d9497c315ec2ba8a9297bf325c2ca423d8102344211dc23b190e2f8c11e8c76847708ec11c8be084772f7c11d8c74a1130c3418388a0a10f319c75050218b4a4082750c4631d4137966f284bca10b325c6404ed589de3a32688c34500512ec62d98d10827b04f45fd8ed5175d035e06b8124827b04f45d88141183904f609d813d176d420e09a82e8a10309fc2c6507f883e0e4a45cc4d71171390e2df8e42a0fb29d41808a1ca0f70c1c197507985623a82638cc71196e0cac64f5077873e2f0a6f5cdeb1d5e165231ac079081218d2640c5991902164a16cc5b305b2351283ac5c518ce16ba830d06720e9270e18389c281cf0ba407385ae9ecb02741924d7f8b8e3d926a8c2b3056a00a2633c2b718cd334e02c80a520c13236623906d191a35fc6524c97813a027c2c64c81882e112a633c2b9005130a62d98cd2977b16cc6a8400180a20002001cc81177a325c614800318cd41d6515831513c92d8621484fe9677135c5b04b3996722cea839c35b1397171c23382b90b5d27262ea85d31eea0c1c4e584d3139141c652b8daf131141be09782e2a0db3294835cc950656319259dcb3b09be2d02834ca23062a276a833c30d060e274a55ecab309a62af2832c0e101c616ba831c2b905c9418602b905f864a0b8a5b8c5b516e141762b9884ea0b7170c2ab505987060efa82bc3430729415610e8e5f042d123e2de848ea0a7110c1df46f38b661b2c3794d37861a0cb221fc5bd09be114c69b85d2885f10fc21780aa8bdf13342f750518ac62532787c5c30b5e3b2e2908f0e8c5f0d8c317448f9a3a333c22984df091e175c08f8ecaa09f0d74241504d9b6e123a05fc0bf0859359e21d8d669f0f36c47c386cca097077c0f68028870b17141028521070a156a7f4c5711fd141262e38d60a08f15d4561504591ea15d45a85043922615d45d1504180de0ef281fc5790ae2247281ec1ed059d181e12f86069fe316e47f8503b8542111c2ca4fd19fa22e3a81cc0970d22139281bc5bd08a6137c69b85d69fcf3f9c5d24e2b9c56175a81ac59b09593f167918d311f8940ce69c8e539ca60b02818c4cf09f140be24f84a1083e13ba669ccd30b9540b623285aea05722342ba896aa053068c27c502786b614d2812c41b07a1408e1aa8d0ca043118c80a4fbd87160efa689cd130b9523e67de857b0ae623e27decb110aea238a7d9cfbd1f653bce0978ef2a02f00f410c4e558a36395273ac4511ce9242e80b890aa03f07c429d490392062e1a80ec13319bd1b7e76b86de9f83015402b81589c6716cc2dc85b5143137266e484cf1c65262e4c589a1099e26524c5c4d709a6262a7c4cf8907f12cd61a283d0923f247c2b9857511e5247e48f857b1669351e6a384ac9f6f3f047db46b189ae1ac4769501b8b8a081428d8556a033137c76950178aea15cc47450158ab6155c2108390a0270d9c74d50118cce0cca807cd9307752c860cf84f892172c842bd890aa01b0db429a500b8af22332804c30d1b61401e2e285230b5d2d9e26f84d316cd401621484f6a00736e42e550018986117423e8711068a011c1bb4fff8a3e078429b4ffd88ba130c23e4ffb8b6616d459841e58a3e079429b4ff98b8616ba44bc973010a225a7fbc0ef0e213c462e28f109feb) (ReplayFast.packedGroup 6 0x35fc0144273884609ca472c2ab0581025e02680b904be025a471c45b205923162698ed2916f16f482685d6905b113c2de8db109ae4132048c037012108b617784090ade08b451481a11059229622d8e30911f39042638877808e11f2402c315055e0bc23dbc0df01c612ea382cacb144e0c544f0427984f208d2381c205042d174e2698ccf1a4640d42e9463f9d82322a120c50701a614220edc02f0482076c77446238c4618fa09fcbbb027e309a380c02106ed049606d812488230fa420846ff976604fc60c4629875e362a208c411166917de00885f689bb0abc1794239837608e426e45f7804a0dda013c027004a0aec36040e581ca04d22f5c0391a01106620c834b07310b6e16d8abf033620f216dc19f033221da028c04f00a20b6a149c2f90526094a294ceb10429115617c8dac84db04bc0ac41d591e21edc47285b71b76223c0ea88d10ac6158447588ed1d36146c76e81d31fae229484d90991b0d075647887b711ca1c0440281d5118a05a435f866d04da0a040cc833284db09b42ff88e884db17ac38081d504da23c43db88e5100a23140b486bf0cda1af434e86170d6e19ec6dd888f0736068c75b8d390666238c13184552062239c261848301de051c0168457817217dc03144558e0217ac13685a90a6a14b4475426d91e21edc47288051b76223c2db81fb81f215720eacdbb111e23c42f587b711ca0754475853b03a605a435b8645116d075614f8dbb111e23c438088050f6e23942af88ed02d21adc32281d5114a0814730821683ab23c42af8dbb111e1c140ec81d50a521edc47281211b76223c15388f10b6e1c0c37f81691cf61ad432682db04da07ec3148ff108aa115c2ee47059b76223c7c988f08e031c0438288f311de2312479c7b711ca23c42f5806f1f8a23a40b48d53114a1ad4667900911e5354e6dd888f0f6e239447885eb00de05a435b86450b6e1c043828d5311d6157c4768205043639860e988b69aa701bc29a901f1ffe14ec2d585a30a3a00a40e9812b0aba0b9c07782ff1cc20542477c06f053e39242cc821d04fa10d46a945eb91e223bc476855f11d60d9c47183530f6e23942f58d0c91df36ec44788ef11e23c44452836711d614b47c94f1191de0d641b487010e0a17141028c671e22239c47987b711ca23c424786b502d13c461ac83690e0a1c0463385c508ba130c78885af06a2037c38848ef86a6238c3db88e511e219d447948b79b5e22da3dbc8f10f6e170c476855f11d6168c29b81d30b8e22942d88dbb1fae223a3dbc7b71b76223c47888d10ac623ac2b088ed11e616cc76e81d31d36146c7eb855d114a03bc07c82051b0e1c44720880516ce116c718838f09dd1ede47887010e0a43ac476855f0b6a23ac7ff90e7070e0e0c878806f1f3623a44778f8b06b6119c3db4f8b80de14d480f85a900521ede096849f02a613343db48efa1e2439c1c188f121d623b42af88eb1ffe1c0438288ef11c642547c54f9b888617fc6e58fd491df23c487588ed0abe23ac6dd888f11de14ec0e98e8891df43c447890eb11da157c47580ef1ffe1c04382835306b6119c096849f099a23bc23b8679199e3e6c47950f191e243ac47685b50abe23ac6dd888f100a43c447180fd022e3022878cdbb111e23c422d83670a7612040e980ef0ab9439e47890eb11da157c4758fff1b761c0438290e7100a43c4471845b06ce42542508d010901439e03783bd06b6119c87350f19b76223c07e8f2b11e143ae1c590eb122143be223806d077d43b602481f2a1d723c46dd888f0a363b742ad81d3040a3e4c45250e98b12155a6ddcdbb11e143962d585369b7736ec45290e511da157c2b088eb11a207bc670853706a60d9c2d588e3199a1adc33d847701de0b326a8cd51005204141654fbd80de3ef2873c12d094136ee47882b121ca36ec47650e58e122442871c521071a156a6ddc7010e0a16d42af856111d623440f782c9059a14dc29d8fff0b9a03bc1ad836701be238c1a88dbb11cd3f1622183c09f6b043c2404fad83de3ffc6708537059a0d24023810500513e6e2da857f0ba50d462d484bb097e0d448124d5b8d32356a789c2f717993bc62be8e489d4f0bdc745c1ef1799380e14f8edd0b32164c20b858d04fa085a6e7c467094135d617c8e028ceb19d46a245ed8b7e17b469d47ff9f5a3e6a3d9c33f006a002a1f5c04d1b9d0f3e064841107d6023c00a83ce8f27438c333477d89863c4a39dce8b1b691b861b186e08cc302bc330472fa1ca0bb22a2cd750f65029e7918ec120f5000e39d90db00061cbc053848709e21ffc385879100b6016402b8cbf190a30bc2a290e90d9d1cee86d80030f221cbc39d805900aa1f2c2e3874d0ffe3b0c7538fc48e5f000c2668ef100061c2c243872e8007436c7da8003099a1c2c72e877d09ae1e4a7dac70b0b62172c35f866d0d7a1a740cf8d5b86661e3e7da84fe8e8b0c043e3474380b6015c25187488dbb0c1c3a14003a1b616c405385cb0d6a333c87384870dba1714278878f05a616c42e586bf0cda016402b80550e8a0cbc19681910502000a3a2c05900ae0bfc17146dd8e1616c42e586bd0d3a2c8436e90db0b62015c02a871f0e8a0a9c6728d5b1d25439e2d8870b0b961ad466790db21ce170c875878f8f1a1e4c2dd878ea1d71c2c2d890eaa1cf16c42e586bd0d3a)))) (q (q (ReplayFast.packedGroup 6 0x381c26e50c78ae2237a861c16f0e4d0a760d4829ca1630c5445f50ad855e01920a2c04f009a05125e8cbd11a89425e4e78556a1130c1c6d8429d853a0cf2813c5ab05720adc81350619786149468a8013022541361b2853a9ab335646b1c6cb0c5a1a246b14eeb981630145f58baf17f63bac5ff4391869a0e42818c0471b390f5e1fd84c507ae0fd280dc14d05c53fe61808315150d08e605e832b05de08e20b1c07902c53f9604c81b49f8f07fc8244f7d81c63df26b2c1a91ac93e2e101831f20dd111609785c7040a358422282e9094216ac1c6902f20ea06b403481589c270bec270c1ad1c251186263810f08fe16b422f846109c13de629a851d1f113d762bb857317493d560cd8b609e0b18443494efd807e023a740c2db036631926b0c5c3040a3584837812f0b5a16ac24f84a11eca107c1c680ab20ea09c40348905042939a627c8f5d095539662698e69095936ce2258b9a963315dc2b88b189b3f431c7ff8e1b06b6407a6cbc36f1e0934fe17b82d09a630bdc78980451a952f2e158810b05991f761588e3683c307843ee4b8987162e1610285588fbb16cc3ee8b830ae22e225b1c6170d791486290838d0aa92416022803b02ad1f762d985b9141216d480d8b84857f0ac482441e18b6e16d42dc85b30b3a16c43ed8b6314122e143ee8d3113422e2469f8edd1d36074c02482051386078487189050052319c09882bf05ce190c17f8bcb14bd34fe2d98f789a6316cc2da8b850b12162c2dc8a090fba16dc5b187db0b620ac410282e921c604c46f4904b2159348617d81e7179932ee17b82b11e2636cc19b4bc3804a00540894b2981f603e44bf40818102016413e8b2887530e741d48bc28d5b016435643a584ce0e9209fc13f18c932360808d5d08ed311626290c2987f34c469d42d98ae22992090c315055e048416c4c31844620125f6cd45061a2f1635f8c290cda15f47e3832c97830bfc61449cf8b56168c17249c383d63b7234fc401031e1a7a460c0df02d907e616a81f891670bdc6a546ad8382195a1ccc27d0aa2082c1cc82d3090e37c22a9c54b0aa616ba331c4210731195e3608e5884d709ac11586630b0d0e9603b86ac8743195c3e3439d873a2f041d28cba873b0e741d08bc491470b246a5804502291fce403857b10a11fbe14b8f8a8fd33d5456247d995360c1c52747d5942a2b1c1808a6e8fa71f4c4ef831514491f4e186830713991c16382830d060e273a24bc497114622cc18a88ce892f422445883011181124e2498497039508ce83082328f9f2a84080895c8f831c5c43047bd98ce392a3ddc23b19191ece67b87b28f6b182c6cb822887ab409486f83d48f4f00fc08d475f808e046a12cc80104b11cce134842c8a0b141417544b3896605aa38bc1011fc91c4e2288d3f09551c3e27780a301551c1e07481668dfb0c344e146f19402295c1808aa28ad3068c77e84f889c3412c1664175833e357a03ec07d02ea1ef427085691d2e1bf42b087131dba074c0f786f10e1e3a24383470f8aea3a243e046fd8dfa15d43d346e588b63fe2270c07d09c21b946cf85688dcb01f42708c3e82e70a7c10f407d80fa05cc2b885790e2d05ce3de807d0ac605cc2b887a682e701f4797843b0aee15c43dd407d80fa01ec03f86e50e661c3c3c48173052e09540e9875f02ca3d043f7470f97da05ca372c7d902e71c3c2ba87e880fb01f43ec85690f7a1fcc0b987cf0ac61e5421d8f2f1d0105ce3f9807d0f7a13843ca85610e121f4a03ec00f003a01f408d86e518621ed203ec1730faa1fcc03e8569186b02645f681b480fb1fcc040807d098212f42818f2f0ad11fce2628bc901451f560b987bd0f6a30d43e787d509c21e542b087d30a363cf43f94c3597921ef404c85630f2a359c0da4c318f7a020474b862f0f9e158c3ca417382e630c43ea417382e630c439c4175852e367a0b9c6e502e605d461a856d0f8130d67ce87bc986305cc2b6817497e3114407d847097a733346908cc68fb301ec03f8c3089c310ec3ec4171988a05c20bac08100f601f42708bf1186a05d45e94bf1810201ec03e84e117e13a5e265836d21611ed63da85730fa937961b38d809003003c00f880098a7338c2cc4c3f852e15a62b48e968c7f18fc7914801852e07ca3ecc08100f60d941fa47bd8ffa40c43ec80a3098a1ef2051c0a3010201f46f247d98ffa1f8440080a30fb213bc269808100fa30fc3b581650ada314a61fc07f00fa30fc0b2876aa0632f248185035852e164a3dec5730f7940c63de85730ff9402614f85fe9ca7081410e4bcb8c56425a300c2a91ca5058e2028bca82bf057c0b186009fe316342c94d9f80f601fc6cf4fd7840a156c2d582e48d9310ec2e6836507f614ec12686c89fab081414b82169f8b041c09681569ddb132c1b68eed1c713ee6012846902ce37d27cdc259018e023a7c5c2fb03ce094a788c2ad01e60b02774c3070f2641ea760c0cb1cbd398603e80aa837f0e1c25041b9837206fc15f4dbb84fe369a1dec10115bd030e1de83bf0186362e1f88dde9b0b06b46c14d7f81a616626a9c4210b2134062bb8b1e9917111c7dc428f851e080c10e4abf84e616424f0c4470b3123ce2c58da691e3162c2c940c38192030c1df48ef8b8a0bb2073c2e901ce3a8c09a48ed8c2237d2475c0131b0923a60778e3e91cf) (q (ReplayFast.packedGroup 6 0x190c3228ccf0cce1754196857d1b4508be4f98973161a04047f585e9163a07260c88d1083030a9c1868e431d860cbc68782c1030202f413085e680332914231801911da3b6200cca4500320f2c2e680971bc21c44626836b1f1e3b9459a859880330f2c2e680971bc2118c83b82fb1c7e127423e8c4d06d600640ee83ed166a09540e4822f217e0852522c5cd166e1c4478280ef189a36041ac8d6d068a0bec17c8b231b0e2914523c571148d361e1a28d8705f2362c5478b2d0c02067c58e4d8b868a118c2b8855f204a3f3c5974d8785f625cc2b88354966f35b42e6900108c63c144de85f709052c8e4bc8a49152a2c8c3ea8b369adb173417d8f3f06c235b40f2849c9adb173479f836d06c20bec388889b1e0a40943db4b3585160a54387449d88c641dc71f8c4d1326000e0018ec8868b2cd41a283d90e2242642e68de51e0a40941b543d58b8e118c83b8cd318ce1ef483e82e886d7118c24e811c868b2cd479f836b07b2118c2e68d0b137a0d141ea4d6982de41ea1b5cb3507b207940f5853b06d63cbc14b8f2104f2164a161ce870585350e1838d6a997b040454d47d5833e18023e9c7d30fa92d460018ec4966b2cd42bb857305f60d545d18f9d16a1151e25085af0726151c2c94cb99e72381c5be450188c6173408e850109712cd62e6846308fa32e42758b3499731734231811d096a337c7974c4d8c2240425d8c15d1c692df618387c6966b0f6423185cd08fa1c4459a8f049677250c5278f9d14d92c5e2d385ad1e1928162d585a70b5a073c59d49bd82ce12fa4ddcf77170d26be2dc85b31409269e2b88afa8853269c58d842916f9269e26b8429162d26762258b8a9327041c08680288f43131c3d043cd83461b2204bc3cd1f7101de03b80968bc316a42f045218b8614822f5c4cb209d052e0a585ea92ef170c871496b8986385a447c45b111d256e0648d8a838701547b140a9838602a22f0c4692041103620685e08b8316cc2e04947856e401a498c0451a85226e0898117008e3ff2092c18502491ce60598ee08e6f169478e439d886a16241c48fbe83ef0e740fb8cb8894b1e3c1244355894a256c4dd89bd06aa251c364d07b1b8235121aac4a512b60d540cf89a68cab0c1c72844a593760d544d389bd094a264c26b8c4c894b36e44d78655094a1b242d4851b0b46392465e849b0842373421d8fb28d931fdc7d944a5894a24c4724857d06aa269c4de8f91084a333461486bd05fe1a7477f8d748cab0d544d389bd12d61b244ce865511360be42e784c512ee1cdc17f8d7503222ec45b047379c9215f461489bc8cab1b244ce8355134e32f44de84a512621cdc32a894713260c5426b8d868e6f13147d84655937a129449885bf1c9215f408e894702ba1952252cdb9135e392425282f91f22105c7ca44a59f6626ec252899d0d930d544d38e490afa26f446286cf0d3a134c6b644a5937a36e44d789bb197a39242be8355134e1cdc39c84c50b9e1b2425289931ad21ac2252c4630b8e047425c84b51eae393425285471d363b74024907485470a8c4f04db98e6e1ce47f186c5a1a61b147c84d879ad626f26bdcdb902d132f62668cbc9ae70f046be83be989b0d544d38c4d02d134b60cf863e99fb04341b48480997b26f41aa89a713763514626cbbd0d7a15f469644fd834635145de86bd0afa1a742ca842509f926161ac847c903b0d9479f47a1914a390422d86f3a03a1fea1c0c2411bb50d564dd838119fa0f641aa8fb2894f361c74d4355937a35cc65e895b0702251c1838355130a129c4ce8165206e264c720845b111e141c284847d1a06337a253ce9d1e290d5625383d9103a25ac1c08355133a408c4c990111bde140625a8f990945129e65e895b137a251c18387370e7219ec3798437053614021aac81d12d60d5465e895b137a251c18383d9094e0594781816b0f4219ec1ef86f31af611246ef8c4c9ae720744b584c7099213044c28977133a0d54781867f0d7a35144de4cbd997a13247d982990a0132f61c08cbd19fb38344bb4cbd87b233f47d949b581f635ca40ec9bd08860e0428384c1133a131c4c2850d0bfe16446e580d1137616cc28687370e723d6c40e80ab08420edc1df8353029a128c65e45018e6e1ce42ff85990b2625ac22484370ac202ac2c589b4891706640b48dc120f50e061c0843d12ee122c4c2844312d60d544dd8501133a139c4de8cbd8cea264a280c739070210dc39b8501053610f44bb844312d6122c4c28355137613347818679199e26f43018ed28a030e0421e8fb289170e0421b8501091632f26bdc99d128e05ac0b28bd4997b13cc7fe871108ba1044460c611097d19c60b283071ab1122e2738e41137a26ec1c0843d12ee267428184370a02133439b8739118215ec44d829b128e05946218c371ab233f4195895a870316441c0842309921cdc39c848b0b310e0639b87390701122e14d8fb287530db474d4381957e143a0fbc3a9197901ce080817680c305945c54009815e00ac03085f10c1219c4039804d031a102c77b848b1af6002409381f7070143ce2e184a0a01715c480550f182022a8a13cc27904a93e560f58edd0c0a3e52362c41705f236b46c180d30d892afe55f85989b4301dc6d0449d896a127280ec507203a1422875c2a90585439e13d820aa1bf05940cc83011abe) (ReplayFast.packedGroup 6 0x192432586170d7e051c0a1802b0a0213a424389d50252171c75182ed19ee3b1c2a585f507260e6c03144ab85f20c9469582c513aa074c2e382ed04ea09521e2c0f90e7a05843b687710c3a186468b86151a460b044728d2b058a051c0a1859f025200b4255860b0786177467783c514951cf60bb861d0c32345c6918d468d4b140c0c886a5022e0d146098bcf217a2d1464683e506a6339c58d46a58322390407782a9217a2e2c349c1e11d2519a600c848705f60be42e683d5099a13a40b5895f13421d0440f894b0e7e1cf40cc8d2702ca262461b888f1c82396c2818625022603bc6818dd9064a315405680d521be357c60c8c431896186413183051a46366c1fe84ae8c83116c66f87fa8bdb221453a90cb171514e619786670cd2191435c8e1c89d72684865881e87bb357439343d58b9a0904312850886b703bc85a434581f21f020e5c1cb1de5021e1ee808683030c0426e4081833e41ea00cc5ed0a721a9427384cd0302171c00c834508c6173483b82fb05f202040f2835b09d604bc2508383025e171c1ea9091120a4392275c8291ff6172c35b86bd0c8a1a742758a21106a43244a7435b9d36395475d82b906b513ae2758b21148513ae4938d430fa9020635284e705f602042f6853909d606042e384630b9a41dc5a884a105360e0c2cc8593088e33c438783d1040612fc38382ec810317b429c86a509d6139c0c08019068a118c2e6907705f60be402b84b5025e126414d8693022e06cc2cc8593088e3a94678808116ce0f4420888ed0c0a00547908ca50c820bbc73b4641822e3224600852b1d5117b67a385388bb3159c115453985f20bec0c086a509ce14e42e38463025e12842e685d90d261f7c1a58b5109d641dc1e8829b0b32164c220858b0e1d17662e384630e0e0d3483f85ed0a9a371c2c9454790b215c442e453985f6060400c83450b9a24cc32082511d62151c34987d10a7217642b88fd50fbe24ec00a8f2103ee2b6a49dd0250d49151e35284eb09ce0604231854702cd19060c086a509d6139c00c846305f60be42e68547127619044de493b8366045c0b845478b9a0bec5a88b350b8e009409882b90a8d24ce35284e705f6006408b818116a2171c23185cd20ee025c49989c3128e24ec4bc84a112e60de4633802907f23c2c6844979826200a44b9c1e91fa924ee0c0893304a23f52499c0970d4a139c17d818109d60be400c85c708c60e4c25084b50366045c6328c4702de3022493c93b1a8625ea476ca47167520a6589897902022c8a3eacf9d162914e62e683510a711a9623185cd0302047425a8e9e8ccb3d245be464f9346067c4ab45ed8aa60bb22eccea916562c347958972893b43c46a287ce8873346403943cb820220da1b5cf5f15750bc652b8f9d14e90986324822f8c2e1a740a383ad09fd072608080f91051060600c834505f60be42e682f103020dac117849d127629040808feb0bd20724521422f8b9a08bc1e582a70872098408082c084c3192c13086bf0a03333453a443994ae29547c08a4c8797252c4a08f8112910dae511893702023cac515418185e2060417c85cd00320d1417d84390a020f2c18a8a89129e0dac08084cd187e36d21e5c2f105f20bec00c81810872140418a82af08c6025c1e589c30bda168c40e83931db6176424d45ed9e7a06022ecc4cd023e17b2280c95f21e22a8c7958ad088730bc417c8323060232921b5c11d02ba12d43528ced1fbd0bc617c8019068a0bec1b582f1124a067c491893520f619a435c8d4512650bc600c82f1138e3e744e942f180320bc45008f9d14390bc617c801905e2276c0808f2b13c90bc617c82fb068a00641b583070552118c2e687d5033e0404774832f02ba199c33284bb0c5a333c26689fd05e2159c2ec436b8b9a0dac4fa89d913de249c4e289f10202139c28483ed832218021b5c5cd045e24b44fc81011e56283a117c0971bde139c283843906d5060600c82fb045e14044f181810c9e23b42b88a0d05f6006428089e3030208bc32788ed0ae20d544fe8f9d07da274a476c9fb125e27341f68a0a8c9f139c70643ed82021f520c0c9e30a0208bc17d8237090e0fb42b888ed099a139c79186cb0d9a1b44322864f0cda060469689a291db173400c82fb023a23b459d43ed8032118c24382fb0b9a08dc1aa82a704c20b0451488ed07da12ea514c10114a5278e4f182f905f63ca24f1c5010b9a006423182f9159e12ec26689e3054e2cdc2b88a9f1452040418a8b24966f0a9c3e98cbd164b352469d4acf8a0208bc17c8acf13c7277c2b889e2959f0be44768a45944a15c451448ed8b7e05742e6809708c60c546d4865b0da234ec2ea84cd0afa12e47e6836a8a030be42808745958e15c4567450180320bec17c85010ae21f4c5aa8a6f136628540808d2b0c86191431586670e8a0cbc0ae819f20222e4a280c2fb00320d547f68b5c845f0be417d8345003208bc59685711526127658a897b149627d408082a706020b0432186450c56199c3a2832f02ba067c8088b24845f0be417d83450032173411789d91512253c51082a702020c541608643199e18ac69d8da9099a3e9a117c2fb068a173400c822f093a27bc49389c5020218040c8819f1a2227c224ec57105f60d54243823704c214041f6c4cd1e461b34368864f0cda0602130c30d0b7e))) (q (ReplayFast.packedGroup 6 0x165c171404d8356013203bc9490202295201bc03300320bec17c803680eb248c08089c680c3252c0808a56806f0c8c2e6850f0322141c266816b006e01844e08937145628b415385b900ea35aa030c06113aa274c2d98bbd1fea0922030c63f129629d41538e0f0b723a4c07780a0806f064401b80770602383c62580a700c101de01b80771d322822050c1011c821bc203bcd43060e281c0b28c4a806f00dc4f389e5124a16cc6b582a900eb3a4c07781011c8241a2031cab512be2a8c87883dc806f311c652831502ca2ad2019c01902d600cc62340358236055a019c035192a00ac2e680330a1200dc097813302ba093c7354037806a00ac2e68033048204e427a8019090e128c68380370516128c2098e5d009b01f40554037993e32740268c22806b00ac01984f500320be401b80750946018c01a4075825e0c8a031cc27090e04e40c281250c261a540318cb0809b062405a4037805617340198509027213d400c848705f208dc01b83cf0496094403b8187009a01d406580a1192602d461040cb98f6307c05ac4a9080e3b9c09240a18272121c0dd82290c6618340928c2680eb324463c8c2d03761ed4092404d890e05346568263030e2eec02680b9196201d42548407207101de65b8cb5191e0624254840709ca1a3c348860d00ee04945df8cf3185500de01b8ca480c712a420384e4806f00ac2e680330a12057409c848717ce02cc851803700c639b4613406384c6399c2038cb0806f1734019850902ba39b401b404f83ba07a401440378066006425180359a0e32b2019c03317ce00ac01a850318ca05fc274813909ea006417d82f9046e01ec1e7824b04a2093c4ad80c9016a015401b80ab04ba013c3d38155025e0c8c83680cb02de3012027c25d02fe04e4243802501aa04b40aa80e100c60c8c83680cb1846013c05040cb817a0a1c31181a6816b05640ad812d0f4d028603a8c8718ee327464d8c2303761ecc09240638b8e36243de4035805639043088c470a02256c01a8be680a7028419240358f4200ce2818e6e8057006424382fb05f2173411b8033111e390428081131dca2f0c011801d01aa037407080df006a30640158cd719b2256c0298c5117662f542178c368057013c280888f08b6141c2878c5509d2396c7418df7064a376405680cb17aa312c6218bb304c6062c015812918a23ab41ec8de10d5e02d41ff8c59189e15341c9403585f600640198e411dca00d42e6888f022603740298507003a2afa029ccdb0c8100d62e685010a1e256c738403380c6006417d85cd046e045c1ea84e902d6036402b849900662fcc607807500a60344287817117f60f3c1258251049e256c0bf8c1118062ff46028c0d080a0d0412f81bb006a02f40af860681a3014c0b58bf300ae0be42e682371cb6140c3128cf31bee0c9460980ad01a22ebc6038bcf07fe3014015818704c604a4357822d182100ce0b582fb022e0be405780db02ca313c01981911cb637dc1778325180d00ce02982fb015e036c0b286d902d6045c17c85cd0a1e05c41e7824b04a2093c06480ab04ba30dc6288c43187a30e405e8033037603d40c980f102c503d602981f9101e204c0ca80f502c507e6029810101e620dc0ca816281b72ca442b81011029036600c816b05f6045c24382f90b9a03641918f65064a388413882d3035e097413f850f02e20f3c06d80af03f205940b78b2910d63184639856f18dd036e5fd8bf317d6301460a8c1100ea05fc06d80bd0812366a06cc01907aa05ac27482fb022e018c24382f90b9a08dc06c850f0322189405680cb018a034460382ef17e62fac602823904c62ffc16a85e71be10bbe057830705de03e41e542ef92a6203c6938950815f02bc0e4880c84732fcc5f58c0518262ebc5e78187009e098c0158129182208b405a86af0d4630541ff85fd181e1834249834b073108b61ec83e31d5a303206cc01902d60bec08b848705f2336c0b8807b079e092c128824f12b603241a280ab04ba036413e823917f62fcc6058beb182a2ff46088c03009e06ec116423983f205bc6348c6f18c231cc177856f0c6107e661b8c1918a2310c62c813b0c69036611c80d9186e30646258c3d0d5230ea06cc07502de036460e8c6918de316c6358c5f009e0cfc01981f884732fec5f98c0b17fa300c11c8c04868b045c02a80590e4a3baa057c0f901f624f2031c2f90b9a0e043348019090e0bec17c85cd046e05ac031850f015e0f141fe886f02ca12ac2808117068a2fca280c45b0ff512ae66b8cd912b631445d9817117aa011c08980d501ba3064217c6a70c161b1c1ef86a287fb066407c8ab502ca2fcc08b845b0ff6223c66c811301ba1bfa1e2c06318c902be2e680630a1e00640b5866905f60be411b8a2d1062297c0cc80f9186e2fec0b0811708b61fec4478cd719b2256c0898c6f176e2f7407080af00560f141ef87730ede1db452586af04ba10ba1e2c405081231b4639854d19b9018e00c816b099a19a417d82f90b9a08dc0c88e5b0a06189419280ad0196031406886a50eda20c452f80f90e7a05840318e4118262ebc6038bcf180a295c01582630e2604a61f283fd0d5d018e00c85cd05f20bec3348625018a03443528a5f099a064441880f90e7a05840568e5b064a140c24381171786223c0898d0301aa03841e2817d0956) (q (ReplayFast.packedGroup 6 0x67c1408005058a192434e8dd709fd00160cf853904c614b407985cb0b3a0b04324861f0d3a05dc0be8dff164213fc0c3840107ca1ce400281da81e71adc35e861b0c8a1a740be88e509fe0f940ed40db8dfa28fa03ac0610056006417d82f90b9a01d40798941126e24fc07f893d08b638fc23e819f02520cbc707866b12461a7406d88a482531c7438d82ff029a248c186894a81ff067c70f818481e700ac00c82fb00c203cc4cb80ff130204a433c87268253173417d80190056018403a80f301fe04a44cb898102ca348c6fc83c302c61adc30d817b01060f7c1fc897082c735144d54129932e2604228816506a611d433c86811a4618846fc84ad02f60f0c1ef84cd010625c41fb812902c605b45f9416388ce04b466f41298ebe119c06e8cde81ff00ac00c82fb01e6265c0b2872b05f2255438580750b9a116c71f810708fa043407f81290d6e058c0538ccd1259058e395870b1c363b2c4d1855f134904a6316868909ba0bcc496859f1a3e38c207fc72b0e160bfc180814d125903ce00c82fb05f203cc4a9819f0d922682079c0750056006417d82f900c20594079819f01fe04a44a887271a4a34f2094c2f905f601840158075003203cc07f819f0e421c7c2e6845b1c7e11f409482ff029a249418a895e829b043422d85c711c6029c1a185ab0396264a094c2f905f600cc4af40ff833e03fa079cd5f0c3a188430f867d0d4219ac39380f309f203fe269895e81e702041978333060203fc26680f281ff03fc452893481e70a046eb84fa80eb00ac00c82fb05f2018403a880d102a205c40781651e72187c3358081103d036e2668b2080eb0bec06d82f900ea24da06dc02b00320bec17c806101b625544cb81991abe187c335907b1355036e00c82fb05f2018403c8953079a268203cc19b02ca357c30e86190c421ae430a8d230c561a842e58145028e34d427f859b0b3a0eb405d84d509a212c417982f500f20f6c399406388b638fc6c08cfd06b2029c4c98c67039a4122030c061003205ac17d80f300c6311c0b289630ac615844cc89c3133501860c4801905f60184094814d01b504a617d802b01e60624030812900c60be44a88813079a26220a6c2fb005603cc0c480610252006403182f901f6203c0b184ea8253260407d881680c30d6c03040ff93120c1c0bf803280c30624015801905f603cc17c806300c224b4494892b124a067c22881651cb224d2007c00f0e0103ce07785cd1c7e03ca026c2f5009a053425740f385f204a40808a9f00c604a4015801905f2040454c8a970326065422c859b00c208dc6fe816501e603fc3bc877b05521f1c17a8269044e05342ef84af0c66197434686890bb21b3c34c8ed309f2065c18d41958b360be40b282a9153e37f42b682f483270be4094810100c6006454b816500562a640c986b705f60be424e41938d1212b40a6c4d3154504a607780610b9a38fc080814d025227ec2b889fc825303bc09485cd1c7e040407c814d216a3aac2bb8f47109d05360a6812901f204042e680ef1c7e064a0a6c101003200ac2e680ef1c7e018c03082f913f227dc0cf8165015e0534378419381de207485a905d1b7905e60f28e9b0a3641ca094c1010251058e2698d428253064c00c85cd01de38fc031819f0d922d140318193033e1b2407f80190b9a03bc71f82fb046e04a40cf8165015e0c0c2b181631b5e1924322861f0d3a199c0bc8b61066602cc2fd4163833e05940578303055206542e5859b02c6199c6ad41638c5a1a2417a8163096106560cf82a90d6e1af435f861b0c5a1a74336817905ea2d8419981bb03b5064e2e680ef1c7e018c0158019032604040b28b4083270404031802b0b9a03bc71f86651699058e2b686b2815f1e4c197406381de173471f806280eb0bec00c802b128224fc40682fb015e15a414084fd1295018e2e682f905f6058c00c802b00c6250449f893d033e114403a835308de19ec34c81858e6a252a03ac2fb00ea0612057c4d3129501d617d806300ea158c49c407585f602bc030835b00e9018e0808062830b3cfc59d406385f6018403a81c901de42d451885610ac629444e18b3a80c3061423685cd05f20bec0318163005604040308940830b173417c82fb00c6058c077802b1c7e2934030c19f1efe01820b1c0ef126e040471f8a2280c7006417c818505f6018c080895302ca11440b1418b89a600ca0b1c2af0b72172c35b862d215a058c17a406380320be40c282fb0b9a018a0c4c5cd11d1018e07780631c7e2a7a031c0ef0b72172c35b862d0ae215cc0318165152e2a2c7278aae80c736a471f8062830b0c046668e0f0d6e18b40b784dc82ff2604269897e82c715ac1aa415f83d60a5c29d859303ca16644ad8278829b04044fb813382ca3ba201bc76f0e9e1f0c3ed8301006d04a6573896d01422bd2092c165168604044cf411b9abe267a07ac025002a046a078ca6d0ae229ca076c13101d9038606e9090806b003400b80550069036615282a705523a8c4e040a793963a8c08980a718cd035654080d18ae22a12065ca7d0ac62aba05ad07f1db5029e1a188e2814305940808438809b15b454f403782ca114432c84dc806705946ac402b85f200ac01b8033025e171c02c805b014a128419285ad1de500ce01585cd0066141c28784e9006e013409782030516) (ReplayFast.packedGroup 6 0x357c0cc80d510e9017e5bd81650202431432186490c56187c053402f805e001400c8b870ae2057c5c0402f80be01dc017846d0162067c0b280630cf61a6439a82f080c700bc03b81010e4d017e03b802f020202c40cf8005003201cc30e8d170cfa1c9c8628a5c805f02c40cf8005003201dc0178b4314aa05940798019000a217c17c80b114aa017c0b5812f05a601dc0158487046e02bc6198c17060a0c0c0da8127015a0a543048d8f1881017e02689fe805f02c4002801900ee1734017805f033e018c0b28a071c7e0c040778ed080c738fc0778cb901b2287202fc02f016200ac002801900ee00c417d82f90b9a018c02f886d11d201d202fc19f01f203cc07f402f8032001452e80b100ee121c2e6823701e220bc02f859f054e0aac15680f9033e046c162802f010e19aa017c0f9033e046c16287650ed234e41998263020e1a6434d861b0c2a05dc0be814302c202cc0178df11b360c743058e69078e1772083c19f020d021e30b861f0d3a021a08dc6490d3a041e39a8a7480bf03e43b2819f058240cc32486450c2e187c34e866702ee05f419981610166098c0838a3d1eaa2c840a384d100be1aba083cde51bc229b42bb8a4881e3173471f80ef00320014058802b00ee00c407880d588b6018406a847c80c7018c03040f381f201d2058c15f000a0be45628571159901de015801905f6001417c85cd135225744cf8949033e059403b80b10c361a2408d8d3d01de38fc4c340b18062001417d89b700ee0d5436585bb137d01de17d802b000a00644cf80b1135100c6002802b00320bec01889a9133e01dc058c4d3137d01de17d80050062252400c899f02ca0be44ae802b1352067c343894912ba0c1c4df40318056001400c82fb05f200c45158ab302ca01dc3e78aa108a202c469e868b1a2e19f4875847503a63b742988ac481632af4568407785f200140188acd0ae215cc56283a9152900c6015800500ee00c453380b101e3274c7f58a7481630064002803114ba00ac533819f016201dc53a80f10c921a7439a40f188b60b041528e5501e100c605880770056001400c82f90062067c07980ff8c022e2a079c2f9003200ac0028077016200c403acd1902e900c638587e116f6059406c8a0f006201d206ccd2b1a5e0602058c0770056001400c80f30162299c52e8a55033e036434c87350bd903ce03b802b000a00640588a6714ba29540cf80d90cce0cbc3b5876705e2111483340d988a2191433d82c508ea0d4c2988e9b14d902c66da86430c921914315861f0cce029c0b28b7b01022e2a053cb7d1e722e6a03bc02b000a006417d85cd01de040403c819f031201dc0928ee916bd01e671f8b4a80eb36d40b286430c9218ac30f8b7d05b6357a026c3010ca60602018c5cd08b6251c07f400580320134018800500f201d2030c45b00c101e617c85610ac6029c058816500f102c64e18aae814f0be40af8ac080f30be44e18297158e16642c984d3084a15f427b85d30d2d01d6026803100560be42b085631572270c55b406188fa238c06c88a4809b00640308075000a01346da86430c56348c0158e910b3607840b28e01096215b4053404d9b6a192434e819f0f1e091a018c075000a018400c8031009a02c403c40d588b6238c71883af1b4a1642058cdb50c8a199c324861f010205d457a85cd1bca378458c8b8280f301d40308005009a36d4324861f006200640ba8f2b1b6a1914333808116890136018807500c20be40268f2b01aa3cdc03a8061000a36d4321862b0056006417c82a905f617346c08e3f1bc2000c08380b101e62abc3c4807902ca20e417982ff0299041e1548bd681e715dc2b88a928163277c2bb89d880c7000c6c0806311c63f941d8826c814301bc136404d80320be40188075000a01842e6804d08b637947c1808394ee15cc542404d9e5636d4321862b1a460aa454b8165009900c603a800505520184015801905f2173411b80f3010629fc556877f1bca059454c8451020e27746da80a10c861924691862b0c3e19fc6fc84ad05e605ec23a8407031e0c4c0588030820f0be400c802b155a17346f28a9908a200143c0870b00ea01840bc8ab90b6a0aa46da86430bc6144479e408380ea001415480610032020c0b286928107020c03a8061000a0aa400c8692810701d403080051b6a190c3158b7d0c92187c69180f3005617340bd808315fa379408383df1bf22d32083c07500c200146da86430c562df400c85cd1bca1f542e683651ef103ce03a800500c200ac00c82f901e62adc5bb81651b6a190c3158b7d172503ce01582f90aee03cc53f8f47151903ce03a8061000a36d4321862b0ae200ac00c80a702ca2de2053cb7d173100160158005014e0b6453040a781e6116c01580051f06029c52140f38056018403a80051e562932053c57314c9001603a8061000a029c03a806105f23cac51140d9868641fa053c07500c20be407980a71dbe2702053c06100ea173417c80f30ea61d44243823705a6029c51385b50aba172c74986b70d7a036430d86170d3a021c4128e3f020e043470d8a44810f066c0a3814302ee05f427f80bb005a37c41f28086814f173417c80f305f61d443a9845b1c7e11f402380a70a36291207fc45b1c7e238c4c9834308f903ce03a8061000b067c00283330492199c2ce8ebe800b))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc1ab8c45145d0c6e17b8dac862706b419d430389ce01ca17ac15d02ca1df457840db81b60c8c65242f3887a13242874221862a351435b862d12c62f447ec8d9503a6088446b42d585aa2c0a178c31521660bbe2bc84ff11ae10943b042d9858627a2110c22105250b562b88b0a858715c44f542b3862a333c3158d3b099a13740ae877c855b0c5415785b300ee33347c286b70d6a1afc6b781830c5a1934336840f100a0b5c6e180bd07490aae0b28af281b7036c4eb80db1ff2287a06dc0db06021bf44f6429b80b62c02148c291146d021e0878086852b116c115429196022bb442389670b6e42e2145c09d03690a1e04f81ae84ef086c10b803d019a01c2139cd7f036109c64b38f191e5509a67ce894c820f259457883bd0e4d0006000810681ab000406a426780023982071c00101c502c600080b0818f000406340b5800202d212fc0011261013e000804e84bb00044c94251800236ea127c001157d092e00086c4848f00046ee42418002118211ec001204d08e60008f7c845b0004765422b80023c3a114c0011ac1089e000865683f3000483a41e58002386a0f1c0010e1d078600088f283b700046d341cd80023eb20e5c00104e507260008d9e8377000411e41b78002421a0d4c00118cd069e000904a834300047164197800237620cac0011e49064e000829a831f00042fc418980020a420c3c00103c502ae00080aa830b00042194029800200a20c0c001199505e64468f5111a905de36a8eb682eb040407d881082a315ec46d405780ae2b5a09fc88d1ea62352093c5b7089e0abc08cc5270a561aaa05cc2b1072102de0ba80ad8af2431a052c3551f3a2c2204dca370ae228ea02cc05915ae15c456d405b8ae22c2202cc57700af15cc57f405593da3f64470404b89860d4201bc35d0ca1000686d8000806b03f4748400d865e10040608263031e00262ed857b0859000e180908b198d00060c2805b000602b409f8009030a000437086e2800704fc00080090dc605dc02d80570e16003422d80031cba3b6c83c86ef099a34b436d400d827e0024376870b0dce05a435e869d0b6e05dc0cf804b1641002601a818500b6016402b80370012003439b88e30a8a1fea006c0370012026c02a8057030a0564093819101de05dc00687490bd21f32006c05b00ae015400684a281370614093810f098e1ca46f28de10e45002601b8cd3001100de02a8057030a056402d8037214e3be201bc05b00aa00365fc83be800304fc0c2817700b6015c02a80010dda003401b812702b203bc0c8809b08a2113c3eb87cb09ce128a04dc32f00b60154333867b08ea0d4c22183b8806f000409f86ed006b33947e0400d80b2015c17f82e30e9a0c043b3400980aa015c0ac817700b6002400684a3006a1d0a006c177001a1d2401ac3010eb10036266819109ce00dc31f86dc801304fc0c2805b00b2015c02a800d184a328c63e8bb901860efc5f28bf90012329a006c0a50641000602a818500021c2c02d90528003003409f8001006a06447e0805700b20b8c17f90dd0e6e1b5c83c86e71f0e1bba01ac4f5013600d40db8c64806b015c02c800105c60bfc27a800d02ee00d405b8ebd0b62012c80140b79c221ca2000c4f50172000401a8179016e012e09f817700b6016402b805519ca306c6318c5d176a012c124403580b6015c2518127099a03bc7474001817200d427a8177027e026c02d805900ae015436981b70db6306c6318c5d176a16e466682d520061afc205818d0cda000419840b9833e05da01ac13f014a015c02a8169089e1adc33d847101de00d40c881510db6309c1908180806b05a435b867b1a1a0d4c35e869d030a016c02a87f509fd003602b8055001a03bc0ab8034816f05e48014035857a11b43924017816e02e4124400d857a11b400b800d006a0464604403580ae00d209fc05700aa04fc09c8efa830b061466981910f523b5c0bb87471dae383c1808754830b015c02a8159027e1b7a0c0cca500b20b5463f417f8982142a0bdc19f1ca105de3ba817b0f1a016402d81770ab105ee02c8055043a0a5c37b87750f22016c02a855f0f0a3d2c0bd417780aa05da0bec4c70a0d05ee2bd877682ef08742c783be82c3131c72240879c1234fc0b08087056a05dc825817b0e1a15d43f3417b8ae215e438a41798b6e16e43a44177810e38242d685eb1221058617b810f1a961d8a059c2f7021e352c09387630165049e02a805702ad02ce0878e090b5a11fc2658bab05ee049c059816082eb2bfc2ba88da82c709dc58b4161853e360c0a6c1a9190104a62bb8a36816733f46a883590165049e1598e08824b068412480b9028d046e1b684cb1ddd041e8328479126103fe15c8e3681e709d41294079931601e44cb40f18f32040416140eb82ca40da071c5c709423b6c2d680c681b316dc4d740d59996120a063cb7111cd02d64c984808167332c7da40b18b5e11ac2348028815f038c78040ad88860eda053c1bd04ce08aa043c2fb0de901e64d584df131901de6668cd11ee901d605a8cec80e7118c24f4031899210f42cc83f7018e00c2031c0eb0c2212cc23f405f8b4e16ac2ab403187ee3c1c1f9402fa07e410a015c5790aee075200cc02b000a00640588077006200bc53385cd00be2d2c03180ef00f1018e5bd816501b236d450786490c3e) (q (ReplayFast.packedGroup 6 0x156420f8176835707cc06f817106820cfc06882050356032c26085e103ae15640bb865f083e12e20ebc58b064a0bba0b8c0df03e60344102817103ae07642be817d82fa05da0eccc29060e0bfc6a286bd0c2e16cc1a2882b0ac6209a0ebc34b06fa03e40cc853905fe16dc0b48b63068905f621b859082ef08142e2805f072215620b8c1f305b1037e06f81f301a23fcc0b88fca81bf05f40f980d11fe6081417a82af02e2171406f81770b663e7454d88c7106e075c0fd4177954620f45558ac7119e43c40eb817682fb07cc068820505ea0abc22181710b8a076417f817d178a35120ecc1d90b66081417a81f301a20abc0b885c51a8a1af430b80df07020c741a281f510c50e062e281f301a205c4157820505ea076406f8d450d7a185c2d98f51063b0d142a341d9840a0bd40f980d1055e05c42e2817d8736037c0ec831c81bf110c0be80df09e507660b486bd0c2e16dc1b581f510c2066407c82490a72051c0ec855c83eb04040fa436b90fe26d45aa431d90ce3fbc59f42f58b120e242ac42af8886427c03e82ef00de34a47298389054206546f4815883e708142e2807d053e092c3818e5300760abc178831d1d82423c0f942f1853e394c381803b040a171403e812305de01ac116831f21d202aa157c03b040a17141c2806f030e0c740f9414385620bd2068c14301a20814110821b05e20abc1abc9650ac6268a178c9610ac6263a10dc96d0ac626ca0b8c2050b8a0ac417882e4828703440a181711e59050e068814302e20d542b8898e834f15f45e041438286034474083850b8a081403e812300de086c0d38f6906a90d06552856314f50cc655b856314fd03460688331154a15c45544331866203441b58143840a0aba068c0d106820d5c0a1838116ca158c57543818b660aac2b181ad10810aae43183cd14b1050e6a286bd0c2e16cc10282af0286158c4d34143840a21c407c90b7033214e40a182a505fe0aaa1abc34106b60d5c1becb6f0ac62bba1adcb930ac62bf21abc0d1068205a435e85b70696068c0d68b0301f208ba1a8cae70ac62d521a5c87f0ac621321a2c0f9216e06640a182a505550d0606883311a8a1afc336813505fe0a6c614832d0afa0a045c283b30b290cc674080d185b20cc419f83410ac603421a0c2ef05fe08142e2812300fa2a0455b8aa50356135c6d88aaf0d9e1a748028a8f002e0a5c10b8097009d0cfe5438563158d0cc60378e53052e0c86805801685b30b64177431d80460adc84142f585ca3d946e3905485e3371c1928e530b16427c1d98b8485df08142e2807d05ca3f5c02f84210b1602ac123806b1ca5088610285c504410b6610285c5024601f417f829b00d208b42ab82d58b160c9214dc2051ca6086c14081d3053504d610285c520c604d4171426380fa04bc0378f8b1aca09b405583871ee2063c69441ff88b601f403788e31f8a33f41368387070600a4145819703fe0872110c2b11b560b920d5c4530b8a0b5426f85ab035507660ec81d704c6115a07ec0fd03eb172c2ae8e930d6e14bc2cf8472835b03e4296855c835716cc2e28b670aae0df42be848d1b6e3b4a08cc2a9089e04620c2c12f00de09b40d681ab030a080c1718dc70439061603e818501560e1c69441bd80de07d40de807d044200a40828e7e8213042401442d793662d5443f803514dd0b5626f845305ca0ba417f811f116d0ace2e2844d0b5216b45b382ed06fa047c24840df89821f94388889b01be0d4483241238572429205fc5b5177a35ac68990030cea16142c1831907c202fa005c44f0b6a14fc28c85171dc61234005818d19ee048a157c5c51f0e06742be82ff212d0aae08f88ee85373324196426b860e30a200bd0471191001e0cf82490b962eec35e86bf002e001c34e866d0be213fc590864704c61a7a130c0f904c20b02110c07d00de06f41104171870a08142e2807d0562348417282e91eca12d40da8dc71ca6085c6c981a701ba05c20c3c2b11166061c06e82e8844307d4095802883eb07fc0ef821a837b07b45e5419d89ae2ef20c3c1a71e2504a60cf812789ae35ea06dc0db169d048617d82b10bca061c16440db9f3a26b2053c3152166134c0b28d628137014414d40879af206c2028c0db05b20b540288d450d6e1ad435e862d0d3a026c18a8d6f1852137426682b30afa05941558221010e210c0908ae9014e0bd40cd82ee814f116c26380a6823b0bfc0c88d74814f1bcc720405185aa0b642dc80db1a8a1adc35a862d0c9a04a418a82af1ade30a473d82d71b5220140ae8165023a049c02881bd023e103c26685b90af215dc2b880a704d618dc29e85130ce642b41e4844d091232b425d87df098a128c5694051855e351435a864d0b720c5416b86b70c5a20140de8da902ca30a41378d6f081e15f473d818d00a21af434e8ccf15e215e41788571033a3682093c62d100a159c57f411d9a8a1adc31688051b5205940ae82af0d6a19342dc831505ae07d46b78c29081e39ec0c684cd09ea0c7409384c1023a12f425d865f089a16942d490ad0ab6144c28a8b04824f2b742bc81270ae2029c27286950c6d0c763228ae105561ba42608e3d12cd04a606d82d905aa351435e869d0d6e1a2433d8645146e28c437489390af222d418e8a35025228bc7668a331cea430c39a431d9c26209c07d8bf108ee) (ReplayFast.packedGroup 6 0x293c7f7882a8253351435f866d0d6e18b41838bd10d92370c6ca8c29034a159c35d41198b6a092c41c8a25153600d44ab8d21002d01ce2e38073056204c425a8fc3114503fe03185610066092c07e80ff12ce1f7483e82be81ff2b8415e827081fb01bc14780fe80c700cc01d8a69006600ec1258ac117422e341e68879060e16cc0cf818b1c5639445bf84cd1e4e2da202ec57b164d00ce01d855f00ba018c01d855f0066017407e8881053606f42e081ac81fb0764440405d8abe00ec1258129006621cc14d80fd1692046455c88730b66172c35e8617056615dc0cc80f9163e051c21d862f06c6017420c83ba81fb157c01d85b301fa0462094c0330536158c2af803b031e093c1f38009055e04a4432424f87ce002442d8f9d10363484127418f8066157c125803b1076063c2d981ac8567378468041bd9bc206f2157cde10aee214a01cc039012907665ac8fef00c506f62bb8b3082df10ec1b18e2882cf325c81d4033853601bc147855f049600ec07f8033172a00ec2af87f904962b2c2e0806f02720f9c2b1800680c726e46908579123500ce125829b00de0a3c07f803b0abe00cc0318d450d7e19b435e869d0b66059c53186c90cca05bc7484167855e020452d40638066092c14d806f051e03fc2af803b00c604664d28d210af22422031c5b30abe00ec031801b128a2644183810f89ae02ee0cf8e2a8037043c0de83590035018e2af803b00c6135c2d9855f033e2c8471586990a560c1c33d8d0d14a1018e4c88d210af223fa019c24b053601bc14780ff0ac6157c01d8a2715722a9c08c8a9d006613b4031871103b213c2019ca2709ae1e2c1f38167178e2ac401981651b920c5c18c843f080602ec2bb842c823316cc2af824b007604640c7c57912b2348446541678e221df426187b702cd03fe037807d03fe42d413683250fba03fc851818f0ebe38a214dc03b0abe158c14d8b06855f135c590429b8076158c2af8a390ac6157c01d824b15060c1c61485790afa40d446e41938a821a0a0a2c5b304920a042ff40c180fa064a004c1a31a8a1af430b81450d7e19b434e85b3164213fc124832f09b61364060830f0011064e0c9859884df3bf412d424b849609bc18f8273853e01f42cc8e49082e0342137c24b04cf01f414f85930b320cec189841701a6110c055827d20a9093e2bc8808849700ec6bb8221053e09cc19d422b884234a2110ce49053e076c2cc831f00fa105c0558d65019e37420edc29f0676076c147827d2035076e03e859903b60cea0fecb030ac22e820ecc77d0836117426188c083af16241c78554837301f40c488f10155069e48a80851659061e04f84ee82ff0c7c0a1417788ba16ba01cc36900720f020b8c0670051052e0c081f8807300e42404143886a111c05541119eba1f544bd41098222042206fc4cb01be11fc23e835d04b9037e265845f030209741b7848481a3112405540cb8aa2152487982dd1d423692033c87708fd017e03e80668077171403e820501a225dc02f829f030e092c10b8e53007606a417481f51989017e06880df02e2017c065817d0286052c1ab821b079a05fa0a5c07d034e07620a1c8110ac62062065c0df0285019e21e8e0d049e0bca02fc0d101be05c415e820512ee17140bb833f0b6607cc03381d700be15641c781b903fa37bc0658f7b029607ea0fece1507a1075e0bb806701a2037c0b881f3067e16cc10289770b8a01f42be8bbd099a075c0658f7b03f6116c4478501035208ac78f849e83f729e42b18a9a83af162c2c490111bde0f446ea82a104cd019e0b8833f040a034403381d683e720e42b1883280cf05c419880d11a8a1ad4667857d177a231426680cb040a25dc03e806703e505de0bb81d9840a03440ebc559071e01f4123859282ef05dc0e1c07d034f16242c5824700fa02ac22485988323223c1bb850082ef03440b885c5040a069c02f855902ee06440dcc4cd09321cba0c8c0d1040a15641c7905b0b5225dc2e2807d093e04c4123819105fe0a6c0e18216832301f406882050ab20e3c06f82470b2a10946a286bd0c2e16cc29e82d3068a351435f866d0d7a1a7435b86450322320c64c8d6b18520cbc13781b9017a103c0c1854303fa15e43754191860e064427f8a350ac621c20c8c191065631c42e88ca082ef034410281a70ab20e3c02f80df02e20af42e2835b06963fbc0d183510296126417682ff0a723fdc277414b840a15641c7905b0b5225dc2e2807d093e04c4123822d02ee391c12f814b0431069e06882050afa069c6148bbd05fe076447781f5099a075a0fac5a9092a2d9a0f9c4630a9a3f720ecc0d1040a25dc03e806780ce06a20ebc5c50a9a126a0d5c25f0905069e06880df1d0105de024901680cf162c2c4807d0156091c0338e5282e30344102807d07162e2417a858b21de02aa06fc205209241bc17882d500bd03460f980df02e205dc0a180d102fb41444ab40d183e605c406f81770286086c068817d0afa30a4183817f9272158c4a14143840a17140a1417783e6034406f817d02e2037c0f982210436069c177417183e6037c0b88341067e034410285c50356351435a81d703b215f402f8177091e10dc143817f019507666a286b51a3a333c1a085b30b8a30a480c82ff01960acc26084b90976197c07290d083af08142668bbd0afa))) (q (ReplayFast.packedGroup 6 0x319203cc07901ba38ea065c36d0fe23e0a049c057000e01f47ff909d012604c4057c02903ca02161af853480f301f429d835f03410176003807d00ba0d7c1b88fff005204ac110807900d7055c0aa806b036901e6087808504261664003805d06e20d7c03e8fff005204ac0878085041e0b8c10980f70352073479880af01de07ac06581d300ae415c2e083e9086237d42788231210201e465f8cc1190a327c649840d19850216003805d06e201f41af82211ffe00a40958159010a041c2cc4085800e043c06580f700ba0dc41af807d1ffe00a4095815900ae415c0d481cd1e6202bc077822103a6170421283e917f237d408c808515de0164573896d1b8a2bf208cc5c1215201e62ae8078821f001c02e837106be01f47ff8029025606a40e680cb00ae14dc70185a32126048c087806b042204640da8154823303dc077859905fe0fc413a8255047604642b0817911a50466484891b11ee388c47f410f843e0564083c2a1036902166a286b70cf60d4c21283e91bea13b423b8b392152344c04241039ce601f48698f9104a2115202ec00700fa14ec29a85a3203e07940918203041a01742cc40f780fa42641b6811b0a6a147c12e40cb800e015c097809380fa02ec29a835f06e23ffc04980e28177147403a409399ba3abc2c84085820e2b7a02ec441086202aa02ccacb0ac22a1a02bc00700fa171474d8edd0a36012402b805d000e129c02b8059000d019604f81b480af015c003405da1324054103814a80b33a6c28d835f2135015e74d8edd0092146c03e805700b2426422d81f880b317141ba834712ee14841c680cb0935015e03e8e9b1dba01241af81a90a36171472a89cb0d5a07d4174403b9baa0192015cd450d7e19b435b862d060e2f445f18dc2800f015c04280070056092c01d809301fa01640fe805f00ba348414b8593052215f42b080ba80b3116c4478e410a02017c2fb837702260d2483c4057810a00ac003824b0076015c07f81fd01fa017c02e82970b2615f405d856100b102ee1358a6880bb01742b0815115ad017602e890e810b158c2af802b000e092c01d805f010a02ec049c07d02c20a1c12385fe810b00ec003802b00be158c2af805701fe02ea02bc4c7030a0182015c02b000e015c7f9824b0076021407f805f021e03dc3f98199028902465f78091012602541dd903b002a198a042c02b000e015c2218ff3030a017c081808502320bfc5f381a71f9230a208cc2b1030a110c03e8e4b02623eec45185cd0b3239140e58506821f23242bd8a8e810b3aa408b8bcf021e225c7f788f5010a2c32087c851010a201a081cbef01220f0207fc4431a5238a46a98d7c8057001c02b8ff300be00aa02bc29b01fe1584003805f00ad03fe01d829b000e2d3c7ce89ad1a42243c02f805c81fb2b042b08a80817f385421e8f97006102ee2bb8ad880e7158c7a240658ae62c9a031c419201e0fea01cc90f0aea2e72019c2471e9e02aa00dc5770ae22cba005cd151395001e01980071726018c2b08af704962adc005801b10e206cc01c8b6509162982016c19902d21afc336832f06220c3c35e86170d6a347435b86450b6a03e485b8f11028e04942ae88e50b3e00b42f983eb06fe138c246403990e2066422d8de1163a01944d18d21120e02145ec8f1b007101964388199172603e43008a60803700cc00380630ac22bdc005816f163a15cc5c7400780c616d42b080330496006c56387ed0fd6001c43f800d8b961afc33686bd0d3a068c69a84ff001a0922003c03300361fac3f6824b158e018c2b08b030b6a04e4003401b80ca006c031803300e602fa004cdff001101ce005801b00ca018c2da8561006601cc6f085cb0d7a1a7405d81a3094902ee05d885080cb006c00580630ac200cc1258a811072066c0328127154901966f08064817715cc43d40738f3e0024423401b80e603f400580630b6a1584019824b01fe135c081810f003602ec51b410f8c9e250c1838e2a820704e40948a370eba1d6c003c06f000d03fe52c8aed0252006c4c740fd8016018c2b08033049600ec0ff88a5146e018426684c30ce22bca039c00b00c600cc1258561150205bc032ca8f0ae62b0a005c033001601cc5b28b471ea2268c6908fd0801701cc019800b00ca03de1b58b6e80cb00cc03180730016019405fc5b50556135c6fd869b0d9a40a4844882a80cb092c41c8a9b154a135c38c8d331a69002e09c803300e6018c16980bf00ca002c4d98d211fcd0196169824b0066018c0398139017e002c2da80650fb2043c59e40658066092c07b806481770c1c05d40f79a42018c2b0803301ee0c1c07e806f01fe388c4168e5101de047c76740ff91fa15d45b540fd82f62bb207bcd21006622ec2ba8a6a80cb250c4c7864f0ca9002e2da80fd14de1fb43f58b5516de0aa4795844f02d2040c07b86b70d6a019468e800a81fb04a45278a5909ae113c0c9819c817f01cc03185610066092c3c38ac7144a1e0c54d8aa509ae02fa039c0630ac200cc125807314c22e4c55b8af701fa21c40cc86c880e7018c2da85610066092c07f807310fe29bc56387ed0fd60b5c0d190031a42172c12489150d7a1afc2bd828505061a7433684ff065e1004182842c80e716d42b0811900e60f343ae800880e7063c4158819060e067c0c58e2b10d21334039418f8252) (q (ReplayFast.packedGroup 6 0x2f413282890c7a183406b87310e5a176a06bcd2b01ae390a0bec0550276040c0c28a9b02fa06366a286b70c8a1ba20c2c007125e3e744fd413b80aa08dc29e80070ac6040c6a286b50d7e333c33682c3027601dc791840f1efe34dc05e8265051218e433785710b0d04ee6a286b70c8a07ec374817c80ab01540568fe680ab001c02a853d027605fe19183270b1639220bdc56302eb001c0bc413b8636001c0288563027605d446482ad117505d600380510ac615d456182ad14d504ee00380510ac605e202ac13b04363f9c003856300a904ee0ba853d02f602b409d417b85fe3bc461440ad8ac602b20bac17b02ea02b40bf417b82ea061209dcfcb000e16cc0bc82a71d26005c0bd8f7f061a04ec73d41858ac605fe7e5800702f20a9c2d98ea91d2505d609c853d000e05fc0ba80ad12ce05ec4f4417f827214f4003856302ea05e47e5817b9a8a1ad43268ccf0d6e191424382a71f260b0400b8f751e46390c687818d01ae183c7594179915215d4509417580fa0a7c2cc859303c20cea0b7c1430b3105667d48218806701f4019414791a6158447b4123a0ca045208cc51b1d720d0c80a410997c207542b988cc81ff322c05540e188ce04a2041cfff03e200a203ccd07076d01a628e851f021100b60988e4a800f001c01680690bfe0a842218fbb00fa372c03c808301c23734211808d835e1432041c18501fd01e6150839d015501a6003815f00d2001c01680830b2201e426384230a0d01e66e684c700f201f47ff81812132046203cc01106e6023403c4083800e00b4034843d0106038417e8e04823f04ac597857b122d046603e851b03f103de582857511b9023684c807d0a6a16a42d181aa80d3001c0af8007005a01a40a3859102b2047c2cc8213041a372c05f81f1010603842c680f7011a14d207bc00700fa16ac2d181e505d2048c06e8119050e03da0acc007005a051c6e5859100d202fc1a3858d0842108c7464147800e00b403480bf0106051c2c9843721021634101808d139e14d20a3c43700fa091a08fc007005a01a405f8083023d04ae2b9857503a9047e29d808d86a60232070ce4904ce09fc13940698b8a3a6c28d8205094e0d7c0349014811b03847d9810111f101a676e80690b32093474d80490b8e146c0eb807d024e06dc1e9803080d3146c04685c703ae01f4068402d80d200b4003807d039200447ff818106ce051c0958ce1023e12020a3c069005a001c03e823d03920094809836700223ffc0c08e2f0b4605bc6c084c3205d03860a386b71a8a247a034c00702be00b4003807d0392056411e806903de0b343dc80e082df14d429d8bdb0b464282034c02d000e01a47d981619f3a23e20adcbe9178e30bc3308c5682b301f414f8e49054616640bf81db03620cea0aacfb31216247c5e88d1318ea22e20a8cc291aaa052e322867b08ee41c20a3c67b08ee23e20a2c8f91d123eca049c367012504fe2e586b70cf611dc2ae896f06a903d622383b502b6055c1458de8814b35c4237408d8b8a162c104855680d30d947b787f7209a10ec28e8f3f00bb427402b805987ea3dcc1eb4057811a09345ef402d800e015c02e806900d6020c01682db00b24234052884d0f5a2c1c57e87af0b6a0032052c561014a22045ca869b0d72386413040839ffe01f415881ef19c214dc166851d02124302016c00700d2015c02e806b03663ffc03e80f5010604fc0a29099212a06040148129028e21143cd879712ca00b457541479a8a1af434e86b70c362c8400484d7108105160a2884515be3fbc4b24145822e351435b861b0012067c41f817517f504fe6a286b70c362be4004884881eb01a402b805d00d606cc2b080f501763192094c5c7215d03d62b08959157220ec07c8d45033608bc35e40bb8332067c439406b853e42147244069800e3ffc03e822100d2426484a825d005204ac03540a58ac22e54598819f16c102560cf8b2109fe1cd42144069800e050402b805d00d242343ea813f0ae615845854069800e050402b805d044201a407a80bb024a029400a851d0a6a3cf43df8343012a32b46558be70a820f7c5de8ad309ae2b52052c1251a8a1adc33d8395195602942a08297196630a4083906a824b2b8c7ce896881eb001c0a0826914f101a600381410ac2049405d8069002a147407a85351e7a1efc1a18095195a32ac5f383a307be32bc58f8b0f12ea353c7994069872a32ac1cf83a719522eec034837481770d1c097902d017604a41a18534828301f415881cc827f3e745ac41298b66172c35f866d068e049c84982ff1ad6133472686771bd5049e29a8dd30a6d049654885731591047e06e8113008a01e2087c4f11f4a25aa052c8f9027e15d40524107992e06d2072cfaf04ad02d60c483388127426403e85350b52147c05a407980fa14ec29b837303c9017602b8093000e3ffc84e80af00ba032c08381b3021e037403c81ef023203dc72f821308822f7a03cc0071ffe427405780dd01ca032c29d827700f20b7c08c827501ee3ac410882550f75043e003805d00ae032c08381b30126043c0f78117023204f472f820f013a417a08cc1190ac2216c40d8f5110c9046640888411ea220fa057c07d015d043e0038537212614ec02e82770406015c1928107a13a0a7c7248599082e1104038828f0b1903de5dd8c090282) (ReplayFast.packedGroup 6 0x57c0198034804f00cc052803b0196009a01dc0b7006702b40af803b0002057c11b856107ce158c00387e3142201cc01980b0815b009c01c80010ac242547ff807d0302047c7c18026807315842b180010071009e056802700020324571855f02be2b82064c0ad004e0004092855f02be09c201dc5610ac600045ce8297007502c608180fc804f02b4000815f004d02b6056902b015a3e7407440ad8ac20004056856100023e740a3857516ad005e2b08001000e02c2001c5b90b961afc33686b70c5a03140018917117a005c48440038aea000c53840c5959215d446540b1942e15d445540ad86aa15d444c40278ac2158c06d4001804e270c0004051818a095a000c001006b001c0284027806a000401383a9014b0294468857311bd02962ba857b15b502567208bc3032100d600080b68067333435f866d0d7a1a742dc8647033e0c24185824909fe10ac21385da802f333435f866d0d6a19342dc830117a63e1486a832d044a36440d286268003000400b807d052e164c2cc85890b16034200bc0011386000400b8563000e1f4c81a857d1852001c563835b1e9a285200bc001002e0004869858b1f22162414c82f903ba08d412b80c90371005e14982751f190006013801700663a6c76e8001038602b2000ce9b21323b7403e851b0b8600047204033802e3b740f780171dba074c013851b201a02f400b8007004e146c8068033014a001c00b8035004e146c8068033213202c42d980cf0afa242c08489c91c4a0252067ce9b015a3b72058c45d0986043c2c480b10972105420f8fbe81633e647d08fbe806b02c401a80168163005c013851b201a3b74003803303de16cc76e81d30a36403414f8599084a0554052c51b201a3b740e986e5054a029203bc45b098612fc3838176806b3b740e9802703de146c80680bc806727d42bd88b0802f00cc0138035002e02c42b1817b0b72172c35b80cf122216e46ea8e15050215f4124819900ed033e3168ac711922b0c6188a24816301f412040178066001c2b181790a7a1f4c0c280171c1e0ab40cf8a6080ef07cc03b834a806b00d40198563000e05e405888c9120e3e0448a40b1800e158c0bc80b1019e255c3278f7f0435033e1218f928163001c2b181790b7202c45638fa306b502c62dc85cb0d7e19b469b8016806700cc03e829f211e39240f08598806b017c488403382f60a7c7e585b90ac63e4c2e586b70c5a164c2be80330aea08fc5d2880514d500ce48a88bb062a30a2013c035138600d476e81ef004d00ae4c48f931401009e01980351dba009c0e9800711223e4c4ed89c7114e00ac5004027806a1c2401340a59a8a355c7d94027806a00cc0038edd03a63a6c1a9802701b202b42be80b1019e02947c9844f1329033e03b8f93111502b62c9820d0159009e17e8edd03a63a6c1a9851b0b86173c013812719aa131407240338066035c06780e995ca15d446940d7938600d2067c033006a3b740f78e9b053e16642128e490afa074c1a9800701d2033c00380b11f2625b44b086b112c902b62c886290ab100ce01a89c3006a001c76e8033053e16642128e490afa07bc7ff81d3015a035c6ea88f881af03c47c9897d13021ac44c440ad806a3a6c2cc84111dba074c024851b000e170c06b80ad01e23e4c4c08989127a029c4bf40f1914e15d44fe4033806a270c01a8edd03a63a6c1a9800703de0a7c01980cf9baa02c405ecf931f6500ce01a8e9b053e16642088e490b16162476e81ef03a60d4c003813b0b4a153c05880bd053e1664724858b0b123b7474d80490066342c64089bd019e1734078413b806a3a6c76e81ef0a36001c0138033024d03c61ba83430ab233fc2c4858b0b1e1414193833881d300d474d80e9000a0a648698f910b16256c0e8825681d3170c01a8edd03a63a6c02483530a36001c7ff81ef053e166420880ad01ae039605880bd817a3e4c1aa40bd8aea3e4c44f88951126029c44440b1817a02c206bc5c31dba3a6c0248dd5004e0dd2058c9d101620d5205ec5751142221c058c2a901e102b603e84630162009c15d812701d237d202ac0e504a500d6003803501b2015405680bd160627a40818a8102fa172a05ec0ad00aa001c08180bd13f60d440ba81fa817b015406b8f9d017a086a06bc03500aa02b40818169046e001c06c82970b961adc35a86bd0cf6333c09d86852046035c55b8dd5151d04ee55287c50f9204ec5b54169800e280c14b818d02d102f617d80bc831b1adc35e867b0d0a408c5058dd513e505d614b80d6815b001c2b1805080ab02b40c681751fce005c03b8ccd0afa1afc3368054831b06340bfc00702fe0c6a0c7c3230fa632920c6c0ad006a001c06c81791f96172c35b86450dd241120c2cac7174a2454537822317a5060e2c48592827701dc7918581027505f635f866d00ee15f402acda31a6d00d602a8005017a00d209dcccd0d7e19b403b840f1efe34dc0c18d98817b079c3f78a05059100d605e803506a2086c1a5817d000e04ec50a417d800e158c4f6813b8b720a9c74a4035817a015409d803502fa16cc42c90e1130505f601a8297020606344ab80d78c0601da01ac0070b6624bc41089fb006a273205ec0bd06a23e7410d40bd827601540c28d450d7e19b435a864d199e1adc3228139046e121c0be8f2300ee103c7bf8d370306)))) (q (q (ReplayFast.packedGroup 6 0x23419a8cba811b021c025800905ee381413685c705623c4c17b808d041a0ba2043c2f700960a7c3a5833d01220bdc04f83368097002400685c7056234c44598f1300960bdc0438e8b211e0a7c18d8cf51d9a33ac17f8d9d0156008404c8deb0755021e00680090b8e0ac48478205010d003617b8e3d053e003417b8e8507dd02663d587570f3a1e540c587b0810f4364172404b853e0bdc19e814d05ee0cdc19e81b1013233ec00480871e2622cc69882b10b8e18440558ceb02620b7c22d80e704be0d3c0258ed48157171c17481c101c608e41a685531bd5021e17b8337010e0cf204dc02506f100ce760809a801300cc00482f71c0900ce00480b305ee33d4847829f19f60bac2cc400985ee0024019908f013733e4168403382e6002600482f700663b046c14033a11e002417b831b053e07bc0f6821d04f602ac2ca80ad19fe026c45980331ca60b8468a8122815b15441cb40ab85ee034c0d8843701560c9c00e80328123338c361400985ee0024057808585ee084c042833d066e352c3b18091013f165413f832681230944724400982e602b408282f7008a0b1c6828e0b1b5a0a7c0ef821d01620244170809f00120eac05b40b185ee36b414f821d04f60a747298763030602aa056c2f7015902be168814f1b0502b66a5813702ad029604e81b0813f0ac405c834d038d024e2ba880a812308748738336811b0b24165804519d102160a78e7880ff07940d48ea280fb395c11681f880f30a5c102852904b501ce5be8d691b6901b622d865080d301fc03d825904ad018e00c8e0480632f240af803080bf2c845d88f38806300c470a8dd5083a091a02ecf1b0121015e71c8e9700d23bb201dc51d010900e622f85ea80670ac4451402b802a022c0238f888037079c17d87ef052e09d40ac4009a06240f46ce400583da042c69f400385f21382000c0070002000c0048039000a0a5c3f7802b087618bc2ca8f590c09001600182970b32000421d8003052e00e4004800700fa057c019803b03d207740c080570b9a001400d847f1a2a172483240578006000401c8297087600cc22384350c0a015201dc2170c7609f412a820b00263c8201cc003052e00e42cc401b8302006c089802906b2035200dc01b08fd00e6001800100fa40d42c581428037261412e400980060004004809f088e0302004c00900063d1c00040098006000400484351f220a5c0af801b04561652004c00302be0022015c29705f600e43f740098006000408180091e8e006e003802b0036063a01cc63b03ce0562015c003052e00ac17d87ef03ce281401c402b8006001c0159035000a15f406c80570a5a063a01cc26f059d00ae00080031fe606cc14b8007022e3eac0e9803900560b6c38b8bf6807316cc01c852b0ae236fc09f4039822e06cc7548bf70aba193a004c0030206002401c803b0002000c00380d900de433c14b85930afa163413e805d042d00ee00180390012040c0008003000e036403790cf206a15f401d805d83a6015e02b8c290221015e00387d30aee14ac2b8813f162204041aa403b800640d4000806f052e08641008551018609e201cc009000201bc21d8d73000210ec03e909f0155009e07982188013000c0008103052e0014013800900aa1814019401b8abe006a019d03500050026001800100de433c00280271fe60a5c03e843b0b2a4164714857d020e18141a9825303a6013c0968f3501de001c71985cb02a21adc004814a804f01bc8678ff300fa3ef41c5843b20820dec3af80f48013001c3e9855f0e09000e00080030012110c2cc8fbb1b9a10840138c9708460a7c0464027888634a2004c003000200240138033123d00260008003004e00cc0038e3300ae0d9c670853b03a600e404980070b961adc30d80010736042448580bd02560024411403980ae000401383670a76074c670800302ce00cc0038e3300fa392414f803b0b32109421a9081007217346f2815480af00040018027122200ce21d8de109960d8c031862e804f009c48f802700be001c0018e330212242c7c085cb0d7e19b4003812b01022742013c05f000600040038057004e01742af8033143101760c28a14804f000400180570876017c003802680af10ec03e81c9209a0d94012805c8083010402b403b80de00ea02fc0030002001c02f908f007601bc03681b080bf00046b3805f1c06074c0a2405f8002359c488403b853e087c10e8f0904fa164a01cc1b1016900ce02f8744804f00cc190400380061c24013403397da00ca013c039004e0004003803b00bf333448886b50876333c02f82810b2a15f47ba8fe90309017e66686bf0cda34dc19681850af2125a01dc007006500e60138320806700cc4548571115900ce2ba85791425009e0bf8002802f27840d840038002000c7b78fb30002000c7b7901302c100362c98de30b32094419e4003922200040018fd31ecd000e21d83630c5e1f9403c40018002009c00b8003014a00040138017017e009c01980030002005c03e80f70b6a07bc29b85ab1a0a073401c85750df61be446c8803001a230a01cc7a50f462bec542800d109500ce01a80038002009c0018017800e1fbc0f382970c76085a001c0010006158408f400380be005c01c8561004e000403e909d03de3ffc05782b5039a34140d980c50176000c62d4027804e) (q (ReplayFast.packedGroup 6 0x2c0f4801919ea003c00880bf0121004622d801b1cae057c1bb8e46801f006c007801111c6116c2a9904880232294471841f1d6a0e4a007c8e3025e002c0af801b0b8e116c5fa83830109002e0af801b0b8e116c008812f002a003c5fa800b002602f40574015802a0044097801b0b8e006422d8e47021a39f4046804b039e0972007c01500222294471841f025e057c00d801908b623ac2fb800f06860974014907f0aa6010c01e8ef304b606540a94015802204bc22d8de100da36341b780248027007c2d740118022002c6f085c70032116c009400d800a4182005cde102be006c2e3801908b600347238ea306d2002c73e829500390046008801900f10046011845b0022365c00c80268023006400d80231c82057c2e3845b00563a8c00e8011002a0274786808c8057011c01a401182be006c2e3801908b63a8c04f8011069a0072008c01b1d46057c2e3801908b607dc00880150039008e015801b1d4600640af8023007d011e000805a8047008c00d8ea30056148c03a403f80f21492015c01b0046171c0254025803239f400d85c708b6128474f834320fe116c012807c804700ac02380228027004c01f402b82be3ff401b804f099600aa01bc1310121008e00280250225007629280850027004c060401b8b56006c7a1801b003a0adc00c8037004604bc036826d01b200fc05582130105009e14b8011004d008e01b82b105720adc0898023009f00043ff40379c8e006e15c801b056e06ec2d585c700ee013c00d82b7057200dc03d802906860d7422d808f0b8e061c24d404f80360adc15c803700f600a41ac834311c60d7403f82b1012900de00d801d05720ac401b8e410226000c050805300c100de15b8019051a07ac15b8019051a0ac415c803700d2013c14b83590152095a01bc01908b6132c01b8e97051a2004742401b856e006400d40238032116c0458d97008a0a3200ec0191c0a008c00e801919ea0a2c0328b17032e0142011c01919ea435c05880a5162e015422a401d80c630d2008ceb100ba01c2006c3591c8d002e098846717ea002c0988011003a008c00683b101c5003601290b502620d940008067006206cc09e800c80cf02cc01288b300d6171c2338131093e004400e80231b9e02e41d783b102d612cc18184b701360c7c0f18067011214cc4e5408980460dec87680891de9019e00e8189043d00960338025000a045c059c3670b8e04c42338bf50185026e09882b91c95019e0128005022e11ec05f8066804b008c00e802504ba033c685809b018e3b7405940c78022007401180c6819f0ae48248131003a171c23381bf040603fa063c0cf0a66031a05cc3871b9e02e425040bb96da02ec5c040d980f6037c6f9404b88ca012a06bd0850b2500d601a8b00806300c40af80d580023eda01bc03702e1034644180fb16b502460028112810f187430f8d170cd60344162406f810e057c0488b9e805b0a7c6ea802d00dd034e00283548193032444e40d184860cca05ac67b0c8a02d2062c0f9033642f2039c66d0c96196c0394049a16222ba00dc0490035026e008809a813b02746f340c38572346a05dcba7014603ac536405585f20cd4028c05100a902be471838304b9020e0b1825680d70ae405d402d810601ac11e81c9018a00b2037c0af018a030c14f806f051e05ba062c29f018902be06880ae81073b740f88082815f0a7c7248599082e163464b908104060a3c0579054810708144bb81a92156020a035c29f1c0639242cc841701a600ec03540d383e2171c04181a90262420417340d18b8a034474d40b78202389c05b40d1840a0462067c35f06e206a2066c10116b5032608088fa80732f0c01c40c5863e05ba061c29f026a0cec0528cfb1fe102fe15c80dd017d03060e7808c800f001c5d640bf840a3f8205ec2b71f8d02ee23380ec817311940144053840a41bc0298228816f059473a403f807e0a3205ac101058a14c47cf40b3804a038201bc45f006d026614c85fe807f00fc04c4061898e0184059407f86e60d8403f40b188b6171c097902e80cf116c71f8067016102ce720888f08b602c65e18129022502be80d833a8133023477e809d0469024e26084ba80431b04042401f803e00842924085838a37b2026c19f0099015e5c8819f1589006e021828c800b02146908001000a07bc0174005810a3484000802f010a024c02b801b000a14dc84e85a30132080c0a0811501ba0c948494093810a34840494057810a006c02b8d210159015e0f7805681270004049802e815b000401740ab841e0b8a051c7e9174d006e000801b1f6d027e47586c10a49026615882e5000a38ec6e382e91e2e0852049c1ef0a6e16ac1664087810e2462048c571175102367cd8252810b001400083230466329202ec0cd04b5005e0498882801b220c2b98854800b0bdc0028d85002d001e5cb84d716e5001600b800505ee00346908ea7179a352c0ef8105000e244404b84c5014600a2003c08d002e0bdc0068d4b020a002469082d300de04e40b684ed000e02146b38d83016201740a4815a800f001c006408d802e00341318008802f0024804800905ee360c14f8016810f15d45d44085889636cc4ce84cf16e900ce2b8887c8013423c00482f719f200cc04282d080970d34250400980960bdc0048c530679002600480870b8e) (ReplayFast.packedGroup 5 0x3e0af80030082007c01d819f0046003c00b803f002200e4000804f098a00b404b80810caa199c33580370c3602d434e846306aa0484029805e803f00b4069801100060104183800f002e00fc0258073003e1a040ae90111a9a00da011c00f002e00fc0018041002200f418685bf000a0d54025805b1eda00ec01b84c108c6008c016405b80060104008804b1fd501360088003008234b42668e65005a05740264059833e009202bc0310159003e016803f0022000c020830702ca007c06940018002003a02ac0011241014e00080d080a30004064404980020122003c001000d012e00080cc808f00047b04045800228aa021c001166501060008acc807f00045ad403d8002286a01dc001172d00e600087fc806f00045b94035800223ea019c001121900be000891c805b0004539402b800222fa014c0011201006e000889c802300045d640038002006c001801101322e5a008c0d300022eb4014801714e6029c50d84d309ea059400d8011005603340b580b109da3122001c00114e600a400b801b00120d5401580010052005c0018b97003600241aa8a73175a029c0668a1b001611545b982ff01d5000e000801b00120d545398029002e00ac07c80028057059485e811d0741008600080208053000400d82f902be173c26287fe8037000401780011f6e00c4000800506aa009c0668b5b14e62eb45cb802916e600ac50d801b0b7e029c00b8463098a008a015c0010ffa00b2014c0010e7629ca013c0cb01a9004600080c5002100860af87fe803b12e400b400f801e2b14081802e801f00745368027002e0ca45d3800f00ae04ca007ca6d004e005c1948ba700420594489800f04863d02013c329174e29b4051802716da00a45c880570ca900a62de8005136201cc36885d7099a00ac049815d005100ae4d880730da21754154844d0b4215945d14027804e410a014c01f074242ec5a94027974e0ca453680a3003a0ca401383a10c0205748088056804f0ca4077810116a6009c5c880630e2202ea013c10116a603bc388819f002e29b40b28ee9174d009612280871ed5008e1d08db502ba190c2f784ba8043005c05d8ac5060e018c5a98165003a007e08083a0801f003c5be401d800a26c200dca1b14e60c545d64019898a005e00089bb0002057c4814015a09a10ec7b783650076010402c400380060042009c6452189004600b888302be00ca007cd411b850036000806e8017002c00d815f001e004400685c708b607140108bf50262089c00c800500d1003672380451d46003422d803717e90046008800f0016057c00d85c708b602140108501000a00e414b80d68023))) (q (ReplayFast.packedGroup 3 0x4028873a8037040439d802b00b2011200bc0050001004623180168003000c2ba85710036057c000400f8aea000a003c0070005002e001815f000f15c400040038006057c00f40038046010c00380170022000c020802d060e007c00780eb006e018c0058024800f00440018041005a003c002835500e61b44003843d0e22433407783ec800f007c00780030082004401d8007211200f40058036804b001c01e40238aee000200fc003008200bc00780570076067c06a800506aa0094077811b0159001e01d8003008200446968047009a001a007c00f005a02b4018803b007e000c02080110102199c32290c501a5) (q (ReplayFast.packedGroup 2 0xaf4000801500aa001400c80030aea00d4015805100261b2c004800d1dba3cec74d40098afe14f400885bb1cc613340248fdb00390016002800f0055001602a80170062003c01a80b7006500060188009000615d4002815f000200d4014801b00650026005801f002a002200fc0030aea002c0158029006a) (ReplayFast.packedGroup 0 0xb000e009c00080d500420006003815f002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21514 : (runProg 6 (evenMask 217) (s21514,get4 s21514 0) p21514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h92 h93 h108 h116 h117 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R (R (R (R Z6554 u28 28) u44 44) u92 92) u108 108)
  have u125 := (R (R (R (R Z6556 u28 28) u44 44) u92 92) u108 108)
  have u52 := (R (R (R (R (R Z7764 u28 28) u44 44) u92 92) u108 108) u116 116)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s21514 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4732 u124 124) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),(R Z5472 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),(R (R Z7108 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3384⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4897 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5592,Z1182,Z1182⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7594 u28 28) u92 92),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3715⟩,⟨⟨(R u14 Z459 14),(R Z5283 u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1554,(R Z5696 u124 124),Z1554,Z1554⟩,Z2482,Z4210⟩,⟨⟨(R u7 Z710 7),Z5375,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5826 u124 124),Z1791,Z1791⟩,Z2840,Z4444⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4807,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5510 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z7234 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3458⟩,⟨⟨(R u71 Z325 71),(R Z5208 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5615 u124 124),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2239 u108 108),(R (R Z7729 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3764⟩,⟨⟨Z503,(R (R Z5312 u124 124) u127 127),Z503,Z503⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5734 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R u121 Z2547 121),Z4264⟩,⟨⟨Z775,(R Z5396 u127 127),Z775,Z775⟩,⟨Z1822,(R Z5856 u127 127),Z1822,Z1822⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4840,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z5532 u93 93),Z1088,Z1088⟩,⟨(R u120 Z2072 120),(R (R Z7343 u28 28) u92 92),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3550⟩,⟨⟨(R u7 Z344 7),(R (R Z5234 u93 93) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5638,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R (R Z7837 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3866⟩,⟨⟨Z557,(R Z5333 u93 93),Z557,Z557⟩,⟨(R u1 Z1672 1),Z5761,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2619 52),(R Z4312 u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5418 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6859 u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u57 Z3032 57),(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4867 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5566 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z7430 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3611⟩,⟨⟨(R u65 Z421 65),(R Z5257 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,Z5666,Z1385,Z1385⟩,Z2415,Z4006⟩,⟨⟨(R u14 Z603 14),Z5354,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1746,(R Z5794 u124 124),Z1746,Z1746⟩,(R u52 Z2674 52),(R Z4403 u93 93)⟩,⟨⟨(R u84 Z894 84),Z5438,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u54 Z1936 54),(R (R Z6972 u28 28) u92 92),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3322,(R Z4668 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4779,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,(R Z5487 u127 127),Z961,Z961⟩,⟨(R u7 Z1993 7),(R (R (R (R Z7133 u28 28) u44 44) u92 92) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3422⟩,⟨⟨Z289,(R Z5194 u93 93),Z289,Z289⟩,⟨(R (R Z1205 u20 20) u56 56),Z5598,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2202,(R (R Z7644 u28 28) u92 92),Z2202,Z2202⟩,Z3735⟩,⟨⟨Z476,Z5293,Z476,Z476⟩,⟨Z1558,(R (R Z5703 u117 117) u124 124),Z1558,Z1558⟩,(R (R Z2503 u108 108) u128 128),Z4224⟩,⟨⟨(R u7 Z720 7),(R Z5381 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,(R (R Z5834 u117 117) u127 127),Z1797,Z1797⟩,(R u120 Z2857 120),Z4448⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4816 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5517 u93 93) u117 117),Z1044,Z1044⟩,⟨Z2041,(R (R Z7254 u28 28) u92 92),Z2041,Z2041⟩,Z3500⟩,⟨⟨(R u71 Z332 71),Z5216,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5621 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R (R (R (R Z7744 u28 28) u44 44) u92 92) u108 108),Z2310,Z2310⟩,Z3825⟩,⟨⟨Z519,Z5317,Z519,Z519⟩,⟨Z1606,(R Z5739 u117 117),Z1606,Z1606⟩,(R u52 Z2564 52),Z4278⟩,⟨⟨Z801,(R Z5401 u124 124),Z801,Z801⟩,⟨Z1831,(R (R Z5864 u117 117) u124 124),Z1831,Z1831⟩,(R u121 Z2961 121),(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4844,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5540 u93 93) u124 124),Z1103,Z1103⟩,⟨(R u120 Z2076 120),(R (R Z7359 u28 28) u92 92),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3569⟩,⟨⟨(R u71 Z364 71),Z5241,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5643 u117 117),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R u126 Z2388 126),Z3881⟩,⟨⟨Z573,(R (R Z5338 u93 93) u124 124),Z573,Z573⟩,⟨(R u65 Z1695 65),Z5769,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2652,Z4334⟩,⟨⟨(R u65 Z849 65),(R Z5423 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z6889,Z1895,Z1895⟩,(R (R Z3069 u124 124) u127 127),Z4599⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4877,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1143 7),(R Z5572 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z7457 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3616⟩,⟨⟨(R u65 Z430 65),Z5261,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),Z5672,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2432,Z4026⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5358,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1753,Z5802,Z1753,Z1753⟩,(R u54 Z2725 54),(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R u84 Z902 84),Z5448,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1951,(R (R Z7031 u44 44) u108 108),Z1951,Z1951⟩,Z3333,(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),Z5494,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2007 71),(R (R Z7159 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3428⟩,⟨⟨Z296,Z5198,Z296,Z296⟩,⟨(R u120 Z1217 120),Z5603,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2213 u44 44),(R (R Z7674 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3754⟩,⟨⟨Z486,(R Z5299 u117 117),Z486,Z486⟩,⟨Z1563,(R Z5713 u117 117),Z1563,Z1563⟩,Z2507,Z4235⟩,⟨⟨Z758,Z5385,Z758,Z758⟩,⟨Z1813,(R Z5841 u124 124),Z1813,Z1813⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4825 u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u93 93),(R Z5522 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 Z2059 120),Z7295,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3519⟩,⟨⟨(R u7 Z336 7),(R Z5221 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5627,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R (R Z7763 u28 28) u44 44) u92 92) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3841⟩,⟨⟨Z535,(R Z5323 u117 117),Z535,Z535⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5746 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u54 Z2579 54),Z4291⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5406 u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1848,(R (R Z6760 u44 44) u108 108),Z1848,Z1848⟩,Z3018,(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4853,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R Z5546 u93 93),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R (R Z7384 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3579⟩,⟨⟨(R u71 Z368 71),Z5247,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5652 u124 124) u127 127),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,Z2403,Z3886⟩,⟨⟨(R Z593 u92 92),Z5342,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1704 65),(R Z5775 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658,(R Z4370 u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z5427 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z6920,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3231,Z4631⟩⟩,⟨⟨⟨Z189,Z4883,Z189,Z189⟩,⟨(R u71 Z1163 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7483 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3642⟩,⟨⟨(R u14 Z441 14),(R Z5266 u124 124),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5680,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2452 u79 79) u127 127),Z4192⟩,⟨⟨(R u14 Z654 14),Z5366,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1757,(R Z5810 u127 127),Z1757,Z1757⟩,(R u62 (R u54 Z2777 54) 62),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u84 Z906 84),Z5457,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1963,Z7062,Z1963,Z1963⟩,Z3351,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5502 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2016 71),(R (R Z7184 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3451⟩,⟨⟨(R u71 Z318 71),Z5203,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1223 120),Z5610,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2233,(R (R Z7701 u44 44) u108 108),Z2233,Z2233⟩,Z3759⟩,⟨⟨Z490,(R Z5305 u124 124),Z490,Z490⟩,⟨Z1569,(R Z5728 u117 117),Z1569,Z1569⟩,(R u57 Z2522 57),(R Z4248 u124 124)⟩,⟨⟨(R u14 Z770 14),Z5391,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1817,(R (R Z5849 u117 117) u127 127),Z1817,Z1817⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z4486⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z5527 u93 93),Z1077,Z1077⟩,⟨Z2067,(R (R Z7316 u44 44) u108 108),Z2067,Z2067⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R Z5226 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5633,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u125 125),(R (R Z7799 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3860⟩,⟨⟨Z546,(R Z5328 u93 93),Z546,Z546⟩,⟨(R Z1656 u128 128),Z5753,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R (R Z2611 u118 118) u122 122),(R Z4300 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5411 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1866 u108 108),(R (R Z6839 u28 28) u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z3022 57),Z4535⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5553 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2100 57),(R (R Z7394 u44 44) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3595⟩,⟨⟨(R u1 Z392 1),Z5251,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),Z5658,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2409,Z3988⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5347,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1740,(R Z5782 u127 127),Z1740,Z1740⟩,(R Z2662 u116 116),(R Z4386 u93 93)⟩,⟨⟨Z884,Z5432,Z884,Z884⟩,⟨Z1924,(R (R Z6936 u28 28) u92 92),Z1924,Z1924⟩,(R (R Z3235 u61 61) u64 64),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4889,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5588,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R (R Z7553 u44 44) u108 108),Z2171,Z2171⟩,Z3707⟩,⟨⟨(R u14 Z452 14),(R Z5273 u117 117),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u126 Z1541 126),Z5688,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z4205⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5371 u124 124),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1762,(R Z5819 u117 117),Z1762,Z1762⟩,(R u62 (R u54 Z2790 54) 62),Z4429⟩,⟨⟨(R Z938 u20 20),Z5466,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1975 u118 118),Z7076,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3372,(R Z4705 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4772,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z948 84),Z5475,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1987 7),(R (R Z7114 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3385⟩,⟨⟨Z247,(R (R Z4899 u117 117) u124 124),Z247,Z247⟩,⟨Z1184,Z5593,Z1184,Z1184⟩,⟨(R Z2187 u122 122),(R (R Z7601 u44 44) u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3716⟩,⟨⟨Z460,(R Z5290 u124 124),Z460,Z460⟩,⟨Z1555,(R Z5697 u127 127),Z1555,Z1555⟩,Z2489,Z4211⟩,⟨⟨(R u7 Z714 7),Z5376,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1793,(R Z5827 u127 127),Z1793,Z1793⟩,Z2842,Z4445⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4809 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z5511 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R (R Z7244 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3472⟩,⟨⟨(R u71 Z326 71),Z5209,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z5616 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2240 u108 108),(R (R Z7734 u28 28) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3818⟩,⟨⟨Z514,(R Z5313 u93 93),Z514,Z514⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5736 u124 124),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u121 Z2548 121),Z4270⟩,⟨⟨Z777,Z5397,Z777,Z777⟩,⟨(R u52 Z1824 52),(R (R Z5858 u117 117) u124 124),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2955 121),(R Z4497 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1089 54),(R Z5535 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u120 Z2073 120),(R (R Z7349 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3563⟩,⟨⟨(R u71 Z361 71),Z5235,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5639 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2380 126),(R (R Z7850 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3868⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5334 u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R Z5766 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2620 52),(R Z4314 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5419 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R Z6865 u44 44) u108 108),Z1871,Z1871⟩,(R u121 Z3058 121),(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4870,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5567 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R (R Z7446 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3613⟩,⟨⟨(R u65 Z422 65),Z5258,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),Z5667,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2418,Z4010⟩,⟨⟨(R u14 Z605 14),Z5355,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1749,(R Z5795 u127 127),Z1749,Z1749⟩,(R u52 Z2680 52),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z895,(R Z5439 u117 117),Z895,Z895⟩,⟨Z1937,(R (R Z6988 u44 44) u108 108),Z1937,Z1937⟩,Z3323,Z4673⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4782 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5488,Z969,Z969⟩,⟨(R u7 Z1995 7),(R (R Z7141 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3424⟩,⟨⟨Z292,Z5195,Z292,Z292⟩,⟨(R u84 Z1209 84),Z5600,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2207,(R (R Z7646 u28 28) u92 92),Z2207,Z2207⟩,Z3737⟩,⟨⟨Z480,(R Z5294 u117 117),Z480,Z480⟩,⟨Z1559,(R (R Z5704 u117 117) u127 127),Z1559,Z1559⟩,(R Z2504 u128 128),Z4226⟩,⟨⟨(R u7 Z722 7),Z5382,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,(R (R Z5837 u124 124) u127 127),Z1799,Z1799⟩,(R u120 Z2858 120),Z4449⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4820 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5519 u93 93) u124 124),Z1046,Z1046⟩,⟨Z2048,(R (R Z7261 u44 44) u108 108),Z2048,Z2048⟩,Z3501⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5217,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1244 57),(R Z5624 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R (R Z7750 u28 28) u44 44) u92 92) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3833⟩,⟨⟨Z522,Z5319,Z522,Z522⟩,⟨Z1614,(R Z5741 u124 124),Z1614,Z1614⟩,(R u54 (R u52 Z2572 52) 54),Z4288⟩,⟨⟨Z802,(R Z5402 u127 127),Z802,Z802⟩,⟨(R u52 Z1834 52),(R (R Z5868 u124 124) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z2962 121),(R Z4508 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4845 u117 117),Z88,Z88⟩,⟨Z1110,(R (R Z5541 u93 93) u127 127),Z1110,Z1110⟩,⟨Z2078,(R (R Z7366 u44 44) u108 108),Z2078,Z2078⟩,Z3570⟩,⟨⟨(R u71 Z365 71),Z5242,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5646 u127 127),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R u126 Z2391 126),Z3882⟩,⟨⟨Z574,(R (R Z5339 u93 93) u127 127),Z574,Z574⟩,⟨(R u65 Z1698 65),(R Z5772 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2655,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5424 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,(R (R Z6891 u28 28) u92 92),Z1899,Z1899⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4879 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1145 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R Z7464 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3618⟩,⟨⟨(R u65 Z431 65),Z5262,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u92 92),Z5673,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2438,Z4027⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R Z5359 u117 117),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1754,(R Z5803 u117 117),Z1754,Z1754⟩,(R u54 Z2726 54),(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u84 Z903 84),(R Z5450 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1954,(R (R Z7049 u44 44) u108 108),Z1954,Z1954⟩,Z3337,(R Z4689 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R Z5495 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2010 71),(R (R Z7163 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3430⟩,⟨⟨(R Z297 u78 78),Z5200,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1219 84),(R Z5604 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2226,(R (R Z7682 u44 44) u108 108),Z2226,Z2226⟩,Z3756⟩,⟨⟨(R Z487 u78 78),(R Z5301 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1564,(R Z5715 u124 124),Z1564,Z1564⟩,(R u57 Z2509 57),Z4236⟩,⟨⟨(R u14 Z759 14),(R Z5386 u117 117),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1814,(R Z5842 u127 127),Z1814,Z1814⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5524 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2061,(R (R Z7297 u28 28) u92 92),Z2061,Z2061⟩,Z3521⟩,⟨⟨(R u7 Z337 7),(R Z5222 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5630 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2325,(R (R (R (R Z7765 u28 28) u44 44) u92 92) u108 108),Z2325,Z2325⟩,Z3854⟩,⟨⟨(R Z540 u79 79),(R Z5325 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5748 u117 117) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2596,Z4292⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z5407 u127 127),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1851,(R (R Z6775 u44 44) u108 108),Z1851,Z1851⟩,(R u57 Z3019 57),Z4518⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5547 u93 93) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2095 57),Z7385,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3589⟩,⟨⟨(R u71 Z369 71),Z5248,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z5654,Z1341,Z1341⟩,Z2404,Z3895⟩,⟨⟨(R Z594 u108 108),Z5344,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1712,(R Z5777 u124 124),Z1712,Z1712⟩,Z2659,(R Z4372 u93 93)⟩,⟨⟨Z864,(R (R Z5429 u93 93) u124 124),Z864,Z864⟩,⟨(R Z1921 u117 117),Z6926,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R Z3232 u61 61) u64 64),Z4632⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4884,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7485 u44 44) u108 108),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3670⟩,⟨⟨(R u14 Z446 14),(R Z5267 u127 127),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5681,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2453 u79 79) u127 127),Z4196⟩,⟨⟨(R u14 Z657 14),Z5367,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1758,(R (R Z5812 u117 117) u124 124),Z1758,Z1758⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z915,Z5458,Z915,Z915⟩,⟨(R Z1971 u118 118),(R (R Z7064 u44 44) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3352,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z5504 u117 117) u124 124),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u71 Z2018 71),(R (R Z7192 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3452⟩,⟨⟨(R u71 Z319 71),(R Z5204 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1224 120),Z5611,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2236 u108 108),(R (R Z7708 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3760⟩,⟨⟨(R Z491 u78 78),(R Z5306 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1578,(R Z5731 u127 127),Z1578,Z1578⟩,(R u121 Z2535 121),(R Z4258 u93 93)⟩,⟨⟨(R u14 Z771 14),Z5392,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1818,(R (R Z5852 u124 124) u127 127),Z1818,Z1818⟩,(R u57 Z2940 57),Z4487⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R (R Z5528 u93 93) u117 117),Z1079,Z1079⟩,⟨(R u120 Z2068 120),(R (R Z7328 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3546⟩,⟨⟨(R u7 Z341 7),(R Z5229 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u93 93),(R Z5634 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2344 u125 125),(R (R Z7808 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3861⟩,⟨⟨Z547,(R Z5329 u93 93),Z547,Z547⟩,⟨(R (R Z1657 u92 92) u128 128),Z5754,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4306 u124 124)⟩,⟨⟨(R u1 Z817 1),(R (R Z5413 u117 117) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1867 u116 116),(R (R (R (R Z6844 u28 28) u44 44) u92 92) u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z3029 57),(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5554 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z7407 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3596⟩,⟨⟨(R u1 Z398 1),Z5252,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z5659 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2411,Z3990⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5348 u117 117),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1741,(R (R Z5784 u117 117) u124 124),Z1741,Z1741⟩,(R Z2663 u116 116),(R Z4397 u93 93)⟩,⟨⟨(R Z887 u20 20),Z5433,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u54 Z1927 54),Z6940,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3318,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4890 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z5589,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R (R Z7561 u44 44) u108 108),Z2180,Z2180⟩,Z3708⟩,⟨⟨(R u14 Z453 14),(R Z5275 u124 124),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u126 Z1544 126),(R Z5689 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2478 u46 46) u64 64),Z4207⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5372 u127 127),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1763,(R Z5821 u124 124),Z1763,Z1763⟩,(R u62 (R u54 Z2792 54) 62),Z4431⟩,⟨⟨(R Z940 u20 20),Z5467,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1976 u118 118),(R (R Z7078 u44 44) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3373,(R Z4707 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4773,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z952 84),(R Z5480 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),(R (R Z7124 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3386⟩,⟨⟨(R u14 Z267 14),(R (R Z4903 u124 124) u127 127),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1196,(R Z5594 u117 117),Z1196,Z1196⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z7627 u44 44) u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3722⟩,⟨⟨Z469,(R Z5291 u127 127),Z469,Z469⟩,⟨Z1556,(R Z5698 u117 117),Z1556,Z1556⟩,Z2495,Z4212⟩,⟨⟨(R u7 Z716 7),(R Z5378 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,(R Z5831 u127 127),Z1794,Z1794⟩,Z2843,Z4446⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4813 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R Z5515 u93 93),Z1038,Z1038⟩,⟨Z2030,(R (R Z7248 u28 28) u92 92),Z2030,Z2030⟩,Z3491⟩,⟨⟨(R u71 Z328 71),Z5211,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z5619,Z1235,Z1235⟩,⟨Z2241,(R (R (R (R Z7737 u28 28) u44 44) u92 92) u108 108),Z2241,Z2241⟩,Z3821⟩,⟨⟨Z515,Z5314,Z515,Z515⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5737 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R Z2556 u117 117),Z4274⟩,⟨⟨Z778,Z5398,Z778,Z778⟩,⟨Z1825,(R (R Z5859 u117 117) u127 127),Z1825,Z1825⟩,(R u121 Z2956 121),(R Z4499 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4842,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1092 54),(R Z5536 u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2074,(R (R Z7353 u28 28) u92 92),Z2074,Z2074⟩,Z3564⟩,⟨⟨(R u71 Z362 71),Z5236,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5641 u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 Z2382 126),Z3875⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5335 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1692 65),(R Z5767 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,Z4318⟩,⟨⟨(R u65 Z845 65),(R Z5420 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R (R Z6874 u44 44) u108 108),Z1876,Z1876⟩,(R u121 Z3059 121),Z4597⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4871,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R (R (R (R Z7449 u28 28) u44 44) u92 92) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3614⟩,⟨⟨(R u65 Z424 65),Z5259,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),(R Z5668 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2423,Z4012⟩,⟨⟨(R u14 Z609 14),Z5356,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1750,Z5796,Z1750,Z1750⟩,(R u54 Z2720 54),(R (R Z4413 u93 93) u124 124)⟩,⟨⟨Z897,(R Z5441 u124 124),Z897,Z897⟩,⟨(R u54 Z1940 54),(R (R Z6992 u28 28) u92 92),(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3325,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4785 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z997 84),(R Z5490 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),(R (R Z7148 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3425⟩,⟨⟨(R Z294 u78 78),Z5196,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1212 120),Z5601,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2210 u44 44),(R (R (R (R Z7648 u28 28) u44 44) u92 92) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3739⟩,⟨⟨Z481,(R Z5296 u124 124),Z481,Z481⟩,⟨Z1560,Z5711,Z1560,Z1560⟩,(R (R Z2505 u108 108) u128 128),Z4230⟩,⟨⟨(R u7 Z723 7),Z5383,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,Z5838,Z1805,Z1805⟩,(R (R Z2877 u117 117) u127 127),Z4450⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4822 u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5520 u93 93) u127 127),Z1049,Z1049⟩,⟨(R Z2053 u56 56),(R (R Z7279 u44 44) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3503⟩,⟨⟨Z334,(R Z5218 u117 117),Z334,Z334⟩,⟨(R u57 Z1245 57),Z5625,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R (R Z7755 u28 28) u44 44) u92 92) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3835⟩,⟨⟨Z523,Z5320,Z523,Z523⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5742 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u54 (R u52 Z2573 52) 54),Z4289⟩,⟨⟨Z803,Z5403,Z803,Z803⟩,⟨(R u52 Z1837 52),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z2963 121),(R Z4509 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4848 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5544 u93 93),Z1114,Z1114⟩,⟨Z2083,(R (R Z7373 u44 44) u108 108),Z2083,Z2083⟩,Z3572⟩,⟨⟨(R u71 Z366 71),(R Z5243 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5648 u117 117) u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2401,Z3883⟩,⟨⟨Z577,Z5340,Z577,Z577⟩,⟨(R u65 Z1700 65),(R Z5773 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2656,(R Z4362 u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z5425 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6895,Z1902,Z1902⟩,(R u126 Z3209 126),(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4881 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1146 7),(R (R Z5575 u93 93) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z7470 u44 44) u108 108),Z2136,Z2136⟩,Z3619⟩,⟨⟨Z436,Z5263,Z436,Z436⟩,⟨Z1393,Z5674,Z1393,Z1393⟩,(R (R Z2450 u79 79) u127 127),(R Z4042 u124 124)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5362 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1755,(R Z5805 u124 124),Z1755,Z1755⟩,(R u54 Z2729 54),(R (R Z4417 u93 93) u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z5453 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,Z7056,Z1957,Z1957⟩,Z3339,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4791,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5498 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2012 71),(R (R Z7169 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3434⟩,⟨⟨(R Z298 u78 78),Z5201,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1220 84),(R Z5606 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2230,(R (R (R (R Z7693 u28 28) u44 44) u92 92) u108 108),Z2230,Z2230⟩,Z3757⟩,⟨⟨(R Z488 u78 78),(R Z5302 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1566,(R Z5716 u127 127),Z1566,Z1566⟩,(R u57 Z2512 57),(R Z4238 u117 117)⟩,⟨⟨(R u14 Z761 14),(R Z5389 u127 127),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1815,(R Z5846 u127 127),Z1815,Z1815⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),Z4484⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5525 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2062 120),Z7301,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3524⟩,⟨⟨(R u7 Z338 7),(R Z5223 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5631 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,(R (R Z7783 u44 44) u108 108),Z2334,Z2334⟩,Z3858⟩,⟨⟨(R Z541 u79 79),(R Z5326 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1640,(R (R Z5749 u117 117) u127 127),Z1640,Z1640⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4295⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z5408 u117 117),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1857,(R (R Z6783 u28 28) u92 92),Z1857,Z1857⟩,(R u57 Z3020 57),Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4857 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5549 u93 93) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2097 57),(R (R Z7388 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3591⟩,⟨⟨Z387,Z5249,Z387,Z387⟩,⟨Z1358,Z5656,Z1358,Z1358⟩,Z2405,Z3939⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5345,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1723,(R Z5778 u127 127),Z1723,Z1723⟩,(R Z2660 u116 116),(R Z4374 u93 93)⟩,⟨⟨Z873,(R (R Z5430 u93 93) u127 127),Z873,Z873⟩,⟨(R Z1922 u117 117),(R (R Z6928 u44 44) u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3233 u61 61) u64 64),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4887 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7508 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3672⟩,⟨⟨(R u14 Z447 14),Z5271,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5686 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2454,(R Z4200 u93 93)⟩,⟨⟨(R u14 Z663 14),Z5368,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1760,(R (R Z5816 u124 124) u127 127),Z1760,Z1760⟩,(R u62 (R u54 Z2781 54) 62),Z4422⟩,⟨⟨Z917,(R Z5463 u127 127),Z917,Z917⟩,⟨(R Z1973 u118 118),Z7070,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3355,(R Z4702 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4795 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z5508 u124 124) u127 127),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u71 Z2019 71),(R (R Z7198 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3454⟩,⟨⟨(R u71 Z321 71),(R Z5206 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),Z5612,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2237 u108 108),(R (R Z7719 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3762⟩,⟨⟨(R Z492 u78 78),(R (R Z5308 u117 117) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1579,Z5732,Z1579,Z1579⟩,(R u121 Z2541 121),(R Z4260 u93 93)⟩,⟨⟨(R u14 Z773 14),(R Z5393 u117 117),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1819,(R Z5853 u117 117),Z1819,Z1819⟩,(R u57 Z2941 57),Z4488⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4837 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R (R Z5530 u93 93) u124 124),Z1082,Z1082⟩,⟨(R u120 Z2070 120),(R (R Z7339 u44 44) u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3547⟩,⟨⟨(R u7 Z342 7),(R Z5230 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R Z5636 u124 124),Z1288,Z1288⟩,⟨(R Z2345 u125 125),(R (R Z7823 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3863⟩,⟨⟨Z548,(R Z5330 u93 93),Z548,Z548⟩,⟨(R (R Z1658 u92 92) u128 128),Z5755,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,Z2613,(R Z4310 u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5414 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6845 u28 28) u92 92),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z3030 57),(R Z4548 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4864 u117 117),Z141,Z141⟩,⟨Z1129,(R (R Z5564 u93 93) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3609⟩,⟨⟨(R u65 Z415 65),Z5253,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z5664,Z1381,Z1381⟩,Z2412,Z3998⟩,⟨⟨Z599,(R Z5350 u124 124),Z599,Z599⟩,⟨Z1743,(R (R Z5785 u117 117) u127 127),Z1743,Z1743⟩,(R Z2664 u116 116),(R Z4399 u93 93)⟩,⟨⟨(R u84 Z891 84),Z5436,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,(R (R Z6942 u44 44) u108 108),Z1931,Z1931⟩,Z3319,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4892 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z5590,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7588 u28 28) u92 92),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3710⟩,⟨⟨Z456,Z5279,Z456,Z456⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5692 u127 127),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,(R (R Z2479 u44 44) u64 64),Z4208⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z5373,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1765,(R Z5822 u127 127),Z1765,Z1765⟩,Z2825,Z4434⟩,⟨⟨(R Z942 u20 20),(R Z5469 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R (R Z7091 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3375,(R (R Z4716 u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R Z5486 u124 124),Z958,Z958⟩,⟨(R u7 Z1992 7),(R (R Z7128 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3388⟩,⟨⟨Z270,Z5193,Z270,Z270⟩,⟨(R Z1203 u20 20),(R Z5597 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,(R (R Z7639 u44 44) u108 108),Z2189,Z2189⟩,Z3733⟩,⟨⟨Z470,Z5292,Z470,Z470⟩,⟨Z1557,(R Z5701 u127 127),Z1557,Z1557⟩,(R (R Z2501 u108 108) u128 128),Z4216⟩,⟨⟨(R u7 Z719 7),(R Z5380 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1796,(R (R Z5833 u117 117) u124 124),Z1796,Z1796⟩,(R Z2848 u56 56),Z4447⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4814 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,(R Z5516 u93 93),Z1041,Z1041⟩,⟨Z2035,(R (R (R (R Z7253 u28 28) u44 44) u92 92) u108 108),Z2035,Z2035⟩,Z3498⟩,⟨⟨(R u71 Z329 71),Z5212,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z5620,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,(R (R Z7738 u28 28) u92 92),Z2295,Z2295⟩,Z3823⟩,⟨⟨Z518,Z5316,Z518,Z518⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5738,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u54 (R u52 Z2561 52) 54),Z4276⟩,⟨⟨Z783,(R Z5399 u117 117),Z783,Z783⟩,⟨(R u52 Z1828 52),(R (R Z5862 u124 124) u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2957 121),(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4843,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1095 54),(R (R Z5538 u93 93) u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u120 Z2075 120),(R (R (R (R Z7358 u28 28) u44 44) u92 92) u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3566⟩,⟨⟨(R u71 Z363 71),Z5237,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,(R Z5642 u127 127),Z1322,Z1322⟩,(R u126 Z2386 126),Z3880⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5336 u93 93) u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1694 65),Z5768,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2651,Z4322⟩,⟨⟨(R u65 Z847 65),(R Z5421 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1882,(R (R Z6878 u44 44) u108 108),Z1882,Z1882⟩,(R u121 Z3060 121),Z4598⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4875 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1141 7),(R (R Z5570 u93 93) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R (R Z7450 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3615⟩,⟨⟨(R u65 Z428 65),Z5260,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u92 92),(R Z5671 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2428,Z4014⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z5357,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1752,(R Z5800 u124 124),Z1752,Z1752⟩,(R u54 Z2723 54),(R (R Z4414 u93 93) u124 124)⟩,⟨⟨(R u84 Z901 84),(R Z5442 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1946 u46 46),(R (R (R (R Z6997 u28 28) u44 44) u92 92) u108 108),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3326,(R Z4678 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),(R Z5492 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1997 7),(R (R Z7154 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3427⟩,⟨⟨(R Z295 u78 78),Z5197,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5602,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2212 u44 44),(R (R Z7656 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3753⟩,⟨⟨Z482,Z5298,Z482,Z482⟩,⟨Z1562,Z5712,Z1562,Z1562⟩,(R (R Z2506 u108 108) u128 128),Z4232⟩,⟨⟨(R u7 Z725 7),Z5384,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1808,(R Z5839 u117 117),Z1808,Z1808⟩,(R u120 Z2914 120),(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4824 u93 93) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1050,(R Z5521 u93 93),Z1050,Z1050⟩,⟨Z2058,(R (R Z7287 u44 44) u108 108),Z2058,Z2058⟩,Z3505⟩,⟨⟨(R u7 Z335 7),(R Z5220 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5626,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R (R Z7759 u28 28) u44 44) u92 92) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3840⟩,⟨⟨Z529,Z5321,Z529,Z529⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5743 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u52 Z2576 52),Z4290⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z5404 u117 117),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1845,(R (R Z6744 u44 44) u108 108),Z1845,Z1845⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4849,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R Z5545 u93 93),Z1116,Z1116⟩,⟨(R u57 Z2086 57),(R (R Z7379 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3575⟩,⟨⟨(R u71 Z367 71),(R Z5246 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1339 u122 122),(R (R Z5649 u117 117) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2402,Z3885⟩,⟨⟨Z583,Z5341,Z583,Z583⟩,⟨(R u65 Z1701 65),Z5774,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2657,(R Z4366 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5426 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,(R (R Z6897 u44 44) u108 108),Z1919,Z1919⟩,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z4628⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4882 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1148 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7475 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3620⟩,⟨⟨Z440,(R Z5264 u117 117),Z440,Z440⟩,⟨Z1461,(R Z5679 u127 127),Z1461,Z1461⟩,(R (R Z2451 u79 79) u127 127),(R Z4046 u127 127)⟩,⟨⟨(R u14 Z653 14),Z5363,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1756,(R Z5806 u127 127),Z1756,Z1756⟩,Z2735,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R u84 Z905 84),Z5454,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1961,(R (R Z7058 u28 28) u92 92),Z1961,Z1961⟩,Z3341,(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4792,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5499 u117 117),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u71 Z2013 71),(R (R Z7178 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3437⟩,⟨⟨(R u7 Z317 7),Z5202,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5609,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2232,(R (R Z7694 u28 28) u92 92),Z2232,Z2232⟩,Z3758⟩,⟨⟨(R Z489 u78 78),(R Z5303 u117 117),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1568,Z5717,Z1568,Z1568⟩,(R u57 Z2521 57),(R Z4240 u117 117)⟩,⟨⟨(R u14 Z762 14),Z5390,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1816,(R (R Z5848 u117 117) u124 124),Z1816,Z1816⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4485⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5526 u93 93),Z1076,Z1076⟩,⟨(R u120 Z2064 120),(R (R Z7303 u44 44) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3525⟩,⟨⟨(R u7 Z339 7),(R Z5224 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5632,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R (R Z7791 u44 44) u108 108),Z2336,Z2336⟩,Z3859⟩,⟨⟨(R Z545 u79 79),(R Z5327 u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5752 u124 124) u127 127),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4298 u117 117)⟩,⟨⟨(R Z809 u79 79),(R Z5410 u124 124),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6789 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z3021 57),Z4526⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5550 u93 93) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2099 57),(R (R Z7392 u44 44) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3593⟩,⟨⟨(R u1 Z389 1),Z5250,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),Z5657,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2407,Z3986⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5346,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1729,(R Z5779 u117 117),Z1729,Z1729⟩,(R Z2661 u116 116),(R Z4376 u93 93)⟩,⟨⟨Z882,Z5431,Z882,Z882⟩,⟨(R Z1923 u117 117),Z6934,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z3234 u61 61) u64 64),(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4888 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z5587,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7518 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3689⟩,⟨⟨Z450,Z5272,Z450,Z450⟩,⟨(R u126 Z1539 126),Z5687,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4202⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z5369 u117 117),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1761,Z5817,Z1761,Z1761⟩,(R u62 (R u54 Z2789 54) 62),Z4426⟩,⟨⟨Z935,Z5465,Z935,Z935⟩,⟨(R Z1974 u118 118),(R (R Z7072 u28 28) u92 92),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3357,(R Z4703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4798 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5509 u93 93),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u71 Z2021 71),(R (R Z7211 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3456⟩,⟨⟨(R u71 Z322 71),(R Z5207 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5613 u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2238 u108 108),(R (R Z7727 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3763⟩,⟨⟨Z493,(R (R Z5309 u117 117) u127 127),Z493,Z493⟩,⟨Z1584,Z5733,Z1584,Z1584⟩,(R u121 Z2542 121),Z4262⟩,⟨⟨(R u14 Z774 14),(R Z5395 u124 124),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u52 Z1821 52),(R Z5855 u124 124),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z2947 57),Z4491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4839,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1083 54),(R (R Z5531 u93 93) u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2071,Z7340,Z2071,Z2071⟩,Z3548⟩,⟨⟨(R u7 Z343 7),(R (R Z5233 u93 93) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5637 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u125 125),(R (R Z7827 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3864⟩,⟨⟨Z551,(R Z5332 u93 93),Z551,Z551⟩,⟨(R u1 Z1666 1),(R Z5760 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2616 52),(R Z4311 u127 127)⟩,⟨⟨(R u1 Z825 1),(R (R Z5417 u124 124) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6852 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u57 Z3031 57),Z4571⟩⟩,⟨⟨⟨Z156,(R Z4866 u124 124),Z156,Z156⟩,⟨(R u7 Z1132 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z7419 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3610⟩,⟨⟨(R u65 Z418 65),(R Z5254 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5665,Z1384,Z1384⟩,Z2413,Z4002⟩,⟨⟨(R u14 Z602 14),(R Z5351 u127 127),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1744,(R (R Z5788 u124 124) u127 127),Z1744,Z1744⟩,(R u52 Z2668 52),(R Z4400 u93 93)⟩,⟨⟨(R u84 Z892 84),Z5437,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u54 Z1934 54),(R (R Z6955 u44 44) u108 108),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3321,Z4655⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4893 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z5591,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R (R (R Z7593 u28 28) u44 44) u92 92) u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3713⟩,⟨⟨(R u14 Z457 14),Z5280,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1553,(R Z5694 u117 117),Z1553,Z1553⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4209⟩,⟨⟨(R u7 Z707 7),Z5374,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,Z5823,Z1779,Z1779⟩,Z2836,Z4441⟩,⟨⟨(R u84 Z945 84),(R Z5471 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1984 7),(R (R Z7103 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3382,(R (R Z4730 u124 124) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21514 ok21514)
