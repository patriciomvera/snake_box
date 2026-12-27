import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28939 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154631311456) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 1035953270701195316) (lf 11208532131) (lf 11208532131)) (node (lf 15503843529) (lf 1130517865612050452) (lf 15503843529) (lf 15503843529)) (node (lf 2039929) (lf 936856481612562500) (lf 2039929) (lf 2039929))) (node (node (lf 24740152582149) (lf 1035945572240637976) (lf 24740152582149) (lf 24740152582149)) (node (lf 90068884478223274941366282) (lf 15435776058) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1130525563669954602) (lf 1712209) (lf 1712209)) (lf 3178785)) (node (node (lf 14161240211) (lf 864776897476165660) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 117653784674380) (lf 16174686381) (lf 16174686381)) (node (lf 794653) (lf 6124985642184786214924) (lf 794653) (lf 794653)) (lf 3539301)) (node (node (lf 32437673631771) (lf 864785693569187884) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629402) (lf 16107044954) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1630363545429098538) (lf 6272586621870053474326) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 11543863340))) (node (node (node (lf 1597579) (lf 8412417942723020161048) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 109963377180726) (lf 11611185315) (lf 11611185315)) (node (lf 57730333810761) (lf 1130491477735243802) (lf 57730333810761) (lf 57730333810761)) (lf 17248952513)) (node (node (lf 647179) (lf 125354526933016) (lf 647179) (lf 647179)) (node (lf 103915460059301) (lf 900825483691229248) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080987069898670280) (lf 138001460822078) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3244331)) (node (node (lf 12147957909) (lf 85769021128732) (lf 12147957909) (lf 12147957909)) (node (lf 12148170915) (lf 1117015860944044108) (lf 12148170915) (lf 12148170915)) (node (lf 53332690018385) (lf 6125012663782550487052) (lf 53332690018385) (lf 53332690018385)) (lf 3252619)) (node (node (lf 18143888187405) (lf 1026915280154820652) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 136354743648356) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131957436235950) (lf 6272613645666841002010) (lf 131957436235950) (lf 131957436235950)) (lf 1080963975456096310))) (node (node (node (lf 10000343173) (lf 819738700165857304) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 126456051744822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 1130500274231050272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3383707)) (node (node (lf 3288473613) (lf 810733699934355484) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 12885639232) (lf 4228259887) (lf 4228259887)) (node (lf 1720516) (lf 5534689829625983565832) (lf 1720516) (lf 1720516)) (lf 3522871)) (node (node (lf 118209782145171) (lf 9150593952646429409308) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 1080981565830021206) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 765688908372852748) (lf 15504023779) (lf 15504023779)) (lf 819738704393715736)) (node (node (lf 6375612447) (lf 864790089602433076) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1130500272620437512) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153054011731837136) (lf 855771896036704288) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 12885426183))) (node (node (node (lf 9740205143286557491204) (lf 7896107267041817853976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 136351656640566) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 137999715991588) (lf 5436465227) (lf 5436465227)) (lf 3293455)) (node (node (lf 14027071633) (lf 900805692213379100) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 13422395464) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 720650713075810312) (lf 53332287348761) (lf 53332287348761)) (lf 3490121)) (node (node (lf 48930482233353) (lf 8855247897879028072492) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953510069) (lf 126458870366298) (lf 12953510069) (lf 12953510069)) (node (lf 125909249589412) (lf 6272586620770541846548) (lf 125909249589412) (lf 125909249589412)) (lf 10470121500)) (node (node (lf 87046201075363972785569808) (lf 126455917412404) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 55530236715075) (lf 1130507969470382092) (lf 55530236715075) (lf 55530236715075)) (node (lf 2056403) (lf 7010555475006696325162) (lf 2056403) (lf 2056403)) (lf 117653784674311)))) (node (node (node (node (lf 155659) (lf 136354878021752) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 12080463924) (lf 11476983971) (lf 11476983971)) (node (lf 15503909071) (lf 1130491477466808342) (lf 15503909071) (lf 15503909071)) (node (lf 206716307046488) (lf 114356189331536) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 81000834017446539126980612) (lf 1008889885857890328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95669055742090) (lf 737338) (lf 95669055742090) (lf 95669055742090)) (node (lf 62128917192777) (lf 1130511270421233712) (lf 62128917192777) (lf 62128917192777)) (lf 3293473)) (node (node (lf 29139004465171) (lf 7896107269240841109532) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 1080981565829988428) (lf 12953460881) (lf 12953460881)) (node (lf 52232909938767) (lf 7231790286609372577804) (lf 52232909938767) (lf 52232909938767)) (lf 3441003)) (node (node (lf 85232590831888008332066826) (lf 1026915279751970860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 125359358771296) (lf 12953559197) (lf 12953559197)) (node (lf 15906676909) (lf 720658410730946582) (lf 15906676909) (lf 15906676909)) (lf 98965375254580))) (node (node (node (lf 873787397950750852) (lf 85772107743256) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125905692565667) (lf 1026920777310109750) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098593321028) (lf 1130500273828397082) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 3219847)) (node (node (lf 647215) (lf 9150666008041444212760) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 105559156686912) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898621072) (lf 1130525565817438282) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3178801)) (node (node (lf 12147925125) (lf 963856088204754972) (lf 12147925125) (lf 12147925125)) (node (lf 819754100241744018) (lf 15301640268) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287299617) (lf 693631314334793740) (lf 53332287299617) (lf 53332287299617)) (lf 3449251)) (node (node (lf 88521223397517) (lf 15436447788) (lf 88521223397517) (lf 88521223397517)) (node (lf 12886466734) (lf 16108011632) (lf 12886466734) (lf 12886466734)) (node (lf 131407076245678) (lf 6272631660065350516762) (lf 131407076245678) (lf 131407076245678)) (lf 9328869434))) (node (node (node (lf 11074117765) (lf 83567984459800) (lf 11074117765) (lf 11074117765)) (node (lf 1324087979878400006) (lf 123157516910646) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 13826089098) (lf 1130517866417356832) (lf 13826089098) (lf 13826089098)) (lf 3260681)) (node (node (lf 5435957257) (lf 1035926880811122716) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1026926275271098432) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 5903633718300100444168) (lf 1761367) (lf 1761367)) (lf 3473723)) (node (node (lf 117659959230615) (lf 9150611967044938924060) (lf 117659959230615) (lf 117659959230615)) (node (lf 11437512780695877238806) (lf 9150593984532266614870) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007331) (lf 7231916387398939181068) (lf 15504007331) (lf 15504007331)) (lf 83568923705351)) (node (node (lf 4228112407) (lf 8855301945472603127860) (lf 4228112407) (lf 4228112407)) (node (lf 17248559281) (lf 137997836812296) (lf 17248559281) (lf 17248559281)) (node (lf 1153054011731607728) (lf 6494019616045590200356) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1026930675532202056))) (node (node (node (lf 13490135177) (lf 109961363914776) (lf 13490135177) (lf 13490135177)) (node (lf 11879637129) (lf 105560230330426) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 1130507971215212582) (lf 7449731147) (lf 7449731147)) (lf 3277077)) (node (node (lf 1543675923) (lf 1008892084880883740) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 117661166649416) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769417) (lf 6494019600652427411464) (lf 66526963769417) (lf 66526963769417)) (lf 3342673)) (node (node (lf 88520954929301) (lf 8412535047308448284716) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499289) (lf 15033172058) (lf 1499289) (lf 1499289)) (node (lf 15504007335) (lf 6272613642368306118676) (lf 15504007335) (lf 15504007335)) (lf 94567328596012)) (node (node (lf 123708011454621) (lf 12080218164) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953832472922519257092) (lf 1130525561656688652) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1728691) (lf 7453340383171314171946) (lf 1728691) (lf 1728691)) (lf 123154631229530)))) (node (node (node (node (lf 548899) (lf 868363) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 100061598400566) (lf 15235113123) (lf 15235113123)) (node (lf 126458200178882) (lf 1130500273559961622) (lf 126458200178882) (lf 126458200178882)) (lf 2056381)) (node (node (lf 702640716170477700) (lf 1116976278525394968) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131685) (lf 1080989262411497530) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298454544) (lf 1130525564072607792) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3162407)) (node (node (lf 10268876947) (lf 900805694495195164) (lf 10268876947) (lf 10268876947)) (node (lf 8855301943827497320592) (lf 7114276940) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12913148743045081579550) (lf 8191020978444014092300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3285391)) (node (node (lf 10470252682) (lf 963864884297777196) (lf 10470252682) (lf 10470252682)) (node (lf 864795044384964764) (lf 131956428636256) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 62129856929839) (lf 7453250300183650320406) (lf 62129856929839) (lf 62129856929839)) (lf 1080962875944468532))) (node (node (node (lf 2483101701) (lf 9150359763266782461976) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 12214435894) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 1130517866014703642) (lf 114912455598217) (lf 114912455598217)) (lf 3285391)) (node (node (lf 1695889) (lf 7379472334386467536924) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 105560230428736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 138002668781648) (lf 5839151123) (lf 5839151123)) (lf 3309873)) (node (node (lf 84022336846697872777953286) (lf 1008892084881145884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 1884236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709957996704) (lf 6272631652368769122316) (lf 123709957996704) (lf 123709957996704)) (lf 3187075)) (node (node (lf 720662262378037388) (lf 136350985551916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 1130480481410842632) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856716849) (lf 6494019610548032061466) (lf 62129856716849) (lf 62129856716849)) (lf 131950724382778))) (node (node (node (lf 13221798021) (lf 7379562404179991855128) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 125356540198966) (lf 12282290339) (lf 12282290339)) (node (lf 5436448843) (lf 1130534359092019232) (lf 5436448843) (lf 5436448843)) (lf 3195149)) (node (node (lf 9731940489) (lf 7379517370382741323804) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 1080969471202246720) (lf 11879702699) (lf 11879702699)) (node (lf 14967038163) (lf 7010438362724686807048) (lf 14967038163) (lf 14967038163)) (lf 3309887)) (node (node (lf 13745439023113) (lf 15436316700) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292327) (lf 125358687682646) (lf 12819292327) (lf 12819292327)) (node (lf 57731139018789) (lf 76972793987084) (lf 57731139018789) (lf 57731139018789)) (lf 774704907143184412)) (node (node (lf 35736342732825) (lf 8412616116499787612212) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 1130484879725854732) (lf 13624713411) (lf 13624713411)) (node (lf 811059) (lf 8781415881189735350308) (lf 811059) (lf 811059)) (lf 125353654517836))) (node (node (node (lf 221195) (lf 1026904284635693080) (lf 221195) (lf 221195)) (node (lf 1351817) (lf 6040420410) (lf 1351817) (lf 1351817)) (node (lf 14966989007) (lf 1130525563401519142) (lf 14966989007) (lf 14966989007)) (lf 3293463)) (node (node (lf 10134659219) (lf 10469457948) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 9150593976835685220424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12691900407449987498008) (lf 882780300735184904) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3178845)) (node (node (lf 10805780631) (lf 864785690750566444) (lf 10805780631) (lf 10805780631)) (node (lf 2039989) (lf 15301640282) (lf 2039989) (lf 2039989)) (node (lf 1108016365720846502) (lf 6272640663966070390804) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 963864887586111532)) (node (node (lf 1008894837687255184) (lf 8855401024664405458996) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15369576645) (lf 1130488178797658132) (lf 15369576645) (lf 15369576645)) (node (lf 8121147447) (lf 855780693203468336) (lf 8121147447) (lf 8121147447)) (lf 7114276871)))) (node (node (node (node (lf 1335429) (lf 6641530511643681980440) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 864791191127326774) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 137998776336406) (lf 44535120437257) (lf 44535120437257)) (lf 140754267504828)) (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (node (lf 1351106279510458404) (lf 131948912394298) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353737) (lf 1130514569895690302) (lf 132506252353737) (lf 132506252353737)) (lf 3309863)) (node (node (lf 86321931657349) (lf 963856087936237596) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187603) (lf 1026943867054456908) (lf 3557187603) (lf 3557187603)) (node (lf 15034212558) (lf 6272568601973985820684) (lf 15034212558) (lf 15034212558)) (lf 3482023)) (node (node (lf 18143888236565) (lf 1026915279752085548) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211759) (lf 15436906596) (lf 35738356211759) (lf 35738356211759)) (node (lf 1648378493627121710) (lf 855766398478565398) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 100064886997046))) (node (node (node (lf 2483200005) (lf 810731500911099928) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 8855401025763917086774) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 1130534358689366042) (lf 58829979623499) (lf 58829979623499)) (lf 3449251)) (node (node (lf 113261375783050) (lf 8855211860285916020764) (lf 113261375783050) (lf 113261375783050)) (node (lf 8707709976289488437388) (lf 1035945574924992576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 1130534363252768862) (lf 1728659) (lf 1728659)) (lf 3424565)) (node (node (lf 84023517546408279781031942) (lf 1080949679992815644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058213) (lf 16643981388) (lf 12685058213) (lf 12685058213)) (node (lf 1859683) (lf 747674509863337996) (lf 1859683) (lf 1859683)) (lf 9328754695)) (node (node (lf 846764701413179532) (lf 100067638165556) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575613) (lf 1130491476527284232) (lf 12953575613) (lf 12953575613)) (node (lf 1657386792259289136) (lf 84669375381530) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 105562445135936))) (node (node (node (lf 1122313) (lf 1035933477612552216) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 1080963973644107830) (lf 15503646887) (lf 15503646887)) (node (lf 5167996941) (lf 1130507971080994852) (lf 5167996941) (lf 5167996941)) (lf 3162383)) (node (node (lf 10805715081) (lf 8412535038512355262492) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 109957203198024) (lf 11745452199) (lf 11745452199)) (node (lf 16577650839) (lf 8781325793804024987656) (lf 16577650839) (lf 16577650839)) (lf 3440961)) (node (node (lf 48929945346057) (lf 131951865233436) (lf 48929945346057) (lf 48929945346057)) (node (lf 16577388695) (lf 14362165334) (lf 16577388695) (lf 16577388695)) (node (lf 125909316706469) (lf 7010438369321756573716) (lf 125909316706469) (lf 125909316706469)) (lf 85771235721244)) (node (node (lf 87045020344130017658339344) (lf 963869282075770932) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1728707) (lf 1130493675819008012) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 90166933520420) (lf 2023651) (lf 2023651)) (lf 131950724382796))) (node (node (node (lf 1269899) (lf 1116976278525280280) (lf 1269899) (lf 1269899)) (node (lf 32438747504683) (lf 622650) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 1130507971483648042) (lf 16040714443) (lf 16040714443)) (lf 3195163)) (node (node (lf 10403111059) (lf 864776896402423836) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 1117019164847833160) (lf 16174686383) (lf 16174686383)) (node (lf 794715) (lf 5534689831825006821388) (lf 794715) (lf 794715)) (lf 3318163)) (node (node (lf 10268876937) (lf 1080958476085575724) (lf 10268876937) (lf 10268876937)) (node (lf 1116998272919437464) (lf 1884250) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 66528037642313) (lf 7010555462912068419604) (lf 66528037642313) (lf 66528037642313)) (lf 94567328989228)) (node (node (lf 1335331) (lf 1080962874132348980) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1130496974890811412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781975) (lf 104460584681534) (lf 16577781975) (lf 16577781975)) (lf 737287))))) (node (node (node (node (node (lf 155653) (lf 1117015862219309152) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (node (lf 15503909065) (lf 1130525562193559572) (lf 15503909065) (lf 15503909065)) (node (lf 1693419988264484952) (lf 107759119564868) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 42334217805837) (lf 8855401009271242670104) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 7114276922) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 138000118644778) (lf 53331750395977) (lf 53331750395977)) (lf 3211553)) (node (node (lf 7748434236364146507923) (lf 8855301932278463594524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1008923970718318668) (lf 106114751766673) (lf 106114751766673)) (node (lf 630813) (lf 6272559594774731063308) (lf 630813) (lf 630813)) (lf 3309929)) (node (node (lf 50031738724379) (lf 105564659515436) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 16643981402) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1630361895557480490) (lf 693636811892932630) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819754097556504628))) (node (node (node (lf 1335443) (lf 1035913686402957336) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 963870381587398710) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852041) (lf 1130493676758532122) (lf 48933703852041) (lf 48933703852041)) (lf 17248821441)) (node (node (lf 253959) (lf 126454038609944) (lf 253959) (lf 253959)) (node (lf 95119232770189) (lf 7896107289032050409536) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 1130534361105285182) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260715)) (node (node (lf 99516339626117) (lf 1080949679992700956) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 15033172044) (lf 12148170899) (lf 12148170899)) (node (lf 53332690018337) (lf 6272586616372495335436) (lf 53332690018337) (lf 53332690018337)) (lf 3375481)) (node (node (lf 2214830101) (lf 8855464070661142249516) (lf 2214830101) (lf 2214830101)) (node (lf 106115691372719) (lf 131956831289450) (lf 106115691372719) (lf 106115691372719)) (node (lf 1080995317645164718) (lf 6493974574551758274586) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 105562444922938))) (node (node (node (lf 11074084997) (lf 819738701105381400) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 100062672404534) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1130507970812559392) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3178761)) (node (node (lf 5435957261) (lf 7896017197248293535772) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1008911876761583680) (lf 7449485359) (lf 7449485359)) (node (lf 1720468) (lf 5903624711100845686792) (lf 1720468) (lf 1720468)) (lf 3359035)) (node (node (lf 100065759912082) (lf 123155772080156) (lf 100065759912082) (lf 100065759912082)) (node (lf 34638307581975) (lf 14362034262) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 765688909446594572) (lf 15369789635) (lf 15369789635)) (lf 83572212318232)) (node (node (lf 2080595991) (lf 7896071253637961613364) (lf 2080595991) (lf 2080595991)) (node (lf 12953559217) (lf 1130507969201946632) (lf 12953559217) (lf 12953559217)) (node (lf 1153054011731837104) (lf 855771897110446112) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 109960491532360))) (node (node (node (lf 9740205143287027277830) (lf 900803494398197784) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368229) (lf 105558217064506) (lf 1368229) (lf 1368229)) (node (lf 6376005711) (lf 1130534359360454692) (lf 6376005711) (lf 6376005711)) (lf 3178773)) (node (node (lf 14027202705) (lf 85767007715356) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 8265105225299742343240) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882121) (lf 720650714149552136) (lf 66526426882121) (lf 66526426882121)) (lf 3195211)) (node (node (lf 10330573015638421454868) (lf 98967589650476) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1499317) (lf 123152416637018) (lf 1499317) (lf 1499317)) (node (lf 1062975421309026468) (lf 6493947549655459119124) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 810742500255236140)) (node (node (lf 123705863938201) (lf 98963160662068) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530505150531) (lf 1130511268005314572) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056371) (lf 7453277332776530870314) (lf 2056371) (lf 2056371)) (lf 117657073041494)))) (node (node (node (node (lf 286731) (lf 131948912394247) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 131953475846196) (lf 12013854883) (lf 12013854883)) (node (lf 117661570236610) (lf 1130493676490096662) (lf 117661570236610) (lf 117661570236610)) (node (lf 17181909238) (lf 130849266532440) (lf 17181909238) (lf 17181909238))) (node (node (lf 81000834017453136196747268) (lf 1026904284635807768) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 94569476931722) (lf 15033172026) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553310987325458780586000) (lf 1130514568956166192) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178789)) (node (node (lf 29139004497941) (lf 900805693421453340) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174817457) (lf 14362001484) (lf 16174817457) (lf 16174817457)) (node (lf 105784551419033653416149022) (lf 7453151215494289850380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457387)) (node (node (lf 85232590957989897477251082) (lf 126455380541484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058221) (lf 1080990369439416416) (lf 12685058221) (lf 12685058221)) (node (lf 131957302001836) (lf 6272631657866327261206) (lf 131957302001836) (lf 131957302001836)) (lf 98965375369268))) (node (node (node (lf 1089541) (lf 6641602569237720039448) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 126456051630134) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1130507970409906202) (lf 14027399365) (lf 14027399365)) (lf 3227907)) (node (node (lf 81605370723245044590002182) (lf 131951596797976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1008911876090331200) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 138002266128458) (lf 1728595) (lf 1728595)) (lf 3211569)) (node (node (lf 6641530511650192507012) (lf 8412679153700431380508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 15435907148) (lf 1482805) (lf 1482805)) (node (lf 123710025113761) (lf 6272613637970259607564) (lf 123710025113761) (lf 123710025113761)) (lf 3473785)) (node (node (lf 86322065875085) (lf 1080958476085968940) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550638) (lf 16644882552) (lf 105565935550638) (lf 105565935550638)) (node (lf 1974385) (lf 6493992588950267789338) (lf 1974385) (lf 1974385)) (lf 123154631229498))) (node (node (node (lf 13221601413) (lf 83568923983896) (lf 13221601413) (lf 13221601413)) (node (lf 1324087980348203014) (lf 1035953270835413046) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 13624688778) (lf 137999447425056) (lf 13624688778) (lf 13624688778)) (lf 3293449)) (node (node (lf 3288604689) (lf 8855247889082935050268) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8855464081656258527296) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 6051207670890045292552) (lf 52232775720983) (lf 52232775720983)) (lf 3211583)) (node (node (lf 117659959222418) (lf 125354795368476) (lf 117659959222418) (lf 117659959222418)) (node (lf 12819292339) (lf 123159664394326) (lf 12819292339) (lf 12819292339)) (node (lf 1035953273856082082) (lf 792710507210866700) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 83572212580376)) (node (node (lf 6375596055) (lf 105565196386356) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 1130525561388253192) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153054011597390000) (lf 7010528450110397169700) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 117657073008716))) (node (node (node (lf 900803498022609028) (lf 963853888912982040) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1368201) (lf 12885426234) (lf 1368201) (lf 1368201)) (node (lf 7449862223) (lf 1130514568285077542) (lf 7449862223) (lf 7449862223)) (lf 3162391)) (node (node (lf 1812111379) (lf 126454306652188) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 1008916274136957000) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287234073) (lf 792708307113869320) (lf 53332287234073) (lf 53332287234073)) (lf 3277139)) (node (node (lf 84122774184073) (lf 819749697295401004) (lf 84122774184073) (lf 84122774184073)) (node (lf 2039991) (lf 126459138834522) (lf 2039991) (lf 2039991)) (node (lf 16577847527) (lf 7010483405318030360596) (lf 16577847527) (lf 16577847527)) (lf 864785695783780396)) (node (node (lf 123705863905425) (lf 963869282344288308) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490495683) (lf 137998105378828) (lf 13490495683) (lf 13490495683)) (node (lf 1126035161941164210) (lf 855777394668585002) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 125353654517850)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138794) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 100062672142390) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1130507970141470742) (lf 1646665) (lf 1646665)) (lf 2105581)) (node (node (lf 774698310208405636) (lf 10201284632) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 15301640250) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 138000521297968) (lf 123709085573321) (lf 123709085573321)) (lf 3211559)) (node (node (lf 99516339626131) (lf 8855337961075482624028) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 131948912263244) (lf 1466419) (lf 1466419)) (node (lf 123710025162959) (lf 666609717644263436) (lf 123710025162959) (lf 123710025162959)) (lf 3309935)) (node (node (lf 85772310036618) (lf 1035945573582815276) (lf 85772310036618) (lf 85772310036618)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 13503521126143666798638) (lf 765694405930991638) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 100059450884103))) (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 963870381855916086) (lf 12148056197) (lf 12148056197)) (node (lf 114362699776136) (lf 137999044771866) (lf 114362699776136) (lf 114362699776136)) (lf 3293443)) (node (node (lf 1433739) (lf 7895981168451274506268) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 1116998268757835840) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12470404365078690807826) (lf 1130534362313244752) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3326257)) (node (node (lf 84023517438318590189256710) (lf 1026906483659063324) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 131948912394316) (lf 169328347742228) (lf 169328347742228)) (node (lf 140752589668512) (lf 7453223273088327909388) (lf 140752589668512) (lf 140752589668512)) (lf 3219847)) (node (node (lf 846764701413228692) (lf 7896026217641687826484) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028272) (lf 1130484879457419272) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129454063665) (lf 7010528444612839030810) (lf 62129454063665) (lf 62129454063665)) (lf 1138746))) (node (node (node (lf 73735) (lf 864774696439644184) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 126456051875894) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 1130494776941264932) (lf 44535388921869) (lf 44535388921869)) (lf 3244301)) (node (node (lf 10805715085) (lf 819740899189112860) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 12885770304) (lf 11879702695) (lf 11879702695)) (node (lf 14430134423) (lf 7453160220494521352200) (lf 14430134423) (lf 14430134423)) (lf 3350935)) (node (node (lf 48929945346069) (lf 1080949679992946716) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292311) (lf 126458199359574) (lf 12819292311) (lf 12819292311)) (node (lf 1603338648727339076) (lf 5682272796012252938260) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 819740903416971292)) (node (node (lf 53330676293661) (lf 1035937877538177076) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 1130485979237498892) (lf 14161584323) (lf 14161584323)) (node (lf 679987) (lf 7453277329477995986980) (lf 679987) (lf 679987)) (lf 15435661323))) (node (node (node (lf 352267) (lf 126454038364184) (lf 352267) (lf 352267)) (node (lf 1450121) (lf 123151745384506) (lf 1450121) (lf 1450121)) (node (lf 16040730831) (lf 137999850209318) (lf 16040730831) (lf 16040730831)) (lf 3326231)) (node (node (lf 10403094675) (lf 7379562406379015110684) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 123158724870216) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376087579) (lf 936823495189987336) (lf 6376087579) (lf 6376087579)) (lf 3162463)) (node (node (lf 10268893321) (lf 94563100737580) (lf 10268893321) (lf 10268893321)) (node (lf 1581209) (lf 15435907162) (lf 1581209) (lf 1581209)) (node (lf 66528037642341) (lf 6494019607249497178132) (lf 66528037642341) (lf 66528037642341)) (lf 94567328858156)) (node (node (lf 1008911880453062808) (lf 117659824472116) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13490495621) (lf 1130491477332590612) (lf 13490495621) (lf 13490495621)) (node (lf 7986667575) (lf 909823887658270768) (lf 7986667575) (lf 7986667575)) (lf 9329000538)))) (node (node (node (node (lf 1597573) (lf 702645108646051864) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 105565330604086) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745221) (lf 1130525562327777302) (lf 57730333745221) (lf 57730333745221)) (lf 17249018097)) (node (node (lf 385041) (lf 1035953268822147096) (lf 385041) (lf 385041)) (node (lf 1351106279510458380) (lf 868410) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085524113) (lf 1130517868430622782) (lf 123709085524113) (lf 123709085524113)) (lf 3326247)) (node (node (lf 99516339658901) (lf 1008892084881031196) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 126458870366284) (lf 3959873587) (lf 3959873587)) (node (lf 123160269340878) (lf 675616915825278988) (lf 123160269340878) (lf 123160269340878)) (lf 3359091)) (node (node (lf 18143888236557) (lf 11543461932) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356211743) (lf 1080989262411546724) (lf 35738356211743) (lf 35738356211743)) (node (lf 132507192058063) (lf 855766399552307222) (lf 132507192058063) (lf 132507192058063)) (lf 1008906381418037302))) (node (node (node (lf 4630683653) (lf 810731501850624024) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 117659958689846) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829174300739) (lf 1130493677161185312) (lf 58829174300739) (lf 58829174300739)) (lf 3482023)) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 138004682096744) (lf 14430134467) (lf 14430134467)) (lf 3473717)) (node (node (lf 100615582834835) (lf 10469720092) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058197) (lf 1008923970718351446) (lf 12685058197) (lf 12685058197)) (node (lf 7181475939) (lf 6494019602851450667020) (lf 7181475939) (lf 7181475939)) (lf 9329000455)) (node (node (lf 2214846491) (lf 900818886352912436) (lf 2214846491) (lf 2214846491)) (node (lf 12953575601) (lf 1130493675550572552) (lf 12953575601) (lf 12953575601)) (node (lf 132507191877809) (lf 747685504979615776) (lf 132507191877809) (lf 132507191877809)) (lf 1026926277485690944))) (node (node (node (lf 9739988966106397196292) (lf 9150449835259330035736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 1116992771199942710) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448837) (lf 1130514568150859812) (lf 5436448837) (lf 5436448837)) (lf 3211535)) (node (node (lf 11879456905) (lf 1035927980322766876) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1008916274136842312) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951382) (lf 6051225685288554807304) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522881)) (node (node (lf 18143619751945) (lf 136349911810076) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841255) (lf 131955757547606) (lf 105015642841255) (lf 105015642841255)) (node (lf 130307497435301) (lf 7453160227091591118868) (lf 130307497435301) (lf 130307497435301)) (lf 963856091493089308)) (node (node (lf 87046200935750735069642768) (lf 98962086920244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1859779) (lf 1130494775330652172) (lf 1859779) (lf 1859779)) (node (lf 2023635) (lf 6494019617145101828134) (lf 2023635) (lf 2023635)) (lf 136348770959436))) (node (node (node (lf 1400971) (lf 10201169944) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 117653784674362) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 1130514568553513002) (lf 1827023) (lf 1827023)) (lf 3244315)) (node (node (lf 12013723795) (lf 8265006121918684200988) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 15436677192) (lf 132504104607919) (lf 132504104607919)) (node (lf 745549) (lf 5682263784414951669772) (lf 745549) (lf 745549)) (lf 3514795)) (node (node (lf 10805780617) (lf 11543199788) (lf 10805780617) (lf 10805780617)) (node (lf 34638576115755) (lf 131948912394330) (lf 34638576115755) (lf 34638576115755)) (node (lf 1621357445551784008) (lf 855765300040679444) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 1080958477897957420)) (node (node (lf 2617548835) (lf 12080332852) (lf 2617548835) (lf 2617548835)) (node (lf 14430052547) (lf 1130500273425743892) (lf 14430052547) (lf 14430052547)) (node (lf 16577781943) (lf 1071961172301643838) (lf 16577781943) (lf 16577781943)) (lf 737291))))) (node (node (node (node (node (lf 286725) (lf 126459139154020) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 1080990366486626356) (lf 12013838499) (lf 12013838499)) (node (lf 15503843523) (lf 1130534358286712852) (lf 15503843523) (lf 15503843523)) (node (lf 206716307161192) (lf 1071964470836527172) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 80999653353768227677749252) (lf 9150548914451132366872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 131948912263226) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843418185) (lf 1130534359763107882) (lf 62127843418185) (lf 62127843418185)) (lf 3244321)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 1026938369496236108) (lf 132504104607917) (lf 132504104607917)) (node (lf 1567305452923486236) (lf 6493920523659648335884) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3342697)) (node (node (lf 50031738740763) (lf 7896107278036934131756) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 8855464099248444571744) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16175177957) (lf 6272613643467817746454) (lf 16175177957) (lf 16175177957)) (lf 98965375107124))) (node (node (node (lf 1597587) (lf 8855139800492854706200) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 100061598548022) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874249) (lf 1130494776270176282) (lf 57729796874249) (lf 57729796874249)) (lf 3187075)) (node (node (lf 385055) (lf 1080990364607578136) (lf 385055) (lf 385055)) (node (lf 130303739125925) (lf 109964048269376) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360086160) (lf 1130517869235929162) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3309867)) (node (node (lf 10537312389) (lf 1116978477548535836) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 126459138834508) (lf 12282388643) (lf 12282388643)) (node (lf 53332689952801) (lf 6493947545257412608012) (lf 53332689952801) (lf 53332689952801)) (lf 3408249)) (node (node (lf 2214830093) (lf 125355869110316) (lf 2214830093) (lf 2214830093)) (node (lf 105565935550638) (lf 1884266) (lf 105565935550638) (lf 105565935550638)) (node (lf 131957436039342) (lf 7010483408616565243930) (lf 131957436039342) (lf 131957436039342)) (lf 9328754746))) (node (node (node (lf 13221568645) (lf 8855256894083166552088) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 12214550582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 1130511269347491872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3211529)) (node (node (lf 2214731785) (lf 8264952078723155656732) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 9150593972437638709312) (lf 3154468903) (lf 3154468903)) (node (lf 14094467220) (lf 666607517547266056) (lf 14094467220) (lf 14094467220)) (lf 3391803)) (node (node (lf 117657945956498) (lf 1035953269090582556) (lf 117657945956498) (lf 117657945956498)) (node (lf 11437512784544503578662) (lf 8412724221582542372950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 8781415867995595816972) (lf 15369789603) (lf 15369789603)) (lf 900803497686532120)) (node (node (lf 4228112411) (lf 864790090541957172) (lf 4228112411) (lf 4228112411)) (node (lf 12953559201) (lf 1130514566271811592) (lf 12953559201) (lf 12953559201)) (node (lf 1085498367919390896) (lf 87967910264864) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 963880280748900424))) (node (node (node (lf 13490004101) (lf 8265042148516679974936) (lf 13490004101) (lf 13490004101)) (node (lf 11208532105) (lf 963875879145439290) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 1130496976098770982) (lf 7449747535) (lf 7449747535)) (lf 3195157)) (node (node (lf 7674638256168252833928) (lf 963856087936090140) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 8855401035659521736776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106505241) (lf 738665111585325064) (lf 48934106505241) (lf 48934106505241)) (lf 3178833)) (node (node (lf 10330573011789929414664) (lf 7896026213243641315372) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711606453) (lf 1080987063388209242) (lf 16711606453) (lf 16711606453)) (node (lf 129757741613220) (lf 7010456383720266088468) (lf 129757741613220) (lf 129757741613220)) (lf 819749699509993516)) (node (node (lf 106113677893777) (lf 1080962874132234292) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505183301) (lf 1130514566540247052) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859795) (lf 792726999885283370) (lf 1859795) (lf 1859795)) (lf 1026938372113596502)))) (node (node (node (node (lf 286739) (lf 131950724382826) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 136351522422836) (lf 15235080355) (lf 15235080355)) (node (lf 126457663258818) (lf 1130494776001740822) (lf 126457663258818) (lf 126457663258818)) (lf 2105595)) (node (node (lf 95118293049477) (lf 83569997987864) (lf 95118293049477) (lf 95118293049477)) (node (lf 95668988559498) (lf 126459138834490) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901283135817486237712) (lf 1130517867491098672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195173)) (node (node (lf 83417800140907063963435012) (lf 8265042150715703230492) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686353) (lf 125351037190220) (lf 16174686353) (lf 16174686353)) (node (lf 12913153249393756454942) (lf 7674512144379207122956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162479)) (node (node (lf 85232590957989897410068490) (lf 1080958476085723180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058205) (lf 1080987063388291168) (lf 12685058205) (lf 12685058205)) (node (lf 1957999) (lf 738672808166719510) (lf 1957999) (lf 1957999)) (lf 1026919680415924276))) (node (node (node (lf 872488965) (lf 774702703892070424) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 100062672289846) (lf 12148121765) (lf 12148121765)) (node (lf 13490495625) (lf 1130511268944838682) (lf 13490495625) (lf 13490495625)) (lf 3252619)) (node (node (lf 1187979) (lf 136349643374616) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 1026926274868248640) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 1130534361910591562) (lf 6107619411) (lf 6107619411)) (lf 3244337)) (node (node (lf 30238650343447) (lf 1035945572509073436) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856932) (lf 131956831289420) (lf 169328347856932) (lf 169328347856932)) (node (lf 141302345375905) (lf 7010483400919983849484) (lf 141302345375905) (lf 141302345375905)) (lf 3506553)) (node (node (lf 88521223348365) (lf 1116987273641803820) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819284142) (lf 16107044970) (lf 12819284142) (lf 12819284142)) (node (lf 62129856913489) (lf 6272640667264605274138) (lf 62129856913489) (lf 62129856913489)) (lf 125353654517818))) (node (node (node (lf 11074183301) (lf 126454038216728) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 1026920777712959542) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263322349706) (lf 1130525562998865952) (lf 113263322349706) (lf 113263322349706)) (lf 3326217)) (node (node (lf 5436088337) (lf 9150395794262824747036) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 6272568599774962565128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244351)) (node (node (lf 1253401) (lf 126454307045404) (lf 1253401) (lf 1253401)) (node (lf 12282388647) (lf 1035953272982896726) (lf 12282388647) (lf 12282388647)) (node (lf 1876069) (lf 855760900920426508) (lf 1876069) (lf 1876069)) (lf 1026904287253135384)) (node (node (lf 6375858207) (lf 7896107282434980642868) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 137997836943368) (lf 5570601027) (lf 5570601027)) (node (lf 974947) (lf 7453250307880231714852) (lf 974947) (lf 974947)) (lf 9328869452))) (node (node (node (lf 1138699) (lf 83568924131352) (lf 1138699) (lf 1138699)) (node (lf 1450149) (lf 126457259556922) (lf 1450149) (lf 1450149)) (node (lf 14027448523) (lf 1130517866820010022) (lf 14027448523) (lf 14027448523)) (lf 3227927)) (node (node (lf 5570207763) (lf 1080949679992553500) (lf 5570207763) (lf 5570207763)) (node (lf 62125695672337) (lf 126457259704392) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769369) (lf 7674728314962298044424) (lf 66526963769369) (lf 66526963769369)) (lf 3359063)) (node (node (lf 10268893333) (lf 8855256905078282829868) (lf 10268893333) (lf 10268893333)) (node (lf 1581237) (lf 1080989262411497562) (lf 1581237) (lf 1581237)) (node (lf 16040911015) (lf 720657310145576980) (lf 16040911015) (lf 16040911015)) (lf 900814492802809900)) (node (node (lf 123708011454609) (lf 8265105214304626065460) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 1130534357749841932) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023543) (lf 882798992432857130) (lf 2023543) (lf 2023543)) (lf 15435776011)))) (node (node (node (node (lf 1138821) (lf 16644137080) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1080963973643714614) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1130514567211335702) (lf 48933703852101) (lf 48933703852101)) (lf 2105533)) (node (node (lf 774704907479523466) (lf 8855446045267516456984) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 24741897609229) (lf 15435907130) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595529) (lf 1130534360165761072) (lf 132505178595529) (lf 132505178595529)) (lf 3227943)) (node (node (lf 10537312403) (lf 9150485866255372320796) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 136347495645260) (lf 3691421747) (lf 3691421747)) (node (lf 123160269340878) (lf 8781316788803793485836) (lf 123160269340878) (lf 123160269340878)) (lf 3342703)) (node (node (lf 10403070090) (lf 8855401020266358947884) (lf 10403070090) (lf 10403070090)) (node (lf 35738356244535) (lf 1080990369707851876) (lf 35738356244535) (lf 35738356244535)) (node (lf 13503521126143666798638) (lf 792716003695263766) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 100064886734902))) (node (node (node (lf 1409392645) (lf 7084360455804573614104) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 8412679167994082541622) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1130525562596212762) (lf 1663051) (lf 1663051)) (lf 3318163)) (node (node (lf 1695883) (lf 774704903854850076) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 963875879414054976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 138004682096728) (lf 1761491) (lf 1761491)) (lf 3375413)) (node (node (lf 84023517546404981246148614) (lf 126454306914332) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170901) (lf 868428) (lf 12148170901) (lf 12148170901)) (node (lf 1153045214564843680) (lf 738667311682322444) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3416479)) (node (node (lf 846764701413228684) (lf 819754095341912116) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926223028256) (lf 1130485978969063432) (lf 175926223028256) (lf 175926223028256)) (node (lf 1657386792662138960) (lf 792718203792261146) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 900825487919087680))) (node (node (node (lf 188423) (lf 7896071238244798824472) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 1080990366620844086) (lf 12282355879) (lf 12282355879)) (node (lf 5167996997) (lf 1130496975964553252) (lf 5167996997) (lf 5167996997)) (lf 3260685)) (node (node (lf 11879456909) (lf 7896026204447548293148) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 136352327729216) (lf 12819243183) (lf 12819243183)) (node (lf 16577716439) (lf 675614716802023432) (lf 16577716439) (lf 16577716439)) (lf 3375425)) (node (node (lf 18143619768329) (lf 10469851164) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282290327) (lf 1080990368768327766) (lf 12282290327) (lf 12282290327)) (node (lf 1603338648727339044) (lf 5903633724897170210836) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 85771235573788)) (node (node (lf 35736342700049) (lf 9150485879449511854132) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 1130488178260787212) (lf 15235326147) (lf 15235326147)) (node (lf 1666396739890462770) (lf 792723701350400036) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15436177484))) (node (node (node (lf 614411) (lf 83569997873176) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 15435661370) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695947) (lf 1130534359494672422) (lf 1695947) (lf 1695947)) (lf 3490073)) (node (node (lf 12013707411) (lf 864776895462899740) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 1035953272043372616) (lf 11879702701) (lf 11879702701)) (node (lf 6107521051) (lf 936823496263729160) (lf 6107521051) (lf 6107521051)) (lf 3277151)) (node (node (lf 88520954912905) (lf 94564040261676) (lf 88520954912905) (lf 88520954912905)) (node (lf 2040001) (lf 131956831289434) (lf 2040001) (lf 2040001)) (node (lf 62129454227529) (lf 7010528441314304147476) (lf 62129454227529) (lf 62129454227529)) (lf 1008900883859898412)) (node (node (lf 1008911880453062800) (lf 1008905279020679220) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571875973) (lf 1130493676355878932) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712130791) (lf 96764003287088) (lf 16712130791) (lf 16712130791)) (lf 131950724382810)))) (node (node (node (node (lf 1204363) (lf 7379400274593406222360) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 900819986133090358) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 137998776467478) (lf 48933166948361) (lf 48933166948361)) (lf 17249018081)) (node (node (lf 647185) (lf 8855464059666025971736) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 16107044922) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178546321) (lf 138001460691006) (lf 132505178546321) (lf 132505178546321)) (lf 3162411)) (node (node (lf 10537345173) (lf 1026906483658948636) (lf 10537345173) (lf 10537345173)) (node (lf 3959840787) (lf 123152416637004) (lf 3959840787) (lf 3959840787)) (node (lf 14967029966) (lf 5903651734897633214476) (lf 14967029966) (lf 14967029966)) (lf 3391859)) (node (node (lf 2214830107) (lf 8855446056262632734764) (lf 2214830107) (lf 2214830107)) (node (lf 34638576148527) (lf 15301689444) (lf 34638576148527) (lf 34638576148527)) (node (lf 132507192058031) (lf 82470352125974) (lf 132507192058031) (lf 132507192058031)) (lf 1026920779927552054))) (node (node (node (lf 4630814725) (lf 8855247886883911794712) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 1008906378532306998) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 1130494776672829472) (lf 58829979639883) (lf 58829979639883)) (lf 3514795)) (node (node (lf 1140957193) (lf 810733698726395932) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 1008911876090445888) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 5460866824533992112136) (lf 14430134419) (lf 14430134419)) (lf 3522869)) (node (node (lf 118207768879251) (lf 8412724189696705167388) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148056213) (lf 1026938369496268886) (lf 12148056213) (lf 12148056213)) (node (lf 6778806339) (lf 7010528436916257636364) (lf 6778806339) (lf 6778806339)) (lf 702645114081869848)) (node (node (lf 2214846487) (lf 98962086772788) (lf 2214846487) (lf 2214846487)) (node (lf 12953575585) (lf 1130494775062216712) (lf 12953575585) (lf 12953575585)) (node (lf 132507057660081) (lf 765699903489130528) (lf 132507057660081) (lf 132507057660081)) (lf 126456722620423))) (node (node (node (lf 79791760533807327459983364) (lf 105563317338136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 12214681654) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1130517866685792292) (lf 44535388872717) (lf 44535388872717)) (lf 3244303)) (node (node (lf 14026940553) (lf 8855256896282189807644) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 126457259589704) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 6272586614173472079880) (lf 53332287348809) (lf 53332287348809)) (lf 3547567)) (node (node (lf 48930482233365) (lf 7379508371979579588652) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642742935) (lf 136353804124246) (lf 105015642742935) (lf 105015642742935)) (node (lf 129757741859012) (lf 675621313871790100) (lf 129757741859012) (lf 129757741859012)) (lf 85771235835932)) (node (node (lf 87046201075363972919820304) (lf 1008905279020564532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 1130496974353940492) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 7453250308979743342630) (lf 2023603) (lf 2023603)) (lf 622603))) (node (node (node (lf 1663115) (lf 8265105198911463276568) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 123151745499194) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958095) (lf 1130517867088445482) (lf 1958095) (lf 1958095)) (lf 3277083)) (node (node (lf 14161207443) (lf 8412580074508629049372) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 13422641224) (lf 12953460909) (lf 12953460909)) (node (lf 745501) (lf 5903624713299868942348) (lf 745501) (lf 745501)) (lf 3391845)) (node (node (lf 720660063086346376) (lf 864785691555921964) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 868442) (lf 34638576050203) (lf 34638576050203)) (node (lf 61030076604459) (lf 7674755343157132083220) (lf 61030076604459) (lf 61030076604459)) (lf 1116987274916986924)) (node (node (lf 2885984291) (lf 8855446060660679245876) (lf 2885984291) (lf 2885984291)) (node (lf 15503794371) (lf 1130507970007253012) (lf 15503794371) (lf 15503794371)) (node (lf 16577650871) (lf 909834883848290372) (lf 16577650871) (lf 16577650871)) (lf 1138778))))) (node (node (node (node (node (lf 548869) (lf 1080989264223535204) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 15436513332) (lf 15235063971) (lf 15235063971)) (node (lf 15503909059) (lf 1130488178931875862) (lf 15503909059) (lf 15503909059)) (node (lf 206716307161176) (lf 111057654448202) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81000833945388945089052676) (lf 117657945423896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 136347495645242) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 1130507971886301232) (lf 62128917192781) (lf 62128917192781)) (lf 3277089)) (node (node (lf 15944596496403) (lf 900805692481929244) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030833297) (lf 126458199195724) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 7010429357724455305228) (lf 1826911) (lf 1826911)) (lf 3391851)) (node (node (lf 85231410240267290920763402) (lf 94564040409132) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 9150612004428334268512) (lf 12953559213) (lf 12953559213)) (node (lf 16175177901) (lf 720658409657204758) (lf 16175177901) (lf 16175177901)) (lf 864790093830291508))) (node (node (node (lf 1597603) (lf 9150287705672744402968) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 1008906378532192310) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745161) (lf 1130496975293464602) (lf 57730333745161) (lf 57730333745161)) (lf 3195139)) (node (node (lf 647199) (lf 10201415704) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 963875879145537600) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906933904) (lf 138002265997386) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3391789)) (node (node (lf 12147990677) (lf 10469605404) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 1117018059967332428) (lf 12282388627) (lf 12282388627)) (node (lf 6510288977) (lf 7010456379322219577356) (lf 6510288977) (lf 6510288977)) (lf 3424633)) (node (node (lf 88521223397525) (lf 1080990365949755436) (lf 88521223397525) (lf 88521223397525)) (node (lf 12886466742) (lf 1117024664419238000) (lf 12886466742) (lf 12886466742)) (node (lf 1080995317645164718) (lf 720660608680460314) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 117657073008698))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (node (lf 1324083581831888902) (lf 8855446061760190873654) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 113263322349706) (lf 1130514567882424352) (lf 113263322349706) (lf 113263322349706)) (lf 3227913)) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1035953271506501696) (lf 4228243499) (lf 4228243499)) (node (lf 1605780) (lf 5682272789415183171592) (lf 1605780) (lf 1605780)) (lf 3440955)) (node (node (lf 963870386017198226) (lf 8855464061865049227292) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11437512784544503578646) (lf 8855446079352376918102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007363) (lf 7010555458514021908492) (lf 15504007363) (lf 15504007363)) (lf 83572212465688)) (node (node (lf 6375596059) (lf 864790091615698996) (lf 6375596059) (lf 6375596059)) (node (lf 12953460897) (lf 1130517864806744072) (lf 12953460897) (lf 12953460897)) (node (lf 9445818464107209818288) (lf 6272640672762163413028) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 109960491647048))) (node (node (node (lf 13490069641) (lf 9150485864056349065240) (lf 13490069641) (lf 13490069641)) (node (lf 1450151) (lf 105559156588602) (lf 1450151) (lf 1450151)) (node (lf 6375989323) (lf 1130500274633703462) (lf 6375989323) (lf 6375989323)) (lf 3227925)) (node (node (lf 1204243) (lf 85767947239452) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 9150548940839411433544) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 6272640657369000624136) (lf 66526426882073) (lf 66526426882073)) (lf 3244369)) (node (node (lf 10330573015638421454856) (lf 819749696221659180) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1581239) (lf 1117015860944044122) (lf 1581239) (lf 1581239)) (node (lf 16040911075) (lf 693635712381304852) (lf 16040911075) (lf 16040911075)) (lf 94561892663303)) (node (node (lf 123705863938193) (lf 1116991671688069172) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530236715013) (lf 1130517865075179532) (lf 55530236715013) (lf 55530236715013)) (node (lf 1859763) (lf 8781442906086034505770) (lf 1859763) (lf 1859763)) (lf 126458199629910)))) (node (node (node (node (lf 548883) (lf 136348770959466) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 864791188308705334) (lf 12013887651) (lf 12013887651)) (node (lf 126458200129730) (lf 1130496975025029142) (lf 126458200129730) (lf 126458200129730)) (lf 2056429)) (node (node (lf 6346382602072256233604) (lf 1080947480969560088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 125351439925306) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 138000521166896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260709)) (node (node (lf 10182728842672787832836) (lf 1035937875927564316) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607889) (lf 15435776076) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913153249393488019486) (lf 666609716570521612) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244399)) (node (node (lf 85772310036618) (lf 11543347244) (lf 85772310036618) (lf 85772310036618)) (node (lf 12684992669) (lf 15033253984) (lf 12684992669) (lf 12684992669)) (node (lf 62129856929871) (lf 6494019608349008805910) (lf 62129856929871) (lf 62129856929871)) (lf 98965375500340))) (node (node (node (lf 1409359877) (lf 8412490000317058220056) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 1080963973643862070) (lf 11611185285) (lf 11611185285)) (node (lf 14027399305) (lf 1130514567479771162) (lf 14027399305) (lf 14027399305)) (lf 3260675)) (node (node (lf 1433745) (lf 774704901707366428) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 126456722718784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 1130525566220091472) (lf 5839151171) (lf 5839151171)) (lf 3260721)) (node (node (lf 47832447000599) (lf 8855401011470265925660) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856916) (lf 136354877866060) (lf 169328347856916) (lf 169328347856916)) (node (lf 140752589668560) (lf 720652912099065868) (lf 140752589668560) (lf 140752589668560)) (lf 3539321)) (node (node (lf 103914654638229) (lf 11543593004) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 16643981418) (lf 1581121) (lf 1581121)) (node (lf 62129856913457) (lf 747682206444732442) (lf 62129856913457) (lf 62129856913457)) (lf 9329000506))) (node (node (node (lf 13221666949) (lf 10201022488) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 8855464076158700388406) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 137999447556128) (lf 44535388921925) (lf 44535388921925)) (lf 3178765)) (node (node (lf 5436219409) (lf 98966515908636) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 126456722964544) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419557713788950) (lf 6493929528659879837704) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3277119)) (node (node (lf 18143619768341) (lf 1080990364876013596) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388631) (lf 8855464093750886432854) (lf 12282388631) (lf 12282388631)) (node (lf 57731139264549) (lf 855760901994168332) (lf 57731139264549) (lf 57731139264549)) (lf 83572212711448)) (node (node (lf 1318945) (lf 8265042163909842763828) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 1130534357481406472) (lf 1614019) (lf 1614019)) (node (lf 974899) (lf 765702103586127908) (lf 974899) (lf 974899)) (lf 123154631229516))) (node (node (node (lf 106507) (lf 1008889885857775640) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 13422362682) (lf 11879620745) (lf 11879620745)) (node (lf 1712335) (lf 137999850078246) (lf 1712335) (lf 1712335)) (lf 3277079)) (node (node (lf 1812127763) (lf 1116978477548388380) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 13422510152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 882780299661443080) (lf 66526426767385) (lf 66526426767385)) (lf 3227993)) (node (node (lf 88520954929289) (lf 100067101294636) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482905) (lf 1117018059967332442) (lf 1482905) (lf 1482905)) (node (lf 16577781927) (lf 6272631656766815633428) (lf 16577781927) (lf 16577781927)) (lf 94567328743468)) (node (node (lf 864779649611399312) (lf 8412679166894570913844) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15369543875) (lf 1130485979774369812) (lf 15369543875) (lf 15369543875)) (node (lf 8121147479) (lf 93465468403754) (lf 8121147479) (lf 8121147479)) (lf 15436177498)))) (node (node (node (node (lf 1204357) (lf 6346382606463792283672) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 12214288438) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874309) (lf 1130517865746268182) (lf 57729796874309) (lf 57729796874309)) (lf 1941693)) (node (node (lf 774704907278172292) (lf 9150593950447406153752) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055082509) (lf 131956831289402) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 1130511271360757822) (lf 132506252353743) (lf 132506252353743)) (lf 3260711)) (node (node (lf 12147925139) (lf 109961632350236) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 737356) (lf 3959857203) (lf 3959857203)) (node (lf 15034212566) (lf 5682272791614206427148) (lf 15034212566) (lf 15034212566)) (lf 3457393)) (node (node (lf 1286173) (lf 117659287601196) (lf 1286173) (lf 1286173)) (node (lf 35738356244511) (lf 1117019166726881380) (lf 35738356244511) (lf 35738356244511)) (node (lf 1648379043718479918) (lf 792716004769005590) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 100064886882358))) (node (node (node (lf 2483134469) (lf 7379508360984463310872) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 1035945574253903926) (lf 15369281669) (lf 15369281669)) (node (lf 50033081294923) (lf 137999044902938) (lf 50033081294923) (lf 50033081294923)) (lf 3326211)) (node (node (lf 1695919) (lf 1035922482764546076) (lf 1695919) (lf 1695919)) (node (lf 8707709974640019669132) (lf 8412679173491640680512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 138003608305758) (lf 1728707) (lf 1728707)) (lf 3391797)) (node (node (lf 84023517546408279848181766) (lf 85769021243420) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 16107044940) (lf 99517816152213) (lf 99517816152213)) (node (lf 140752589553824) (lf 6272640659568023879692) (lf 140752589553824) (lf 140752589553824)) (lf 3383707)) (node (node (lf 846763051944411276) (lf 8855256909476329340980) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926222913568) (lf 1130488177992351752) (lf 175926222913568) (lf 175926222913568)) (node (lf 1657386792662138928) (lf 855768597501820954) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 105562445021248))) (node (node (node (lf 319495) (lf 864774697379168280) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 15436529718) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 1130500274499485732) (lf 42336231399437) (lf 42336231399437)) (lf 3293453)) (node (node (lf 14026940557) (lf 819740900128636956) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 963880277192048712) (lf 16040468655) (lf 16040468655)) (node (lf 14967038103) (lf 675614717875765256) (lf 14967038103) (lf 14967038103)) (lf 3408193)) (node (node (lf 48930482233367) (lf 9150666010240467468316) (lf 48930482233367) (lf 48930482233367)) (node (lf 16577388711) (lf 1080981565830152278) (lf 16577388711) (lf 16577388711)) (node (lf 1603336999258325028) (lf 6272568606372032331796) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 864776899690758172)) (node (node (lf 53330676293657) (lf 109963242962996) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663171) (lf 1130491476795719692) (lf 1663171) (lf 1663171)) (node (lf 2056439) (lf 855774096133701668) (lf 2056439) (lf 2056439)) (lf 9329000524))) (node (node (node (lf 1155211) (lf 1080947480969445400) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 7114162234) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1130500274902138922) (lf 14966972619) (lf 14966972619)) (lf 3162395)) (node (node (lf 14161191059) (lf 7896071240443822080028) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 1080990367828803656) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 74773770731528) (lf 52232909840411) (lf 52232909840411)) (lf 3293535)) (node (node (lf 10805780629) (lf 94565114003500) (lf 10805780629) (lf 10805780629)) (node (lf 2039961) (lf 136354877866074) (lf 2039961) (lf 2039961)) (node (lf 66527500738633) (lf 765693306419363860) (lf 66527500738633) (lf 66527500738633)) (lf 1026915282369413164)) (node (node (lf 1008911880453030032) (lf 98963160776756) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15369543813) (lf 1130494775867523092) (lf 15369543813) (lf 15369543813)) (node (lf 16712130775) (lf 909831585313407038) (lf 16712130775) (lf 16712130775)) (lf 136348770959450)))) (node (node (node (node (lf 1335435) (lf 7895909108658213191704) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1035937877672394806) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1130534358420930582) (lf 57729259970569) (lf 57729259970569)) (lf 17248952545)) (node (node (lf 253963) (lf 9150611964845915668504) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 16643981370) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 1130525565012131902) (lf 132506252353681) (lf 132506252353681)) (lf 3195179)) (node (node (lf 10268876933) (lf 126454306799644) (lf 10268876933) (lf 10268876933)) (node (lf 12282405043) (lf 1080987063388209228) (lf 12282405043) (lf 12282405043)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (lf 3424627)) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 131956697071716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131957436235982) (lf 6051252716781923729434) (lf 131957436235982) (lf 131957436235982)) (lf 100064887128118))) (node (node (node (lf 9463472261) (lf 98966247473176) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 1026920777310224438) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 1130496975696117792) (lf 58829979607107) (lf 58829979607107)) (lf 3547567)) (node (node (lf 2214731789) (lf 7084360458003596869660) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 1026926274868363328) (lf 3288719399) (lf 3288719399)) (node (lf 14161584277) (lf 6272523563778688778248) (lf 14161584277) (lf 14161584277)) (lf 3359031)) (node (node (lf 118209782161559) (lf 1035951070067294236) (lf 118209782161559) (lf 118209782161559)) (node (lf 846776247694688404) (lf 117654858448982) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7181459523) (lf 7453250294686092181516) (lf 7181459523) (lf 7181459523)) (lf 774702708119928856)) (node (node (lf 4228128799) (lf 1080962874132086836) (lf 4228128799) (lf 4228128799)) (node (lf 17248559295) (lf 1130496974085505032) (lf 17248559295) (lf 17248559295)) (node (lf 141303419117745) (lf 792721502327144480) (lf 141303419117745) (lf 141303419117745)) (lf 105562445267008))) (node (node (node (lf 9740205138888510980100) (lf 900803493458673688) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035927981531652258) (lf 131953610063926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 1130525563267301412) (lf 1695823) (lf 1695823)) (lf 3260687)) (node (node (lf 11879587985) (lf 100066027552796) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 1117002666804346952) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 693629115311538184) (lf 66526963769431) (lf 66526963769431)) (lf 3342661)) (node (node (lf 48929945329673) (lf 810742496027377708) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 1026943867054456922) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 129757741858980) (lf 6051225691885624573972) (lf 129757741858980) (lf 129757741858980)) (lf 85771235967004)) (node (node (lf 87046201075363972919787536) (lf 1026919677798481972) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 1130500272888872972) (lf 1613893) (lf 1613893)) (node (lf 2056419) (lf 855775195645329446) (lf 2056419) (lf 2056419)) (lf 1138764))) (node (node (node (lf 1155085) (lf 8412679151501408124952) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 125351037190202) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 138000118513706) (lf 16040845519) (lf 16040845519)) (lf 3293467)) (node (node (lf 12013756563) (lf 1035933477880987676) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 9150666034429723279432) (lf 11879686289) (lf 11879686289)) (node (lf 794701) (lf 6051198665889813790732) (lf 794701) (lf 794701)) (lf 3457381)) (node (node (lf 1269787) (lf 7896071249239915102252) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 1117024657037197402) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1630363545429098570) (lf 81370840498196) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 11543085063)) (node (node (lf 2886000675) (lf 123157382692916) (lf 2886000675) (lf 2886000675)) (node (lf 14430101705) (lf 1130514567077117972) (lf 14430101705) (lf 14430101705)) (node (lf 1117028512710705334) (lf 936856480538820676) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 126458870718560))))))
set_option maxRecDepth 524288 in
private def p28939 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0476381849dcb0bbc72e82449dc71cc43484ee1875a0d9c1d44edf85aa0eec1d44edb81463b6416a83a901460eec76cc6110c1e0ad415c807b05b63b6a181c0a30c22183c05680af07520c0c76c82b51dbb0ae476dc20305193b6605180af07520c0c64a83af0e2e02c4056828f01ae034c0688449196631445e78cad1d2a0d44029807518ea0afc75045178a3a145c05b81e907513b5e0558ed58cf23b4e399865a87830b541e083a89da31a040ed4eb980f20642051cead190a3ae47628c51014632541dd83a706820d4c1a88c1f18ea01540ff82c504da09cc1228c63179e1a4401880c502aa3b26312864300b53b161de83a881473ab464280a30522318c1498bed009201dc15e8eb918a23a541388bcf1d92065c047871703220d041a983511872307c63a80ef03fe3b12764c2bd075a0ea41a98351075e307c63a815503fe3b2275cc0a31d5a321405780b305760b7c16a8c75192a07fc148829318c62fb4024808f032e3ae41d383af077a31447668ecf84e22f3a766cec9029a056c0aa8c05183e3b2e07881429d93032c74a805703b21a043128691048d3ae605780b31d5a321405182d5192a0a44631829317da012404782df18ea07fc15d834106a6307c1388bcf1d8e31440d481ad1d713b1e02b82450d22189432180c71d2a3b140aa800300b53b1602b81551d8704c4760c2451d7f19bc38886969d7330e407781c300ae30141388bcf02a200bc0638eb78262016c74ec66b1c371cc4321477f8d061ccc33240a38146266a31fc42f00d5028e0518ead190a01cc3bf878112f626bc13e863f075e3ae405780b705aa325474e898d877a314231fc3a706a63ab464283a7135e25ec051898d0c7e307c75b836b06c60da425689b112c620cc2f78e17062e386c39187370e353ab603d8eac9d7b01dc75dc03f01253ade75b8e9381ce03bc7494e4f80fa393a75cc36707593ade02a83a707520d0415d82df027231d475ac67103fe0914759c6350d313ac60f485348e0f1cd43834eaf8d3202ac31a86609d5b0b6c14440a39d2a31440518c390386307c1a98e9f877a0e9a051ce9518a2027c04c80790322069c0cb81a9180a2fb401a80850ca218a43558e9518a2029404c80a307520ebc1e082ef19293a560dd81bd1872307c45ac0791d5506060ff82448147029405180b3016e0b7c16a82db1d5a31d464a8c85197207fc28e8519099206041d38341048a1a5c318866f116a30e40ca80e701f203cc60f8c05026a054c65a48b5838606161a98c1e8303029404f8099075e3abc1778c390d5206ec3128c510d3a07a413f8185030222d24c6c98d074e0ebc38b8e9f016602dc15d82df05aa0b6c63a8c95190a015c0ff80731d2a026417786a90c4a1a7413f8ead197214647578c39030a06ec0c08c5103d222d2757c191032a07a407c8c51037a307a756c1cb038e307c61c8eab81f2065274ac3af1d3a31447508cb31c6632e474c8ea90182031c5f68bcf1d2a024a754c2ef1d4f02ac752c6a91d471cc432c4ea1819e0bbc35486250cb202ac2308e969d3b032c17786a90d5e189431886590d0e02ac74c8cb90a32147c0ee81971d3a064461c4e9f931a0eb274ec1970332066c6028bed1d37011c0474e9988ce3a5e7328cac8e2f02bc1d6463b8c761c5a74ac60f0bbe010c02285629d2738fc61c498d86a62632748c3f1098138fe03c8194931b0d4465a860f0c1a17842ef85d7183e157c2ae8cbb0ae2014474884db08f6399471b8519195a38fc65985c1077a0ea405780b305aa024c64a8bed0b66114c4c64e919326132c65c8e8f88f614724c4c5e10bae1034207847b09b51b0623d852e8c7f26644d08e65195a10e44c4420d8c7e1b02105c20b041a17aa737ce6f0d853a3618b8e8b8c0e3a261978e878e4a1ade39a86b68c731c9c31c86d907653a16082832e9d07186c3054e81840a00a2320c6410da939fe25a8127098539f632086d5076939ee1da83471cf31b5435fc7370d7d39de25a8e75823a130a739c315065d39c609783468e3f1c7c2ea4675820203fc2f5463d8c7a19d2737c7370e4539b60f485368ddb1cdc37646b99cd617aa187c7290d710bee18782fb017139ae01180250a950a1616d82849cd30b6414344a98c3a182a250c4a1016212a2733c4d709a2040a19bc33701ea04aa732c07d08ea0f5c2264e63964a39865968573165d397e1788e5d8d22396e39886a89cb30e1c30c4e57881a17e4205417581b205d40354e558e2219ba729c0b50051081610282070bd5394623a840a9c9f11dc2264e4d8c1617d42fb84109c9703640b781ee9c9317042e582d71c8f11fc05c4e4588e21452247c461091d390e7198e3c8de71cc437944a78a5611c42534e418e621b9271fc60d0a6d14b629686189c7b2f1427b8bca9c7707bc0f886230c3138e626d85f91c6d111e03e83d1088d38de237842b1c6b0f3c2064e338a5611c428c4e3188de10bc2064e2f81ba10c6218806a888f11b42234e2d88de10bc205422b847e08ac0144e2b8be213b43034e29871e1862713c3890c31389616e82889c4708241424e218c0a155470fc7250dfb1cd437e4e1d8ada383270dc53b0ba93866249849b0171385e2f784e70c0d063e080818e9c2b17c43034e13896e12e40144e1185d616e2707c31b072a0dfa706c20905b2097a14cc2eb0531) (q (ReplayFast.packedGroup 6 0x1ccc3284ea79d4e0bc279ec6310b8d3cee1a081809e6701dc7994f1f9e1232ba5b9cf0917d1202e1ef84c08fe3035c024808e8b3322d405183a305863bbc7328f090b323c7c6328c81184e31ec23580750fe2015c7848c81038e202c0558ea90cba0ebc31683a70d2a0d0412547f18176032c06780c7018230fc63e8bbf0fe22f72405cf09190213dc0e3807500ae22d4147880b015602ec06780c7018231f45df8bdd1e5210bc0b5480b851e01d402b865b0cba18a431686790dc61a541258247068200340088717075a062422080b3032e020c04a8bdc8b333c2445a80a307460b0c7778599101615f479c8c2516e631c279cc07300ae07fc7888f3585021a4c77ac7330d3d2dce0518eef07461664405857d0bbe175c27b857116e5202e0398f091cca22d46178c6b1952071c0ff846b1d8e02ec06580cf018e03046238ca5178a2f943f8c16f007e18fa2ccc0731e12399445a82c3051e0a44149880b0b6216bc1768599185e31ac65481c700ae3c442358eae8e1f3bd434a45998afa3ce42cc80571e6a1fc22ccc4690afa166431686951e2231ca2ccc70f0b313ce65f48c5f195e01dc0248f3381ae024a405cf09116a0b0c79984690afa164c387862d0d2a202c6388f3780ae3c42405c60f0c1a170c4058b7b1e223cd627b8c249e670a4c148828f00e63c2473288b505862f946178c6b18b632a402b8f11009211ac0e386930d2a18a431686790cba1c3c0558593019e09ec65280771cca22d461782c301ae11bc0478f07032e32a423581c70156061c06580eb188e3a6c5ff4f318092024a54bca9717453cbe6358bc51e22031c72f4f2d80fa1122795c6590e62193a794c077007e023a0b5c6111e4e01ac0b7816b03653c9e308803f008206da792c07d08da1122318c46d0c613c8e00282469e4319740554f1f85b60d4c1d64f1d83f20a321d1ceef01460e8c45a8f17185231dc7848c910bbe175c7328c8b0ae215f427b8b729e370b3478cc057048d3aae14780928c6301dc22443a39d5602ec04c83a301463bbc63382cd00ae304478b8c7703fe3c645e080c518823b3c7768c29048a03bc34b86310cde04c40a6815117f60ef40d681ee9e330e8c78b8eab017600fc03b8f158c22183c785c2711e152a5e13d8a969e170ac40494eab874601dc7778c6701463c5478b8c771dc202dc78c8eab1e153c660ff82cd00ae091c45a8c291e1e0b3402b86950c5a197405581c71e0e324278bc2db1dc13c560388073185231dc71f82db1e27008c1464f0b9e1e0b3402b80ab0cba18b434a8f0b06820eb416d8c771e2307fc1234f0b80ae09140c081f918ee0b6c1464eed86823a7a755c0771d563bb428bcecf18810e8e0518f0f1dde319c16680571db22f7c756806f18ee0e8c1d385171e2202ac1d680b3016e3aac6208f0b18223bb40e58eb9192207a428c4eab837606f46148eab18213c460ff82cd00ae1974786c62d0d2a091a28bc3a3074e2f7c05f83bd18810e8e77780a30bbe175c2b88f0d191a319c76c8ead18ee07fc16680570682091434b86310cde1a54316865d17be01bc78785e10bae145c05580bf017a31045e08e3307463244608827118ae0a5464784db0996264a787c4691c63399464543a397be01bc71980e1192211ac05580bd178211bc78783a3017200847184f0f916a184472581b7008210bc0ba45178a2e22d461481c7037632447198c409e1b319c76c8ead18ee07fc16680570682091434b86310cde1a54316865d17be01bc06184650156145c785c8b51852071c6488f0988f63c1e26b851c8a2f0d04633805718223bb40de81cb1c7e3ae46208c9101ce03cc28b8bfb099204d40a98c8e996316c42d78cb09e0b039c0778e3f184d3c0e7328c2e9e03016c00181309dff021417786511dfb1ccc3554efb80fa11b405c46b18d6202aa77cc7210cd93bde3368ef58e421972358c65f1caa04c231ac6350d613bce0388073184d3bc603b80929ddf0b7c1a883ac9ddb30a40e18c109dd7309c0e18c0e9d3701dc0d68e9a9dd31cc43354ee580aa00c406281551db7016c751c0ab1d46190a181c5af19050616388867c8147184430780a31db601dc0c2830305be3b7c1588ecd84120a3274ac3bb06a20e9a181c18518c631d40fd805701460a3c308860f060602640528e9518a20f0464a82b105b60eb41d48341075e3b9272ece5d05dd0c0e0518303192a0b5417e83a8860706146318c7503f63b6c03b80a3051e184430782e705620b6c14680231c7e30e403883031d8e032c7628c5086070b6c76d80770606117c05c4ec7857e015c0558ea90cba0ebc31683a70d2a0d041224e9383020ebc1a083a6830b3b6c0c2819700920c0c70dc0770121263670d8690830b06140a68edb1d8e31447678c391d9a0d041388bcf00a6028c1538c950546321415e898d0c4a19ac348818118ea0d7460f8e931dcf070c098498d830a053476d80a3054e32541388bcf018e014c7638c510c86016c01781771809061676683411db6028c1538c9504e22f3c06380531d8e31441518c85057a0c0c4c683a903de0b7c0d68c75180a060401786910c4a190c02d815103092636763898c9d9f06a475c4ecd9d8e3a7c6284ec79d9e3b6c05182a3190a3b8416f8c7503fe0a9c64a82bd1d8e0e9c1d78ecc9d8f3b6c05182a7192a0a8c64281ff057a) (ReplayFast.packedGroup 6 0x98436187370d6a0a3c1a0831b07060dec50c8c7904f20434634826304ce31641488c86821b0d041bd828f143231e4039810d05220a546438be104e62f0c06a88b5182601e40ca8ecf004a310c0de8ee508be02e422682d71e6332642348ca2943301e450c410d80f20a3c62c832d04e209b45e18c87021a2f841498c7904060a2a086c0c71ebe22d460981ab17fa03a40a88c1d1eb204321c1c341063a30ac1bdcf5b07590c76147837b063a0d0418d839510262b4c1c18c270516008c1048c2506860dcc0a18c068707204c1c9828f0cca0db4504838314330a2c0118e3e8707177c307838318a9271e0fc828a863b0dec1c9831c84c309841c9837b070a0c6c18ec9c7116a0c724e3c28f184e01ec14582890032080c05782d1184630a414b809317a90dee1bd8f611e6126d62ef860f0abe271c50c8a4d043226d24e3c36706c6271c10c8ac89e63177c3078a5d1e62308c1b18f5c9e63204c147826d06ce30a4569829307622f547988c209ec30dec1c9828f0c2218341ca881315a63d841368c2907960a4c5ea8f3181a63cc27b0c5df0c1e308c1b68f5d94120e0e10c855f17390dee1bd839307060e54569866506e6229c1b68a09116a01e42ef860f032a03cc7ae855f173a08645fa8c3a9ebb09dc1e38ecf1d262f7c14a8c568ccb085403c86110c1a09b41ba836d06e60f2c5d78a09114e064419681e90d7a2e3c36e872f1c550e0e45a8393063b178c2eb8a5d06be09645d2426187020e0c18e831b062e09e40d4c2611dc20a3c6158bc3116a304c3328be101a23ca40d581a917fa310c0a788b51826034479481a9188606f40d58bfd00aa04c4335866f0e621c443318697021a060401c8c6904ca3162332c295052631641378c8684c33d746158079116a304c3328c43032a3b3c0798be117fa02f40a882608ccb22d460980c502aa09867af805300b6190c32287310e661a44332818118d204345f08295052631641308c86821b01e40d58bfd021a065c0c841ab80f206aa7afc079005a00bc5f08bfd035703cc0d581929ebb3d6c1d489b586ce0db44da4ee19dc23d6e17182d506053a6e0698e9a9eb3199439986449eaf309c2be8c2e9c7b38f45db4f558b9616927a9c47301713d4615e82bf18c93d3e23389a89e9b03cc71f4bf597ea053c6054f479e8e3d2e1718ee09e8f0b9c1814f4586a6050a769c0ab1da61a7a7a1c7310d393a4e7498f4717b93d067328c7a9e5f0ebc1794f2380ae092a78bc7210d293c166078bf9177e3bae0a881309d8f031c0608bb09d270a5c1498c5498c31a14323c7210c8d307602b8f4495a305540ec4a9788d226a21d1c05501563bdc09c43039dde0c0c1d189a99cca31aa312c6a905e5166606780aa8747015c181859901460e8c1618eef0c1e18342ef85d71e0a189413885c30ae2399460a8bc5195616bc4528155188e3b1416d8c7b152e3cba4d3c7370d85189618183a31dde028c308860f0c1a177c2eb85c30ae218946308f170b5e0ac462a8a971351189630782750c22189478b82b1134e16bc64182911351269e03e89a705220a5c5ee80d11d7518960fd8057058618443078cab15a2091c4d485af0d220ac431282db0d523b1417880cb188d2e8e0ac8ca695a30a3c1488ead18f518a606580c717710c0e1d18eef01460c0c2be8ba3019618a41de8eea8c532e8c7a0830303fe028c2be805700ea0e8c161860f0c1a0e9c1a081810d2618a434f828105d20bb42e18ad09747028c181857d183a3d04234807507460b0c7778ec7037a3a4c77583bd0c1e18342ef85d70b8615c456782eb17453a4e0ff805705021a7434f86250c521aa43498e9305dd3c161b98369074d3bae307860d0bbe175c2e185711e86313a763c057058618b6055865d0c5a1a547884ebd9d0e1812181cc1d1e82015c051846900ea0e8c1618ec71d5a3af41818c3f037a02ac32e862d0d2a3bac5df827118aa07ec1234eeb80ae06f4055865d0c5a1a5432c86250c860554791805a8607028c1d1859900ea11a47a08c1d1d8e3af41818ead1e0a015c1618eef0c1e18342ef85d71d8a0ef405780b7074e0d041b481ef032e3bac76781a717ba2fe414b8c5504e2170c2b88c83177e16bc0a888a49dd701d47758c270156196c32e86290c5a19e43368189027213dc264851d19013af675680bb018e03045df8ebd17b90c0e7568303037a3bac7a58c3e8607015c16183031d4d3d2e7568e3f01e62fe475c819700ae0b0c1de8ecf074e2f741a08035010a193c312869104953b1e60e8f4100ae028c23480750b320e8c16186110c1e0a3c76c8ec7056209c46418bbf0b5e031c75381bd1dd63b3c61f4ec79db201dc1478c1d1e82028c234807507463bbc307860d0bbe175c16d828d1d8a008c0fc8e3f1e963b1c06585c30ae2313c2d78b75174610e45964f4b837a070c6104c1d9e82028c23480750b320e8c7778c1d181e01ec16d8289051a3b14147802303f2302471f80cb180e06ec7634c1d8afa30727a4c69f1dfa0bc260ec60f0c1a177c2eb85c30ae23d0c60e4f4785222f620bac04102e93d16017805a9e83028c77783a30b323d04632857d1e893a2674486049e8b183c30685df0bae170c2b88c731e8716bc5d14f41981a01542348075058601ec16d8289051a0a3c0118e3f184a070c7628c3d01963a9c2d78c729e7f))) (q (q (ReplayFast.packedGroup 6 0x9c23c844c8c6332045ee8c7d09ee18c463d4fc598ee16ec63e4fc3982630547e0cfa708893efe60d84f718293ef660f846918293eee7dd82c705923ddc6514fbb9e3a31e47bb8f729f733d042348c849f673dcc7d94fb7993e399427b8c989f6b3d0427b8c809f6731e41648ca29f6302ac32c87310c86017a7d7c05302aa04ca7d6c10d1eae30e2222c57d08893eae27b893a9ee70b1c7b94fa98afa3e927d3c2c706fa003c008818d087e0a0a7d2c4f515053e8e2c78ad2941305545044fa18cb202aa4b8c3b106fa25c27cfcf79058231e27cecef30c5a309a781c4671e053a9605583b11d4a0bca7cdc4671f33399464c4f979f2e0b341678c689f2f31d41658ca29f2b39946544f9387622b027c8c4f716f13e3e2be8a829d5f3abc1234f6d88d23db27b5cf6b01553e362be8c789f171634181471d8e6a1c742ea4f89948a3e1e1ca8a889f03014c7c04f8586fa0e7a751c6470d59018e75180629f07014c0314f818062016a7bfc155018a0afc75b4f7d990a0a746314f7b80a63b6a7bcc2c7057a321a764c0531d913dde2b685a8835700b40178bdb03562fda7bac0530066107c02e4f73859e32127b8c3b105e53dbe29284909d6f014c78086f90d32091400680051d6d3c06029864b0ce23c0274cc46b1d311c3e387824a9edb39946234f6b8cbe1b3e38886ce9d933b2432c4f6988ce02aa7b3cc8706863042352c66104fe1be43524f6585ae16a27b1cf6318710a76101829c9ec70df46424f6185a2319214fc077053e0a227aecf2b01553d6e32d80aa9dab0df40558ed5030d390605584911c8219627acc2d70b813cd663b837d190d3c7603d8810853b01ec14e828a9dcb31840ec46d58e4e1b52770c053017a021402e86470ca53b3607781309cfb0df413f4e5b80e609fa625c779015529362cd860d0c1e293254cce3f01e606e252dc15f02b22fba526c46f0b811b1639a86c49413014c06281bd03b204c477c868492d709e436c481184120b6414646338df218ca3bcc7110cbd1c9e3938c0902c22ed2393c15902ae2ee236acc19189605545e446c38b76169234ecef90d41199673e86c284f31ca439342438cc202aa0c8cc2b116a304a0b5c317065d043608682791dc205ac45a82431826199462181bd00aa321c3bc8611032a0644011802501e606e44088c790daa25ac651869d08be11a42268c988d3b0af403980cb0d3925ae23e860d0c1e02e42d280d70b951b566438c79057a1de405b844d19321b541708f3918d11b566438c79057a01cc06586d51945204645a8c13037a032c02a828d016e0aec16e84491946326403a86d588d21a7675385af194119963bc8243116a304c02a8c87032a06447678023004a03cc0cb8be117fa01bc0608035010a194432787330e62196c355869d0cca0a3405b82bb05ba11341788ca3193216c42348c9b015638cc0e58c9e8ccb2f840378c8718f20af414081ff03fa31a41318c5884ab321c308860d075e0f2c0ca81911d9e008c079819717c22ff403780c1006a021432887330d560bbc15d82bd051a31e2121c8b50ef218442ef85d70c1a183c36a8255135e090c1e5836d032a3b3c01182b505720a3413182dd0ae22a545048a5d062e199212ac7790c22178c2eb860f06be095476688108dab1de430885e30bae183c4d7881306be095476686d482d73b84615896b02d6204e1d78641153505ae0868ee1185626bc13c8c2905821844307816b184e3bcc40982b1184a09c40ff8bb70502031c4d6c69d1cb60bba0b5cee1185625ac121837302d6178416c8c2514ba0d0c603814301e2130a4b5c16b04f230a47708c2b058204341a08255184a0d8c4b58277135a2a6a4dac5b1153126b62f08a09062e0e1436187370d6a26ae1978105098525ae02b8c271de607fc79a818082d709e4086896b02d630924b5c7791d9a204e308860f10231b544d742438c8229a20b5c10d04f21de4121816b06ce0dcc40847798c22183c03d8077056a1de2408ca5d04f230a47708c2b058204341a18c070286008c1468f39184d05ae54d89ab18423b844b58c2504f230a4615810d0c820da440880bb018e033c06081ef03ee2edc6188bd502d601dc70c48118c820d0402b82c1136a0e5c40989ad0d321a4437c87310cc21aa417885ab149a20440554a4d88be02e42d280e11872119461849ad80ae26b24dac0570f7e0bbc35687210d2a26b60c082451e3a309a4d5cee104f230a461583b115a525ae6128c2b0bc6175c603835f0686190450946d584c60ac213cc10d04f20eec0868279063b3d6c1d44279863a09e461589af06020bf43208bad0bbe183c136836b186e157c5d78573173909e618e85e30bae22d4133835f04f2190417e89ae8c8329741ca8ad284f3177c136860f0abe22d42f185d704ce0d7c3068ca104f219044b58a4d060229642b9860b14b5190618e82e7063619041c042798bbe09b4307855f0daa099c2eb898106020bd413c8ace8c830ecc32086c28dab0bf41ba830b135626842b989ac863b25dc18082f50bbe175c1338a9504f315c423e85a4821b043454d42619d0e0cb20d4c1e907950436770810d063a098436187370daa06a4643826d18b20ecc4da41a9821a0c7461588b518260a3c50c8c7904f2098436187370d6a0a441498be103562ff407481a907070c5c196410d863a) (ReplayFast.packedGroup 6 0x10dc6388a890ffa14341be852518ca30f4168848381be02e221bce6500e2071402980ab00c610dc78f8eef0cbe1c4437a865b0e661b8c0e2806300e2120a78fc071038a014c74ac0111d5d10de03184371dde399432f87110dea196c39986e3038a018c0388f7d1d2a14342908c7f05a23f441838441090e2e02003c06305ae169473285ab060e001c78f8eef18c93c7e0e2806300e2014c16580ab0cb61ccc3718c73084a32ac641844108a60df45f587a901aa02e2639c05301561964398864300be00147574007838a01c40298007001e3c7c6388c73084a31947bb82c701550c1e03d8289060e02e27bbc06300e2014c32c865b0e621ccc32186e50cf201742488f6f0312053428f8c3d032e037c0f84f1f80220714038805305963aba279c06300e2014c05a80b708be13cc64f81c71cca11f464c8f97014602ac32c865b0e621ccc32786e318de001c78f8c790afa11442214f1f853e0a245f0828f08a60222637c445088231e4229829f17c113ce22f806300e2014c0e2847d1f2e02ac32d865f0e661c4437186f51cca13cc63784831ddf0df454444839d2a14342418b169d2b32a46408441053e114c5f44c6f80a6018c23e845f00e207147cb80ab0cbe1c4437a8c6f0cba1c8434a8011048d31be0e2845f18e214342908c6e89e7018c577840116f110de32c87310c863fe2031c4f3086e018c06280c70192401476f900280c7018c7778e9500c63c7478f8437190e39947f18f9f1e62404274ac0631d2a3c7c03182d31eee3cb421b8f311f75018e0318fb920263e2a80bc68103bd40560778faea0273b7c7dcc0630b1a10dc80b8f519cca3cc2031c4370146018c7a5cf4b0145018e27984371e3e147428c80631f72147c264807100b231a464d8c87193a40147328f091fae38cc7a88727037632646098c79202210f407781ff1f5e19ac33787310e221a0435181db03060a0a7dcc60d05ae3ee42d285bb0a6d018e78f843700c63f8c051846520263bbc64382c32021404e78f84f30a32018c240860d05a6404c21b8f1f00c63f8c05184651f773eec8084063890213cc78f843700c6028c2329017202a0c0a80bcf972021405628c860d20270f0429b501189e63c7c28e84c9086e01c4029900f9e12304c64e80ef038605647aac0ab1dee04ca031c4811e3e10dc279860d0c1e402c03182bb1ea9018e27984371e3e402c240900d00c639942308c98a01b183430782e31ea9018e279843700e2014c7848c13193a070c0ac842300c5402e24085190a3a183416b8e651fe216a429b807708060f045f08ca11932114c21287c2a00b326c7198c429f7338cc1e08c9a889b01f42264f1f88f613ca21bc4f30bc6175c1c984370176031406380bd0192400c7dc837d200a01dc23d90071e5a3c7c7198c47187a3c247ff835f18123144804c3430afa284a78fc3930a0e178c2eb8ca51e3e3ff4636835f06863ffc509857d1965401e16980b8a00b2f9c7198bd6a00731047198c8c9f7311247198c3f053e2f5a224cbe7053e31f221bc4f3089210da5d1c60d0c1e12042328e9714ef0b847aa44379f720df40e284f300e2014c5d1845f0a3a1464264851f086e3c2460a8ca701de0564099866b0cda1cc439086810cf6061c53b8fe3195a11946528e33188e077c0cd83b117ca322c03b82d31fe129de60a82c71fba31aa21bcfb917460df421b843d14ed40061d88a689fff0b5c7f84ba39f720b1c0e284f300e2014c055865d0e4219b427a8f0908f6305428e80ef09922e8c0994ffb88f6147426480531ff603bc099815919693ff678f8c169ff73c2460f4fd5838a01c47ea4ff980a6001c02f4fe78a3e12427f2c47108fe32ca7dcc4f31f72112603e847708913ee60e284f31fc23f9c7f2846508d23ee47848ca500f620447de8e33152e0d0c6238f7f19160b447f84fe59fce0b3c0e284f300e2014c055865d0e4219b47f28f1d1e1211ec607851d01de1324099815918fd3f967f382cf00e2071402980ab0cba1c8433684f31fee13d4784847b1fca30527fbc0531e1211ec606851d01de1324099815918dd3fd60298f67191e30440ac81369fe702dc14681f91d5d3fc6306847b0a3202e40718fef81be14da7f6c0531d5d3fae1678071038a3194784847b1fca303a7f4c4710a393f9e2798fe10726178c2eb8c85195a01ec4088c751fce118421e8f0919660d7c60f8e33102603bc1a18c511426060c5044fe7990a01ec4088c7507263e5c0e280711e1211ec60f8fe58a3a03bc1a184c907453df632e87210d2a19643988643190a01ec4088c7507263e5c0298f7d05a207ec7c0828d048a053401183410686050c60f4fe188fe3f847f1c2e11eed3f8623f81c51f8a3f6c7848fd718ca31fc6078fdf82b23f761a18eb69fb70b041658c669fb311fc28e84c9038a01c47848fd718ca3f546074fd78c1a183c16e85a51f92172a7e2c47f0a3a132428c81c500e2183417382d70b4a16ec784853701be02e403d8c7b18ca3f1460782cb08c23f560778343074513ce73284f28c5b014c316429f85a20a7a7e9c3410759328e03e846d01c602e2051c0a319453f46029807b10220a3463581f9059a3aba279c4f309ea32a27e7c0c7017a2f7a7e6c6e509193f2e29287aa92e30a4c4b84fc98c22183c03d8289051a02e410180d705713f1e03d82dd051a)) (q (ReplayFast.packedGroup 6 0xbba316c487150a001c0388a971ef22dec3f8862d18d11fc603880530156196c399869f0cf226a4031837d0f5206340c5800d032e09fc147829305223fb43f84b7b890e2a140388007152e3de43168c6c952f11f40038a971fae31e254bc487150a11f44d4800705823f5c7e18c83084e31fa542c1c5037640142dd47f197b61fc462949a9800e26a418189a9138f0e4c2c68f4a9353001c031807100a6321c0e28fc5192a0b3c055865b0e6619e434f86e31c62198478e8fc118ed198603184f38bbe175c2b88b78890f001c03185e30bae1204243845f08ca118421b8e97174640347328f09193231ac7f0835f182a12261be83431421121e00389a906061204003860d0c1e26a42e38063090e12244d486611e3a3ecc038805300c61204003860d0c1e171c2438b7b038a02ac32d87330dc61a7c33c86590e62190c0bf84f28cc32a1478389a91f2e121c24080070c1a183c2e3806300e2014c33080a318d22dec2d8807b1d4e1c3e757828f138d19864d484870902001c306860f0b8e018c244866100f626a47cb807100a602ac32c87310c86121c63a870f00be108c65a470f80e2014c055865b0e6619e4031802b0006001401681890e1e2fb40cb828f012d19864d48f970cc2121a542c4870902001c306860f1352171c0318a851e3a3ecc5bd81c5152d2dee0518c790b6239947de4a9780e2014c055865f0e221bd478e89a900c611ec54b8f60950b11ec2dd806313521204003860d0c1e171c2438e651f2e02dc05a807100a62a140518c990b622dec753857d051e0a2463c4a8580c626a424080070c1a183c2e380b7016a1984146828903f20a3c387848918e91c3e038805301561974390869500c63aa47c382448cc301c402980ab0cb61ccc371869f0cf2196439886430902001c306860f1352171c031817f091213ce74b8c851ec63e9c3878a85090a1102244c5b11701121e00389a900c601c40298c87192a3eec0e28e65059e01ec4088c8b0156319c32e87210cda3f4424484871921122628e84d709923fd2243c1c500e2014c16780ab0cc21be4389865f0e221bd432d87330dc61964398864300c614342cb8489090e13ca7e8c00700f6204463382cf038a01c40298ff2935312044d4800708fa40324d4c481000e26a423e8a76935311f44d48f07838a070c2dd8f07182526a67e2847d000e01c44d48c691fae0afc3168c7893531204003860d0c1e172c03880531f8a0b04055865b0e661b8c33c86590e62190c0318fd106fa1c3c0c68a85001e00342428fed088226a27e8c47d0b4a0b747e1842519053f160038071190e071423e8fd71fc631dc6338fdb0c5929de306860f14ed3f0e0388c7318c93ef664c857d16f51c3e031807100a61c3a7ddcf3515113eae0cb80909f1f3bbc6434f8d98fa038c3fe80b89f1702ac7c5865a9efb14dc28c4f61990232e4732837d1f1e32a278fc4530f992a5e78e8a890a1a0df42908c7e8e1f0634001805e8b7707140e38c9e800f099c76f800688871c3c055421d858a0602003c007043a326c221845f0d163d42221c007043a326c03880530886327c802847103761a2c28e8f97099202ac32e8f090e42304c33690148887001c10e8c9b01c6018c0388053038e16ec3458f97014602ac32d87330cf21b8c7328c990d8602e41688c790afa1114221800f0a060622361c07b1f1a1fca345c2d70d8516ee003821d08de326a10ec00700c6178c2eb81c5043a117c2dd85191e3e147c7328f0906be3ef47c4868b152e1c9e1a18a448d1701646598ffb196a38cc335872718a21cc480b45bb8b763a6465c84691f2916ee22f82d70b4a39942dd8caf08ce329210ec1c500c601c4029821d1e3e3e5c055865d0e4219b47fb821d000e11ec0e2807100a6018c78f8f970156196439886810a32147c28e84c90a0e01642f185d71faa3ff47198f0906be302436a8f8903bd08760038063043a1a2c63680e315121ff405c837d1ec11a2e0e2807100a6001c10e868b1f2e02ac32f87110dea018c7be8eef1cca07140388fbb1f563d041688fd09f7732bc6408fb981c63dda7d5c1c500c614443fe850d1f5602e416880630bae183463f860b09be2e0a7d5c17f0c22038c06a80df089231240da819b1f553df60e2807100a602ac32d87330dc61a7c33c806319663df474b80e306fa07fc7d384410f52062c13f8083032e0a3c04a8bec8d170b5c2d285bb060e31b463e82cb0c5908760e2800700c601c402980b5016e11f47cb80ab0cb21cc432786430d1611bc544837d18fa112414e828d051200b462e8019004607e41478f81043a02140a6832b0216065c0958c0098df0df47d3818b0a061102003c00718de3ee422f846508c2402c74b4fb998de001c038805308f6147480584c91f2e403a7c5c7330dc531be003806318de11942308f1f1d2d31be0e280070902018c03880530c1a31bc28e851909923c7c7cb80ab0cb6197439987210cf21a7c371866d1ff63fdc7328f091faa3f0c29b8feb01be3dde03d82d101713c7e16b8e651fe23f1474ac37d0f5131be23d800689e73fe4220400780c601c402984f3086e001c64f8c69038e399464c8f1f1f2e028c055865b0e661b8c74a8c6e9e3f0b5c2d28307194231e421282c518e510de23184611f29001e0e284f300c601c402980071f2e02ac32f87110dea) (ReplayFast.packedGroup 6 0x3ae4224819501e6204416e80e71fb6014c28b8f1100e607fc34c8fed0df2192c3388437182a0d0c09c44378bc6175c1af818b000e0434308860d08c210f421b8a851c660f2a330c18b08fa300403c88b51d7211240ca80f310220b747ed80530cc231940d58c0d17ee31c403981511e9e3b6a330c18b08fa300403c88b51d7211240ca80f310220b747ed85170cc207fc03980531fda3c4423386991836300c37c834302a23c02408c60d0c1e169405c85cb0c22204228bcbf90a2e303a600cfdb000e30a46178c25018e300428e84d7180e30cc0e48fde9803001c7eb8c2703fe01d461480c700c630d47818fec9023038406b81b88cc731ac330cc1517fe145e1a181511d6d112606280c70a2e3f3a222cf791f3e31da21bc81118da305c60081511839062e003810d086e062c05184450afa3e62222c18b08920b4463c418b886e062c2228f1d05a619847968ec4888b399421b8f970316001c08680531dee01e445a8eb9032a19840cb80e701e60b44222851d0992123c75a857d18d630545ff8343005e054409a866b0e62198c0874eb5916a31ec60781c91e09123e0298c1f190a31d40e483431d6a3baa222c2d100f2065407980e7116a001c0298063091e3c147a0844518d53c1603c819501e6039c45a8007021a014c03a84690afa31945fc8c0f02a20d0c098866f0e22197c05580c5017a30fc7678bdc891f001c0318079032a03cc07388b500a6321465c8eeb00e63a6433787110cbe123c0554ef79d8a01ec168828905ff0bfc05c448f818a02f424746618c221982762c0071f59062e13380071d8a3bdc03180b7016a10dc7cb8f05116a065401180e701e60a34732818b08de2042782c46f18613bde05b80b5000e04342388fe508ee30c465281950afa008c1468c7c9d8b099c003847b00c610dc7cb80c9016e02d476288b5032a008c07380f3051a39940c5c45f000e0434029818b00e602ac32e87210cda3bac2be8c6b182a2a5c5ff4eeb80a6307c6028a9718e9062e22f80b7016a014c02c818b18ca303c03a834301563bdc7824ec58192117c05b80b5000e04340298c391cca3d5c617829d053e0a2403a8c2317aa0a3c055803108a63cac0444ec38392307c60a8c8f8afa303a54bc3431dd5111660a844517fd123e6288ecf17d911160ff834302a23b0a21bc0070c220b5c247848705ae001c308847d152e11f422282d7000e32d46478ec51fe210da647c2d7191e1692762c2d708fa169422284871022001c02985e30bae3fc418382fb00c62a141af88b5184a0b2c7ce4cb580f201dc03e8bd51e3e30ba647c30d200d320e1658c64888b0b5c0038611088a123e61580791d720654079847d091d111624382d7000e184423e8445152f30c4330c0791d720654079848f8cc202e2222c47d1fc6001c0868e65088a01e461784390fbd1116243881108fa399416b85a5088a0b1c039800700a63ffc05c8063086e037c05586590e621b942478c6b19561094639448f8b56121c4088007021a10e4247848d084a32dc2928c4e9023001c06280bd019231245f38ecf18611b0e017868b82a2016a222c487000e18442228f1d184e01e475c819501e611f4803866181aa037c0dc448788e61a2a224c007185631e403c809a888b111416b800708fa16941838f4118fa309c6328c8300ea118403c82cb084a3fc40318c72888b02f406484488317001c6178c7b01373c4c0ca40638392073460d88b51869001e00380c5018e018c04d8c4106060b8c762409b9dbe018e00380c700c6026c7c782670889026e0318b79000e031c0c5809b1f9e01dc63b8811152d062e0318007018e02f4064818b088a3c74169846f1f19111604d86608317323464d8eef0891026e00380c9018e02ec031848708e61a2c2228fcf190e01dc1be80b905c2319c04d8a8514223d9c1b9884b028603c4647815f17f5026e24384730d16001c06480c7088a321c1be806301763f3c03b80b905c2319c0628c410132026c03880530bc6175c1a0835f03020d9c0b8818b0d31121e00380c9017a031c05d8c8d17ce0b5c03b800f88fa02e2003c007001e0c0c4e3800f80c61b0c777800e81530ec4533400f801e3d44007845f1fc61b0c00780a70152117c2438053196a3e6c6348c9f0a3a401426b84c9182603bc7d7866f0e221a5c7884f07950a38c6784835e996b1b0c1be80631511062e37c81ef0cfe065c0c54c5d852625d2542cf8915811b0e007800700c6184430686c31d3226a45428b7b08d23e5471983cb1eda39947c98c9896f7184430680a3197238cc1e58f9318a12a160078487196611a47328ca493533c3c64a46c3801e001c3168c791e8210d42338fe1190118b622f8fd6888b323463b801185ba3f22007c007001e0c0c4e3800f9352121c003806300e2014c542862d1e3a3e7c055865b0e6619e434f86e316f631747778c9b0146399464c86c30afa1114007801103120a040cb828f05262f8406b809498bb2dec4d480070c5a3c74031860d0c1e32142e18c8318a716bc5c04b7b890e2a1403880531352001c3168f1d1f3e02ac32d87330d3e19e46298c5d16f6326a62ec487000e018c038837d0f5206340c5800d01d6065c13f828f05260a445bd8c0117ce317453b804d0162023a629cf1d18fa2dee2398fe2952f177c2eb85708c5b18b433047f1851e)))) (q (q (q (ReplayFast.packedGroup 6 0xa445d88bbb00ee01240448e9b01a62ecc04780eb032e061a044c37d0c1a0224183c47f1ef90a7e0038bbd176a38f4393424b89ee3bba0c5cbe9189a32bc0cd845311c502263068535000e38f45e58bc71772149453e40818102001c1254081831601c4183808100f60b44144828f053e0a740e2866f04e6001c0448bc48cdf038c335c46f017102260038bcf08d22ef402b80888c8b038c28bc47101710c1e040847d05a20c1c2d24089800e2ef45e38bbb17620b2c01b845301863d7404440818102145c5f88c2a8a2f07140e185bb08933c2460940819de6001c22486451f5a19ac04385e30bae0d7c1be808118d630541a18a1681030df42f185d706be111442b80db010213d454185170afa0d0c63a408186fa1e4c3ca8a11142610f427b85170afa10fc0778c75197211ec0ff851d09923f5409c866f0cda1c44390862f0d4619ec009827f030e00ac040828f032e023c5f64857800e2ef45da9009179d19ae3228fad0bc6175c224835f088a001c5df8c7918ca303c02b80ef068619ac23d851d099204e433787110d2e09bc62a81fb048919ae7da8a448c8b178c2eb844906be001c16b84870cd604346158c2f176e30946038c3101b60d0c23e80b90c8a32d2335c48705ae1124306866b08fa16a442b8ff10a32147403b84030a6e073c4e38c99200a32845f08c9d08a610843e149c786fa1eca42bc48705ae178c2eb835f0912036c05c807710ae32647db8c9b1e3e2f8242bc37d0f2a1ea43d787a51f7e10e41a18c6a8913178c2eb835f000e2ef45da8bc31c7a1222335c2d70bc6175c1af8007177e31e463d8c65181e036c1a1847d01721e7c3cc864588721e5a224c4490c8a19ac7d646e386fa3ea2361c2f701711a2e17c80b88cd709cc334c00717862f145e7837d0afa2a0c7848e3c8c8b112400382d70c8a037c23e80b91e1209cc5db80071c7a3a545e146638dc61a7c33c84f7000e31bc5e14645890e0b5c003860d0c8a04346178bb71862308406d847d01723c2465a8535186a10e429287ce8c8b121c22484451de611f4784864518e232a46268caf00ae07fc2308661819a3aba322c4870c1a3c2429a82d7000e191471e8fb709ee036c1be8ca5188e3f2c05c4645890e1834784853505ae001c322837d1786326c62180db0a4a1fa405c4645890e0b5c00387a914fa02e406d8bc90a422f1a288c007177203345e3448f8cbe1c4437a848f1e123202247c007177e05bc63d8c8508d2309c27b850d0a22224c2708c7e8893001c1398bbe888b111416382c518d111166418c78849709cc5db41ab84fe00340ff818d18d613dc638418b800e021e1398bc2805f11fc53b4007805e001c0438302813f1c443344087938e001a017cedf000f001c0178c2b00f20654012808708963262043c007005e06446158079032a03cc5fe8151031611247af810d00ea021c6348f1d18f211142be80a3013e3dec0e581bd193e310c23f8e3314ed027e22f8fe2810f01d4003802f032230ac03c819501e62ff40a88eb9032e062c2248f5f183a19143998651013e072c0de8c9f188640147678be108a6021a04fc18b005e321c0038191185601e40ca80f317fa05442248c1d0c861cc43358659057e01d40738053015604cc22f84670992147464f402f9cca001c086809f03563c7476288b51d86027c0d58f1d1d8a01e40ca80f30316112445a8007021a10dc7b9805300b21844306824b1d2e30545ff8c7b005e05440398ec90156117c5d18e99194a32a471983cb1eda0ec40be885c8497027c0d58f1d1d8a01e40ca80f30316112445a8007021a10dc7b9805300b2184430680750a2e092c055846708d210f42308c05197232cc0a88e33079631440be83b110ad092e003810d1e3a145c02986590e62190c125857d0d862fe2125c6590e62190c02986c3180906ae04f818b000e18343078f970cc201e445a8eb9032a03cc0d581c9037e018c6088c1f182a302423d85191c663b3c0f185c7182e2f4c60c85b108a6296c43b41ab8316027c7cb866100f206540798449116a198c04f8f970316198445a85e30bae0d7c003810d091e06ac4d4846708d210f42308b7b196506ae50c807500f2065407980e7089222d402980ab0cb2197439887210c8619b454b824b035630343458bf6849701d402980ab0cba1c8434a86590e62193c1478007021a3aa47c48eaf049610e400281fb0686022460582a317a52a5e0298c1117f62a5c633448f80f2065407980e7116a3c142474661800e30e47628c29185e309403a84690cc22fc60e4806310233c246034661818e001c02980ab0cb2197432f87310e421c4432186950dea198460383430885198606380070cc203c45f88c1d02be30ca330c07b000e014c3308f8100b6308c0158033040600a41e78c2c8cc3001c7848c3500a605340a1814506821324122850f18660014275805e8a2f323c60f4437991631dc2be8c94813f11f47f1847d0316001c6008079116a3ae40ca819701e6204416e8437013e07240e681bf00c630445f78c0f181200bc7678e3318322f4c7fe8a5b0526108c7704437831611f46008079116a3ae4224819501e6204416e80e71fb6014c330851d0992145c6328c0d17ee31ac0398151026619ac33787310e22190c32f84370155300e24c85ca8a2f11f4330851d0992062c6008079116a) (ReplayFast.packedGroup 6 0x30447b380ef1d8204e20c5c07b03f207ec14582a318ad061e02b8c4100f602dc238828d191a07e433040c397be02fc06180b70a3a13247ea8f091821030e03d86110c1e3b7414440a99fb6071403885e30bae13dc5428ac106be05cc44981d703aa143405587790de9024e306861101020f2c04482e5086e024c05480c300ee034423d80b881870204044860d0c220f2c21b81b501860df430782b509ea0c1a061cfdb18ca30fc5ee80570762066c48084f911f102a60038bcf177e2ee42be837d2001024e04080890c1a18441e58437012602a4061837d0496061c0c5424b818602a47ed8793049631c221bc4371e6a3e92044c0810c22183c044807b05ba0a24146820305721224069800e8913022416e807b05120a3c0408fdb038a01c42448c6b1916311c02b83b1019618b4754448981020224307861100f60b74144828d04060ae41478fdb038a01c4003862d091211fc05c80d10c622f02244cfdb038a01c4244863101a2003a318c007177a2ee4314805707623aa2244c0070c1a2f046208c9101a213dc05c84730a6a32342928b6884ff020413f86a5091219e4471427f8c22183c15a85e30bae0d7c0038bbf18ee31946408c0f09ee0d0c42b8966831731c427b8630812718343088081079631940c3818a8113020400386110c1e02245e28c7b06fa05bc049827e8c7f036431f464f819e118c055427f98f6322c308860f056a2f94149897a82df31ec1be8c8b0c2218341e58c47076229aa044c0810c22183c044816f1c66038432786790d4a01dc52d827e8cc700fc070817b0c7d09fe0708e3301023f6c0e28071000e2ef42448e3d1796015c0ff84670cc605c439986930d9609fc79d8a8484ff01dc1be81c500e20ebc7c283410286005c073818d0cfa1c443518eab04fd1a961be80811fb6071403886110c1e0ad440989c7052603044ba876712ee13dc21e8c71015607fc3524813800e38f462e8bb08cf30df40708e33000e18443078bc1192213dc3d482710562315c4ba82951d762f7a327c0e11c663f6c0e280070c22183c5df8c7718ca320402b846709ee193c03b8a5a8c9f001c5df817b1c663204070807117ba030405586590cb6197c39887330e22193c33c86f5102607c428f850b18fe13242658c0f028a00947164813818201c40cb818904e2000c749808482df0204308860d079605bc6328c67187a19061be897082df18343088081079602242398fdb0c1e015c0c3851d099219041be88af14ce285c509881314d2261c174816f12f5204e2f185d7087a204a534cfd51e123022533c007177225c61d88a6912e2299a457c0810112061c7ed860d0c220f2c23985190a3e22bc06b8077000e183c5e08a5b807e3c2a409ca691e120d7c409464188e6146428f860d0c220f2c7ed8c77187e0ec40658a170c82261a50bc5e30bae3c1a320c1c500e2178c2eb818303ba1a1c388865f015610f47188640915f015c0e280710c22183c15a81b512020df40ff88af060e285c5eb8293018225dc13f843d1da5285e1be830714270ec44c3ca6912e310e453148af86fa001c5e08c4117be066c457829504e2315a480c1c500e231dc5ee8c3f033603041d881dd120223e4343843d189506ae32f80aa830f015c306861101020f2c7ed81c500e202a4061818706fa25c431884f7189a0ec40658a69087a02ac32d87330cf21a7c0d5829104e2317a318c03f0c1a18441e585e30bbe175c3078a8514ce0d7c1d881731c5e09c42b18c45187618c46274971807e178c2ef85d70c1e324427b8a8506be05cc71782711912158c62b8c930c63154453f418780fe183430883cb090231dc61f86311f25030e308860f056a06d4061837d030e0c1c27b8c4d12e22fa2183ca6712ea0ec41498bd6830f31045ef8c91033613dc47340c398ee2f7461f8c8103360ec427b88f88153001c5df8bc1177238f41be80a881130204308860f0112030c632837d030e0c1c049c16f01250c1e6338c6518da184430782b517b6114c1498972830f030c632837d0102319c308860d079630f41d88a6709ee0c1c63840c3810202240c38a11130e030a2ccc4610b31024e01f807701b2024a0b7c2710561030e23f851d0992146428f85071fb6184430782b514260df40618c8d17ce0a4c4bb8975087225ca061c46101862f7c0678fd516e62f4a061c46106fa036402b81c500e2030c22980ab1faa25cc32c8293052a1cc46088c570dca05bc021848b082601aa509cfdb18ee2f7463e80c108c23f62508c8e3130f00fc03b80d91e29238e308860f056a238c1be89c7130e3234657829309ee25d24e3c6110c1e0ad45ef8be909ee215c4ba498788a625cc538829309ee3242471c6110c1e0ad463b8bdd190231f427b8453130e215e1388e92830f02040448fdb0c2218341e58187060e1e4e02b81c500e2062c1be81ff0f26196c399869f04fe0a3c39347938f2632346248caf01963da23c9c4610156033c0668c408e4f00fc0688ef08317183429a8c77187e320463e83b109ee149455e41878c1a184404083cb036a0c1c308860f056a183429a818706fa062c27b88e714e229f453389750106074c5eb41878c1a14d463b8bdd187e320463e84530762149455540899fb607140388007177a2f1c5df8bc100ae033c230837d03fe02ac32d87330cf21a7c13f828f0526)) (q (ReplayFast.packedGroup 6 0x2f1c2888461015619743908695049a07e40ff828d177d00460038011005e09ac5db402f8022001c040801104d602a41be809300c6004478e813b005e098c0038bc10c22183c5dd82b10315061e1aa8142805f001c71e8e43005d04ee0038bc1178a18343078bcf05ca38cc2e381868153004478e800704d62efa049c2670021018e0318011000e02061358bc280c7183430880630796004478e80811916311c63d83b10151022609d810281030044031860d0c220f2c1358f1d000e2efc5e086411771018e008800701120044003808100c600441348f1d000e2f3c3718bbe80c7018c008408984d22f0a040c2691789018e23e8fe2802318343078081002230bc614809300c638cc61880891872171c2d885df0bae15c45d44089985238cc6188c2500ae01d46158fdb0112092c14f8598849738cc61880cf08c2001c5db86590e621b94125408988fe14646148e331862033c2308007176e036402b807518560ebc0f482711846022414fc1c9102102260038bb71d520a7c1478f2917a9018e0498011185e01d40408c2b011230946148c351e06018c0038bb71fb605ec1388c23060e03045ea803f0c7d0c1e0fd816e811330d47818c2b00c6309402b8fdb1852001c5db8c31019e193c32c87310dca0224125c17b186e16cc12540899856018c6148057186a193c32c87310d52033c1d7808905e5024e0088c2500ae30bc03a808118563f6c61486110c1a0f2c61081bf0762032c0498fad187201ec234870f1d51024e6158c25021a024c21e8f928127032c0df8075060e16ac044809318610c1e06581bf00ae3a92051c07b1c49024e02b84730b4a0b747ce40898b6630da008c08100e2022464c8c69190e00440e780931e62028c80280cf060e001c5e1827118b20a8e0fd827e8147028c049c1cf18d2321c0038bc301264014151827118b10a8e03882a3060f070c22442a383f6033c230827f857e05be02b8eae812731a403885bb193e119c27b8007178603642ef860f02f609c404980c3192e158c0b7807b05ba0a3421781d5803201aa0b7cc59190e18443078c7905620a444cc85511941030e0228e2e8127321c0038bc304e231640fd82bf00ae326c0678eae802302240408c99002213d404940a3993e13dc049c0a3190e177c2eb860d0c1e170c2b88ca10b5e2dd2008cc87188631a415f8007178600441388c5903f611fc0dd8057193a147478482470992304c34c80ef02ae1be433881328023310c0dd8071193e119c04984730022321c0658057057e02ac32e87210d2a31e415f8f368127310c0dd8071190e032c02b82bf193e119c05586590e621bc427b8c9b0a4a06742288504811301c40408007038a3f6c044809302de38cc0618bc518d6322c6568ca500ae119406785b10156196439886a90dca07540bd824b81b207bc0fb8f270a3e09fa0eacf2f1915030e0408089012605bc719860d0c1e171c06182a303aa177c2eb824a85473f6c0e28071192a31d4659805708c2033c05586590e621b940678007179e03640bd81ef03ee32ec793851f0b6609fe03584130921030e306860f1c66171c7ed81c500e2177c2eb80c303aa092e2b88cb117510756306860f1c66171c0e785df0bae400c2b88c930b5a13d45ba4187800e2efc5e3837d0afa26d2061c3af1c66001c5e78c9518ea32cc06c827108c2033c631824b01862fb414782911e5232140f481870a3105be044808102de32b464585df0bae1834307827e82df05bc04980890102075415142e5800e2efc71e8eee85473f6c0e28071000e178c2eb8bcf18ea32e406c80571d3213dc542817b04e20d041af8c631c9607ec0fb8197048a147c34c86f90cfe1bdc0c4850b01ce13240a2416f811202042ef85d70c1a183c0b78c8b195a09fe2e18571054632aa0b7c081012602240b7827f03ab07542ef85d70c1a183c2e185711f2232dc151c5af17510a7e14b80c11d5109fe0ea83af1fb6071403880070bbe175c5e78c75197205ec13880571d3213dc1258bed007e0d9c2b88a410686307c0038bcf01b201ac03d814300460a2c1478ea1085e32ca125cc6301820a5c06141d5992213dc279416f8102024c003816f03aa2ef46328a110cc61a920eac0810112024c0b781d508d20b942f185d7049601dc069827f06be0a7c3358a1084ff024c234824b01a601dc044808105ca02e413f86690cc6284213fc007177e11bc508424b80ae0204049816f01123f6c0e2807104fe1a945ee80c1091e02aa0eac0070c22183c5e78c851ec632e413884f70562318c0c5c29112e905be0038bc118ee19e450840c398ea015c75440938c1a184404083cb01123f6c0e28071000e024c5e28c6b191632b462380570762032c0b7807b018632a412581d50a32062c34387110cbe1abc0558fa31ee1075622f81d48497311c3088be5036a066c48240c3988e07140388e9901562b04535865903061cc434081dd0a46329a054c37d14d5024e306861101020f2c04480930152030c2f185d71e120d7c27a8a8483ab015c03d80b705120a3c754418b8a3e034401f8fab03b9061e02b807b016e3f94144828f1d41030e0408089018618343078c51189a13dc2e18c53189d030e306861107960ec427a8ac08153183430883cb1fb6071403880071782319c62089a900ae02a464880c3030e1474264818b1e12) (ReplayFast.packedGroup 6 0x1ca605880af0b491b8e04286e303b51c8607f81928e3f05b40a1471b8bd60814014854304811c661d881bf04891c560a2836902951c4e0e4834302611c461e784d70db919f679f8ef50cf91a1e14881fd0d0d1c3e0258ef08e1b00c402f470b8ace15ac2f547058a9617aa1edc3db07b217aa381c073058e3b5237fc98d1e311bee25a84c08df30d040a1469d8d3a0a0a37bc47b08211bd61e186188de30134078833d0b7f05b4095413b8d423be409d45bd8b7e16f430c42a781aa01241538ef08ddf0e3c2c382b68dd70b5432246e981e2052a371cf3f0d05169e23f85a68dc30afc2d785928dbf0b8c72346dd88f6102a36dc31706fd1b4e0cf810e8da311bc20546cb85c61692156c0af07510aae15682ab0c310efe1df86188d7b009c1fc46a9857e16bc72f8f188d4f18cc76846a58c663f32351c02304811a7e04f84f28d330f3c20846958c8e017a348c47d1c691a3628486b48b4f0b8c2d342b388de1042157c2b30c2e0aba343c2bd1e920a0233fc0d31de119f60428005050119e61d783a48cef191c02d466d879e0fe2125c293057a01cc330800504950f56039829103fa092a1e9c3d507a617aa334c2e30755199e35f86b48cc7030401b82970cc112260aa84888123011c04840a9839a02a2017c057005d092e15e824a8cc301bc77f444380ae110a045c0570115197e0398e7c8cbb118c7b7465b85823dc232cc1bd1f5d195e0de8f7e8ca70b1479c405f80a6017a02dc05300b50186029806080bb014c02e428180e60a020c4c07103110636038818c810b01bc042424980ae0922126c057049904e602a813882670154099413580aa04d209bc055026d04c602a8130888301d4220428380e60a0a328c171030d193e394871e8c831cd435344a78e42129a31fc7210ddd18de39086668c671cc47d046318e621c32317c6dd0db518b636e86bc8c571bec37046298e321c2a313c7190dfd142639b85088bab1b4c38a45bb8da61c122d5c6d30dd1166636986de8a4b1be438945118df21c0a259c711096514363888686891f1ccc247450b8e661a32284c71b0ba91416378850489671bac25940138c6e004a279c62f0025129e3158012891f189c0094245818a014c122421d80ae0872244c0ef00aa3b9a243c5f50c15114603d8e68850b01ec1424337809a0cda225c0e1094d025e03b8096889301f4225428d80f60a32143c07b050d0a2603d8288888b01ec711428b80f60a2a047c077011d025603b8094831f01e40c7419380f2064a21ac435010110fe2fa8e8288770f5c7284007800e2f2221bc00717890c1e0038bc085cb001c5da429f800e2eda134c007178506b60038bcc812306b4048425585c63d4a125c9ad0501091e0b88142848b3b9402d416982d23b2a0d3c61d032b17dc305418b8582062a0c8c1730285062e06583b105dd060677e869e8277071402b83431d99043601f80d11c35024603b80d3012102a60548139015719c404d83a0815314247b583a081371be4368408b859607141be818107421a5439086cc81033b7c00840638e6219da017c18104f63972008c02f002222d40038063178a32646458c1504d609c47ed805518d6316c1a181fb048a1a6437c865701023b3c75c8be5032e021e03780c1052e00dc0424081802200bc0318007178a09ac635827118b607ec64c8fdb116a305402a8343048a1a4439886a90bc6175c1af8c8b02fe0434308860d0796311c06583b1141e0bbc13d828f143231ea031c17f021a22d403c86110bc6175c3078075010e09ac138835f00c60204767817b1d720ae40cb81a714320cfc222809b01163a4c05483af03d2095403a81c901563aa422f8467087a1464638834312cd02ae2ef860f0abe033c0608bdb17ce2fac5ec8343018625a42a88be28153175c306860b06f1022e222860f0c220ae403185e30bae0d7c03a8c6717f62f7c62b8c771ece00e414a81fb048a259c34c84390df2195c045409b80c630346088c0b17a62fbc74981fb018200d40428f0d0ca5020645a806302fe02040c88c691886321c62c81bd019638fc0fd82bf00ea05fc08680e701e62ff401c8eaf048e10ec05440818c1a18441e588b50bc6175c1af807502fe0434542843d087e22d40318fdb013601e40ca80e701e6020461e8c3b17e60d0c0fd8039048a02a600986330d31020603c819501e63ae40cb81c91fb622d4031808101960ec40558ea90cb20a3c3988a190d0207640a78bf505222fe2040c06318ce2fec62b8f6703f63b04040409b916a30246088c0b037e032c1d88ea9051e0a4450c8c0e810f001c5e18bc101360b04043409b80ea3ae40d381971d9e22d40038bc1176a3b1c5d88bb3058201540e480350136021432887330cb616640558bc708ce38cc5e5409b800e0a3c1498a19177d021e45a8007178218a45da8bb903920ec47a68bb301d2053c00388b5176a015403a8eb9032e076434286870e421c44336865f026602ac264845f08ce14745e5408181d2053c098402f84ce004445a80070bc6175c1af802f010e05fc08688b5078e09cc5428007177a2f145da8343010100be003802f010d024e2f080c3098100be0088273005d020621c8a3080c7015402b8c0c805f05fc08688b500f2001c5de8bc517722ed416581bf068600bc5e7857d177e0b4404d402f80ea015c00382d7090e))) (q (q (ReplayFast.packedGroup 6 0x1f4c380477580ee01ec2c4823b056d1da611682ae8eab2eec3aa46ff8dfe017a3a8c4850b691c7e3c286258eba13ec3ac43318b0a186205ec71f06ea205405e83310ed21d943b98625073a13e43ba46258ee60db43b183730e7e01e43a886250216060c6a9812f12d61dc23b4c2fd0ed11e1628184fd0f991da63c2838700ee01ec15a82af0b1208543b487a1100e20342f8831b0a760db43c883830d761ad431385090aae1e0e255880a8ed308541b9836d0f061da439286fd0d6e0e0c3c78bc50f191e0e2e685f10f061e741c185730aaa189c35d47698c0a15cc2bc874d100a1f2470b876788061f92198c0bd06ea205403b807b0f2a1da42f887850f620cc439286050ae60bf43d68231055d0cc605e876906ea20543ca83310eaa1adc3b34785870e01dc03d830517911d9e1b9836d0e861e143a0c31502160cba312c01d002a0dcc1b6812a86630e745e587ab042a1894082833d0f0a0c54198862d0e5e38ac1b987428c4b0e1c0cfc07700f206da05ec375102a1c7c05e819f0f290e761c4807700f22f720cfc5f100fa007400a807b06e60db43a18785062a067c095875502160cbc35a86ed0f5225ac3d384e7025e12b42668d571ab613dc5f6419f8f0a0c543a1807700f20e245df81e90f5638ac39286b717ae0cba05ec375102a1c7c03b807b00f20dcc1b6819f07122efc1e383bd03d21d041ce80bd178d0e763cd84f90f3102f61b9836d07122efc1e383bd03d21d04059807d00ee01b403d801f0c4a0e7405e8767052e34641a18d368ecf363c1a18dda817b097c13580bc873b01dc03d8de1052e34f205ec1c5073a02f469f8d191a76350c65f8055018e15b46a285af0f2d02f614b80371b1e33a46f28de300aa02f42b68de70ece1e5c321857900bd1e5e234874f8b2e1494121462586e60db41c48bbf078e0ef40f48741075e02cc03e807700f6007c3a78dcb17b2362c6988dcd1b9207141ce825f00aa03046e7856d1ba216bc3b386248e9f1d3c3cb862d070613fc3c447978e5e38ac27f87468e9f098c1c48bbf03d20ef45ed87ce8e8301dc13d874f06fa2f9c3a0474f84f62f8c3a0c79f0f1e1d3c40083831d0e38aa0cfc36d06e61c7c03b80790fe60f1c1de8761033e09ec3a0879717c62f341318be901061f5a3cbc01d002a04ac03b818306fa2fbc68382931af11d0613d879e833f0ef41e3801d002a04ac03b807b033e1e0c3a0810b1a06020c3cb419f803a0054095807700f601e45e38183033e2fbc681829717a92fbe3a5810b0f152f565ea8d751ade0d0c1318d70978f348c6c08db11b660d0c14b8dad04c636a23f9c37306da1c7c3f98bc704f61d7a5e3c73d003a0054095807b178e35a46ab81571aed2f1e39e807b178e36140a98dbc978f053c0ae8d928fe700741b9801506da04ac38f807700f22f1c13d87f317da2fbc68b8d1d029e1d3a3f9c37306da007400a812b178e09ec3f94bef85260a540d08da304da367a5f6c07700f233ec14982951ac609b46af4beb9a9e0a546eb4be99a2e34841a18d26833f01dc03d8d3b033e35ca5f3c2950522351a5f2c7250d6e0e0a5f1c07700f20a541488d2497c314ec2aa4bc780f62f1c5f0819b033e35a25f0cbc700ee01ec68181991a552f7e03b807b00f2060c0418bcd1a4a0a4469147f38fe61d7a5eec1e903692f6e03e807b0f361fa45e7880097b3372c6c583431b8d2f5e08281b697ab2f545eb83bd1ab12f5e6a98cf9033635525eacd5706fa354a5e9c5f31ce12f3e13d84391bd236441a18ddc9007200c27c87f68b0714ec13d84390b052f3603b807b00f2347c6d482931b552f2e1c4807700f601e415783c703692ee61c58bb89793161c15a4bc780ee01ec03c8d231b4206846b047f383061fca5e2c53b0ae615525dcc22d056d2ede5db8bb88e3f00740a5871f12d508362f8820c976f2edc6b5819f1a592ee65dc8da4841b0d1c303820d0e5d1c7e00e871e8ccf17c418d832f0cce0d1a5e1c07700f2078c0da4bc18f7213ec3db4bbf80ee01e40da4bbd87e21bea5ddc4fd0f512ee66b281a11a4d2ede0cc819b1a0d2ed60cf8d2e84233a74098420f841e08442f54bb380e60af41214bb19e660e3c70d4ba980ea119c319450f8a42143a021c04300d52bde2bb857315ed2e8e70f860496f714ec2ab445388a6113c6844b73915e3852560cd0f02b233e254bc0e101a63432542c57d0d0d2a0e2b6825e94ff0f3c260403b8076043a2cac57d0b2929de03d82db017129a607480ef19f5299e07f8e3e94b701547aa4a4180a200a250cc5fb0bd5060615e82ef0302396a140c2bd03fa0a441404a1781f2052a4e3c475138d0e9616d83a4861f0c3c36c4a1381e6064a508c4c1141f17942ae49c787ae10324dac5db098126b62c285ca8fdb182c2ec855e8fa718b4196429b8fda1f4a037c06f00e60a6a3f6c4fb0fd926a6310830b0b85266625a84c4931b0fc426349878c4614ba4bac61f0c3125c630f84990a6d25ae25a84c28d8f1b1c187816a92d317f409f84da92cf1c943034901824a1312471c5450a8600a2457c96b0769079e0f380b890af049c19f429b85d60a6a409c07500e61de2408c4710f27127c05c47798a76160a3b3c07508d218ca39bc0d70e6b012c70d473388f613440c781e70a29145e0708516873f0b041d8839e8e6300cc063841f00bd) (ReplayFast.packedGroup 6 0x172c69085c29a6317ec68f85ea9a5f0e5454d4865879e3492430c86110c934b607e85ea9a572ebc13d8a9e9a4f157c2f385430a8a0cfc08980289a4b0c8419180289a330e341f78d189a3f0c9468f4d2188e6128a68fc327005134766f78df906fa36e2176c2cd05d934660938d178f2a0cfc190802899d317f425e83270bd532fe7098029022a130a65dc395109d32e607a80f70bd532de05881f6996b078c4b845578be2155a659c5f90ae132c650b817c8f3714ec3cd4a5f8be2297a4fcc573140927de4fc84fb13c9278e4f184fb13ed32be4fd84fb13d122460dc80d70e1d21e644884fb10f10eae05783aa995b078c29b4cab879e103a654c53b0afd329e2f88ba2994b3ccc29b4ca18bea12a25b1c0b10a3915565b18554981f179425b8bd696f717e42f586bb8a8e303a346c4e71131155e10c868d0956086418a832d0d76189c40585568f1b1e345bd4c9f844608cc01449678be2259a64ec30d093a171264dc6031c3e2f8264cc4fb16051a3618a868c8c9f0c542f9864e8d47013435145818a76160264bc315192b08643c74c9187b61042647c4db08f6146211fc2350ac1048e091823f067d323602581b68b6f0bac2db46a187ea1582253c1fd094e1a8472d4c8b8a821582644c58517d1321e2c285648cff06cc33f81b6990b011413a4a198a822862641c2370ac9320618a85f1068905a60b48e38900317c452b447788ee200263fc4df139931f608a84c4936717c42f789b298f713fc4f24c79824e131a507c4c10c26283a571c26d0795277657189dc98ef15e44e94ae389fe13e44ed486189da137c274886090fb02b40fb8bbe90cb219427384ef15c5219643284e310f92ace27f8ab298eb13fc27c8a2498e30bac1d94c6f85a20a1a444c2370ac121be44484fb10dd31b60f283ca986f17ec12c85410ae12e1e25585d3170d30be0828c2e97af15c423e840a970f3a142624a3d823a2632513ca3d09f6289a1eec3dd0ab92dbe1e8844896cf30dc19945d19c421c942e88bd696c7173c3c64b1d963a13fc27c8b10963b2d8c27d8b1c964304742634b15962a13ec27c8b20962b2d9c27f8b1493eb2dbc27c8b8693bb277427d89f4957b2af4635c4f918d313fc58b4abd964613ec5b44aab98d22aac27d8abc98d313e427f8aa896bf2c6427d8b5e968b384c26049e789c62d12466c8cd0a06279a633c3df1745319670f860298c7013c1fc4c5f820a39ca62ec545044a157a62dc5850f312c9e4a48503164d25062fc85ea924b316c49284ff1281316e2818501164123ee62d8aab0a0623ea62dc4ff0a0223d2608c5fb1821316662a8b2318af140c4a14c5589fe140449349df9712231627f8b28918323044ee85031189230627f85011181231e4ef8503118d186e2c2861a8c7318e43024ba397461e724b3c3150e3a259a629c96f132e04bc4194c5189321712627cf590b9531367b285ca84c3098470a468b861a1a2a625c049012d312618a832c8c37186c2e04c4789321702622c0491c35310e17382b098730c0461c4c4181ae386a61fc10d057111b6236844c987b126461a4c3b8602172a61cc2310561098618a826097bb2f743034c379d0e182251dc5ef0be228ea489c5730aee244a5b9c39516e512ee25d8028986b187c2974c3386020ae25eecbdd0e490c3e18783b68d4b033c3524c318c5a0cba5f6cbed1c29074e0e98b72985f08541994c2d84621592615c231057130a616e85c2984f01a40be4c25885a09d2381c2dd0b491b8e05f86e28cc3071438140c181821982611c4790899143e231850e8497030412546d381d61b4a5fec05717f91fce0e387f298430b542414c038c3e300a32fc2c70cbd1976066865c8cb7032c32d4a8385c22a0a5d8c0d717611dd61c58774983f0fe42604c1d85ba02e20d4c3930351306e0828332982f035c04a418b8522062a5dac47f0a3106660cc8bb51b4d2e5e2ba8579172d2be62ba857315f130562688e8e98273afc09b4c118bd60f4c607c549005130361e786d088a308242284c0b820238fa2d0c20104bd167e2cf80b70b4130262d98e40980f1a4c78c4c05899219620ccc1a1033234a2600c105098d2ffe17583b68cef19dc3424bfd80e607fc24746d3806a1b4a5fdc5db09852fe61a186568deb190c02d43c987921bd2315c27b1c1d10a6315842897ef17bc3034bf58c4618641e2853297e707fc0b74bf1858a3cda355c50b0d552fbe1b9812a886f0a546744435886a10da5f6c7250d6e39ca5f4c5410abd18ae315872c97cf0b2c7ee4bdd8d6e0cca5edc1551ab92f660bb896a88833e2c2204bd78d6e0cb25eac5850ab92f2e2c486188d1b1a34196439f837e0e7a5e3c1c3038a39ea5e2ce79076924f649584df12792eee0fd8f1a8d2b1a54373403f807e03440354a9980360084013880d9c261312403c0b1015e16a2400c3d108991fce27b818c8b93073416783a08273070c07781388b8b171430985c88fcb03f4269814a8b27072409c42ed80ea15f40ff816f1e32194c34d82ed0baa164a3ebc3f7009a158a3e9c8af0c111ec61c787ad953206d23d5c145003a02e23d3c4b50bfa17aa3d0c6231cb10ace15984328f3f131c25b83f88f3b14ec2a9479b87ca15dc2a941a98c2e184c0d447998a8215723cac323022e0cfa1f6c3ed07ea00a23c8c04b012d1e3e29d85550f1b)) (q (ReplayFast.packedGroup 6 0x10dc31f81cf1ca200d40ad807f0daa053402781a50c460cf409580231c8e0d9c13183f10ab62344483816d1162186415088e10772242c5e789108c7f073c728803502b601fc31185370a6611c425f81a5075e18fc14f851f08260f3c72b81cf0daa0534043867703c10a7e14f816102aa365214fc29f199d19de19e8337040a314c2f5463f882613c60e786d508e20f0a21bc08703c307840b08d8c810f02fc04386630caa0294172c50d03b90a7e0ab8cea83c333940ab8cca83b3008c095418f809e0cf42ad8bee80ff01fc05f81a5075e147c0f0802d0ced01fe0d2807f073a0dcc39e407f8c46073c01a85330a6e076460684c91c6e0f3c2388e57086e0ebc28f81a5017e07843418f3f0d0a18fc77c815b097e394403f8f4d01d21b4c278818f01ce044407a829f037a04ca14fc2e50bd6150466b85771041063e0e7807f01d230341e784711cae013c05f8029031e06f414f418f879e013c0148c0d08e2395c1728e41040a332c1e1818e853f1324099800301de021414f8e41040a337414a8cda8da7335466f81bd0c6f03bc0994437834a07640e7807f06e620741c487ac83b3073c311842b0a6d05b631181cf088e14da0adc1cf006a01fc078804f02da056c0a1418f806e021c21b808482b722d40748361025503a61c481b4806b39440e7837303b200d40ae8e7917b500d605f8e51034a01fc6c881d90a3e0ebc074803506e6078434286370da6063c73c8cc6806b147c1d780bf03b200d40d2815b0cee07820ecc1cf0c4614dc728837300fe36440d28e7b198a00b41d78e7d1cf2063c6ae8d5302c206ec0ec4e7d837a05540ec4cc59cf2331466081570856207273dc96b0826303273cc96b098612e40a24e719d460bba72ece5d19be05546c1418f831e130a5f7c3f9004a2fba734c20b1b5d0f0e1e18e68853f3ae414f4e698b7a038c2524e5f885630322dfc0f10b7d39760b08157198d25e607e814a91af005c46b438186360e024b0c96102d625e272cc0b50a39314e2ac8e46830307f414881808ba30b142e843d59a0a33fc1ea8d028343314c0418a3110f604bc58540e981d2068246bc02507f11dfe013802511ad06860de814f034200d43bf81de91af0ca41e948d391ae13ec469424b8afa092a728c1cf0c460dcc06185369c97187429b4bbb88ea0f5c20845bb97761a6c2dd857a980f16144d44bfd80aa015c1a445d197fa301a2aac5d10b9a15522e8c5d10c091236230848c9c8f01441204e43820a25aa498c54107e21582214c4290c0510c618586211912172c2e1856508e616a440382e104ea0dcc02284309237246c27d89309abf01446af4e4189aa13441074e3d80a63ec271cc07b05b202e2388c42b0e2136360aa8d8c9c6b031c02f4e318bde3a32717c3f10b121e62715c64900b93896300837898c30c5c1c041d9818a0764630805c9c470c5c2844e218d6e0c5c5c38508868b0c6c1ca83449c3f161c31083050b8537a670d82b89bcf0fc45ea4de38b0a37861f887989bbb083c1464123871a048a6c2c6231d61358e2c48c2c978f16246c240a980aa02a23cbc0750f2d1ac602a86b084fb06ec5e3402f84fa00ba150c2a11ac5376e34b864900b6375e0028f18861f0c3c0b54dd3808201aa6e8c55d18ba0fb26e6c38b0c31372e0708f529b9316142af48af915e18126dbc10b1d15120e16b8482989b31342e04889864e0c942a083fd07da222468f4daf99be36dc6d78be71b05371e2c2871b071a08d42af85e710ad36ce0a08d4509b530e6131835e85f30be42ce85c48207176c2ee81028e37161462e871b071e08c41808c390aca157c15c807b0a86012c65f4dad8a82364e2fd825917ad363e2a183ef0ab91b6e13d86da8e37161462e8da50e36316c1f78d9f197d35961c481e90f591c6e6d28d930b0a317438d861f0b86172c24b8d650aba17942a184c50b52045405980289acb1c6c6c985850c3e172c24b85c31b4a31741f785a9016632fa38dcd930b0a317438d86151ac91c6e2c28d931b1e362c6b2860d1b4a384c6d685650aba13142f385d9022a1c6a6d6c5851b26363c6c58da51b570fbc65f4da58b0a0fdc6414d8f871218844d48d8f0b9607a424b8d470795364e2c28d9304da2fa26c9c5851b2636926d4c3c10021369613685649b27364c6b583ef081a0fdc1f780b51a3e36941f783f7016a32fa6d2c545044a09441094da38bca13026d0c7db0fef13ec3fb4d9384da364a6cfc7df09f61ff23e2c7470e97139c27787c48e8f1d1c27d874a9b270c2c2c2855f0bca39d41bc4d91871207a40dc4d8f8712188469085cb03ca035c3d64d1987ee34626c5c19f023a21f26c2c5450452157a6c0c59d051934ee69d8ad49af33cb4008467d8cfa3d6a6b9c11d03c606c460584c282270e340dc81b5022635ca537ca6f09de213a3bfc77f021d0c1e7a383069aef0a441d94d7587de2a62539cd7514fa13ec5394d7589f213fc5384d7380f200a2699cd331ba60a4c6e64d71900e17126afc07d1abd35be30a85c29ad70b441444d699966102a6b2cd21100e170a6b1c2030515358607c81429abf0f440144d598892150c1e8856297b735646b68bdb1989356e18282b89ab3338466a815b1b0d33860a7815119c1355e22680109a8f0b8c2d44d4588f61032695cd2b136134ee54f839514c134de25e81029a43) (ReplayFast.packedGroup 6 0x27c347448d889e123222cc2cd18e510fe1648594887303746e9436583361b8a1b0ca230a0623520d8ca1d0a06234205ec4b5128100de01b807700f21c7c08e80bd0361067e0cf876a861f005400f8241087e27e205ec1e3035d00de05e803702250a7e70a8e6f1c1d067e3ab87bf0f721edc0cf87a284f301dc03d85871771067e13d807d00ee01ec03c80831a7e348c21c81830f5d066611a8c88822701dc0108015003e1e143c581130c4900de05e8037033225c40d74199806e0cac05e83650c02008400e801503320414095819f0f8a09e427d87a91c621f8a13cc7a51c621f2a0e7c7d109f61faa0cfc4b509821c6c1fc419980ee01e40d8871e806f0cac05e83650db215e40cf845900ee01e40e78625033200da0e7c07700f20a7c0e787c309f61f1a0e7c3f1142100de03b801d002a01e409580370c49067e1b286d90af215cc19580bd033e1d343e4880509ce1d9a0cfc0b5015a01dc00e801500f2067c095829f177e18540d787470a6e139c25283f10f321bec3f3419f931a25ac3a58744817b0d843c580bd039e0d94056870903de0c3c082819f071e1b642b985790dde09e43dd898d0f691bbe0828777131a1db213cc2eb04f11b663fa84fb0fb10c3e05e830f08b3116427d83650fea15cc3f5445986ca1f642b987d0861f02f438481cf016602b403d8079061e116427d87b70fb21f542a082e50622263c1758bff0dae13d435b8db117c60cca22cc365016602b403b87b90fea1f342bc87c70fde150417283110ee60bac22c845507e23522187c747015a1c2405e8365016601f436c87b90fea15e43e387ef0a820fc417286fb06221f7c3f182eb061d1b663a380ad0e1202f41b280b300fa13ec3db87d90af21f0c3ea854105ca0fc4188898f0df60bac3e5830f89ce37ca05ec0bd035f06bc3e784f90f9906be27d84ff0fd102f60e78365015a1c240f7896905ce02f40d78bc104f30edc36c8279100502f603c80ad0e1207bc00a8361017a25a421f86ef0cfe041417381cf0f161ff427d87b7061e1e923c5c78b09f61e22377c07700f61bba21fc015003e10fa4b4c0ad0e1207bc05e8361002a007c4b4824113f30e3c4fc4969817a0d8403d8077055e01f43ef87fd09f61f443c4821912d11ffe2f484c2817b0d8400e80150ffe07a409580bd0616161430f80b50166008460185c30b5215044b58d9290071d1c4b5880309f6385c3e548039c2e1f8a3ffc585015a07bc30f836106ca180405a871b0932378c6264361815a0d840f7877b871a049c0cf436186c202f23bbc3650ef615cc3bb436595c60d94401443f860209021b2cae30ffe10fc571836506ea02d4010840b1cee39343b0c61510f90d961bb80b5004210fc20585f515c6007425a8c8f034a0d940a1443f86ea0dc42fa8ae3003a005424386130c2a10fc6c583770256130c4c684c70bca15c4133807700f6007c15a8e470ec110fe05a80b3087e1692571c0b5004236840d38ca1082129f618085c28db7269c36d49f980ee01ec5e444318b0a10c23efc98f09f61dca3d9c0b307591e061488d048aa333fc2a88d088ec31ecc3fe87df0f022f7c3b047ff8ffe13e43f74969979a13d46994911816602d42d441db8336076a474c021002a0fe2384c3670179193e05a80b30b4a10fc2d4457f8c2a185c61d41d584b20c042c3827506d200fc15c82af0c2a172c2e180dd03aa3602256c4ad0872193c384857e91c31e745d187010b9e30c2458cc650f3922be4578a7d0a02239a457c4fd09f223a23f8c93b0a022da236ac2b701aa386a369c38b045a0ac2084c31902120cba35ece9d02691abe4fc8a008d130ef4334424983f60922341c5f11d7a312233bc1e90a6519562f888ae854b0a942e0463f8b3a170a2dfc5fb06bd13c618b827b0709120e1ca8e0f076609dc62144379c860cba1e8c53b0c0a1c943918ba307be38821e4c2190aa90f0e00c86bc85cb08c4154c5890abd0a9623f8482854316142e0406984ea01a41bc429f8c2e06d2125ce711f01078627d891883bb355c1e88010834b12d44b584c1009e16fa0c7c4b512d105b64b5815b809e1302079c47f0d95030603d82dd1b9502960d88bb10365021e1658f22810b0b74146407f8ba6133a01bcd0f1ace066c6b64035839e188c1d7851f1ca2069401a853302b601fc36a80f3024e0e2430c8477014a078401b83bb010e0a7a01bc0bf1ca200d40ad807f034a03cc09381cf0daa188c1c486190a6611dc05281e1006e14dc23883af0a3e0f2c1e185bd08260fc4060858b051e021432a850d03ba06fc0de8cd08183055415040a5839e188c1c48ae3039e188c29b853308e2013c05f83af0a3e0eec131829f031e0a3c2c382a502da077405281bd0d96092c01680c084973334669824b19b105b6152828f053e02fc3418f3f02da021415e82bf005a339a0c7c55b1c8e009c1fc89710b1505b63448635053e02fc3f840f3817e394401a815b00fe073c36a814d0c4614dc02781a5075e147c0b6828f0f420b940f082a9067a063c14f812b003a03cc70c8e5d057606ec17781dd0a1a1aba172c0bf006e021432a850d03ba06ec5098e5c82db05b403f815b0c46073c29985371ca213c472881cf02b601fc0b686d507e225c42c583c885430ebc0b083bb00be366432481bf05c905b603f815b034a39441d7851f053e))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac2bd8cbd01960a8c3d4457b838e1164288c7d51a25090606582c5004a005c01185d508ca11a46868d0b09ae1b4438887a30826342465e8d130b5e1cc42dd86430c963b8c31a85111e460bc42bd8341051e15340a4836f0481175602b80cb038e0d6407c8cfb00e20b1412186351d66175468387d1197a010c67e865b0b5e344a3e8c1c701f233ec03882c506b202dc01284d70816104c63945d585b615be68181ff1e35071e1ac80b7015e03e467d801d014e071c0e28d111a0e13d636f84799a2a142c68943598e7611e4683835902820eb21acc5d51a2a11a400e8359017202ec23c8d070ade340407c8cfb058a13d43e845d586b211e468380fd01f62f443858d4689eb01c40e38fd308850d662b78d0109ea0d6468181ff08be03e467d8071058a11ec68881c702dd13d6064896888f303e467d80e700461f94508818509ea11fc23c85d51a2128762268d0a89eb009450e84f51c9e342a27ac0f919f60714508818501ce008c1468d0306fa13d40c64a1d81f233ec0128a11030a039c0118d11089a175668587f306fa1752067c4d7019d28462b78d010d2e008c5f885d48fcb00743f289f98176032405c896988de34323f2c7e51a29235607d80f908d611a46888d0b1cce2eea3f2c0f919f607142b78d0100ae0b14011828d1a0607fc1be87e5050615f4685874d004a117c22647e580e20b1477a8f5b0cd711a439d456f86aa03f407d802317a2097c2b4c5690ade17aa2eac28d1a05168e00e80dd0cd50b1616285a31a2a0b0c35545a388fa0b1415d801d004602e41468d03057a3414239c56d061a168a162cd01058a340c15d835980460a32101c2cd1a2a11cc1ac41f9839a1bbc1a98d0682f70b3478c869b0baa05ea013c5490b1a009c0118bd103f233e40a587e5081217e4201820b1ad107e60fc82531a0107e646a80c903f2007c166896900e601d46818d0b05a2080c23a8cff01b602e465e80df19fa3c640aa8ee30c863e024b4c2cd08ca03240fc816e91ab007c0e581bd0392344467e8d0708f63082468c46508d234346518d0a848b05540de80e7000629a43d28244900b11941678f2089171d9c689444f81921204685844f08c2122a401c2d71ea51fd63fa83cf1531021e1a18c13010d1fd623d87ef92d6102a3f1c0430fc633f23f5c4231a1d1f8e0ab8d0e8193032406687e28fd33a747c14459859a11623f3cac119791e0621287808197032c06387e399fa010c65e42f385860bca3eac4271a1d1e062318e3c8dc309ac65e46ab84ce3412222ccbd1a0e0ec416080c504c633fc125828f0522111468142f38b5e0bca2a8c4cb1a1d142e01b80b914ee0aec16f82d51a06340468281ff1e321a6c2ea86e10afa1cea0bdc2cd08be165a067c47d0821010e13580cf1a1a10bc02140cf8fce1f8c689803701b211f43ea8d0301721f8c6808d1305ae341406785b304e207fc1628d0919fe154401e82910eae1aac10f40439a021f8c3ea8d0303fe344c3f380d902f6010c0358cff0aa200ac5f886930a16087c13987808fc71f8c3f3c17b008a0364216806a8fc7344c6808d151a121f8c687841b04e216ea3f1cd130b5e1daa2ddccff0aa216ea3efc413083e10341e78d088fab11f406c807b18391d3e16c8d0300e60b4c68282e11a2a015415d80cf08ca16c43a747d18a3a344213fc07303fe09fa352c5b10d490bb623482ec8f9f06f40df835d99f20d7468347cb81f634b23e4cfe70a3519a65e8846108c6342c68884d117750eee1dd86688f8f05340aa814319f119e615e82910cf2092a3e1c427018e190c3728f8302c233f454b84630a421d9a3dfc4d71a211eee20980bb1a1a2a5c06e8cfd197a343c3dcc1611f051ed62328d0c8f5f098c67f47a984e233fa006c00d1e31036e06d80b88f4b065c0c9434f82e60d3a1acc2bf058a34147dc8d02869f0d546808cbd029a0d0404e8d0f06a6341c1a78d0d08461e947c1434f827e05341a0809d17a205cc65e835506b20d3c68083db0da210ac6848d131eea1e963218ee3010d1e8e1eb8e2c8f330f4c520477797a23e0402d8cff00560804019802907a634223b9c35519f11db6064805e8ed709cc6824767819e16cc248475785220bc23a6c07317e51bd679184431dc6000437a474b8dbe1bfe01b8d128a2f16bc14280730016340c35482db051e0a22142c2bf00ae05bc75381f903fe0a3c1428d0288b3116423bc00100161bfa225c47b0ada340468982bf006e112c28b80b91a1a036465e84250e9a342c23b874a8e9b01d42308c7288ef036423b84328e9711ec6898037089602e406c8cbd0ada340415f843b09ae33e438d8ac11d6e3bb4683444b9a2615b468082bf05c60b742ce8d071a0601cc0ff8bf102de3c5c356874b089634342d9846105e2342c148843b19fe135c138871b19791d2e23d84030a3614ac3a3cd0d0e8b118439dce651a151c6e67c8ac11fb91bbe3778cfd048e03e467d81c51d3e341a377c1bb038233ec68886e389ae285a363c6c718c11b6627e8b0c8da7161c18086d28d332944566839515251a564c1896f072a25ea268c4d109aa082a22ec847197621720afc15902be05846aa4457818a2b42227c44f1afa115c686444f88ba113c685468f88221a641ecc3d9098119f606486950919189644584fb10e101b603682c90afa11a439d867c813f) (q (ReplayFast.packedGroup 6 0x36c0548d0104ae00744fc40ab81fe04042b440a9815232f40558341019e33e41a181851a0e02640de812d19fa0ef41d28d0317e23b8c32180e6830b0b1404e80cf19f202ac1a18d07030a3f4c055418585aa0b6c6828d0301961d32054c0ab019e33e40c2813301b602740678cf9008633f40de80a90b4634340648bd104e609c46828cff1a260a8c28b80711a2a33ec2b585670ce902a616a825705b634146808d03019609fa04ec09d197a02ac0678cf9015206166838343026709ac68040a9813a32f422f8025003a02a405c82e312d6345471687b48153019c06e87f51a1a118c688409d819e2b04054809d01cf14447c140a98e8e009422f80e7014e033c67c86431dd204cc264840b0156343c68984cb1a22061468280a909361452054c64b0c6a190c771809d08be036c055801d017206ac680856d05be38e468a8d071a060bcc1ca80a8835702ac0678cf906862fc46838a771a0506160678cf9003a071a06dc0cf19f2039c01280db0822103426481ab1a1a10bc65e8ac1030a029c04e81331d3a03f20c2c02501b610340d58d0d085e32f42158d090066033c56084130822132467c80e7030a34440e581331caa192403041858356343406d80ab019e33e400e81851a0a071e37580e31a0e401c1a18d00830b009406d840d035634342178cbd1a26033c67c801d019606140de81c919fa341c54b86df0a1634520d5c02501b610340678cf9003a06ac65e8ac1038e029c0de81c919fa341c6108d05197a343c06484131a263e0c2d9864d0b56149c24841c7804a036c20880cf035632f456080c9081a104c2648cf901ce1fa409941ab804a036c2088d0f081a104c26480cf19f2039c021842d0fc633f468481bd0a5204cc33985ab0355061601280db081a104c20884c9019e33e416280e7030a04cc52d8e55000238aa0c2c0cf1581036e0678cf9058a039c22f847b08ea11bc6888d0b1a1a072c03a80c901b6296c09ac18519f1036e0678cf908f6154468840ab819e33e416280e70156117c23d847508de34446858d0d039601d40648551074502ae01287ef019e104c0558e550c92071c65e81351a02036c6828ac10483032c7c140fd88562b046898f751a11036e00e80db05a6401c46880fc826b071c65e80ab1caa19243388eb308260b140c681351a0a027406d41c7815619cc2d58413008610bc2168cfd1a1a3424687852903573994227413588260b1409a805e831b38d409ac005049902ae20980cf19f200945e881ab1a0e063404c80a7039606f40e18d1119fa33ec02180ff020232f40558d01026a10440e3870b152e11e209ac0cf19f2039c2648ac10269071e06d8d05058a00945e884110e163c8c68a869b0b6216ac3e440ab81320b7c055418d819e33e4073818c8357033c67c80e70392063609881858fc61f9a07cc4770885036e0678cf900aa0b14073802501b60b4c16a82d11a02341c68181c900e603e479080c91a1a061410e8eb3085e19c465e8ac10e25061620584c90b263afc10e40db819e33e416280e7003a02e433780db0176037c6868cbd19fa05540de81310d62395400086490fd60172055c01d0172033c67c80e7004a2f440e581bd0386344467e8cfb00861ccc07f8cbd0ad2104420684c908262b0435e8f82815302a468280ab0273099c68040fd88e63452055c0cf19f20d0c0e482c501f21b341d040a9819e33e40e4807300aa0b147328d0b015234041a180f90d9a3c841cf846108ce33f46868e331a2102a60548cfb020203fc0678cf9039201540118bd10ad202ac05b845f08f611f412f8bb31a2234541a0809b0b9102ae5e880a919f603fc08085691cca342c0398025004610440e384c908d202ac68a8341150502ae0678cf903920b1407380ab0b2503e678b821c81531cec07380cf19f2072407c818d058a01cc0c280fd1a020d0c0548d1103fe00940d5841109920e8c09c843d0d3906ae176821d1a2a1a5c22586cf073e33f20c2c47b08ea344427b8d0a81fb01cc16280cf19f2072402a817f01fa06ac72a8bb30a4a009401181851a2a39946898d0b0b5e16520e3c0cf19f2072402a82c51e42191c012840d082609ac1318cbd0e1a33fa0c2c2e10ada03ea07ec0cf004a008c22f80fd150615b41938d37082103f63358d1481f3033c67c81c900e60154162867b030a191c77c81ab01f2340407e82e11a2a1194686845f019e00944b58e2d081632f42098ac11f0503f622f80cf19f2039c012801d004602e407d856d1a2a11946868a970f76168c67e840b180a32f207dc25f08220d04264813881f319ec78b81ff06860932067c2c501ce009407c8cfb00e20d640e382411a2a0b5c17182dd05c234146838d031a02032c1be805701f6033c6888c231a161fcc2338ed681f7090468a80fd01f62f4438542418af61a4c1ac82411a0a0b4c68082d10add15ee07c8cfb06b2090468282d51a0e0b44681837d05a634040ff80b7058a009477a82830afa2872120c2411a0215ec65e805301f233ec1ac82df1a0e0b6468180cb038e02dc0578071058a039c012825711aa104420682431e42198409e84130c6a191c0cb8d0f1f0616ec0b083af03de33f22ddc0cb05e6344a2bdc0f919f60d641208d0105be341c16c8d0306fa341c0218cfd0762032c0c0826519fd090606581c701f233ec03882411a22) (ReplayFast.packedGroup 6 0x341c23284611a2a342c03e86de81b7036c68a84691a16117c007802f1a020afc065800b197a015c0458d0714ee340c4b58bf108763b8c32180fc81b7021c688800f005e340415f80cb001632f402b808b0e96341a043c00f005e340415f80cb001632f402b808b1a0e118c23584671a1a345468582e31df5015e0058cbd001e00bc680809d17a2015c0a181450682134c26b8d0f1a22118c23584671a1a34546858d130dfe0f5c77d842705ba340c10e8ee30c8638d4398802b1a12347c6088e3680af029c0058cbd001e00bc68080cb013a05341a7814b09ae343c688846308d6343468a8d130dfe109c12a80991a0e1a140b880e719f900be017805705c23454007812d1a1a0b7c68382d91a060aec065800b197a344c212808704ae33fc4e380da805f015c1708d15001e04b468685b108ca0b64681807305be341c15d80b30196002c65e809d0826021c67f82011a2600bc68880c5080609740a58cf903921d3a017c00b197a014c04e81cd0f0218cc01586e5005d021e039805300620a440fe805f0c86192c7a186350502396c04382ef072e163c319412d80ae0b6468182e11a2a003c065800b197a344c2d7826319fe1a1c043857d0d5a342c32384470e62342206dc201001e002c65e8057016e02cc04e8d0b01b61cc4684805101f70f3c014405780ae343423786ff0171015e00782e71a2600dc05c812d001632f4689800f019602742b6847b08ea102468a8d111a160964129814b00ae03ea050c28f08a1021e15e875680c307e402bc1cb19f1003e682800f1a25009e3e38cfc801f003c68a8037001632f40138d0100ae3ddc05c8d0300c20b545f88d071dc6190c043800b0faa32f2013c0a1001e345401b8027200d03260a68142804f117c1698037013a19bc23d84051a1a3444064802b1ca6096c01340c9801632f416980370cde343421285ad01921db432685ab0922148468740a18272003c68a80370016015c7bb80b91a06018416a8bf11a0e3b8c321800b197a1f7c0058cbd010f3e0c0a680871581015e01b80b70cde34342d6817b03fe340c14e81fb19fd003e01b82d7001d010e3df8cf8805f00a41e783d71a12342c20b848c80171dac1388d13005e345401b800b1a1a037423780b919fe04cc68985af0576032c0218cfd03f63c643548f1705221ab4681865b05b6341a017cd13006e002c68680dd08de02e406582e7008633f404e82e105ba0b8c6808d031a0e0ec41388cff07aa060401783410686064467c400b8266344c2d9804319fa02740058cf900ae1acc2d58d0f0842197468884d702e6051202bc04319fa027432d8d0702e63d12005c1371a1e002c0218cfd037a344c06584210e8a0afc02b8c0880170afc68980a10016343c21087670dce3c5c78c4137808633f42948d0e825b34142d980cb08fa11d468a8d0b025a08041048cff150a340a096c4751a1611ec688847d1a2a032c04e825f025a1b8407dc42501f504b60e581cd06b903ee02980750586117c3528e3d08a600ac1e78e52818b099c687842308f6014c5e88d05025a104426b84d119f22b0412086430c8e3ba409b80fb19f601e406280b8826f032416f82d905c2341c6818d15039201cc402412d879e342401983d71a16343c211867d0b66344a07fc0ff0f9e0d0468280cb013a0d4468383b1025a0d541ab834d19f21ddc1228210825b341c681807919f60df41b4874281ff05543b940c5818a027468280ff029a061c56040ff84c633fc3258635013a03fc683813719f20d54328812d037e33f209bc64301fe341c1318cff0c9618d477480b117a20724096834106ae0d3409b84c9192104b605d80af025a097c70686691a062a5c0c58cfc81ff02bc1318cff01760d4470686791a0503163d780310176017a04cc2bf019602743238f171f0606340a686f91581022e67c81c90e35018665e80cb1a0a0b4c68082d11a060b5468380c519fa01840b88087813a050c1a0808b01fd018667c8ac1019634141698d0105aa341c1a182d11a062fc477186430d2e39540648d0d0132021c09884c900060184209841f181a3422096c0531c1a16846818cff00e60b1c0188eda81ff38fc67d40db9c72340c3218631006e02e480382e11a0a34542d78469087d030668980370856342465e8053013a34041018e651a1603fc68a80db1a0a1cc43218ee3030a341c0968cfd0182340c10e83410686091c67c412d8196014c04e81bf025a1c6c68884d70e290616689803701b63414065846f05c6372c05c8e1919fa12740968d110b4e100c722412d83822ea207fce651a1634041018cbd085634246898037082611bc240846901fe02e405d8a9708b233f40df81c1037a06ec6838d1119f233ec1a986e281ff344c6808469197a00cc057850b1a0e03fc68182d11a0a032c39884590c8607247718cf91e460d0437740ff83fe2fc42be86931dc63bd4321828300c20df456088b519f5039e29183b103bd036e0718802819f2f9c68040a98dfe02a416b8644815333f465e8d0501b634040738cbd019e02a2073ccfd197a036c68080cf176a20442b685a681b7033c32b8bf906820eb468340cf85c20b8c6808bf91a0d02ae0398f1d1a0502a60aa8444813b033c67c8055058a2f4406d809d015234042b68d151a2602ac67d80710386039c121852504ce34142d7859681cf))) (q (q (ReplayFast.packedGroup 6 0x922006c001057e09b46824009800a037c001cd0500020b0468382bd1a060b0c68a82bf1a020d4470e4001801e001405d800b197a00040178003152e11940158d151a02022c3448d06800700040058031000a03940048d0b19fa003c67c8cbd0066340400186431dd23b8c060843b0992003432c4009801e33e4005846908ce0022001ccfd006634040078cf9001632f40aa8031000a039401780bb00b6009c07e80031a1230342648ddb1caa1962019c7af001e33e40058cbd02aa00c4682802f000a02ec0578f810c9618d40198d03031619e468340338c9618d40188d05005e001405d8e1d1a2a344c2d782f30cb60ebc1d58d06806300bc00080a7001e33e400280bb015e002c65e80e301be23446868cfd1a2a00ac0aa8d0107762f9c683402f80020d040178d01014e003c67c80050176002c65e8ac11d6d00be002800b197a00ac6868a9701c633f478e80fe8057002c65e846308ca344468a856d0189002668a80a91a210006017800f19f200ac06d802b00120004680803106b6001454b800f19f2072c68881c319f6002c65e8bd1018a1ccc2b44031800a00ac0078cf9038633ec00480011a0202ac0218d05017602bc0058cbd013a00c468186790f5d00c60c981e5074900ae0008d010156001405d800b197a014c76d802b006600c402f8d088003003c0058cbd158200240078cf9000a02ec0058cbd00c20ebc0008649077a143467e81bd08ae14040ef4001800a02ec0058cbd00b60174000805680c30024156800480bb00140078cf9037a33f454b80bb001632f43f58f8280af001405d800b197a014c7908edb1e2e375a021c00f19f2001406f8cfd037a038c68680bb001632f402986330c86010a004c00f19f2001405d800b197a341c0e480091a0a037c67e8155019e1aac004c0050176003c67c8d070392015c0048d010686110a004c009001e33e468381c9001632f402980050176015c3198643004e342402e802b0062017e67f8201000a02b404e80fa80bb00240078cf91a0e07240058cbd00a6001405d80570c66190c04e8edb0f8e33f40438a96804f002c65e8033000a02ec0058cbd013a032402d8a97004d015e0078d07000a02ec0058cbd00ae022c6804057800a341c004805719fa2a5c0058cbd00e6340c00080bb1c1a344c2d9842500be190c318856d0b2e345202bc00b197a01c467d8001001e33e404e81550f4a1c62004cd0700ae3404030805d1a1202740398d03041201d468580051abe33fc0048341001e33e40e480bb001632f45608078810f002c65e800501761fac02f407982623a747c0405d80c200240008341001e33e40e480050176002c65e80791a0a038c06f8d0d19fa10640aa821100b901e6030807119f601cc68180090682003c67c8005001632f404e8079152e33f41d887a5141101e600280bb00f2192c31a8d130b66028417840798016032465e40618682003c67c81c9000a02ec0058cbd00a618cc79086430d023be403c80610192342203cc00f19f20724002800b197a02746868a9701c633f46828489076233ec3d2845680c3003c67c81c9001632f400280bb015a02745e8834d06ae018467f80310fd638f2030c2010f31015e0078cf91a0e072400280bb001632f45f3802f826a003e02b86f3000a00bc06f8cfd01c6343400784c909ae343c68881c10a1d015e3218005005e037c67e80e31a1a02ec0058cbd0087343c21187b8805f343c0058cbd005e109c689402f801e135c6888d0f001632f4682802f1a02026434286e70086343423185210915010e00784d71a22343c682800b197a001405d80e119fa05840e0852303be0ebc1d88d0706a60eaa017c09d030e34140078005001632f45e8813f09a6136426b8d0f041634445418d151a2611ac16187c30b5e18c42cb400f813a052c0a2834f029a0d0400280bb001632f40078d0d152e038c67e8d0506aa0d4c6808d07057e06fc37a400f9a1e02740a58145069e0d0400280bb001632f4211800f1a0a037c67e826706a6340468382cb037e03e2007c00b090202740a2800505ce05c40724005800a003c23d80611a21003e002800f19f20724683805700f1003e021800f005e340415f809d029605141a0814d010e190c7718f22810f010c0438d0d001632f400780cb01923e0c6848413079e102a021c0431a0e001402b80e719f201e60e181cb19f6344403c84f481cf021c6868057005e3404007800b197a135c6878d110846148404c86e70915010e00281c9039a010a002c0871a1a015c007802f1a020afc0058cbd019600146848033083211dc71e400580ae003c0178d01057e002c65e80cb00a60f3c0028f2100ea342c4b58477082610ea002c0e70fde021c6868057001e00bc68080cb08fa11d468a8d0b0b6201d400282851a0d039e0058cbd001e00bc68084130131032601984190ed9021e02b800f005e340415f80cb08de0324689803701720b74681874d019211bc689803701720b8c04340db837a33f2064c0db1a25001602b800f005e340415f800b197a032c029809d02de110c002834106863b6c0648cf881b739946858d1508de015c007802f1a020afc0058cbd0196014c2d7850b0f2e021e683846f039207340df8cf91a2233f426b852b0a35015e02b80db1a19015e0438d11001e00bc68082bf0196002c65e80570116) (ReplayFast.packedGroup 6 0xa0e1ca8d771c1d0a0627381d100ad09fe2c483f11859095e2c38dcc809f013c6464101820219fa12ac3f1141e182a126cdfb1bee15f46f54249997212fc0a542479e3a0ac20cdcdbf1a96066c6da42458b0e300a120cd891b360ec46cb421d8c2614da108c4ff18ad083e27784e31105082624f85c680db01b4478420797ca180a101ce051bda15f46fe42018992218457884e110cd07fe3098cac83f317a425b84b9193e00aa0efc861110a2b9c2758b4883b717742f385708357185430b8a7c831712e409540db8c2a185c18085c3071e185430b823101b630b2016c0df005a06aa06fc02d070e0e3c06f88fa827712d426081db031d037e721813b01be077c0fc85010992062c01681ff09de29241b4889883ff390c09d80df03f2140474684fd008507e6016838f128600b41c784f90fe1077e1c78c5503bd062e0b5862d0e5e062c70a41df805a0e3c0ef81eb927e13f45b041df8806243427e8aea83b70f3c6a241d5896a25ac53f811e827700b41c7838b118103d627f891e81bf0e3c457802d9c8604ec07a81d5072a0c6c0d3838f071600b4466832f0d6a269c06f8380805b04ec07a81d5005a13241c7838b031606f206dcbc7135a1cdc06d418b872a0c6c333832f0d6a1adc35f89a70dae32041da8157031507561c78190827704ec1c780be839b055c66041c58c2a11bc360419382ee14da09dc369027603d41c7838b0325070e40c84fd107507062018a00832705b44b5812b064e03c40c981bd839a233a0c9c96b020a064c0ddc1d51051064e0b584b50bfa064c49d81a589f6249a0c9c6b70dae074427e83b50726064c5bc413f803a04aa09dc36b071e1d541b4802d0c2a04ec29b838f0df610ac5378a8709fa23ba09dc13b03d60e1c156838f0bfa0e2c25a816d12d6069400d8d1f032604fa0c8ca8909fa23c209fc8eb09fa2a0209dc38f070e0da40f740f5870e0e3c072c0e511f213ec47a40e589fa140c554402d81ea00b430a8bd90a6d02fe52284fd11bd0266110822f005101b60e08904805b03d41c7838b070e0a3c0d286fb088e1854072852b12d605b428f81790e6e18440de8111096a132426a8e37079e00b43858b7b00f600dc6e28def1c0e3544705819b037602fc036402d822205340c88099023e082c107802c8133007c03d8329069a00b60168d1b1a9a350404c8d38805b070c09d8cd51b0e00b41b2413b82763be4342813f1b8236f404c8dba837b1cdc5098111096a05346c18da71a5206f405f84d51c6e0f3c0e2819103b6007c194834d1b5d076e0a686111cd2047a0e2c4b50c2236e401b8b7a838707140e18d9883ab13f444940f581ea18540ea81db09fa2a220edc96b020a0c5c28f84fd032a2e0c0218e8a83ab03d41c581cd89fa27ea07ac38f0716233c1c7838b0c22185407a41cb929215d44ab40f591e20c5c25a816d12d60414095832f01ea18b4397819512b6385430488df12a2100c50c89170aee252a0d5c1ab071e24920e4cddf0ca637aa0e3c395070107061ca88de835718540ca41938c2215a41af419186960e9a0c6c913128d062e1c0837f02763afc5f841878bce17742f185e9041e3c740428570830b17bc5a141838af210a208fc111023e00a209fc1bb027d06061c48c6c82f7188c33b41738a3e010a007c38b001d05c61038c5282c7161c0b1416d896a05b20b7c47d1cca1b2c00840e181c2095401b83c11e8e324a0b4c38d1a4d059e30887ac82a7054c6704163870e356a0a5c04d1d0104fe05f81da8277070c31b413982f210e209bc61d0a5d04d609281150d7504ce090896a8263163461b412d8b0e38a207fc39501f5015e097805681fb047c1f984c481f70c6c5e940f992f21ba426140e787d61302072c18f019f25ac25a80cf0981037e5c1818312b5036e04282ae81a70a942e540cf8a5e05a429940cb8a822502064c1ff0ba1031625a896b09820306027866c80ab0c6c38e405380aa014c0b340bb85f6188400440ab88fe351a054c86309f6217a053c6230c3a0de2050c3db0815027605781ee812b034c04a4047836a011c0d9409983fe04ec32f408f81ee12ea018c8e3047600c2045c38b0476345a043c0471881000e0018b97010e15dc5ca4087972e2e9a03cc587045e30ca03ac39503a21952039c4b5096e364a038cdd118ba238c1f68c8280c318842c383050b95017e2b085650bce185c19f405d8a821a8202dc1d10fa5015e30481630c7a1cb2021c5ef0be2173c2f68b69168629145bc87fd008627ec02d8b7d00ae322462d821500a2002c1128407133600a468f8141065a30e435a83930db62a2202bc9fb16e22de42f78b4300ba15dc02b405d96f217c452285cf192a266c180858718061e3c10a81d480b72e0402189fb0be229142f78b430b9e016c1b4889300ba182439286b7086d01765bc85ef168613bc02b405b96f217bc5a1857900af100c57740438be20d8c522401b804a006c0954005800a352c69a82911a8500ce18a8db6806316242b1402f87de1302015c38d10ad009e2ed8e90801f08e4094833e801b035c047400b8b1208c45f4400987120f2a002c0051bca0a546ea4005852e0a4c6e7400395ea2bdc57c8afe8003000468082670005000600082cb1a0e0b3468a82bf1a0a0eec0078cf9001632f40048cfd02aa001405d800d19fe3e043218ee30682)) (q (ReplayFast.packedGroup 6 0x316c2a08c890b0a363c2fc84091aae09244b545478aee0e8a2a2ca2909f628fa290c52114a114a628186d88a4f23642818a2883ff185c0f1889103fd149605b8d688a47397c2e04521959a2e744d28a930a3709ec14f45178d7615c228acc3f04e91446024804d0371143e2a083cf17ad14361fb83ef0a17347c3d384b503d6238a282c4ff09f22b642bc8b128a0312f40f5413598ee281202fc23500bd001e09a8007077f0fc41a5c037077d00be58385031259001e003802f0af204d41a583ef1b5a2bea1a5c02f0af20d2c57d44f78a0621ca1a5c0730981001e0178579000e04d401b834b177a1bec1fb83ef15ba347c27b8cbf0a8a317430787a689ef140c48744f1961213ec5a0447f9612140c497445382fe13c221cc503165910d61f883bf89820b0c25b84b907010ace1ec82b2805f00bc003814588be2cb2017c007026a15041a5814500e600bc6c94145986e09640b7803711120da40a243b98c46389a1a5c0370a82096461b8403080e05bc2048ce906d20e041a585a4870308dc112802886970b5c645845306950c3601b8be918ba08dc0144307802236a418341458a8217ec2b8840102890b0e6d1856080bf00dc2b0805f0a86151420241458bf61b2c0a285be81bb0ee41df4007826a161400380dd1806126416380370c3e313c186861f05863132186c30d080202e206ec0070c3e04d42c280dd187604d42c2800700e203743008dc7093e386c18080db1855022e202808a81bb04d4003861f0b0a0e042e080dd058711fc29740dd8c3e16142e08c4d0b0a01c401b8c5d1c260d9c6c7859b058501c600b83f700e203721c0c135000e18046e384970b0a0d8c6c783671b4a00dc62e8e130586130c30f849708da00dc08f843905f6351c2e18391086a25d217dcd57072225d2161c0370a820c7469840719b1e00dc2ae85e50bbe17641c04007800e04d401b858500e200946f183f10df60b0a156c73705590b0e643827105650ab639a80d51ae109762fd859d04ba15c20f5c5fd1b65001e00381350c02371c07ac0f503d5099662282b484b70bec1e540dd806e15942af83f711c5022618582c2800f180409a8dc70b0a00dc2fd8c5b1912150402880dd011221846c78bd704b60994003848c811301442a085fb006e363c5eb8d1f04b600a4709811f1d7202220fac0b103e9037609a80dd18b6322402885410b0a00dc20483691b1e12d42268d310c1a07741568d2100d610d206ecc5b191201442a085fb0b0a00dc06e8d8f17ae096c2468a4d081503763108c5b191201442a08585006e10246c784b51a62077417d84bb0b96037418344f59192140c4f044e191fe13662818aae89af2ab427d8abe89ab25142818b24826b04d4269cb3109f62de2268c03712e20bcc345849912e2171404e85a88997243c2818adc899320844388083105d03d628080f481d3005c7784047808e3bc407444bb8c4200dc17d863f017112a602581b88937028c109449189fe27fa246ce131a61122e1f984330082131a244c6171add12062f28547080a130a23cc61f006e204405c8fef0b891016094840488ef047c261444f8bca151c60f815b82b6130a09ac135089e10a223ac0c304e9114e0288c84889f100c09ac135089e0d8c23541358656113c09a836900e6130c260801b18c504d601b80730986130409a845288e713bc574424586020912227c44f08022af4237c4990c3e147429741e783ce25c2235c9d70aee280a233cb890aee2bca231c463169613b4443446389be1a32230c4e90aee279a227c3a3089e15cc3008e6108bf13ec5ba445987d600a2227c44f08af101c201840c8897139c70b87250e461adc2254453879e364a227c3a3089e15cc5ad444f86d20e8c2b9836314160e8c2b9844f09ce22aa227c5ef0ae62fdc39287230d6e2a74225ce8d05820e0c2a78e22863b0c746ab444587e62402221c5e5026a130a21fc43f168e139c44a443f89da137c441443d98f627f221bc4ff161110a6203840d82da0fe437d43b58c020ed45b54405822e00a21edc4fd16d90f5e49984fb12390f5647e83c189fa2afa1ddc82109fa222a1dac4fb1cc50ec627383a5967a13ec58243a396e20e7e27d8b28872f13fc7314381829613121bfc7830a110df662f896a86f7085401543658b0e0dec714435d8c3e14ca1adc27d06f10d6657084fb15dd0d5631181e900110d462818ad685ab080416a434f8a76155a1a6ce1309850b5648584fb120d08e60e882d4844f0e2c2628295097212dc11c82270051066e175819a85ff0bd417f434b815e0b841a1c06b04e90cb656f850312290c26479850315410bce05881ee85e3130c25c8e3f036d0bbe7998e3f01d10bb64ea883709ce2732171c4fb15d90b761ef8b8712cd0b6e2738ad685b330040b542d5978a03ea166c12709860afc26384b705990b4e63f89ce85a3094c5eb42cd80a20fe2039c5e500e509f63bd820d824e07e426140a59ae639d408e81e3098e14dc0258c0b0149062618486c280c70c6c0e38395041a09f41da80ef033a062403185048403140c27e8ad883bf08040ef42c78c3e311a0a2c7cb02890b163118e6c80af139c02b42c38c4226b2160c1050956130a14ac295067d0a5e0938296857f049c3ff802a854b1ffc19f42a38ab6186214ecbfb09510a5e01582958bd21312142c22d0055) (ReplayFast.packedGroup 6 0x1c30080370912091c055822f058d03d62b88e5f136902ee00483010b0e02ec2bf85c501ea07c411686d3026a061c142810c83e3002400180bb0afe0c042c38061000e180401b81f1045e0884163ce1301ce0de215ac2c7197d06ae70980e7025600a41f5880c81cf039c26140bb8012161c001849d056a02ec0d542b587160ad2171c2211c26130c08a8099058f0fac5a241ab800e00240018601006e06ac11782211c260b1a073c0e7023d0b1e201844c83570c042c381f100d215b40d542b58b0e0c04116842f0269096e2f88a4a848f01a470682b080f30e3c046807883cb0c042c3838b03ca1b4a0f8c24700d10796706822d0a2904d6123827481eb0c042c382b9056a08846c040ab803208846f44071806e04d470f4009800603d4038800880bf00dc02f40718b0a00dc6f383f100e2179463e88e280bf08d40b4400981ea017c00180070c0202ac65a800906b502ae001805f03e2096c07a80ab05f20792055c38d024e0b8a004c61f093207a46c2830b001202ac2e240f58006017c07a861f09320bec2c282c708fa313217dc00301ea017c17d836f06da134217dc05f04b60bc417ccb99174a0d3c50342f1917613f44cd425b800e295a09acd47026907c64038c9c81eb017c07a41358c4207c412d405f8006017c01b813515790b8e263870f05e10b361f983eb1a4907964c784ff133d04d624c8134828b21ec58580ff14f104d617c840103cd02ee25d859b1351019e05780b103ca0eb405d405f800600dc09a814518b2126430f8c3512e20dbc02f82f90916034c0f782f308f2183c0338433097e2194385414586da04d60018de3037a04d400388d3129622ec1a78954826b140c4c7856116520d3c59a405f893230d460a84c28007017c16681350c02000c0a28235006e0bea0a2c14500be0b3409a8601000608d401b82fb0af210e4166c13505c618046e382cc85c7051402f813507b600dc17184610b0a08d40b48dc90bce048a230c13500be0f6c16682e287b7001c186c38b0b0e1b4c11683011c1a0ae413a836f007d0b8e2bb813500be001c26a858507b60db4171850311b6253445b88ff0a3623aa177c5ef0be228da171cb2b061a28aa09ac05f026a0b8c56e414580be132a09ac05f006e15dc0a28135140236942c28d8f18ba32fc27a41458af2017c17781448873017c21c894e85df15dc02f860105de371c5cc440d89f613fc5b0430d93162abc28d8a74855b161c18080db185a08c415682b885df017c1778585061a0f6e0388d8f006e13bc62e8e1308ee0d2e27b8822861b017c177830d00be0d2c48f84fb12690d2e01b858500e231747098d8f08ee017c2f8803309ed0c3600388db060b140c51542ef80be15dc26a426584ca0ac212bc007143d08ae057846683ff049c6ba82bf098612e4115405f80be0d6206bc96b0036103202fc05f0016035c2bc8577173d064e0c6892309f624e20c6c503166d017e177825701ae15e42bb80070c02017c27184ef031a064c0ff835a8327035c2bb857904ae017c27184ef031a11fc230834b07de0fdc2a0803708d6044408f830d04a6184c65984090e5212940c9418d969e227473b83db0319017e00382ef0af2035c2bb845300be180412b830506f207fe0ff8e751b1e12e4186405f8a8200dc11a805f17d20fdc1f786171a2e3494202836584a6084c051852505110c1606b8305000e15dc2bc80d705de114c2a08a5f06de0d2c1fb83ef08d60414303872506ca1adc241446b898625ac235448397da25844f189c90a3626fa235c0370bb60b461688e1288a72e6c52789a31522146c56542ef88a6095c31180d70af211ac05282ef041d11ae06b857908a613bc1b9846190ee140c41241ff823a07fc26343058af2001c182445386da035c12b84610aee15e45cf800708d6114a177c1e90c4625ac0b68e6d022a0bba235ca0b03d20e245f68261020a08540dc8c8b01ab1c3c05780d508cf0eb41aa44538af2035c12b8461071207a40038a5f14b225b44db8a151d1a181c082872503661b14229446186da035c2bc800706e60c161b2830512b217c4281803310ed0d96517850311b90c164f2850311950bee68c805e84af035c2bc85051721074e27f8a2e81af0bec06b861f0b0e00dc18085c30b96166c2ce879282f3095c3698fc70021035e17d800b05f6035c11682fb01ae0e2c2c383010da60dbc15c8f1d007e09d206bc2fb01ae001c2bb817908c228ec30387250d6e074c10a8a51189211aa0e9c0071476181c397862f0e4a1b1434c8587159a294454981d3071e120a0e9c007159a119c4a581d314a105e617d80d70602161c300800701be05e41108379006e101c08f896a82f30ac478e827506f205e44b540d785f6035c030862106ca0c1409685e1089b397c2604365800e0bec70f80d70b361884203844d060a04b41b28010860b0bec70f859d00c20c141c38587044208bc1468c410569035e70f859b00c2058c06b84a285f7151c6448abd0aae08d42c28d8f18b6001c3008dc70c3e1544291859b074e0bea2abc54718b60fdc2c28d8f0c0200dc6e380070332155c2b384e309de3174709847710d6140c40f4567991218046e382150ace09846574567800e234c2b0c0070a0613f451245578b0a316c6c78c89006e15042fc896b180e1024124859d075a07722a8c037074e)))) (q (q (q (ReplayFast.packedGroup 6 0xbd4146406d963a1e744ef400f80da002c08980c500da002c1b181450352003c116829702260d64260844f0302176c25b82d0828b01b4005811306c608b415f83df000603140a241818302073c3c283e50eb106a62f483350989044e036822d0716044c2c386d304f20c0478e80090a29044e036822d02260a5c38f806d045a044c1c58795044e04a419a86bb0982176c70982530802084c3818570822701b4005836307be044c1ef806d00160e2c11683630006002420181459476181439286fd03c9044e3bd818080db0dbc1b6811300da08d45f4861706c632242a0823f00061e541f783f70352077400f807b015a02cc188814483bb34941b28028835301b411a8c8906c607720c6c4bf0bd505163ca83ef07ee051c0148077015a1ecc3bd800503de067c3b2873f03521dc2089c06d0a820fc411f406d86c60dbc1b6806c821b043426040e589c62152036c11300da000c22b8a3b031a0d6412380e50ef6049c0fc84c507be05142a288b114b905161ef80031476180c39186bf0a4222c44538a9b16b203fc56940e5817e03940018a3b048e180c39186bf0a42051428183e5116225520cec4e3110d063613e861f093225c429782f30a39044e1958113041a31620c5c0bd0a921202089c0ad03ee044a036c36f06c60db40364085833a0e12036c06d14be000c30287250dfa07c40428359041e114c0c5877b024e07e426283df0f3a2eb20c5ca5f0006181439286c5031a062a0f8c40303b9021613e8084834b088c119833d069905460a88d9c80db0d8c036410189fa0692036c36f048204041ac824706da000c51d86030e5e18bc29081f114ba211c4b78a1b1162326c17583df042a0ecc5ff829703a201b20f8c0030c061cbc31787230d7e1c9438381fb03e222c464d853b10260f7c1f38215052e097c42e87c114d608bc55d425f8a362ffc47881d1109d091e27184ef110d07c6569872f0c5e1c8c35f81f103f50906099810103bb12d44b5816d0982045c204836d074e077412080ad016601ac1888335067a15a413a424190ca2dea117c31b00aa12c405541fb930625ec41980ff132d07c61758d2f076501fe097807f17a5040613e836d0201079600180e70f3a074e0e9893709f624820e9c4fd0a062c42080c36f010b0d8c20181490006021426084c70bb617942f484b9096e04a408080ad01661ecc0cf878503de0c443a9875b0e7a06a60978240820300a464f8100810b0f7c04281818006073c3c2875f194e1d4a042c3f307d6349408685490446094c0428212821b0fcc1f58405069903ee28d81c7072a2dcc0ce88b301f6205a080c2530426028c2b840f9815e0eb40c040bb8c1e17ac65c8100810b35ac6124009850a0a5c3ca832107e61162001c0bb0006021400385730a89000e05d80850ae6277c00180070012043408e8e7701bf078c07c4009800602ec04285730012037c20183b10c49002605d8085000e18040e981e5021a0de42f886070e461bb435f8003000e100c0a48573001222840d48b5083cb15cc13e80e683a702ec04280df8ae600241da40ab8d7e04bc5e9834903f60b2c78c8693091e14fc2578508810b002400381f103a6079412f80ab03e2037c0048003006e099408e8e77098e39d422183f30956176c709843d04a615c42c682af010a08bc12384df0a762c7c2568b64855f09844b3854f118a2e12132c601072e2e2a12fc00301be28f405541f181be043473b800301be001c08681e3023a03e607c8c2681bf002400380df03a602ec06f8009000607940f8840312d62e2c35788a5020a13b45f641f183e2001c0f28e2483e3002406f81e5087a10fc117824703e2225427f8876848f2e3427f8b3283e317c43038723025e1bb439286b703e22e1c267422f886e2d1a0f8c00903e213e427f8b1283e302ec06f80ab0012000c01b8b8517160d3c4ce82fd062a2e341ef83f307d61e3410a8cbf04a630920f2c037000602ac093838d03f213141f983eb1a2e088c65f41d383a6291a06fc0ab0012000c0038a5f04fa02ec0f2884501be26dc52784031472112c50a41e58006002405d860103ca100c22f8e6283cb00240f2887709f6223a0f2c0070c0202ac13e83790012000c00380ab04fa02ec0a48a5f006e188c1c481e902f639b40f284e716ae2d545a789f108860d3c4ca82fd079603cc70c82df01e9079630387230d7e1bb427881a982f6141c311812f1832133471385d30b162f4c17e81a88357179c190832307da08fa0c5c8dd12a622e4481862b11d9043600183bf015615cc073c52907ad017611b805c81bf001c52a40bb877e000a055c009032502165c284df169d01c670980e680d313040c584c68013000c01b800900d20e2c0388127044e0fcc1f5822d1a2d01c6003800901760794034c003001202ec01b8601000e161c180806900c215fc2e28247045e088415a8807010901a60018009048a02ec2c3849d092a01a470f86211e4a01c47138d47002101c61b9838700e101a600483010176161c00180070c0200dc034838f00f20b8c12340698006002418080bb0b0e001c3008037055a02ac034822f0442384c086861101be06ac2618e6b0bfe32e2086c0090c02001c001858701760c04055806904421274042c08504c901a612380691c1a0b84157825f00322ec2055c009000602ec24e83010b0e) (ReplayFast.packedGroup 6 0x288c27d8a32801f00ec0dd80550076003c2f88053000618040fd80570c0a1c9439586b70c760164045896b020a371c739883d105620e40ee883681170674054405983f626340828e730465015e0fd85f1106a0c5402b8851041a039202bc1f71319015601d81bb0076014c13e80030c4a004c119403b8be2014c00184ef0076015411386050e4a1adc02b896b177a041473982d5177a09f44dd405780a6003c27384ef0076015400185f10c0a1cbc31787250d6e180402b898500b20d44484405984fa27346e38e7315ca05745ff405780a6003c273803b00aa000c2f886050e5e18bc39286b7131a0fc408284c11ce617945ea8057010a01640e8850317fe2c22042c99109fa22ca02bc27d0445015601d805309de139c0018055177a2a9202ac5f1154626340828ab50c0a1c9435b8e73138609f427e88f6807717c400186050e4a1bf401d827d02d2014c01d827d09ce016a01dc5f10006181439286b70dfa014c277803b0df625ac1ef81050f3a39cc0e089d08077014c273820e8063270c4bf8c97156d003e01d808b001e00c42818871001e17c400181f1063613f44254031801e01542f88003104207c418d881a801f014c277803b0006015c11380850062003c53640858be2000c30287250dfa021428181090df60f7c3ce8b288213021402b800300a6089c27384fd14f502162f8800300ae181439286fd00a6089c273805502d2239202bc05309de00ec02a805700620c2202bc0030be2015402984e700ae181439286fd0a06021437d83df0f3a2ab2042c05309ce17c40018ab703e20c6c532405791ee06ac47e403184760fc4018403b80aa014c02b8084802717c430287250d6e39cc34180390e461afc18a8bfd0e0e14ec4098ba3042e00ec38e81090a0613f41e684f3002612cc2cc84e307d102160e185f10006181439286fd062a3a24082896b098e0f7c3ce83bb131a021428180ed90d6138c42f4085903e138c40e405780a613bc27380550be2000c30086050e4a1adc02b8085177a0b52042c27f05da1d0448440578be2000c30287250d6e1bf402b86fb12d60f7c082879d1ce6231a02bc5f10c0a1c9435b805717460f7c26381051ce6021201dc0390c0a1c94383853b10262e8c10b871d01da0f3434f803a846720ec27d8838845f212427d884a844f17c430287230d7e0c6c1ca834702ae1952107c003041e088e4ec84fb13d5083e2f8831503e20e92106c96b03ef041474441f18c0a1c9429d8ba30f061c720d5cc670df502f62a080bc83030e6c3534165824a0454471405380a6015405f410198ea289a029c053001e04045d24053800617c408086030e4a1adc029837d13c50406712800f02ca04045bc416582ca07ec71241659c4a014c0018e150e4a1bf40b281698df60f7c3ce80e682cb39fc029412f90161e72083c2350eea16240d580ff824605a2029c05500a602fa07dc1f71341014e02980558c020d6a029c05300aa0604055c3f1056609c4161409791ee140c5534085918613f44f5405b80b2140c27e8b0080b30784494405793de24ac3a0887e80ab060417780030c061c8c35f80571c4a015430187250dfa1c1c396863d0e5e18bc02c84d50c061c9437e879d07be1304255834b0c061c8c376812f099d01664c98ab9125a22045a681d117c22ffc117405583020bbc00186030e4a1bf439186bf00ae0a6c029872d0c7a0e2c116802f00aa23fc42c87bd158e2f843ce83df007a01640828107067e0c4c0554059825e059402c82b280ab000c0c082ef0c061c9439186bf00ae00bc02d822d07161bf4177853b0f3a0f7c14a8105098212ac02a884d050223aa03aca3507922592029c60106f209f4029405b91362d3407f8a8c80a738940c08053060a014c0c088da80a7016c029820d03020bbc0018603010a01d40c084d880eb1cbc317850301f608d400185851b4a025c62e828b00ea212428d882c80eb01d40e88973076e0b9c00240fb90e60744397862f165a2ffc4c54085830223fc106805b03020bbc00186030e4a1b1445b862b11d5016e0c082ef0006180c39186bf00af2d4c4518acf01fe2a52029c0bf041a0604107835900a6089c1e082ef0006180c39286fd0f36214c30187250dfa1e741ef879b0a761b14531805509561314082831b12fa2a9c13d808500ad014e1ac82270a062ca400182ef0c061c9439186bf0e5a18f4397862f044e140c38386c50dfa2f840f884fd01f6212440981d100b60edc029839b0732088c34a422f83a2016c1db805307360e6417482910ef21e5c2c0422785de000c30187250dfa243c4a2879b123d088e17482910ef216042348440841f0604567894d1146000c03a8a9482f3161c116830107160ae430f8975074e00440bc8f3c841b18041bc820d011708c4045403187161e5401881290529022e3ba85891b1e2f1c2b283f701150836300837903020834525835905de000c30187250dfa294c3cd8a2a841b08b40c082ef0006180c39286fd09aa08343ce83df04110836001838b0f2a051c6ce8b53025e228a104c3d9081d07fe30f820883f71dec0ff41f98c22183c08940338be200ca063c0c7049500c63ba803083ef0a0c54741f187c214f42a941e589f622320eec4851c2106a630487250d6e1bf429d82dd0f3906060078e24828b0f7c03640e589de0392089c2b9056e)) (q (ReplayFast.packedGroup 6 0xa92050c07d033e0dc41b6819b01be0e9c69d82690141037e1b8836d067a0cd40948117097e0f3c1d38d3b023609a40c586bb080a15a406f840a8167072c0598b26819303240a341a3825219b20cdc19f06e202941964147904e22a442d819b106102864b584c3028e176c2f482630142071419f419f86da003a03ec07d04e231640158c790ef601144324147898625ac05ac5db181d01f613e807c812f093405a407d86da0dbc1b881f3033e0f0c47488d7018a0d6404b807d079e051c2028bda833f128405282d4833b2fac6f54197801e26c40078baf153e2b543158a6082a3003c5d5411b801e205205ac151039102ce2bb8575023501ee05a80b3001e169403d407d874e11740648df880f700dc03e807b074e203c69d824c83030b5c188417d8daa0ac20b4c8f114f2020c4bd410d9c2604320aac51d0a6105466f58df10526353a064c0c90af215dc44e414d9672140c4ad4145859a1312090c59f060609bc0d6411b89fa2dfa087c00505e1042627384ed160503ee012850081df351476584da81c714dc29980e30b7a11c425240eb9afe054467b40e594ce0cfa052c0e5014a109c20d842119d9039605280e5083a105467a40e599e2108c70040df816e0a2410940a5814a037c20b841919ed037e679841f1c1100d601a8dc4819322a42ba889e812f077c4308096818f371467b81551b3902967018dff084a33ba04fce1b015e377204bc09709d613744424097912e13945a4408b8cde14d2042c0b7075901d64718d1f0f4d015e58084fd1231014e3878f3316c614c201dc40d161e13e458d40398982305461e402f8bde05cc27e81e0802717bc64c8042801f003c0098a2d09f6290a007c02f0026003c01c80bf1cee00ea017c00f06de00bc0098544805f000c009802f12d61bec08283df00ad00be01c8013001e000c029802f0e4a1bf43ce83df098e047405f405380a602fa02cc2150aa900e60098100805f18142f780751365004e02c808b005e004c00781d3023600e202cc01313c60c5400185f11d120414045802f001e074c01cc96b007500be0528013007200bc4f180030d0617c4302872f0c5e1c9436280fb0be2000c30287250d8a1c8c35f83c912ee383c3298344805f004c56480131562025c0428013156200e40078133005e016204bc0130072260400183c913c500e600981d3001e022c01c8e770076003a01cc039001e014c045c0131639021627f8ac280df01ec03b82b68027004c0078133002617c400186050e4a1adc4b581051ce632ba02cc50309f623e201cce77001d00be0f1811b071a06e401781b28063204c65487790592129a017c7271961004e007836f005e0164009800f011600c41698a3d118100c627484e313d900be001800f0062004c02c8039013e147c2f886050e4a1adc73981050d060854397862f029a025c4c6819305aa00bc271808517fe068c037402f931a0b54271800b005d027e2f886050e4a1adc73981050422263404f84e909c62c0a04fcad709be2b6a01cc0310026003c01d80030be2181439286b71ce61a0c01c83150e461afc3628e75095629cc38e81c71c1e0d1429f80eb019101be2f886050e461afc18a8bfd0e5e18bc395863b0e4a19040378bff0b6e0bac70880cd0b22163c0c0863880c7002c15640598026003c02c8063011700ec0de406393ba0166009854d0be200c400186050e5e18bc39286c5001e0534045851f0076016428184fd00c629c202cc059124e13ec4734097898617946e4408b98b2004c0188003001e05342a6819714e6016634185f10c0a1c9435b8e7300720c5439186bf0d8a146c1ca81c7053e0d1c07781fd043e027c08740138006003c0458059012e039c001800f0116016404b85f10c0a1c9437e8723029a004c046831b01c9025e2f8811d01be131c1ac83df09c62e8c5a840598006053404b85f100b1022e0638521018e022c00780e700a7047406f8052818f17c400186050e4a1adc29d80c7195d022e001808b13bd039645e84fd1379031e73982c112cd025e04b80131181025e49e85031632137c582408b8352277202cc0030c0a1c9437e8145164100c60528031012e003c018805909c204242a080e50be2053400186050e4a0c2404584e30bb612dc5eb845104ce09ac1318def1bea33dc6ec82bd0522031a084c03100b2002c27040e587e226346b184c102220b0c25b819f070102961b7800e81171adc261808b020a140c73988be8117130c0828e731381016602c8031001e048426385f107be000c045405980620162046c53b06fe154a02cc0030be2016408284c707be022e5d183d480b317c430287250d6e39cc45f84fd138900c6555800f006200ee01d80558c2a0292018c00f06de000c0078aab023a037c029803100aa138c1ac40558be2047430187250dfa131c1ef879d09ad014e0f1838f037202343cf8e7480772f0c0f18e75023a06e40d984c7142e0fdc0be8e13178e1c9a007c00f0076079443a403b8076014c277800f15fa100c5d2403b80a6139c5ac800f8076003c42084fb108500ee01d805309de003c02c8055177a06c202cc03b00a613bc007800300aa288437d83df080620045d1852680ab139c1b0403b80a6003c27384ef00aa00ec5de8a2080ab014c13e8003001e01544b581050df60f7c528805791c226e202ac4e70077) (ReplayFast.packedGroup 6 0x1a0a067c23100ad032610a8056815f1bec07a40ad847a08a4014407388da111c1ee4039814617ec05684c1014601cc01c8abc815b02b40518259015e15c423e825d019201cc0f38abc8193153405180af02b60f3c1fc8d31085a06b2056c0a304b202bc2b8847d04ba153405683670752032426088e9035e100c23740c98bd212d41b487ab06bd02be00485e50a72110c26083df098604142a986270e561c0431686050b9e0cbc3c540a38086003a04ac15702b2338a049cbdb02be024c0a9815d1991024e0af81cd198501e619386b880cf17a4192832702b6130c15a812a809f049402784c480c307b4071404982b60ad2006c0490019016602a8bc280870024001804313d228c453c85f107a22cd2021c4ff008612445458a490be20f445c74043808600fc31181e9073a016417e837306aa018429980f3058a0c0c2498e1905be1ec428e82ab08ea1bea030c05905fa010c01f8355010a0eb405784a50589016601f81e90c46010c2a6858b1c4e178426080d502cd010e01f862106e6010c0968061012606b2021c067008617c44ee805907920f444bd4043808626e2033c03f06e60c2c31081e906aa25c4033812d00f21c5c03581ac80cf00fc1ce806701c901661e489ae80870f244b7403f8012000c01f89e90a06000c467803f80b20016002805701cd00c60168390800b001449384fd162d00160048004805f0c640184005837a001400384ff09f6064401781d300862e8a017c3df04220c5c37d802f03ee131a002c00f18b20d9c0028057007e0254073403389ce00ca04ac573032500fe04a80570146115c51d803e814700240de40958012015c40081bd007f181439287230dfa039c05f81d3062a0232002c003061600142c3838702c609141b9803f02690016064830b012a0bc4051800481930c2c2e28c1701923ab40874027804e0952040ce65010101fe2f9807e81930dcc62c830b01ae032471985c48193035c04a8621019e261c0a481ed0616314438483af092e02e415d80f51aa237640648d9c81af0c2c62886210012015c1e586170b8e125c08980d70a39044e3108532819337d40d08662812b305c04a80e280af134c005805709a60324086c9310bf632242a08be904b2322c61b83690c1e143c1fb8ce901d202b40c08342820f046425440ff8276036207ac0f509ce138c43440f588e6221a078c5e502ca1312076c39d1c320b12074c3f707de01d2059c0b309be13a457440b381662bca072c0471c7e03a46b2404783d20e2402340e38c4614da06fcd59002103664b5816d096a006c0f5812a81930d9c02b40b389c62d2a058c3c50c3101f607684ef05b5015e55e80570b12003c3d085df0551015e02b800f02f60b1423880b30c1e07a43118389016201f4071822b094902de4f481dd13ad02d617e83028163015c0588389001d02ce0f483b90bbe35642b1801102ce1c5c38740b18b0a25d42ef8dc88143275c24289e880af0024050807d000602c40de80bf00ae17c418a820c816306f405f850309f617c418a820d0161015e02b84e305a902c648584e31251028600780090162249c27e8373014102c627d85031275028651289db006621b204fc3d3011d008600f80210a9502762c28c02812f025460b8536811f0814382408787c600c203ec3f1058501ee04880870a6d017e19a818c808b00a404780f109b500261b1805f00f608d40048dc90bbe0664022830c80bf0db41b8800900f608d40078d3b1b92179c2c28c5d190e0e9c145805f0f2226c44ad8d2b1672020c69e405f846a03fc091805f00ee06743be407b80f60db40048179033e0db41b88a9f174226c40cb8baf16721b243148583170501ee1b68371001e34ec004836f00fa2e4c03d82770da634aa03ec36d06e2003c5598ac480f72a7c4568a6103ae19947074065900e07fa022c235071616240838d6305ca2f1c1fa85e50bb2044c04f817c801300240fd836d06e20106007814c80130db41b8800f175601041b68371008a08b41c5806500f60022032c36d06e2003c69d806506de2d74456895b153e2b5411c8a6080cb100c020404586da0dc4022811b0349011613e836d06e2046c02080450bd20cd40a2404586da0dc408d8041008a0cec03282530986131c1f98e1280cb046c26184c70bb6179425b84b907e6145c24d8028808b0db41b8811b00820cfc022825307fa1012022c33f06da003c1b8811b00820dbc0228065022e100c35d8925021a084c051828901ea02dc04e8154808b0cfc1b683710236010413a8d6b022e04a435d821307fa00a2020c37100820db40a8404186de028401f827100820e3409380e5036d0106050827104e60dbc01f8041008a0e2c06f8768808b0db41b8836f014209cc138826b001e010469d83a706b200fc022833f0646076c394872103de050c5db80c90396025a022c36f00fa028430a80b1008a030c03580d90a6d02c6050804104d625ac05a84c4812f35ec6cd814f1b8501061b6837106de01f4050827304e209ac1ac803f008205d419a833b027201ac05680af01620eac3948d79012e087415c4097801e34ec144818b087602cc04b40a184fa028206fc187067d028606f80a1033e397c1b8836d12d60cd41d38d3b023609a40c540df81421bec06f84c0828f0bfc13a40df896e1b42050c359014208b41c580a50346))) (q (q (ReplayFast.packedGroup 6 0x39dc00e8017021a12d426083cf096a00b400f804f022a1c2401484c1000a2f1c1e1402182ea01ac06881b4803b00743068194803b1bec73b896b002e12d42fb83cf022a0dd473f8005003a18743b0814b013a014c070401f92d6045471f401d805a00145e580c4800b100c0028017003a007c01080430299001600e8017003e0084021800516290086010801d0df60fc44fa86fb07e2005c12d800300420f7c034860480431bec1f880e7000b007c4b586fb07d60014076839d058a045417e80990092030c1278274803f00740028017021900760d3803a8023007c00e8022800b1bec73b8021003e009400884b5000a0ffc105806e800b00142fb814c804339dc012800507d60fc400b84b512d611dc09981110652100c01b8020804b005c0088025096a03f4022820500e1011673b8045027a044475c8102808b005c008802507d60262012c3eb07e2007c00e8403004a00dc384800e804b12d401240378bee2022012c08f00120ca2008c0170df62dbc00883a7010a100c6a380b4802f12d4022805b00da019c37d805107d6009426184490022100c0048221002e01241878037024100960338025008a016c37d85fd096a100c04f407384e206b2036c04500da10a409d406d831e11ec73b805b008a00942fe84b508060fec047860d0102355c261851900f63b6202dc369008a00942fe84b500da016c010c01f00ee00840fc85ea80b7019c02d86fb07d612d4222896b022a00a412880670df60ffc037c42d028d01b6201806680b725ac25a84c102b6016a034c7250dfa01b2033c16d0df60114336405b8012005a022c27f02da009425a804501961e9c2a1802d0b1208c4037850a808b2ef425a84c107de2dbc005801106a6262200bc017025500961938325063e178c6cf86fb03aa019c07480c4804700a443e812a802f0d9c00b83ff080617f400e8435097a009418e8078802f016c00b8141064e17f461c40178bfa009400e80170046011423d806911ae00c428c4069802e007401285fd004601140798017004a03ec61b83f880b7016c00480d906ce037c46b4059818e025402c405b80460074012811e80b3335c0b08d8880ab0f1471d404b9956029201ac00f0c46004c001804b00aa015c02c836d006a08dc13883c500d206b4151403580b2188c11b8097006a01a202cc1e9073a0e242888225016501560078055058a3fa40bd40558012012c0a480a30026000c0028c4b04e201546a880eb0991015635180da80970dcc0074035806a354201ec0730c11004e00980a306d2004c01e84fb00b6012c2738b0a8097000c43a886b0bde18145d1872507be1adc2638c79020a20fc0b5822e802700f427d805b0026021c03e8b2103c635cc02a80591cea04740838e13021e015c114804a810f00f427d805b0006021c02b81fb147a263410a8105015a0ccc316872f0c0a17bc58540ad82122762043c39f007b004c02d803d001e028c1ce8373010e10d408d408786e603d201ec0ad0026016c00181730c0a1c9437e872306d2038c046811717c20c4c1bd86050e4a1bf45f0803d07be1c8c046853b0e0e044c27389eb16021f841e4808682271bf45f0803d07be14ec383811304661d2443680879c420c6422a808681c72cfc273888c815b004c02d800301c62c840f18d7300b239d425b84b916e2015c056804a81c7038c08dcb3d09ce222a071c1730c0a1c9435b805703f60854071898d020a0ccc4f5810989ce08ca071c0570f8a089411b80b39b562d1202dc0b30006016c2f786050e4a1bf407181d28167016c27180b309fa140c10085290f9a10d2059c0b30eba242c21a8932816713ec16a80e70eb210d2009cc590166046c009886f09ce2cec27d8108802728f45908b1d00260f7c08b8b5e824705ac539411b89fe13e426f8b008233001c072411397c2002410c8232821b00241bc40ef800e1812071c0af17c1036e19e80da81c3009c37d80e101c5014e2a082a88097012c02940bb8c2e02ea070c3f10a19037e005810c81a703241c14049896a012205cc4b500ae25ac2608111022500ce574890f04ae00cc4e940af842a001204ec77f18c501961f8898d00c7013407b4031806201941ae4031806201944b840318062161430f8e5901a500c62c280090c3e069c2898dc701c226b42e1849f013a1b7c077806306ce00c2031c1a71b8e05342c2861f01c2170c4d6849f0a26027405c859d0dbe069c6e38063182e317408c8003001e0dcc75c80df0d2202ba04ec1a7013903860d38dc70a261c7c34540df9aa234740b440d396c63fa472440738e4a1adc19981bc80cb01942c2861f00e614ac13685ca813b371c38f40738b0a30d403980d30b0a187c296809d01c236a42e140db809a04aa069c61f0a5e1264069806506720f1406d811a81a7161406980df034e397c2ae40d38b0a187c30d864f01a630d206fc61f0bb2182a032c5850c3e1fb4032805703c60532032c58500ca0f1c00483011b92177c06f84990a5a046e6e3839081bf32242c2861f054230d448880d280cb01942c2861f077a0f1406f8330813b161430f849701dd0196644809d0b0a371c03281ee82330a1c6378c28822f000c5d1411387de0e02087c3c3069903de09580f7098103be6bc861881cb2ddc27d8b2e803300640ec40e3896a17dc06bc6fb09860fbc07740d58192) (ReplayFast.packedGroup 6 0xe003800307ee2662003c4b50986001c08a8018800f005c0018007002a0024095800f0df60fbc009800d00e9004e30686111c7e008c3d6802108920c1a006c0130019005673b8018800f2ef4001c36b018a100c00d400186ea002400a8367003200041aa83930e2e00740bf80030d8e001a00ac3c70e120bdc311818908f6022a000c37500320d9c1b9810503d20e240d980151b2235841ba80010e4e024a005c4fb0015007600a80468003000443c401b8002039200cc0010299004e00087f6801f000458a400d80021f6a005c0011671001e0008a9e80072834000c003001e004c00d87250d6e000400481bd01a60642000c00d0c0200046e380128003001400e8007039e003400080cf09f6000c00d87250d6e00243db87d90ede1e2439c80d3003d001e0028013004a015c11b82251c260854006800100361c9435b800909f6002c00385fb0031001e00385ea8017015c10a800d000200b437d800a800f00040038072804b015c067800902e203c2005c0010016006c39286b700120062006c00d0027001400e839e801b000c5de800f001602aa001c36700021c2400184350c46009400e800d12d605b407380231ac9003600180250069000e3848001001200a402b83f10006089411b8bbd1476004c3018725101a1adc0064029803a277a012c01d019e009400a89de804b007406780e6803f0d04003801b0e561cbc31d862f0b6e38445ff8c71059e009200ec031007e028c00e857300361c9437e801f0bd20c4c18f8029025e278a014c01b0e4a1adc4d5401f966a006c39286fd003a15cc5f08215005627a400e857300361c9437e879d07be29e400d87250d6e0b6200ec003007e2cdc01c8b30803329d41c189e0802b07a4311801d0a663fa4162400d820a007a000c00d005e00043008015003225aa00ac00d0002002410a80130051000601780cf001e0dcc1ac802f00120034001800f0002005411984ef0c121cac31d80a10b7216d450382e70b1a15044dc80030c121c8c37686bf13ba0d541318393196601fc4f94015805e000c06a8359001a003c00182150066041400a810080672d9c2778846802b0e240f485110c46364477882a701f100060008009001a000c10a89f714be181439286b70706005450a403189f6001200ac001001227dc00180d5005d003602b802e800300bc067800f005e18046e38373001231ac2188089001a00c430089dd12362264591899f0216020c00a8000805f003c02183a2805b0fbc1fb8d1e805306f413080be8017006c39286b7001600a402b8215183615046ba8d928053006c39286b700ae08540058333020a2632005c009001638bc0148763086900a62a0800b1bce27dc02b8e6507e2085400d800700520d9c2a08de11c5e015c2fd87871382140c45f888900ba0ff405d83808053278c395863b0e4a19042db8e110532163413b89e908b6080a005c009005227dc1b3801b0e5618ec003800b016e272a005c00b001200a44fb801b0e5618ec003895f12ba04c43a84029801200c44ee401b80521bec1ef896b020a005c00380ef0b9e1734016801b134a154c380862d0012005c19789628037001c016801b001232bc1e4839e805b2ef400d802d09f62b82016c0070c1213bc27e84fb124e39dc43d4025837e119406683a101360092014c00700261822012c0250485001655e8005006e2e0a00dc00506d62e0a002c01b000a00a401f8b70805300a457783f118020324001802915de0ccc316872f0c0a06142018b78800b000c0148aef000a2dc401681730c0a1c9435b8057185e2632016c00516e200a45778a3d00ae2ef42318215030a00ea002c0051336000c1e44005800600cc0148aef0aaa00140c286050e4a1c1c37e872304360a3c3fc8b1716fa004c458808d07c6115418b802e805300a45c18377005900a6001802d06d200244fd8601148a00a434180c916e100ee1038a888067033c5b8402d806600244fd803b1706224c0168173007a24ec08580af17b900f601d8b83001200b40b986070e4a1adc4fd803d16e2015c10a8383151100f601d8b83005a05cc2bb8b1707ca2de401c8b81090a060a01dc033006f32845bc403398d22da2016c02d112613bc27584e517062da40d38b42805b00b41bb8b82805b00b45b887fd09c602e45a1402d88261534016889309ca03145a1402d86d20ddc014c0a31705006e00489fa803300541b983690081005662c833d0062019413880150036156c00c8029006d006e19e80628033005401682710062156c014801917ea04640864019867a0194138801500323fa40254019867a019400a802d015200cc1964015867a006c018806504e200a419b80bd0da200c419e801b04e200a4026854100320054246810d014e018419e804d01ee14dc2ad80548053098c014402d867a01940398019002a01347098337003603dc2ad802d017a286408686dd17e900b6026833d0256019403980f70ab232e42ad82710de2085401b803b021a0d5c118802c80770d9c2ff4037867a09c4378821501fe04343d08263005b006400d8105089205340018037021a00b406e8059051608bc4498847106621ec5e788a6806f000c06c8013007900b608680a7016100a62eb85df035a05bc0018571175500963ee84fb0ff5008e0488ca4802b005409f401f8246277200ec4b50986)) (q (ReplayFast.packedGroup 3 0x6004800307d6000400d84110016004a001c3eb0002006c0bb84111c6e1bdc001801280370034008800f801e2af2002c013023a001200cc47b002f00043474005800a07d2001c1370005005672580028027001465b40118c16000a007c61d000500362fa800280170a74001400986ee000a003c00119560822002c3750007002c00240018012001c001810d0002003a004ce770032001e4b580070012030437d400986ee17dc00184b5034e0ffc765851909b5001e0038377004e17dc00184b501ad001e1bb85f706ea121c2a084070c26183430a861d12d61f5c2ae855f00be0044124400386d6001c00181250031) (ReplayFast.packedGroup 1 0x4001800f0022176c21584c08007003c008800d000d0006000801b001e006429740018006006c0028001000d001600d84c7000a005a001c0151579))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28939 : (runProg 6 (evenMask 217) (s28939,get4 s28939 0) p28939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h51 h63 h64 h79 h84 h92 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s28939 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4660 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5403 u51 51),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1797 99),Z6152,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z3071,(R Z7810 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z259,(R Z4871 u51 51),Z259,Z259⟩,⟨Z1046,(R (R (R Z5561 u51 51) u93 93) u109 109),Z1046,Z1046⟩,⟨Z2030,Z6484,Z2030,Z2030⟩,Z3469⟩,⟨⟨(R u65 Z431 65),(R Z4987 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),(R (R Z5717 u102 102) u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6888,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3783⟩,⟨⟨Z602,(R Z5243 u117 117),Z602,Z602⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7176,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4745,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R (R Z5453 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1835,Z6236,Z1835,Z1835⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z310 7),(R (R Z4893 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1107,(R Z5587 u102 102),Z1107,Z1107⟩,⟨(R Z2077 u102 102),(R Z6596 u116 116),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3521⟩,⟨⟨(R u106 Z482 106),(R (R Z5008 u102 102) u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1270 121),(R Z5736 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2459,Z6919,Z2459,Z2459⟩,Z3854⟩,⟨⟨Z663,(R Z5299 u117 117),Z663,Z663⟩,⟨(R Z1579 u63 63),(R (R Z5862 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7295,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4802 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z915,(R (R Z5483 u51 51) u109 109),Z915,Z915⟩,⟨Z1893,Z6308,Z1893,Z1893⟩,Z3341⟩,⟨⟨(R u7 Z337 7),(R Z4941 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6731,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3579⟩,⟨⟨Z535,Z5040,Z535,Z535⟩,⟨Z1341,(R Z5793 u109 109),Z1341,Z1341⟩,⟨(R u121 Z2535 121),(R Z6978 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3992⟩,⟨⟨(R u7 Z714 7),(R Z5341 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,Z5988,Z1640,Z1640⟩,⟨(R Z2925 u116 116),(R Z7457 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R (R Z4465 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4840,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z5508 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),(R Z6396 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3388⟩,⟨⟨(R u71 Z369 71),(R Z4967 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5662 u63 63) u102 102) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,(R Z6789 u108 108),Z2249,Z2249⟩,Z3658⟩,⟨⟨Z564,Z5205,Z564,Z564⟩,⟨(R u92 Z1421 92),(R (R Z5818 u51 51) u109 109),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7056,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z784,(R (R Z5368 u51 51) u102 102),Z784,Z784⟩,⟨Z1715,Z6068,Z1715,Z1715⟩,⟨(R u121 Z2959 121),Z7634,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4589 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4704 u51 51),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1808 99),Z6176,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7844 u108 108) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z270,(R Z4876 u109 109),Z270,Z270⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2047,Z6504,Z2047,Z2047⟩,Z3473⟩,⟨⟨Z446,Z4993,Z446,Z446⟩,⟨(R u84 Z1225 84),(R Z5722 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2412,Z6893,Z2412,Z2412⟩,Z3805⟩,⟨⟨Z621,(R Z5262 u102 102),Z621,Z621⟩,⟨(R u126 Z1542 126),(R (R Z5842 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2816 126),(R Z7200 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4272 u102 102)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4750 u63 63) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z897,(R Z5458 u102 102),Z897,Z897⟩,⟨(R Z1839 u35 35),Z6252,(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z3320⟩,⟨⟨(R u7 Z316 7),Z4901,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,(R (R Z5600 u102 102) u109 109),Z1115,Z1115⟩,⟨(R Z2082 u102 102),Z6664,(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3545⟩,⟨⟨(R u106 Z486 106),(R Z5021 u109 109),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1282 u93 93),(R (R (R Z5742 u63 63) u102 102) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2472,(R Z6928 u108 108),Z2472,Z2472⟩,Z3861⟩,⟨⟨Z680,(R (R (R Z5306 u51 51) u63 63) u127 127),Z680,Z680⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z5867 u51 51) u63 63) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7308,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4815 u93 93) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z941 u20 20) u51 51),(R (R Z5493 u63 63) u127 127),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6332,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3355⟩,⟨⟨(R u7 Z341 7),(R Z4947 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5639 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,Z6749,Z2189,Z2189⟩,Z3594⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5045,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1365 u28 28),Z5800,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2548 121),Z6984,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4017 u109 109)⟩,⟨⟨(R u7 Z722 7),Z5349,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u92 Z1650 92),(R Z6016 u108 108),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R Z2929 u116 116),Z7501,(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4492⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4848 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1002 84),(R (R Z5517 u93 93) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z6416,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3417⟩,⟨⟨(R u1 Z389 1),(R Z4972 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1196,(R (R Z5679 u63 63) u127 127),Z1196,Z1196⟩,⟨Z2259,Z6818,Z2259,Z2259⟩,Z3696⟩,⟨⟨Z573,Z5216,Z573,Z573⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u99 Z2655 99),Z7070,(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R Z4200 u93 93)⟩,⟨⟨Z800,(R (R (R Z5372 u63 63) u102 102) u127 127),Z800,Z800⟩,⟨(R Z1734 u42 42),Z6092,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2963 121),Z7654,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z5423 u93 93) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6192,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z295 u102 102),(R Z4881 u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1077,(R Z5574 u93 93),Z1077,Z1077⟩,⟨Z2055,Z6524,Z2055,Z2055⟩,Z3498⟩,⟨⟨(R u106 Z470 106),(R Z4998 u117 117),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1232,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1232,Z1232⟩,⟨(R Z2427 u63 63),Z6898,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3823⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5277 u109 109),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R Z1547 u93 93),(R (R Z5851 u63 63) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2829,Z7232,Z2829,Z2829⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5463 u63 63) u102 102) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1857,Z6276,Z1857,Z1857⟩,Z3324⟩,⟨⟨(R u71 Z322 71),Z4925,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R (R Z5604 u102 102) u117 117),Z1124,Z1124⟩,⟨(R u57 Z2099 57),(R Z6684 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3550⟩,⟨⟨Z514,(R Z5029 u109 109),Z514,Z514⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R (R Z5746 u51 51) u63 63) u102 102) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6947,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3866⟩,⟨⟨(R Z700 u110 110),(R (R Z5312 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1614,Z5956,Z1614,Z1614⟩,⟨Z2888,Z7332,Z2888,Z2888⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R (R Z5498 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u46 Z1926 46),Z6348,(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3373⟩,⟨⟨(R u71 Z361 71),Z4954,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5647 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 Z2226 99),Z6755,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3611⟩,⟨⟨Z548,(R (R (R Z5050 u51 51) u63 63) u127 127),Z548,Z548⟩,⟨(R u92 Z1372 92),(R (R Z5806 u63 63) u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2576,(R (R Z7032 u108 108) u116 116),Z2576,Z2576⟩,Z4056⟩,⟨⟨Z770,Z5357,Z770,Z770⟩,⟨(R u65 Z1692 65),Z6032,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2946 57),Z7511,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4532 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4853 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2012 71),Z6440,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z5691,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2265 u42 42),(R Z6861 u116 116),(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3742⟩,⟨⟨(R u92 Z578 92),(R Z5222 u93 93),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2661 u116 116),Z7095,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4220⟩,⟨⟨(R Z806 u79 79),Z5387,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u106 Z1752 106),Z6108,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z3022 57),(R Z7703 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R Z5439 u117 117),Z882,Z882⟩,⟨Z1831,(R Z6220 u108 108),Z1831,Z1831⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z4888 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5581 u93 93) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2073,Z6580,Z2073,Z2073⟩,Z3505⟩,⟨⟨Z477,(R Z5003 u102 102),Z477,Z477⟩,⟨(R u57 Z1245 57),(R Z5732 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6905,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3830⟩,⟨⟨Z653,(R Z5286 u109 109),Z653,Z653⟩,⟨Z1558,(R (R (R Z5856 u51 51) u63 63) u127 127),Z1558,Z1558⟩,⟨(R (R Z2851 u51 51) u63 63),(R Z7261 u108 108),(R (R Z2851 u51 51) u63 63),(R (R Z2851 u51 51) u63 63)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4788 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z5478,Z907,Z907⟩,⟨Z1879,Z6292,Z1879,Z1879⟩,Z3333⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4934,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1128,(R Z5620 u51 51),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6708,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3566⟩,⟨⟨Z519,(R Z5033 u109 109),Z519,Z519⟩,⟨(R u92 Z1325 92),(R (R (R Z5752 u63 63) u102 102) u127 127),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2507,(R Z6967 u108 108),Z2507,Z2507⟩,(R Z3930 u102 102)⟩,⟨⟨(R Z704 u110 110),(R (R Z5326 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 Z1633 92),Z5972,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7393 u108 108) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4440 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4833 u51 51),Z141,Z141⟩,⟨(R u84 Z952 84),(R Z5503 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z1933 46),Z6368,(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z3382⟩,⟨⟨(R u71 Z365 71),Z4960,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R Z5655 u102 102) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 Z2235 99),Z6763,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3616⟩,⟨⟨Z555,(R (R Z5055 u63 63) u127 127),Z555,Z555⟩,⟨(R u92 Z1377 92),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2596,Z7044,Z2596,Z2596⟩,(R Z4080 u102 102)⟩,⟨⟨Z779,(R Z5364 u102 102),Z779,Z779⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6048,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2955 121),(R (R Z7562 u108 108) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4544 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4857 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),Z1025,Z1025⟩,⟨(R u71 Z2019 71),Z6460,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3443⟩,⟨⟨(R u65 Z424 65),(R Z4983 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R Z5700 u51 51),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6884,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3756⟩,⟨⟨(R u92 Z586 92),(R Z5232 u93 93),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1443 92),(R (R (R (R Z5831 u51 51) u63 63) u109 109) u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2683,Z7119,Z2683,Z2683⟩,(R Z4240 u117 117)⟩,⟨⟨Z811,(R Z5394 u109 109),Z811,Z811⟩,⟨(R Z1761 u102 102),Z6124,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z3058 121),(R (R Z7792 u108 108) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4645 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z5407 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1799 99),Z6160,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7813 u108 108) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z267,Z4873,Z267,Z267⟩,⟨Z1049,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1049,Z1049⟩,⟨Z2041,(R Z6488 u116 116),Z2041,Z2041⟩,Z3470⟩,⟨⟨Z436,Z4988,Z436,Z436⟩,⟨Z1222,(R Z5718 u102 102),Z1222,Z1222⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6889,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3799⟩,⟨⟨Z609,(R (R Z5246 u63 63) u127 127),Z609,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7184 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4746 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R Z5455 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1836,Z6240,Z1836,Z1836⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z311 7),(R (R Z4894 u51 51) u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1108,Z5589,Z1108,Z1108⟩,⟨(R Z2078 u102 102),Z6600,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3522⟩,⟨⟨Z483,(R Z5009 u102 102),Z483,Z483⟩,⟨(R u121 Z1271 121),(R (R (R Z5737 u63 63) u102 102) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2461,Z6920,Z2461,Z2461⟩,Z3858⟩,⟨⟨(R u46 Z665 46),Z5300,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1584,(R (R Z5863 u51 51) u117 117),Z1584,Z1584⟩,⟨(R Z2874 u117 117),Z7296,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4805 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R (R Z5484 u109 109) u117 117),Z917,Z917⟩,⟨Z1895,Z6316,Z1895,Z1895⟩,Z3351⟩,⟨⟨(R u7 Z338 7),Z4943,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5634 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6733,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3589⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5041 u63 63) u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1358,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R Z6980 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u7 Z716 7),Z5343,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1643 92),Z5996,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2926 u116 116),(R Z7459 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4472 u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4841 u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5510 u93 93) u102 102),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1986 7),Z6400,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3412⟩,⟨⟨(R u71 Z370 71),(R (R Z4968 u93 93) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z5673,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2250,(R Z6791 u116 116),Z2250,Z2250⟩,Z3663⟩,⟨⟨(R Z569 u28 28),(R (R Z5207 u63 63) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5819 u109 109) u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2611 u122 122),Z7057,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z4192⟩,⟨⟨Z797,(R (R Z5369 u102 102) u117 117),Z797,Z797⟩,⟨Z1718,Z6072,Z1718,Z1718⟩,⟨(R u121 Z2960 121),Z7637,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4592 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4709 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5416 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6180,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7851 u108 108) u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z272,(R Z4877 u109 109),Z272,Z272⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2052,Z6512,Z2052,Z2052⟩,Z3488⟩,⟨⟨Z452,(R Z4994 u109 109),Z452,Z452⟩,⟨(R u84 Z1226 84),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2423,Z6895,Z2423,Z2423⟩,Z3806⟩,⟨⟨Z623,(R (R Z5263 u51 51) u102 102),Z623,Z623⟩,⟨(R u126 Z1544 126),(R Z5844 u51 51),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2821 u102 102) u117 117),Z7203,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨Z35,Z4768,Z35,Z35⟩,⟨Z899,(R (R Z5459 u51 51) u102 102),Z899,Z899⟩,⟨(R u99 Z1845 99),Z6260,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z3321⟩,⟨⟨(R u7 Z317 7),(R (R Z4902 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5601 u102 102),Z1119,Z1119⟩,⟨Z2083,(R Z6668 u116 116),Z2083,Z2083⟩,Z3546⟩,⟨⟨Z487,Z5023,Z487,Z487⟩,⟨Z1288,(R (R (R Z5743 u51 51) u102 102) u117 117),Z1288,Z1288⟩,⟨Z2489,Z6934,Z2489,Z2489⟩,Z3862⟩,⟨⟨Z683,(R Z5307 u117 117),Z683,Z683⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5868 u51 51) u63 63) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2878,Z7309,Z2878,Z2878⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4818 u93 93) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z5494 u51 51),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z6336 u108 108),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3357⟩,⟨⟨(R u7 Z342 7),Z4949,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5640,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z6750,Z2196,Z2196⟩,Z3608⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5046 u63 63) u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u92 Z1368 92),(R (R Z5801 u63 63) u127 127),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R Z2556 u117 117),(R Z6990 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4020 u109 109)⟩,⟨⟨(R u7 Z723 7),(R (R Z5351 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,Z6020,Z1656,Z1656⟩,⟨(R Z2930 u116 116),Z7503,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4520 u102 102)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4850 u102 102),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1997 7),Z6428,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R (R Z4974 u51 51) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R Z5680 u109 109),Z1197,Z1197⟩,⟨Z2260,(R Z6835 u108 108),Z2260,Z2260⟩,Z3703⟩,⟨⟨Z574,(R Z5218 u117 117),Z574,Z574⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5823 u51 51) u109 109),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u99 Z2656 99),Z7073,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z4204⟩,⟨⟨Z802,(R Z5382 u109 109),Z802,Z802⟩,⟨(R u106 Z1740 106),(R Z6096 u116 116),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7658 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R Z5427 u93 93) u117 117),Z859,Z859⟩,⟨Z1818,Z6200,Z1818,Z1818⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4882 u63 63) u109 109) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1079,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1079,Z1079⟩,⟨Z2061,(R Z6528 u116 116),Z2061,Z2061⟩,Z3500⟩,⟨⟨Z472,Z4999,Z472,Z472⟩,⟨Z1235,(R (R Z5729 u102 102) u109 109),Z1235,Z1235⟩,⟨Z2432,(R Z6899 u116 116),Z2432,Z2432⟩,Z3824⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5280 u51 51),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1553,(R (R Z5852 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2848 u51 51),(R Z7234 u108 108),(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4783 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R Z5473 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6280 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3325⟩,⟨⟨(R u71 Z325 71),Z4928,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,(R Z5606 u102 102),Z1125,Z1125⟩,⟨(R Z2105 u42 42),Z6688,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3551⟩,⟨⟨Z515,(R Z5030 u109 109),Z515,Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5747 u102 102) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6953,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3868⟩,⟨⟨(R Z701 u110 110),Z5318,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5960,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2897,Z7334,Z2897,Z2897⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4827 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5499 u51 51) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z6352,Z1928,Z1928⟩,Z3375⟩,⟨⟨(R u71 Z362 71),(R Z4955 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 Z2230 99),Z6758,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3613⟩,⟨⟨Z550,(R Z5051 u117 117),Z550,Z550⟩,⟨(R u92 Z1373 92),(R (R Z5807 u51 51) u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7037,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4064⟩,⟨⟨Z774,(R Z5358 u51 51),Z774,Z774⟩,⟨(R u65 Z1694 65),Z6036,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2947 57),Z7516,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4535 u51 51) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4854 u51 51) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5535 u93 93) u102 102),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2013 71),(R Z6444 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3430⟩,⟨⟨(R u65 Z418 65),Z4979,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R (R Z5692 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2299 46),(R Z6874 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3750⟩,⟨⟨(R u92 Z580 92),(R (R Z5224 u93 93) u102 102),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R (R Z5828 u51 51) u109 109) u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2677,Z7107,Z2677,Z2677⟩,(R Z4224 u109 109)⟩,⟨⟨(R Z807 u79 79),(R (R Z5389 u63 63) u127 127),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u106 Z1753 106),Z6112,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z3034 57),(R Z7719 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4737 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R (R Z5442 u63 63) u127 127),Z884,Z884⟩,⟨Z1832,Z6224,Z1832,Z1832⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z305 7),(R Z4889 u51 51),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2074,Z6584,Z2074,Z2074⟩,Z3506⟩,⟨⟨Z478,(R Z5005 u102 102),Z478,Z478⟩,⟨(R u57 Z1248 57),(R (R Z5733 u51 51) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6913 u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3833⟩,⟨⟨Z654,(R (R (R Z5291 u63 63) u109 109) u127 127),Z654,Z654⟩,⟨Z1559,(R Z5857 u117 117),Z1559,Z1559⟩,⟨Z2857,(R Z7263 u116 116),Z2857,Z2857⟩,Z4344⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4791 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R (R Z5480 u63 63) u127 127),Z908,Z908⟩,⟨Z1883,Z6296,Z1883,Z1883⟩,Z3335⟩,⟨⟨Z334,(R (R Z4936 u63 63) u127 127),Z334,Z334⟩,⟨Z1129,(R (R Z5624 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z6712 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3568⟩,⟨⟨Z522,(R (R (R Z5035 u63 63) u109 109) u127 127),Z522,Z522⟩,⟨(R u92 Z1326 92),(R Z5789 u109 109),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u57 Z2512 57),Z6971,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z3958 u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z5328 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 Z1637 92),Z5976,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2914,(R Z7419 u108 108),Z2914,Z2914⟩,Z4448⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4836,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z958,(R Z5504 u117 117),Z958,Z958⟩,⟨(R u46 Z1935 46),Z6380,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z3384⟩,⟨⟨(R u71 Z366 71),(R Z4961 u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5656 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2238 u108 108),Z6765,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3619⟩,⟨⟨Z557,(R (R Z5056 u63 63) u127 127),Z557,Z557⟩,⟨Z1378,(R (R Z5815 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2605,Z7047,Z2605,Z2605⟩,Z4088⟩,⟨⟨Z780,(R (R Z5365 u102 102) u109 109),Z780,Z780⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6052,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2956 121),Z7567,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4858 u63 63) u102 102) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R (R Z5551 u93 93) u109 109),Z1032,Z1032⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6472,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3445⟩,⟨⟨(R u65 Z427 65),Z4984,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R (R (R Z5701 u51 51) u63 63) u127 127),Z1217,Z1217⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6885,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3763⟩,⟨⟨(R u92 Z589 92),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1458,(R (R Z5832 u109 109) u117 117),Z1458,Z1458⟩,⟨(R (R Z2689 u20 20) u51 51),(R Z7143 u116 116),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,Z4244⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1793 99),Z6128,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 Z3059 121),(R Z7796 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4676 u51 51),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5409 u51 51),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1803 99),Z6168,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7817 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z268,Z4874,Z268,Z268⟩,⟨(R Z1070 u93 93),(R (R Z5563 u93 93) u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2042,Z6492,Z2042,Z2042⟩,Z3471⟩,⟨⟨Z440,(R (R Z4990 u63 63) u127 127),Z440,Z440⟩,⟨Z1223,(R Z5719 u102 102),Z1223,Z1223⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6890,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3800⟩,⟨⟨Z615,Z5249,Z615,Z615⟩,⟨(R (R Z1472 u30 30) u61 61),Z5840,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2809 126),Z7190,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4748,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),(R (R Z5456 u102 102) u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1837,Z6244,Z1837,Z1837⟩,Z3318⟩,⟨⟨(R u7 Z314 7),(R Z4895 u51 51),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1109,(R (R Z5597 u63 63) u127 127),Z1109,Z1109⟩,⟨(R Z2079 u102 102),Z6656,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3524⟩,⟨⟨(R u106 Z484 106),(R Z5010 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1276 121),(R (R Z5738 u51 51) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2463,Z6921,Z2463,Z2463⟩,Z3859⟩,⟨⟨(R u46 Z667 46),(R (R Z5302 u63 63) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R (R Z5865 u51 51) u63 63) u117 117) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7298,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4380 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z6320,Z1897,Z1897⟩,Z3352⟩,⟨⟨(R u7 Z339 7),Z4945,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5636,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6744 u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3591⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5042 u51 51),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1363 u28 28),Z5796,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),Z6981,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4004⟩,⟨⟨(R u7 Z719 7),(R Z5344 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u92 Z1644 92),Z6008,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2927 u116 116),(R (R Z7484 u108 108) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4480⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4842,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),(R Z5512 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),Z6404,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3413⟩,⟨⟨Z386,(R Z4970 u93 93),Z386,Z386⟩,⟨Z1177,Z5677,Z1177,Z1177⟩,⟨Z2251,(R Z6802 u108 108),Z2251,Z2251⟩,Z3689⟩,⟨⟨(R Z570 u28 28),Z5213,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u92 Z1424 92),(R Z5820 u109 109),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7059,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z4196⟩,⟨⟨Z798,(R Z5370 u102 102),Z798,Z798⟩,⟨Z1724,Z6080,Z1724,Z1724⟩,⟨(R u121 Z2961 121),(R Z7641 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4712 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z5417 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6184,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u126 Z3195 126)⟩,⟨⟨Z290,(R (R Z4879 u109 109) u117 117),Z290,Z290⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5572 u51 51) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2053,Z6516,Z2053,Z2053⟩,Z3489⟩,⟨⟨Z461,Z4995,Z461,Z461⟩,⟨(R u84 Z1227 84),(R (R Z5726 u102 102) u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2425 u63 63),Z6896,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3818⟩,⟨⟨Z625,(R Z5265 u102 102),Z625,Z625⟩,⟨(R u126 Z1545 126),(R Z5847 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2825,(R Z7211 u108 108),Z2825,Z2825⟩,Z4292⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4773 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),(R (R Z5460 u102 102) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1848 99),Z6264,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z3322⟩,⟨⟨(R u71 Z318 71),(R (R Z4903 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,(R Z5602 u102 102),Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z6672,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3547⟩,⟨⟨Z499,(R Z5024 u51 51),Z499,Z499⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5744 u51 51) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2500,Z6937,Z2500,Z2500⟩,Z3863⟩,⟨⟨Z689,(R Z5308 u117 117),Z689,Z689⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2884,Z7320,Z2884,Z2884⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4821 u51 51) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z943 u51 51),(R Z5495 u117 117),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6340,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3359⟩,⟨⟨(R u7 Z343 7),Z4950,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z6752,Z2212,Z2212⟩,Z3609⟩,⟨⟨Z546,(R (R Z5047 u51 51) u117 117),Z546,Z546⟩,⟨(R u92 Z1369 92),(R Z5802 u51 51),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2560,(R Z7005 u108 108),Z2560,Z2560⟩,Z4028⟩,⟨⟨(R u7 Z725 7),Z5354,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),(R Z6024 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2939 57),Z7506,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4524 u102 102) u109 109)⟩⟩,⟨⟨⟨Z194,(R (R Z4851 u102 102) u109 109),Z194,Z194⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5527 u51 51) u93 93),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2007 71),Z6432,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3425⟩,⟨⟨(R u1 Z396 1),(R Z4976 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1198,(R (R Z5682 u51 51) u109 109),Z1198,Z1198⟩,⟨Z2261,Z6858,Z2261,Z2261⟩,Z3716⟩,⟨⟨(R u92 Z575 92),Z5219,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5825 u109 109),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u99 Z2658 99),(R Z7078 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4208⟩,⟨⟨Z804,Z5383,Z804,Z804⟩,⟨Z1741,Z6100,Z1741,Z1741⟩,⟨Z3018,(R Z7665 u116 116),Z3018,Z3018⟩,(R (R Z4631 u51 51) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4732 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5428 u93 93),Z864,Z864⟩,⟨Z1829,Z6212,Z1829,Z1829⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z297 u102 102),Z4886,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1082,(R (R (R Z5577 u51 51) u93 93) u117 117),Z1082,Z1082⟩,⟨Z2062,Z6532,Z2062,Z2062⟩,Z3501⟩,⟨⟨(R u106 Z473 106),Z5000,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1239 57),(R (R Z5730 u102 102) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6900,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3825⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z5282,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1554,(R Z5854 u51 51),Z1554,Z1554⟩,⟨(R Z2849 u63 63),(R Z7244 u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4786,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),Z5475,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z6284,Z1871,Z1871⟩,Z3326⟩,⟨⟨(R u71 Z326 71),(R Z4929 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,(R Z5617 u109 109),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6700 u108 108),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3563⟩,⟨⟨Z517,(R (R Z5031 u51 51) u109 109),Z517,Z517⟩,⟨(R u92 Z1317 92),(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2504 u110 110),(R Z6957 u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3875⟩,⟨⟨(R Z702 u110 110),(R Z5323 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5964,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7351 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R Z5500 u51 51),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u46 Z1929 46),Z6356,(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z3376⟩,⟨⟨(R u71 Z363 71),Z4957,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 Z2232 99),(R Z6760 u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3614⟩,⟨⟨Z551,(R (R (R Z5053 u63 63) u117 117) u127 127),Z551,Z551⟩,⟨(R u92 Z1375 92),(R Z5808 u51 51),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7038,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R Z4068 u93 93)⟩,⟨⟨Z775,Z5361,Z775,Z775⟩,⟨(R u65 Z1695 65),Z6040,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7520 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4536 u51 51) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4855 u102 102) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5537 u51 51) u93 93) u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6448,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3437⟩,⟨⟨(R u65 Z421 65),(R Z4980 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R Z5693 u51 51),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2304 46),(R Z6876 u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3754⟩,⟨⟨Z583,(R (R Z5227 u93 93) u109 109),Z583,Z583⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5829 u51 51) u109 109),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2678,Z7109,Z2678,Z2678⟩,Z4228⟩,⟨⟨(R Z808 u79 79),(R Z5390 u109 109),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1754,Z6116,Z1754,Z1754⟩,⟨(R u121 Z3046 121),(R (R Z7728 u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4640 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z5443 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,(R Z6228 u116 116),Z1833,Z1833⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z306 7),Z4891,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1103,Z1103⟩,⟨Z2075,(R Z6588 u108 108),Z2075,Z2075⟩,Z3517⟩,⟨⟨(R u106 Z479 106),(R Z5006 u102 102),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u57 Z1254 57),(R (R Z5734 u102 102) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6917,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3835⟩,⟨⟨(R u46 Z656 46),Z5295,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1564,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1564,Z1564⟩,⟨Z2858,(R (R Z7288 u108 108) u116 116),Z2858,Z2858⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4796,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,(R Z5481 u109 109),Z909,Z909⟩,⟨Z1885,Z6300,Z1885,Z1885⟩,Z3337⟩,⟨⟨(R u7 Z335 7),(R Z4938 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5625 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6713,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3570⟩,⟨⟨Z523,Z5036,Z523,Z523⟩,⟨(R u92 Z1328 92),(R Z5790 u109 109),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u57 Z2515 57),Z6973,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3976⟩,⟨⟨(R u7 Z710 7),(R (R Z5332 u93 93) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1638 92),Z5980,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2920,(R Z7430 u108 108),Z2920,Z2920⟩,(R Z4449 u51 51)⟩⟩,⟨⟨⟨Z163,(R (R Z4837 u63 63) u127 127),Z163,Z163⟩,⟨Z961,(R (R (R Z5505 u63 63) u117 117) u127 127),Z961,Z961⟩,⟨Z1937,Z6384,Z1937,Z1937⟩,Z3385⟩,⟨⟨(R u71 Z367 71),Z4963,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R (R Z5658 u51 51) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,Z6767,Z2247,Z2247⟩,Z3620⟩,⟨⟨Z559,Z5196,Z559,Z559⟩,⟨Z1384,(R (R Z5816 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7049 u108 108),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z4092 u109 109)⟩,⟨⟨Z782,(R Z5366 u102 102),Z782,Z782⟩,⟨(R u65 Z1704 65),Z6056,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),Z7572,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4551 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4869,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R (R Z5559 u93 93) u109 109),Z1038,Z1038⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6476,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3446⟩,⟨⟨(R u65 Z428 65),Z4985,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6886,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3776⟩,⟨⟨(R Z594 u108 108),(R Z5236 u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1461,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1461,Z1461⟩,⟨Z2735,Z7158,Z2735,Z2735⟩,Z4248⟩,⟨⟨(R u1 Z817 1),Z5400,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1794 99),Z6136,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u121 Z3060 121),(R Z7806 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4684,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5411 u51 51) u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1805 99),Z6172,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7838 u108 108) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4875 u63 63) u127 127),Z269,Z269⟩,⟨(R Z1072 u117 117),(R (R Z5564 u93 93) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,Z6500,Z2044,Z2044⟩,Z3472⟩,⟨⟨Z441,(R Z4991 u102 102),Z441,Z441⟩,⟨Z1224,(R (R Z5720 u51 51) u102 102),Z1224,Z1224⟩,⟨Z2401,Z6892,Z2401,Z2401⟩,Z3803⟩,⟨⟨Z620,(R (R Z5260 u102 102) u109 109),Z620,Z620⟩,⟨(R u126 Z1541 126),Z5841,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2813 126),(R Z7198 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R Z5457 u102 102),Z895,Z895⟩,⟨Z1838,Z6248,Z1838,Z1838⟩,Z3319⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z5599 u102 102),Z1114,Z1114⟩,⟨Z2081,(R Z6660 u108 108),Z2081,Z2081⟩,Z3528⟩,⟨⟨(R u106 Z485 106),(R (R (R Z5011 u63 63) u102 102) u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u121 Z1277 121),(R Z5741 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2465 46),Z6923,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3860⟩,⟨⟨Z679,(R Z5304 u51 51),Z679,Z679⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5866 u51 51),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2876 u127 127),(R Z7303 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4812 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5491,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6328,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3353⟩,⟨⟨(R u7 Z340 7),Z4946,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5638 u51 51),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6748,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3593⟩,⟨⟨(R Z543 u67 67),Z5044,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1364 u28 28),Z5799,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2547 121),Z6983,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4008 u102 102)⟩,⟨⟨(R u7 Z720 7),(R Z5348 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1649 92),Z6012,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2928,Z7489,Z2928,Z2928⟩,(R Z4484 u109 109)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4847,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5513 u93 93) u109 109),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1992 7),Z6408,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3415⟩,⟨⟨Z387,(R (R Z4971 u93 93) u109 109),Z387,Z387⟩,⟨Z1182,Z5678,Z1182,Z1182⟩,⟨Z2252,Z6806,Z2252,Z2252⟩,Z3691⟩,⟨⟨(R Z571 u28 28),(R Z5214 u109 109),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5821 u109 109),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u99 Z2651 99),(R Z7064 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R Z4197 u93 93)⟩,⟨⟨Z799,(R Z5371 u102 102),Z799,Z799⟩,⟨Z1728,Z6084,Z1728,Z1728⟩,⟨(R u121 Z2962 121),Z7642,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4604 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4716 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5418 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6188,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u126 Z3197 126)⟩,⟨⟨Z294,(R Z4880 u109 109),Z294,Z294⟩,⟨Z1076,(R (R Z5573 u93 93) u117 117),Z1076,Z1076⟩,⟨Z2054,(R Z6520 u108 108),Z2054,Z2054⟩,Z3493⟩,⟨⟨(R Z462 u42 42),(R Z4997 u51 51),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1228,(R (R (R Z5727 u51 51) u102 102) u109 109),Z1228,Z1228⟩,⟨(R Z2426 u63 63),(R Z6897 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3821⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z5267 u63 63) u102 102) u127 127),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u126 Z1546 126),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2828,Z7227,Z2828,Z2828⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),(R Z5461 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1851 99),Z6272,(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z3323⟩,⟨⟨(R u71 Z321 71),(R Z4923 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,(R (R Z5603 u51 51) u102 102),Z1123,Z1123⟩,⟨(R u57 Z2097 57),Z6680,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3548⟩,⟨⟨Z503,Z5026,Z503,Z503⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5745 u51 51) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6942 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3864⟩,⟨⟨Z690,(R (R (R Z5309 u63 63) u117 117) u127 127),Z690,Z690⟩,⟨Z1606,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2885,(R Z7328 u108 108),Z2885,Z2885⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z5496,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1925,(R Z6344 u116 116),Z1925,Z1925⟩,Z3372⟩,⟨⟨(R u7 Z344 7),(R (R Z4951 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R Z5643 u51 51) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2213 u35 35),Z6753,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3610⟩,⟨⟨Z547,(R Z5048 u51 51),Z547,Z547⟩,⟨(R u92 Z1370 92),Z5804,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2564,(R Z7007 u116 116),Z2564,Z2564⟩,(R Z4036 u117 117)⟩,⟨⟨Z758,Z5356,Z758,Z758⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6028,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2941 57),(R Z7510 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4852 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6436 u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3427⟩,⟨⟨(R u1 Z398 1),(R Z4977 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R (R (R Z5686 u63 63) u109 109) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2262,(R Z6859 u108 108),Z2262,Z2262⟩,Z3727⟩,⟨⟨Z577,(R (R Z5221 u63 63) u127 127),Z577,Z577⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5826 u109 109),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u99 Z2659 99),Z7083,(R u99 Z2659 99),(R u99 Z2659 99)⟩,(R Z4212 u102 102)⟩,⟨⟨(R Z805 u79 79),Z5384,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u106 Z1746 106),Z6104,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z3021 57),(R (R Z7683 u108 108) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4632 u51 51) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4734,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R (R Z5430 u63 63) u93 93) u127 127),Z873,Z873⟩,⟨Z1830,Z6216,Z1830,Z1830⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z298 u102 102),Z4887,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1088,(R (R Z5578 u51 51) u93 93),Z1088,Z1088⟩,⟨Z2064,Z6572,Z2064,Z2064⟩,Z3503⟩,⟨⟨(R u106 Z476 106),(R (R Z5001 u63 63) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5731 u63 63) u102 102) u109 109) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6901,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3829⟩,⟨⟨Z652,(R (R Z5284 u63 63) u127 127),Z652,Z652⟩,⟨Z1556,(R Z5855 u51 51),Z1556,Z1556⟩,⟨(R (R Z2850 u51 51) u63 63),(R Z7246 u116 116),(R (R Z2850 u51 51) u63 63),(R (R Z2850 u51 51) u63 63)⟩,(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R Z5476 u51 51),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1873,(R Z6288 u116 116),Z1873,Z1873⟩,Z3327⟩,⟨⟨(R u71 Z332 71),(R Z4932 u51 51),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1127,Z5619,Z1127,Z1127⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6704 u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3564⟩,⟨⟨Z518,(R (R Z5032 u109 109) u117 117),Z518,Z518⟩,⟨Z1322,(R (R (R Z5751 u63 63) u102 102) u127 127),Z1322,Z1322⟩,⟨(R (R Z2506 u108 108) u110 110),Z6959,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3881⟩,⟨⟨(R Z703 u110 110),Z5324,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5968,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7366 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4428 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4830 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R (R (R Z5502 u51 51) u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,Z6360,Z1931,Z1931⟩,Z3378⟩,⟨⟨(R u71 Z364 71),(R Z4958 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z5654 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 Z2233 99),(R Z6762 u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3615⟩,⟨⟨Z553,Z5054,Z553,Z553⟩,⟨(R u92 Z1376 92),(R Z5811 u117 117),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7041,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4072⟩,⟨⟨Z777,(R (R Z5362 u63 63) u127 127),Z777,Z777⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6044,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2954 121),(R Z7537 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4540 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4856 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z6452,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3441⟩,⟨⟨(R u65 Z422 65),Z4982,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R Z5699 u51 51),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2310,(R (R Z6879 u108 108) u116 116),Z2310,Z2310⟩,Z3755⟩,⟨⟨(R u92 Z584 92),(R (R Z5231 u93 93) u117 117),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5830 u51 51) u109 109),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2680,(R Z7114 u108 108),Z2680,Z2680⟩,Z4232⟩,⟨⟨(R Z809 u79 79),(R (R Z5393 u109 109) u117 117),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u106 Z1758 106),Z6120,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z3047 121),(R Z7785 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4742,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R Z5449 u51 51),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,Z6232,Z1834,Z1834⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z308 7),Z4892,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1105,Z1105⟩,⟨Z2076,Z6592,Z2076,Z2076⟩,Z3519⟩,⟨⟨(R u106 Z481 106),(R (R Z5007 u51 51) u102 102),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 Z1265 121),(R Z5735 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2454,Z6918,Z2454,Z2454⟩,Z3837⟩,⟨⟨Z657,(R (R Z5297 u63 63) u127 127),Z657,Z657⟩,⟨Z1574,(R (R Z5861 u63 63) u127 127),Z1574,Z1574⟩,⟨(R (R Z2872 u117 117) u127 127),Z7293,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4798 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,(R Z5482 u109 109),Z910,Z910⟩,⟨Z1888,Z6304,Z1888,Z1888⟩,Z3339⟩,⟨⟨(R u7 Z336 7),Z4939,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5626 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2171 106),Z6719,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3572⟩,⟨⟨Z529,(R Z5037 u51 51),Z529,Z529⟩,⟨(R Z1339 u122 122),(R (R Z5792 u109 109) u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2524 57),Z6976,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3984⟩,⟨⟨(R u7 Z713 7),(R Z5337 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u92 Z1639 92),Z5984,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2924,(R Z7442 u116 116),Z2924,Z2924⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4838 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z969 u67 67),(R (R Z5507 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1977,Z6392,Z1977,Z1977⟩,Z3386⟩,⟨⟨(R u71 Z368 71),(R (R Z4965 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5661 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,(R Z6775 u108 108),Z2248,Z2248⟩,Z3641⟩,⟨⟨Z561,(R Z5197 u102 102),Z561,Z561⟩,⟨Z1393,(R Z5817 u109 109),Z1393,Z1393⟩,⟨(R (R Z2608 u116 116) u122 122),Z7054,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z4108 u117 117)⟩,⟨⟨Z783,(R Z5367 u102 102),Z783,Z783⟩,⟨Z1712,Z6060,Z1712,Z1712⟩,⟨(R u121 Z2958 121),(R Z7603 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4552 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨Z247,Z4870,Z247,Z247⟩,⟨Z1044,(R (R Z5560 u93 93) u109 109),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z6480 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3447⟩,⟨⟨(R u65 Z430 65),(R Z4986 u51 51),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5705,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6887,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3780⟩,⟨⟨Z599,Z5238,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5835 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7168 u108 108) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5402 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1796 99),Z6148,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z3069 u127 127),(R Z7808 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4656 u51 51)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28939 ok28939)
