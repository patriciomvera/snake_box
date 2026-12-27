import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36232 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 8855301945472603127860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 138003608412254) (lf 1679437) (lf 1679437)) (node (lf 13577312605488242360368) (lf 7969759141945038684196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112711552966797) (lf 864774695634288664) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350187) (lf 918834386655871030) (lf 33538393350187) (lf 33538393350187)) (node (lf 1761367) (lf 1130494776270176282) (lf 1761367) (lf 1761367)) (lf 16779149532)) (node (node (lf 7822230220957885309074) (lf 918820090991296540) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517749035156) (lf 123158187999296) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510338135) (lf 972881980969123902) (lf 6510338135) (lf 6510338135)) (lf 3227941)) (node (node (lf 1278107) (lf 864785692495446060) (lf 1278107) (lf 1278107)) (node (lf 12886466742) (lf 8855392030659290234956) (lf 12886466742) (lf 12886466742)) (node (lf 9076870068535266394310) (lf 7674512144379207122956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597))) (node (node (node (lf 1597587) (lf 12885426183) (lf 1597587) (lf 1597587)) (node (lf 1351813) (lf 9150539922645040398388) (lf 1351813) (lf 1351813)) (node (lf 8117504253868195217548) (lf 1130525561388253192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 7969849217236121141290) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 10201415704) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907620) (lf 9150593966940080570422) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571270) (lf 1130507970812559392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293443)) (node (node (lf 117657945956498) (lf 8486421093999130017820) (lf 117657945956498) (lf 117657945956498)) (node (lf 1107989974220062870) (lf 8855401031261475225664) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025212065) (lf 1130531063375659082) (lf 123710025212065) (lf 123710025212065)) (lf 3244337)) (node (node (lf 88521223348365) (lf 918828889097732140) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953452704) (lf 8855473099850629562452) (lf 12953452704) (lf 12953452704)) (node (lf 16712016103) (lf 7969732107153134878732) (lf 16712016103) (lf 16712016103)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 6346382606463792283672) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 918834384642457654) (lf 11879637157) (lf 11879637157)) (node (lf 1712209) (lf 1130522263121756172) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 8191327260602071187536) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 8855473066865280729112) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 14227767354) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769369) (lf 1130496976098770982) (lf 66526963769369) (lf 66526963769369)) (lf 3293453)) (node (node (lf 5972893717) (lf 98967589650476) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 13691076684) (lf 34638710399003) (lf 34638710399003)) (node (lf 15504007363) (lf 7231754255613330292744) (lf 15504007363) (lf 15504007363)) (lf 3277117)) (node (node (lf 6375858207) (lf 8855473077860397006892) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 1117010363385987158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194667) (lf 7674728321559367811092) (lf 7584194667) (lf 7584194667)) (lf 3285391))) (node (node (node (lf 1188963496839159814) (lf 810731499703140376) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 32438747504683) (lf 864791191127326774) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916739) (lf 1130488178931875862) (lf 14295916739) (lf 14295916739)) (lf 16577650871)) (node (node (lf 117108257235091) (lf 810733698726395932) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840787) (lf 117653784674362) (lf 3959840787) (lf 3959840787)) (node (lf 52232909905995) (lf 1130522265135022122) (lf 52232909905995) (lf 52232909905995)) (lf 3162395)) (node (node (lf 972865490711134356) (lf 819749697295401004) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362575901) (lf 15033172058) (lf 4362575901) (lf 4362575901)) (node (lf 61029808365607) (lf 7674755336560062316552) (lf 61029808365607) (lf 61029808365607)) (lf 3162443)) (node (node (lf 123158188531868) (lf 864790088797077556) (lf 123158188531868) (lf 123158188531868)) (node (lf 12027736550504384708614) (lf 1080990361923174502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960551) (lf 7453340372176197894166) (lf 7449960551) (lf 7449960551)) (lf 3408249)))) (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (node (lf 1315075282931302404) (lf 117659824472116) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 42336231399437) (lf 1130485978969063432) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 8781541981979301953572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112161730035853) (lf 1008889885857628184) (lf 112161730035853) (lf 112161730035853)) (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 1130511268944838682) (lf 52232641470535) (lf 52232641470535)) (lf 7449862207)) (node (node (lf 1237015) (lf 1080949679992553500) (lf 1237015) (lf 1237015)) (node (lf 4228309031) (lf 136352327729216) (lf 4228309031) (lf 4228309031)) (node (lf 6376087583) (lf 1071961172771455038) (lf 6376087583) (lf 6376087583)) (lf 3227943)) (node (node (lf 18143888236565) (lf 112161729380396) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356260913) (lf 1008918473160212556) (lf 35738356260913) (lf 35738356260913)) (node (lf 9076870068535266164902) (lf 8781316788803793485836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424599))) (node (node (node (lf 872488965) (lf 105560230330375) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 98963160776756) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898083468) (lf 1130484879725854732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 8560262121186212380714) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 7896125281440327368728) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 1080963973644107830) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061472918) (lf 1130525562998865952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 1253401) (lf 963856089278496796) (lf 1253401) (lf 1253401)) (node (lf 8120623157) (lf 1080969471202115648) (lf 8120623157) (lf 8120623157)) (node (lf 123709890896033) (lf 1130531063778312272) (lf 123709890896033) (lf 123709890896033)) (lf 3391797)) (node (node (lf 990879889489084556) (lf 8855392013067104190508) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033746499) (lf 1008923970718351446) (lf 5033746499) (lf 5033746499)) (node (lf 16712081641) (lf 7969786150348663422988) (lf 16712081641) (lf 16712081641)) (lf 3457383))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (node (lf 15637815463) (lf 1008906378532044854) (lf 15637815463) (lf 15637815463)) (node (lf 12396716473473078755344) (lf 1130488178797658132) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 8121147447)) (node (node (lf 14161207443) (lf 6641602571436743295004) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 15435874362) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136904298930391) (lf 1130514568285077542) (lf 136904298930391) (lf 136904298930391)) (lf 3244303)) (node (node (lf 88520954929301) (lf 810742496966901804) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 14227816532) (lf 34638576050203) (lf 34638576050203)) (node (lf 15637979301) (lf 5903624711100845686792) (lf 15637979301) (lf 15637979301)) (lf 3350935)) (node (node (lf 53328528777233) (lf 9150666019036560490540) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758931139) (lf 1080987063388209242) (lf 13758931139) (lf 13758931139)) (node (lf 7584194605) (lf 6272586621870053474326) (lf 7584194605) (lf 7584194605)) (lf 3408241))) (node (node (node (lf 221195) (lf 7896017195049270280216) (lf 221195) (lf 221195)) (node (lf 58827831861283) (lf 116560447045686) (lf 58827831861283) (lf 58827831861283)) (node (lf 1744981) (lf 1130496975025029142) (lf 1744981) (lf 1744981)) (lf 8121032793)) (node (node (lf 86321931657349) (lf 810733701947621404) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388643) (lf 126450683035706) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 1130507971886301232) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326235)) (node (node (lf 1269787) (lf 11543199788) (lf 1269787) (lf 1269787)) (node (lf 95507501207548606221221916) (lf 16643981402) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 61029808136231) (lf 8781623031379431981064) (lf 61029808136231) (lf 61029808136231)) (lf 3293515)) (node (node (lf 2885984291) (lf 1008905279020417076) (lf 2885984291) (lf 2885984291)) (node (lf 15503909063) (lf 137997837049864) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 7674728322658879438870) (lf 16175194343) (lf 16175194343)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 10200743947) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 12080463924) (lf 12148056227) (lf 12148056227)) (node (lf 12249124496039062568972) (lf 1130494775062216712) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1085498367919587504) (lf 7010528451209908797478) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 253969) (lf 105563317338136) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651620) (lf 9150539923744552026166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151126) (lf 1130522264061280282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014103650366)) (node (node (lf 84023517546404981246148614) (lf 9150449837458353291292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 8855355995265201438784) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1130534361507938372) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 10478020867438799962132) (lf 123156845821996) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575905) (lf 1080976068272013388) (lf 4362575905) (lf 4362575905)) (node (lf 197919610052710) (lf 7453160222693544607756) (lf 197919610052710) (lf 197919610052710)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 15033171979) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 1035926877456089140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1958097) (lf 1130493675819008012) (lf 1958097) (lf 1958097)) (node (lf 2056371) (lf 7969903271426765963326) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 9150503878454858579992) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 954868679756480570) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 1130496975964553252) (lf 66526426882133) (lf 66526426882133)) (lf 3227913)) (node (node (lf 18143619768329) (lf 1035913683316555804) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362510361) (lf 8855473088855513284672) (lf 4362510361) (lf 4362510361)) (node (lf 1013431976714698912) (lf 1130534362850115672) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211577)) (node (node (lf 2214846487) (lf 963864885371519020) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 1117010363385856086) (lf 6644392003) (lf 6644392003)) (node (lf 61030076801099) (lf 8560262104693537964044) (lf 61030076801099) (lf 61030076801099)) (lf 3342697))) (node (node (node (lf 188423) (lf 774702702684110872) (lf 188423) (lf 188423)) (node (lf 15637717129) (lf 1116992771199549494) (lf 15637717129) (lf 15637717129)) (node (lf 16175079633) (lf 1130496974890811412) (lf 16175079633) (lf 16175079633)) (lf 7986798679)) (node (node (lf 1220629) (lf 7527046286976412385308) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 112156226453562) (lf 16174686381) (lf 16174686381)) (node (lf 123709622493337) (lf 1130531060959739942) (lf 123709622493337) (lf 123709622493337)) (lf 3178773)) (node (node (lf 119307817394327) (lf 8855247897879028072492) (lf 119307817394327) (lf 119307817394327)) (node (lf 11584834534455803985946) (lf 131955623329876) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 129757540286628) (lf 5903651732698609958920) (lf 129757540286628) (lf 129757540286628)) (lf 3547567)) (node (node (lf 87046201075363972919787536) (lf 7527091336166825705524) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931077) (lf 1117019159478976602) (lf 13758931077) (lf 13758931077)) (node (lf 16175177901) (lf 7969714098252183502870) (lf 16175177901) (lf 16175177901)) (lf 3506545))) (node (node (node (lf 42334217805837) (lf 9150395792063801491480) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 126456051843126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486509076) (lf 1130514567211335702) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 136905708339416)) (node (node (lf 117108257235077) (lf 7084369465202851627036) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187621) (lf 126450951569466) (lf 3557187621) (lf 3557187621)) (node (lf 15101304989) (lf 1130522265537675312) (lf 15101304989) (lf 15101304989)) (lf 3178785)) (node (node (lf 50029859659795) (lf 1008900880973905964) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362592311) (lf 136354475212896) (lf 4362592311) (lf 4362592311)) (node (lf 128108608643271) (lf 6051198665889813790732) (lf 128108608643271) (lf 128108608643271)) (lf 3457357)) (node (node (lf 6644129827) (lf 1116991671687921716) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 137999716098084) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913489) (lf 8781623039076013375510) (lf 62129856913489) (lf 62129856913489)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 12080021511) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 8855355988668131672116) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 8781505954281794551846) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 117657945423896) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 1035927976699183158) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441649815) (lf 1130493677161185312) (lf 119311441649815) (lf 119311441649815)) (lf 3219847)) (node (node (lf 118207768879251) (lf 126454307012636) (lf 118207768879251) (lf 118207768879251)) (node (lf 855784546461073558) (lf 9150539929242110165056) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287299617) (lf 1130531063107223622) (lf 53332287299617) (lf 53332287299617)) (lf 3391789)) (node (node (lf 88521223397525) (lf 136350985551916) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 9150548947436481200212) (lf 106115624206496) (lf 106115624206496)) (node (lf 16175145191) (lf 6051252709085342334988) (lf 16175145191) (lf 16175145191)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 1008923970718318603) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 1116991671688314932) (lf 15503515811) (lf 15503515811)) (node (lf 1827015) (lf 1130507969470382092) (lf 1827015) (lf 1827015)) (node (lf 1126035161941164210) (lf 8781623064364780814404) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3422773267) (lf 1008889885857890328) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 1035933474257109050) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 1130514568150859812) (lf 66526426882073) (lf 66526426882073)) (lf 3178765)) (node (node (lf 5972893719) (lf 1116978477548781596) (lf 5972893719) (lf 5972893719)) (node (lf 1405158271735988248) (lf 9150666030031676768320) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323)) (lf 3359035)) (node (node (lf 4228112411) (lf 94565114265644) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 9150593984532266614870) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164705535475786) (lf 8781397857995132813332) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3457387))) (node (node (node (lf 9739988966106397196292) (lf 774702704831594520) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554490237064) (lf 7896071254737473241142) (lf 127554490237064) (lf 127554490237064)) (node (lf 6107603027) (lf 1130514567077117972) (lf 6107603027) (lf 6107603027)) (lf 16712130775)) (node (node (lf 46732801187861) (lf 8486276978811053899804) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 1117004865827602490) (lf 1466419) (lf 1466419)) (node (lf 1008925627905638552) (lf 1130511270018580522) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227927)) (node (node (lf 119307280490633) (lf 100067101294636) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124077) (lf 126458199326806) (lf 4094124077) (lf 4094124077)) (node (lf 61029942616135) (lf 8191210127429340741640) (lf 61029942616135) (lf 61029942616135)) (lf 3227975)) (node (node (lf 123708011454617) (lf 8264961099116549947444) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687883331) (lf 1035951066711900256) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 7453232285785140805654) (lf 1957999) (lf 1957999)) (lf 3473779))) (node (node (node (lf 81000834017453136398098442) (lf 7527091320773662916632) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11544125602) (lf 7896125297933001785398) (lf 11544125602) (lf 11544125602)) (node (lf 990910679573217428) (lf 1130531059885998102) (lf 990910679573217428) (lf 990910679573217428)) (lf 208914994790460)) (node (node (lf 117110136348821) (lf 819740901202378780) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025196665124454420) (lf 112163071557696) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826911) (lf 1130511271360757822) (lf 1826911) (lf 1826911)) (lf 3293473)) (node (node (lf 85232590831888008332066826) (lf 1116987273641410604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341791) (lf 16107044970) (lf 4228341791) (lf 4228341791)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631)) (lf 3244369)) (node (node (lf 12013854883) (lf 864790090541957172) (lf 12013854883) (lf 12013854883)) (node (lf 12175328519691929477130) (lf 138001460928574) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 62129454063665) (lf 8560262112390119358490) (lf 62129454063665) (lf 62129454063665)) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 9150449850652492824628) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 138004682154094) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577312604388730732592) (lf 7969786163542802956324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 94568470126724) (lf 10201022488) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941055131661) (lf 8855355989767643299894) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 1130496975293464602) (lf 52232775721031) (lf 52232775721031)) (lf 7986864223)) (node (node (lf 7822230218758660702340) (lf 954848888547131420) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148048020) (lf 126456722931776) (lf 12148048020) (lf 12148048020)) (node (lf 53332690001951) (lf 1130522266477199422) (lf 53332690001951) (lf 53332690001951)) (lf 3260709)) (node (node (lf 10470252690) (lf 864785693569187884) (lf 10470252690) (lf 10470252690)) (node (lf 1564854) (lf 9150539935839179931724) (lf 1564854) (lf 1564854)) (node (lf 9076870068535266394278) (lf 7969660049559096819724) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133))) (node (node (node (lf 1597603) (lf 12885426187) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 963869282344288308) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707800064226900869260) (lf 1130531058946473992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651122103079349665842) (lf 8781505956480817807402) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957261) (lf 131951596797976) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907596) (lf 1035927976967716918) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191327264458147414166) (lf 1130512368859136032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3318163)) (node (node (lf 963870386017198226) (lf 9150503880653881835548) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653868811560468630) (lf 1008911876090445888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179297) (lf 1130534361910591562) (lf 123710025179297) (lf 123710025179297)) (lf 3309873)) (node (node (lf 121506840682645) (lf 8855355984270085161004) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 9150621005030519259220) (lf 1597507) (lf 1597507)) (node (lf 16712081641) (lf 8781388846397831544844) (lf 16712081641) (lf 16712081641)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 6641530511643681980440) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 954863182198292534) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192781) (lf 1130525561656688652) (lf 62128917192781) (lf 62128917192781)) (node (lf 991351) (lf 8781623070961850581072) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 1080947480969691160) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 14362001466) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622509781) (lf 1130500274633703462) (lf 123709622509781) (lf 123709622509781)) (lf 3326221)) (node (node (lf 2214797321) (lf 7527082324569524437036) (lf 2214797321) (lf 2214797321)) (node (lf 33539064422427) (lf 131955086458956) (lf 33539064422427) (lf 33539064422427)) (node (lf 15504007331) (lf 7453115184498247565320) (lf 15504007331) (lf 15504007331)) (lf 3244351)) (node (node (lf 1318945) (lf 9150620983040286703660) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9150666042126304673878) (lf 1613893) (lf 1613893)) (node (lf 7315742797) (lf 7674755343157132083220) (lf 7315742797) (lf 7315742797)) (lf 3309935))) (node (node (node (lf 10268778629) (lf 98966247473176) (lf 10268778629) (lf 10268778629)) (node (lf 58827026571307) (lf 8855301946572114755638) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 1130491477466808342) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 99516339626131) (lf 7084360458003596869660) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 1008923970718318650) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 1130525563669954602) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 972861642219094152) (lf 8855256905078282829868) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074925) (lf 15435874394) (lf 4094074925) (lf 4094074925)) (node (lf 56631493189671) (lf 8781587002582412951560) (lf 56631493189671) (lf 56631493189671)) (lf 3195211)) (node (node (lf 123158188531864) (lf 12080070708) (lf 123158188531864) (lf 123158188531864)) (node (lf 14430036163) (lf 1117019159479009382) (lf 14430036163) (lf 14430036163)) (node (lf 7449960495) (lf 8191210135125922136086) (lf 7449960495) (lf 7449960495)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 810731499300257799) (lf 155659) (lf 155659)) (node (lf 1315079680977813508) (lf 12080332852) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 44535388872717) (lf 1130488177992351752) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856689) (lf 8191327236412815376420) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 918828892453707908) (lf 83569997725720) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 59926403964965) (lf 8486457137089800208438) (lf 59926403964965) (lf 59926403964965)) (node (lf 65427317907527) (lf 1130512368456482842) (lf 65427317907527) (lf 65427317907527)) (lf 210014640652382)) (node (node (lf 47832447000599) (lf 105563585773596) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309015) (lf 7822338327135587500096) (lf 4228309015) (lf 4228309015)) (node (lf 12913153249393756520478) (lf 1130534361105285182) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3260711)) (node (node (lf 18143888236557) (lf 116559775957036) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592305) (lf 112157300310092) (lf 4362592305) (lf 4362592305)) (node (lf 9076870067985174806694) (lf 5903633720499123699724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 1080969471201902599) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1116991671688183860) (lf 1368103) (lf 1368103)) (node (lf 1712331) (lf 1130485979237498892) (lf 1712331) (lf 1712331)) (node (lf 2023603) (lf 8781623050071129653290) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 8486421091800106762264) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1116992771199942710) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 1130531060557086752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707)) (node (node (lf 18143619768341) (lf 8855401011470265925660) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362526745) (lf 1116998268757950528) (lf 4362526745) (lf 4362526745)) (node (lf 123709622460577) (lf 1071971068376105040) (lf 123709622460577) (lf 123709622460577)) (lf 3424565)) (node (node (lf 990878240020267148) (lf 9150539918246993887276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570617411) (lf 1035945568885227606) (lf 5570617411) (lf 5570617411)) (node (lf 61030211084363) (lf 7969849200743446724620) (lf 61030211084363) (lf 61030211084363)) (lf 3178857))) (node (node (node (lf 13221666949) (lf 8855139800492854706200) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 1035927976698921014) (lf 15637733513) (lf 15637733513)) (node (lf 1513271053890756624) (lf 1130491477332590612) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 974951)) (node (node (lf 12013756563) (lf 6715389547731715719196) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 868410) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709622509721) (lf 1130517866820010022) (lf 123709622509721) (lf 123709622509721)) (lf 3260687)) (node (node (lf 84122774184073) (lf 8264952087519248678956) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 123159530176596) (lf 32439015923739) (lf 32439015923739)) (node (lf 129757943185604) (lf 5682272789415183171592) (lf 129757943185604) (lf 129757943185604)) (lf 3375425)) (node (node (lf 53330676293661) (lf 819754092120686644) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 1117015860944044122) (lf 14295802051) (lf 14295802051)) (node (lf 7315497005) (lf 7010456384819777716246) (lf 7315497005) (lf 7315497005)) (lf 3441009))) (node (node (node (lf 352267) (lf 810731501850624024) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 117659958689846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486623812) (lf 1130500273559961622) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 13872496543863466164312)) (node (node (lf 99516339658901) (lf 8855247889082935050268) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 7114276922) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 1130512369932877872) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440925)) (node (node (lf 32437673631771) (lf 918828887084318764) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 5534689831825006821388) (lf 65427854647335) (lf 65427854647335)) (lf 3342667)) (node (node (lf 3422855203) (lf 1035926877187293236) (lf 3422855203) (lf 3422855203)) (node (lf 126458200121538) (lf 137998105485324) (lf 126458200121538) (lf 126458200121538)) (node (lf 16108085478) (lf 7674755344256643710998) (lf 16108085478) (lf 16108085478)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 1008889885857349639) (lf 548883) (lf 548883)) (node (lf 1351843) (lf 131953475846196) (lf 1351843) (lf 1351843)) (node (lf 12249124497688531337228) (lf 1130496974085505032) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1085498367919390896) (lf 7969759143044550311974) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385041) (lf 7527136356769936703512) (lf 385041) (lf 385041)) (node (lf 90673421238059478307602444) (lf 963870381855916086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311441748167) (lf 1130525562596212762) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 84023517546408279848181766) (lf 116558702215196) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 9150503900445091135552) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018385) (lf 1130514570432561222) (lf 53332690018385) (lf 53332690018385)) (lf 3195179)) (node (node (lf 10478020867438799962124) (lf 126455380754476) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362477601) (lf 1117004865827848268) (lf 4362477601) (lf 4362477601)) (node (lf 197920146923622) (lf 7674521151578461880332) (lf 197920146923622) (lf 197920146923622)) (lf 3473755))) (node (node (node (lf 2483134469) (lf 15435874315) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 8855473082258443518004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663175) (lf 1130494775330652172) (lf 1663175) (lf 1663175)) (node (lf 1859795) (lf 7969930293024530235454) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 8855392002071987912728) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 963875879145439290) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 1130500274499485732) (lf 48934106603545) (lf 48934106603545)) (lf 3260681)) (node (node (lf 2214797335) (lf 8855473069064303984668) (lf 2214797335) (lf 2214797335)) (node (lf 8120705077) (lf 9150620994035402981440) (lf 8120705077) (lf 8120705077)) (node (lf 1013431976446263456) (lf 1130531064717836382) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227961)) (node (node (lf 4228128799) (lf 8855401020266358947884) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 8486511197877514797142) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801067) (lf 8781623033578455236620) (lf 61030076801067) (lf 61030076801067)) (lf 3359083))) (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (node (lf 15637815433) (lf 105565330604086) (lf 15637815433) (lf 15637815433)) (node (lf 132506252353741) (lf 1130500273425743892) (lf 132506252353741) (lf 132506252353741)) (lf 7986798647)) (node (node (lf 29139004497941) (lf 7822194192156302082076) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 1008918473160097850) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762026649) (lf 1130534359494672422) (lf 136903762026649) (lf 136903762026649)) (lf 3195157)) (node (node (lf 119307280507017) (lf 9150395803058917769260) (lf 119307280507017) (lf 119307280507017)) (node (lf 11584825526706189451290) (lf 136353669906516) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 129757942939812) (lf 6125039683181291503624) (lf 129757942939812) (lf 129757942939812)) (lf 3195205)) (node (node (lf 106113677893785) (lf 7822239241346715402292) (lf 106113677893785) (lf 106113677893785)) (node (lf 14295801989) (lf 131948912394330) (lf 14295801989) (lf 14295801989)) (node (lf 1941709) (lf 8781370837496880168982) (lf 1941709) (lf 1941709)) (lf 3359091))) (node (node (node (lf 80999653353768227677749252) (lf 819738698957897752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11544125602) (lf 12214681654) (lf 11544125602) (lf 11544125602)) (node (lf 119311307415701) (lf 1130517865746268182) (lf 119311307415701) (lf 119311307415701)) (lf 16712007896)) (node (node (lf 117110136316053) (lf 100066027552796) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187605) (lf 1080990361923141690) (lf 3557187605) (lf 3557187605)) (node (lf 14832804045) (lf 1130525564072607792) (lf 14832804045) (lf 14832804045)) (lf 3211553)) (node (node (lf 50031738740763) (lf 1035922479140782124) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592287) (lf 15435907174) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777063) (lf 6124985642184786214924) (lf 131407277777063) (lf 131407277777063)) (lf 3490125)) (node (node (lf 11208532131) (lf 105565196386356) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 137999850315814) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856913457) (lf 8781370839695903424538) (lf 62129856913457) (lf 62129856913457)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 864791188308672523) (lf 1335429) (lf 1335429)) (node (lf 1417381) (lf 9150503893848021368884) (lf 1417381) (lf 1417381)) (node (lf 114912724033677) (lf 1130514566271811592) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 8560262118987189125158) (lf 974931) (lf 974931))) (node (node (lf 9961448981879765155846) (lf 10201284632) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 97318390243469) (lf 100062672404534) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 1130494776672829472) (lf 122609976631495) (lf 122609976631495)) (lf 3227907)) (node (node (lf 118209782161559) (lf 131951865233436) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161190) (lf 963875879414054976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457315920) (lf 1130534361642156102) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457325)) (node (node (lf 88521223397517) (lf 7822338316140471222316) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953567408) (lf 1117009263874228308) (lf 12953567408) (lf 12953567408)) (node (lf 1908967) (lf 6125039685380314759180) (lf 1908967) (lf 1908967)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 7114276871) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 9150666023434607001652) (lf 15503646887) (lf 15503646887)) (node (lf 1958087) (lf 1130512367516958732) (lf 1958087) (lf 1958087)) (node (lf 991349) (lf 8191327255104513048646) (lf 991349) (lf 991349))) (node (node (lf 5570256915) (lf 1035911484024766488) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 105560230330426) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 1130517866685792292) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 18143619751945) (lf 6715425585324827770924) (lf 18143619751945) (lf 18143619751945)) (node (lf 1405189058732671000) (lf 116561923440716) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1892579) (lf 5534653800828964536328) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 6375596059) (lf 1080958476085837868) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 8855473100950141190230) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164705535475754) (lf 7969849205141493235732) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539307))) (node (node (node (lf 9739988966106397196292) (lf 774702705905336344) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555161342088) (lf 864791190053584950) (lf 127555161342088) (lf 127555161342088)) (node (lf 6107619411) (lf 1130517865612050452) (lf 6107619411) (lf 6107619411)) (lf 16712130743)) (node (node (lf 83417800140907063963435012) (lf 774704904928591900) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 1035944469373550650) (lf 3691421747) (lf 3691421747)) (node (lf 1117012018962530456) (lf 1130512369530224682) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3277079)) (node (node (lf 119307817394313) (lf 7527091331768779194412) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094124061) (lf 14362165334) (lf 4094124061) (lf 4094124061)) (node (lf 61029942616103) (lf 8781505937789120135176) (lf 61029942616103) (lf 61029942616103)) (lf 3260743)) (node (node (lf 105563922071704) (lf 8486322028001467220020) (lf 105563922071704) (lf 105563922071704)) (node (lf 1468220762288046086) (lf 9150621011627589025888) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 62129856929895) (lf 8191102048734865047574) (lf 62129856929895) (lf 62129856929895)) (lf 3506547))) (node (node (node (lf 95118293049477) (lf 819738701105381400) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400994) (lf 918834385582129206) (lf 1400994) (lf 1400994)) (node (lf 972894631594852500) (lf 1130534358420930582) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056429)) (node (node (lf 117110136283269) (lf 8855256896282189807644) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 116561118134336) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 1130512370872401982) (lf 53332690034775) (lf 53332690034775)) (lf 3326241)) (node (node (lf 85232590957989897477251082) (lf 105564659515436) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 16643981418) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805726941351) (lf 7231790286609372577804) (lf 135805726941351) (lf 135805726941351)) (lf 3342673)) (node (node (lf 15235080355) (lf 8265006135112823734324) (lf 15235080355) (lf 15235080355)) (node (lf 12175328519691862294538) (lf 138001997799494) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577312605488510992464) (lf 7969849211738563002400) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 112162266251316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 59928820162635) (lf 1130480481410842632) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507192074449) (lf 7969849213937586257956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112160656171140) (lf 918817891968040984) (lf 112160656171140) (lf 112160656171140)) (node (lf 59926672416811) (lf 9150503894947532996662) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232775720983) (lf 1130500273828397082) (lf 52232775720983) (lf 52232775720983)) (lf 7986864191)) (node (node (lf 7822230220957683957892) (lf 85767947239452) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 12885770304) (lf 1499191) (lf 1499191)) (node (lf 6510338079) (lf 1130525565012131902) (lf 6510338079) (lf 6510338079)) (lf 3162407)) (node (node (lf 1269906) (lf 8855301941074556616748) (lf 1269906) (lf 1269906)) (node (lf 1581121) (lf 963882476483821644) (lf 1581121) (lf 1581121)) (node (lf 8781695141208057757862) (lf 8191020978444014092300) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539285))) (node (node (node (lf 106663500726404) (lf 1008911876090232839) (lf 106663500726404) (lf 106663500726404)) (node (lf 12148121765) (lf 8486466143189543338036) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898132620) (lf 1130534357481406472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 8781587021274110623786) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 136349643374616) (lf 2214731785) (lf 2214731785)) (node (lf 1062944631225090188) (lf 8855473083357955145782) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 1130514567882424352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3350935)) (node (node (lf 117659959230615) (lf 8855392004271011168284) (lf 117659959230615) (lf 117659959230615)) (node (lf 4362526773) (lf 1035933474257322048) (lf 4362526773) (lf 4362526773)) (node (lf 123710025113761) (lf 1130522267685158992) (lf 123710025113761) (lf 123710025113761)) (lf 3326257)) (node (node (lf 720662262378037388) (lf 9150503889449974857772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 1080980466318524500) (lf 4765294659) (lf 4765294659)) (node (lf 1974505) (lf 7969759128750899150860) (lf 1974505) (lf 1974505)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 702645108646051864) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 963870381587251254) (lf 15637733541) (lf 15637733541)) (node (lf 1513262256791060496) (lf 1130534357749841932) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 8121147495) (lf 8781695132953935151192) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1116976278525526040) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678124) (lf 737338) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136903762043093) (lf 1130507971215212582) (lf 136903762043093) (lf 136903762043093)) (lf 3162383)) (node (node (lf 5972959257) (lf 7822230229749414133804) (lf 5972959257) (lf 5972959257)) (node (lf 34638576115755) (lf 136353133035596) (lf 34638576115755) (lf 34638576115755)) (node (lf 15235326117) (lf 7674476113383164837896) (lf 15235326117) (lf 15235326117)) (lf 3277119)) (node (node (lf 18143888220177) (lf 1080958476085968940) (lf 18143888220177) (lf 18143888220177)) (node (lf 1459208065340948484) (lf 1035951066443415642) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7315742765) (lf 8191327227616722354196) (lf 7315742765) (lf 7315742765)) (lf 3342703))) (node (node (node (lf 10201669764) (lf 7527082313574408159256) (lf 10201669764) (lf 10201669764)) (node (lf 58827831877675) (lf 9150449851752004452406) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 1130493676490096662) (lf 14430134467) (lf 14430134467)) (lf 8121147497)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 117654858416186) (lf 12148170915) (lf 12148170915)) (node (lf 50033349713947) (lf 1130531061228175402) (lf 50033349713947) (lf 50033349713947)) (lf 3277083)) (node (node (lf 972865490711134344) (lf 9150404810258172526636) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074909) (lf 868442) (lf 4094074909) (lf 4094074909)) (node (lf 65428391780423) (lf 8191327221019652587528) (lf 65428391780423) (lf 65428391780423)) (lf 3244363)) (node (node (lf 1335331) (lf 918833285130829876) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 9150666050922397696102) (lf 15503777987) (lf 15503777987)) (node (lf 7449927727) (lf 8781505945485701529622) (lf 7449927727) (lf 7449927727)) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 810731499300257803) (lf 286731) (lf 286731)) (node (lf 1315079681447600132) (lf 123157382692916) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12249124497688531386436) (lf 1130491476527284232) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789224625) (lf 8560262117887677497380) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 139275) (lf 1080947480969297944) (lf 139275) (lf 139275)) (node (lf 26941055082509) (lf 954863183674900534) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 1130514567479771162) (lf 52232641372183) (lf 52232641372183)) (lf 210014640652350)) (node (node (lf 84022336846697872777953286) (lf 7822284264148849655836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691307031) (lf 8265060184905422045248) (lf 3691307031) (lf 3691307031)) (node (lf 15101321431) (lf 1130512371275055172) (lf 15101321431) (lf 15101321431)) (lf 3309863)) (node (node (lf 15944730714125) (lf 117659287601196) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592289) (lf 1117004865827717196) (lf 4362592289) (lf 4362592289)) (node (lf 1908841) (lf 6051207673089068548108) (lf 1908841) (lf 1908841)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 14362001415) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 8855446060660679245876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712327) (lf 1130488178260787212) (lf 1712327) (lf 1712327)) (node (lf 2056419) (lf 8191327243009885143088) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 918817893981454360) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 9150666024534118629430) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 1130534359092019232) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 13745439023113) (lf 1035913683048022044) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120705079) (lf 9150593972437638709312) (lf 8120705079) (lf 8120705079)) (node (lf 1013431976714764496) (lf 1130534362313244752) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522869)) (node (node (lf 990879889489035404) (lf 963864884297777196) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6644359235) (lf 117654858448982) (lf 6644359235) (lf 6644359235)) (node (lf 61030211084331) (lf 8191210129628363997196) (lf 61030211084331) (lf 61030211084331)) (lf 3228009))) (node (node (node (lf 13221798021) (lf 9150287705672744402968) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 100062672142390) (lf 11879620745) (lf 11879620745)) (node (lf 15101206733) (lf 1130493676355878932) (lf 15101206733) (lf 15101206733)) (lf 974935)) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333661712) (lf 16107044922) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 136903762043033) (lf 1130522264866586662) (lf 136903762043033) (lf 136903762043033)) (lf 3293455)) (node (node (lf 119307280507029) (lf 8486313016404165951532) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834534455804051498) (lf 126458065109076) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 129757943185572) (lf 5903633718300100444168) (lf 129757943185572) (lf 129757943185572)) (lf 3408193)) (node (node (lf 53328528744465) (lf 7084369478396991160372) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295867589) (lf 126450951569498) (lf 14295867589) (lf 14295867589)) (node (lf 1974509) (lf 8191048005539336503318) (lf 1974509) (lf 1974509)) (lf 3457393))) (node (node (node (lf 614411) (lf 810731502924365848) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 12214550582) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308436063486623764) (lf 1130507970141470742) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16712122600)) (node (node (lf 117108525703317) (lf 9150395794262824747036) (lf 117108525703317) (lf 117108525703317)) (node (lf 819754100241744018) (lf 131948912263226) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101305045) (lf 1130514568956166192) (lf 15101305045) (lf 15101305045)) (lf 3490077)) (node (node (lf 50029725442067) (lf 954857684640153644) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 15033253984) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 5682263784414951669772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375437)) (node (node (lf 2886000675) (lf 98963160514612) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 137999045009434) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 7969930271034297679894) (lf 1974385) (lf 1974385)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 1008889885857349643) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 136351522422836) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 1130500272620437512) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085498367650955440) (lf 7453340380972290916390) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 385035) (lf 112160387203096) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 8486466144289054965814) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881943) (lf 1130531060154433562) (lf 122610110881943) (lf 122610110881943)) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 117658213859356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 8486457142587358347328) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 1130517868967493702) (lf 53332690018337) (lf 53332690018337)) (lf 3244331)) (node (node (lf 10478020865789331144716) (lf 11543593004) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779502624) (lf 9150666036628746534988) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1621361844068098150) (lf 8559964867118130970636) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 16107044871) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 9150620987438333214772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827019) (lf 1130496974353940492) (lf 1827019) (lf 1827019)) (node (lf 1859763) (lf 8191327250706466537534) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 9150539907251877609496) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 105559156588602) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 1130507971080994852) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 1677910025) (lf 9150620974244193681436) (lf 1677910025) (lf 1677910025)) (node (lf 8120606745) (lf 1080969471202246720) (lf 8120606745) (lf 8120606745)) (node (lf 1013430876934635680) (lf 1130534363252768862) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277113)) (node (node (lf 6375612447) (lf 1008900880974168108) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1008923971389489238) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 5903633724897170210836) (lf 61030076604459) (lf 61030076604459)) (lf 3391851))) (node (node (node (lf 581639) (lf 7527046284777389129752) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 7527136373262611120182) (lf 96768164659336) (lf 96768164659336)) (node (lf 131956429430988) (lf 1130507970007253012) (lf 131956429430988) (lf 131956429430988)) (lf 7986667575)) (node (node (lf 46731190542357) (lf 7895981168451274506268) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174817457) (lf 1035940071326974010) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930329) (lf 1130500274902138922) (lf 136904298930329) (lf 136904298930329)) (lf 3162391)) (node (node (lf 88520954912905) (lf 819749694074175532) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362575931) (lf 14362034262) (lf 4362575931) (lf 4362575931)) (node (lf 1892455) (lf 7969714090555602108424) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 123705863938201) (lf 7896026217641687826484) (lf 123705863938201) (lf 123705863938201)) (node (lf 954875284410613892) (lf 136347495776346) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1941677) (lf 8781388851895389683734) (lf 1941677) (lf 1941677)) (lf 3391859))) (node (node (node (lf 81000833945388945089052676) (lf 7084369463003828371480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11544125602) (lf 131953610063926) (lf 11544125602) (lf 11544125602)) (node (lf 121510330671253) (lf 1130522263792844822) (lf 121510330671253) (lf 121510330671253)) (lf 958525)) (node (node (lf 99516339626117) (lf 7822239228152575868956) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074901) (lf 131948912394298) (lf 4094074901) (lf 4094074901)) (node (lf 14832803997) (lf 1130531061630828592) (lf 14832803997) (lf 14832803997)) (lf 3244321)) (node (node (lf 50031738707987) (lf 94565114003500) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341815) (lf 131956831289446) (lf 4228341815) (lf 4228341815)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863)) (lf 3178833)) (node (node (lf 11476967587) (lf 7527136372163099492404) (lf 11476967587) (lf 11476967587)) (node (lf 12175256454401242972170) (lf 138000118751274) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 62129856716849) (lf 8191210137324945391642) (lf 62129856716849) (lf 62129856716849)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 7114014727) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 8486457135990288580660) (lf 12148056197) (lf 12148056197)) (node (lf 121509793800333) (lf 1130517864806744072) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 7969786166841337839658) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 123155503644696) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 8486511180285328752694) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653068487) (lf 1130496975696117792) (lf 135804653068487) (lf 135804653068487)) (lf 3252619)) (node (node (lf 118209782145171) (lf 136349911810076) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161174) (lf 8486466149786613104704) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457315872) (lf 1130517869235929162) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178801)) (node (node (lf 86322065875085) (lf 918828888023990316) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567392) (lf 8855446078252865290324) (lf 12953567392) (lf 12953567392)) (node (lf 136905372803303) (lf 6125057699778824273932) (lf 136905372803303) (lf 136905372803303)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 126450951569415) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 864791188308705334) (lf 127005875298467) (lf 127005875298467)) (node (lf 1958111) (lf 1130514566540247052) (lf 1958111) (lf 1958111)) (node (lf 958549) (lf 8191327257303536304202) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 83569997987864) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1080969471201902650) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 1130525563267301412) (lf 53332287332377) (lf 53332287332377)) (lf 3244301)) (node (node (lf 2214797333) (lf 810742494819418156) (lf 2214797333) (lf 2214797333)) (node (lf 1405189058732654616) (lf 117661435084876) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 1859779) (lf 5682227753418909384712) (lf 1859779) (lf 1859779)) (lf 3473723)) (node (node (lf 4228112407) (lf 1116987273641672748) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 9150621006130030886998) (lf 14161633475) (lf 14161633475)) (node (lf 13355929156955920744490) (lf 8781505944386189901844) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3162479))) (node (node (node (lf 1188959098322862084) (lf 9150359763266782461976) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127555161325704) (lf 8265006136212335362102) (lf 127555161325704) (lf 127555161325704)) (node (lf 5839151123) (lf 1130525562193559572) (lf 5839151123) (lf 5839151123)) (lf 16577781975)) (node (node (lf 86321931657363) (lf 8855211860285916020764) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 1080980466318344250) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570648) (lf 1130514568553513002) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293463)) (node (node (lf 720660063086346376) (lf 7822239236948668891180) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362575925) (lf 131955757547606) (lf 4362575925) (lf 4362575925)) (node (lf 65427989127239) (lf 7453367386077380771848) (lf 65427989127239) (lf 65427989127239)) (lf 3293511)) (node (node (lf 123156108116120) (lf 819754095341912116) (lf 123156108116120) (lf 123156108116120)) (node (lf 1468229558381068294) (lf 1080987063388291168) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7584211051) (lf 8781397859094644441110) (lf 7584211051) (lf 7584211051)) (lf 3252619))) (node (node (node (lf 112710479093893) (lf 819738702179123224) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 8265060179407863906358) (lf 1417261) (lf 1417261)) (node (lf 990909030104334484) (lf 1130491477735243802) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056413)) (node (node (lf 6641530511650192507012) (lf 9150404801462079504412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148162724) (lf 117660629778496) (lf 12148162724) (lf 12148162724)) (node (lf 6510338139) (lf 1130514569895690302) (lf 6510338139) (lf 6510338139)) (lf 3178789)) (node (node (lf 85232590957988797898440714) (lf 7527136367765052981292) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12886466742) (lf 136355548954736) (lf 12886466742) (lf 12886466742)) (node (lf 131407143297191) (lf 7305577262904345001996) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)) (node (node (lf 12013887651) (lf 8486367063997741006900) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 138002266234954) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992432) (lf 8781505950983259668512) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359103))))) (node (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (node (lf 1315079681447600162) (lf 116560312827956) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 44535388921869) (lf 1130484879457419272) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192074417) (lf 8781505953182282924068) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112161729912964) (lf 83568923983896) (lf 112161729912964) (lf 112161729912964)) (node (lf 33538124898341) (lf 954863182601158710) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106488855) (lf 1130507970409906202) (lf 48934106488855) (lf 48934106488855)) (lf 7986733119)) (node (node (lf 7822230220957885309060) (lf 85769020981276) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228309043) (lf 131954281152576) (lf 4228309043) (lf 4228309043)) (node (lf 6376087639) (lf 1130531062570352702) (lf 6376087639) (lf 6376087639)) (lf 3211559)) (node (node (lf 1286173) (lf 9150449846254446313516) (lf 1286173) (lf 1286173)) (node (lf 4362592317) (lf 8855401037858544992332) (lf 4362592317) (lf 4362592317)) (node (lf 9076843046387410583718) (lf 8559955859918876213260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359063))) (node (node (node (lf 1089541) (lf 1008911876090232843) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 8855401024664405458996) (lf 11611185285) (lf 11611185285)) (node (lf 8707854107422429315212) (lf 666609718516678668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 8191327239711350259754) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 7822338305145354944536) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 9150620988537844842550) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076770979996205891734) (lf 1130517866417356832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 117659959222418) (lf 9150539909450900865052) (lf 117659959222418) (lf 117659959222418)) (node (lf 3691421721) (lf 105560230543424) (lf 3691421721) (lf 3691421721)) (node (lf 123709890961569) (lf 1130525566220091472) (lf 123709890961569) (lf 123709890961569)) (lf 3375413)) (node (node (lf 990879889489084564) (lf 954857686116761644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730115) (lf 1117009263874359380) (lf 5033730115) (lf 5033730115)) (node (lf 2040041) (lf 7674638245168773726220) (lf 2040041) (lf 2040041)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 7084252369413516525592) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 100061598400566) (lf 11879637129) (lf 11879637129)) (node (lf 1513271052884082704) (lf 1130485979774369812) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 8121147479)) (node (node (lf 12013723795) (lf 9150666008041444212760) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 15033172026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441764505) (lf 1130512369261789222) (lf 119311441764505) (lf 119311441764505)) (lf 3211535)) (node (node (lf 5972893705) (lf 7896017206044386557996) (lf 5972893705) (lf 5972893705)) (node (lf 34638576115739) (lf 117661971955796) (lf 34638576115739) (lf 34638576115739)) (node (lf 15906709701) (lf 5534689829625983565832) (lf 15906709701) (lf 15906709701)) (lf 3309887)) (node (node (lf 53328528777241) (lf 1116987273641803820) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 123152416637018) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584194637) (lf 8781623037976501747732) (lf 7584194637) (lf 7584194637)) (lf 3375473))) (node (node (node (lf 106507) (lf 7822230218754297856024) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 112162400469046) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 1130494776001740822) (lf 14430134419) (lf 14430134419)) (lf 8121147481)) (node (node (lf 117110136283283) (lf 7822230220953321111580) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 123151745499194) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 1130534359763107882) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293467)) (node (node (lf 972865490711117960) (lf 864785690750566444) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094009373) (lf 16107044954) (lf 4094009373) (lf 4094009373)) (node (lf 65428391780391) (lf 8560262102494514708488) (lf 65428391780391) (lf 65428391780391)) (lf 3260747)) (node (node (lf 2617548835) (lf 98962086772788) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1117024657037197418) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503521126143666995246) (lf 7453367393773962166294) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3473785)))) (node (node (node (node (lf 548875) (lf 10200743943) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 126455917625396) (lf 11611185315) (lf 11611185315)) (node (lf 12249124497688531386380) (lf 1130493675550572552) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1085498367919587536) (lf 8781623046772594769956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 139271) (lf 1116976278525132824) (lf 139271) (lf 139271)) (node (lf 59926672416805) (lf 8855392018564662329398) (lf 59926672416805) (lf 59926672416805)) (node (lf 103367511432038939215151174) (lf 1130517866014703642) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 210014640521278)) (node (node (lf 84023517438318590189256710) (lf 864776896402423836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307680295) (lf 918839884214009920) (lf 34638307680295) (lf 34638307680295)) (node (lf 15034212566) (lf 1130525565414785092) (lf 15034212566) (lf 15034212566)) (lf 3326247)) (node (node (lf 18143888187405) (lf 11543461932) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1035940071595622476) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642343) (lf 7231799293808627335180) (lf 66528037642343) (lf 66528037642343)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 14362001419) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 9150593965840568942644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1827025) (lf 1130491476795719692) (lf 1827025) (lf 1827025)) (node (lf 2056403) (lf 8781623053369664536624) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 8855355973274968883224) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 12885426234) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 1130494776941264932) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 1677910037) (lf 85769021243420) (lf 1677910037) (lf 1677910037)) (node (lf 8120623129) (lf 1035933474525855808) (lf 8120623129) (lf 8120623129)) (node (lf 1013431976714764448) (lf 1130525566756962392) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178809)) (node (node (lf 2214846491) (lf 8265105209906579554348) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 1080981565830021206) (lf 5570650179) (lf 5570650179)) (node (lf 59930564976683) (lf 8191327223218675843084) (lf 59930564976683) (lf 59930564976683)) (lf 3309929))) (node (node (node (lf 73735) (lf 6641602569237720039448) (lf 73735) (lf 73735)) (node (lf 15637815461) (lf 1080963973643714614) (lf 15637815461) (lf 15637815461)) (node (lf 16174948557) (lf 1130494775867523092) (lf 16174948557) (lf 16174948557)) (lf 974903)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 16643981370) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930389) (lf 1130525563401519142) (lf 136904298930389) (lf 136904298930389)) (lf 3326223)) (node (node (lf 88520954929289) (lf 810742498040643628) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834534455804051482) (lf 14227947604) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 127558517031076) (lf 7969669054559328321544) (lf 127558517031076) (lf 127558517031076)) (lf 3522881)) (node (node (lf 87045020344130017658339344) (lf 100067638165556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 1080990361923141722) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 8781343815899115896854) (lf 16175177933) (lf 16175177933)) (lf 3482023))) (node (node (node (lf 1155085) (lf 8855247886883911794712) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 123157516910646) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308434414017740820) (lf 1130512368188047382) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712122584)) (node (node (lf 99516071190661) (lf 819740897981153308) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 136347495645242) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 1130517867491098672) (lf 15101305037) (lf 15101305037)) (lf 3522845)) (node (node (lf 50031738724379) (lf 94564040261676) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 131956428636256) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 5903624713299868942348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391821)) (node (node (lf 3422904355) (lf 1080962874132086836) (lf 3422904355) (lf 3422904355)) (node (lf 50032947060803) (lf 137999447662624) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856946225) (lf 8560262110191096102934) (lf 62129856946225) (lf 62129856946225)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864785690750451719) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 918833287144243252) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082829) (lf 1130507969201946632) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085497268139327664) (lf 8191210143922015158310) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 253959) (lf 116558433779736) (lf 253959) (lf 253959)) (node (lf 97318390292621) (lf 9150548930943806783542) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804250415303) (lf 1130534358689366042) (lf 135804250415303) (lf 135804250415303)) (lf 3195139)) (node (node (lf 100615582834835) (lf 123155772080156) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 8855392024062220468288) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332689952801) (lf 1130525565549002822) (lf 53332689952801) (lf 53332689952801)) (lf 3309867)) (node (node (lf 10478020867438799912972) (lf 131952938975276) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106115691323553) (lf 8855401042256591503444) (lf 106115691323553) (lf 106115691323553)) (node (lf 197920146980969) (lf 6051225687487578062860) (lf 197920146980969) (lf 197920146980969)) (lf 3211615))) (node (node (node (lf 4630683653) (lf 16107044875) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 1080962874132480052) (lf 12282290339) (lf 12282290339)) (node (lf 1958091) (lf 1130500272888872972) (lf 1958091) (lf 1958091)) (node (lf 1728691) (lf 8560289153779092930622) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 963853890255241240) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1008911876090232890) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348761) (lf 1130512369127571492) (lf 53332287348761) (lf 53332287348761)) (lf 3326217)) (node (node (lf 48929945346057) (lf 1080949679992946716) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120705049) (lf 1116998268758081600) (lf 8120705049) (lf 8120705049)) (node (lf 1859683) (lf 1130534363923857512) (lf 1859683) (lf 1859683)) (lf 3309881)) (node (node (lf 2080595991) (lf 1035922479141044268) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 8855446079352376918102) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 8781343814799604269076) (lf 58830516477995) (lf 58830516477995)) (lf 3441003))) (node (node (node (lf 1122313) (lf 7822194189957278826520) (lf 1122313) (lf 1122313)) (node (lf 127555161342116) (lf 7822284278442500816950) (lf 127555161342116) (lf 127555161342116)) (node (lf 5839167571) (lf 1130512368053829652) (lf 5839167571) (lf 5839167571)) (lf 16712130791)) (node (node (lf 46732801155093) (lf 774704903854850076) (lf 46732801155093) (lf 46732801155093)) (node (lf 131954281685164) (lf 112157300195386) (lf 131954281685164) (lf 131954281685164)) (node (lf 1117015867454570708) (lf 1130507971483648042) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211543)) (node (node (lf 119307817394325) (lf 7084369473998944649260) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094124085) (lf 123159664394326) (lf 4094124085) (lf 4094124085)) (node (lf 57731273482311) (lf 7969849198544423469064) (lf 57731273482311) (lf 57731273482311)) (lf 3211591)) (node (node (lf 123708011454621) (lf 819754094268170292) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 1117024657037197402) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 6272640665065582018582) (lf 15906480301) (lf 15906480301)) (lf 3424627))) (node (node (node (lf 81000834017446539126980612) (lf 100065759117336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1409195) (lf 136351656640566) (lf 1409195) (lf 1409195)) (node (lf 990910679573217476) (lf 1130525562327777302) (lf 990910679573217476) (lf 990910679573217476)) (lf 892989)) (node (node (lf 117108525670533) (lf 7896026204447548293148) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 136347495776314) (lf 3557072917) (lf 3557072917)) (node (lf 14832738461) (lf 1130534360165761072) (lf 14832738461) (lf 14832738461)) (lf 3277089)) (node (node (lf 85231410240267290920763402) (lf 1080958476085575724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341807) (lf 136354877866086) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526567) (lf 6493920523659648335884) (lf 131407143526567) (lf 131407143526567)) (lf 3211601)) (node (node (lf 11476983971) (lf 7822284277342989189172) (lf 11476983971) (lf 11476983971)) (node (lf 12175328511995280900106) (lf 138000521404464) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129722695761) (lf 8191327230915257237530) (lf 62129722695761) (lf 62129722695761)) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 7114014731) (lf 1335443) (lf 1335443)) (node (lf 1482917) (lf 8855392017465150701620) (lf 1482917) (lf 1482917)) (node (lf 8707854109071898132676) (lf 1130522262853320712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 8781442906086034505770) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 126454038577176) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 1008906379203444790) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976533143) (lf 1130500274231050272) (lf 122609976533143) (lf 122609976533143)) (lf 3285391)) (node (node (lf 100065759912082) (lf 8265060165114212745244) (lf 100065759912082) (lf 100065759912082)) (node (lf 1107986125593821334) (lf 963875880487796800) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401054597152) (lf 1130525565817438282) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211569)) (node (node (lf 121506572230797) (lf 8265060173910305767468) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624206496) (lf 1035944469642133588) (lf 106115624206496) (lf 106115624206496)) (node (lf 16175145191) (lf 6272631652368769122316) (lf 16175145191) (lf 16175145191)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 131948912394247) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375714) (lf 12214288438) (lf 126456052375714) (lf 126456052375714)) (node (lf 1071978771065159878) (lf 1130517865075179532) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958517) (lf 8781623067663315697738) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 1080947480969560088) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 1116998268757737530) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865689) (lf 1130534359360454692) (lf 66526426865689) (lf 66526426865689)) (lf 3260685)) (node (node (lf 1677893641) (lf 7084360466799689891884) (lf 1677893641) (lf 1677893641)) (node (lf 34638710399019) (lf 126457528238156) (lf 34638710399019) (lf 34638710399019)) (node (lf 1859747) (lf 6124949611188743929864) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 6375596055) (lf 1035922479409578028) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1080981565830152278) (lf 15235375299) (lf 15235375299)) (node (lf 1941613) (lf 7453367392674450538516) (lf 1941613) (lf 1941613)) (lf 3244399))) (node (node (node (lf 1188963496369373188) (lf 6715425574329711493144) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1400875) (lf 8486367065097252634678) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 1130534358286712852) (lf 14430150867) (lf 14430150867)) (lf 16577781943)) (node (node (lf 99516071190675) (lf 6715425576528734748700) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 1117009263874179130) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454554264) (lf 1130517867088445482) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3326231)) (node (node (lf 7969714099905612644488) (lf 7896026213243641315372) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575917) (lf 136353804124246) (lf 4362575917) (lf 4362575917)) (node (lf 57731273252903) (lf 7674728314962298044424) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 1008911880453062808) (lf 8855256909476329340980) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1468229559387742214) (lf 1117015860944126048) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7584211047) (lf 8781415873493153955862) (lf 7584211047) (lf 7584211047)) (lf 3375481))) (node (node (node (lf 112711552835717) (lf 9150404799263056248856) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 8486421108292781178934) (lf 26941055131685) (lf 26941055131685)) (node (lf 990910679573102740) (lf 1130493676758532122) (lf 990910679573102740) (lf 990910679573102740)) (lf 1941725)) (node (node (lf 7822122132367603810436) (lf 10469457948) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148162708) (lf 12885639232) (lf 12148162708) (lf 12148162708)) (node (lf 53332690034719) (lf 1130517868430622782) (lf 53332690034719) (lf 53332690034719)) (lf 3195173)) (node (node (lf 85232590957989897410068490) (lf 7822284272944942678060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1573055) (lf 954875278302806092) (lf 1573055) (lf 1573055)) (node (lf 135805189808295) (lf 7453151215494289850380) (lf 135805189808295) (lf 135805189808295)) (lf 3391829)) (node (node (lf 15235113123) (lf 864790091615698996) (lf 15235113123) (lf 15235113123)) (node (lf 13691871426) (lf 138002668888144) (lf 13691871426) (lf 13691871426)) (node (lf 13577312605488510795824) (lf 8560262115688654241824) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p36232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bee0298129029e31ec750830d036e3bea780cf1902523c047868cad1e36325c1c183051e2a30940278009053633dc14c8ce705523c7434a86d50e0a3b84669831518f63a8478fc1b702193c767808009053633dc78a8c25014e0a6467382a904fa1c74161838506fd3c661bf8f011e1a32b478d8c9707060c14004829b19ee3c5461280a7009e0a6467382a900d609f41c28f190d2a1c1476a8ee1036e334c18a8c7a9e37066c0c04f19814e013c356871d05860e140ed81a118be3c5e015813f00b13c561c18f01008a3c3465682430c621894776831e9e270b0c742822c9e231fac3824f0d83863c04004829b1d213c061bf8009059e3bae33d82a30d570a9c047c1f504f5002613b8ce71e022ed467b86ab0506311413f8cbf008a020c0d08c5f0336325c04781870011023e0228129027e019461240098d5609dc6738f01176a33dc1418c4504fe32fc02280830342317c154806b016a023c0048c7b00a206dc7878edf821a1b64494c69d0ecf1b2404d4009811e1aac13b8ce71e022ed467b8283188a09fc65f80450106021c20082a900d6002420b8d2309c634d42178d2d0ece1204494849f1a3524a61d4805507b61d5434a86ad0eea111c2fc80611a6e094461247678a1e075c1bf4417880210cc20c84171a36344469683a50ece10d469a48bf8fd61d523b3c0550376026c36286c90d2a1a743ba8759088a13ec1ed400999ee0a0c62281a118be02d4154806b0012348c2198d1b00aa10d469a81bb02f2026c0bec6e30fda1b1a004ccf7050631140d08c5f016a1004154806b0cf622fc30980091dbe34d449487670d3e1b940be8265117a2f4c0e982bf164d24a603583f5075210e468d400982f21b8c37286990d3e1b1c3b3809b00120fd245fc401085e106c69a8d1103763c32047cf01176a33dc355827719ce24a469180af1a5a10bc69a808f09c622fc63d4bb5872e0dfa45fc67b19ee09fc16080a7197e3094128814f0c2222fa494c37f1e020e5c67b842b1dd5023e27c8091011e3c04355827719ce01ac317862502123a84787810d0dae1a64371817702f209942718d230866346c255848d125222dc0ea84fd17693c3e18283829e1b0e9c0bc83f50dca1f043b34f0381563c22780c27719ce0e0c780831519a60ac40f68053060a32b476e806b1e063ba604d8ee90d993c2e1bf83851e13073c783c09b1e0b3b643784f039e0232b433e809f014a3114612803b1db6020c0d3814b00c93c061c18305195a3b74318862518f60144099831f06fe0e141d08ea1021a1b5434a86f11e02073c052824718493c060c381811d96325a77fc31f07053bf605e811e9df7043477cc22d1def1b6c3e0870a9deb029c779c10d00b21b54778c7eb0d593bbe01d8eed829e0192775c0af1a593a8605880b71d413ba61168ee78d461c32772c8010f6b1fcc3da4ee38e1a026c35186cc9dbb06bc0d88edc812f026404b8ee183da08b276fc1bf03763b7663d8c971db703140c24ed98fd61b1276bc0af1dab0b0c769c71d1da31a54362809a8d571aac1c14ecf849e0e82765c1870312062c62f8c451d8f010c04149ad9a3610cc69146ab8d5618942d3866c8f9b17f4353c6a70f991aae35589ad13313b0e27c8530935b16344d684ad06d6394a748c3a106fd394e321868d131f394c33546ab935a12b433d836b13323a444cb860f088210ac4c789951a46190c1f8868d13121ff422986ab13221e7427e851a9d2334dc31686250b1e264c7488582935b3b0c4d689989d43061464b49ad935a3b2c698867d0c6218bc7638853022e061464b898d131e25a4258816f13163a844674ecb8c62046c7654ecd8882107a765c8531d8f0cd44a089af843e0bf24d6cec51a6218bc312831518f619a469b8ec71d96129c68d850f090e34d44d784fd13593b2e33d862d0aea3b2c1d982450aa13b2e317862507d610e42524ec79d8e3b2633e842d087214b2763cc7b1a6218bc31284a71a36121c4c64ec58c62189418f4ec38c4a19ba760c67b1d7f0b5475ec6111d7710c430b4eb989e611da75bc1f903f618e2354c6a90fd13ad60e3851c9d67046c18f419182de0642758c6430d1d1ca63f987289d5f0b8c17f4ead8cb619ba753cea70a393aae32c84cd0cdd3aa6327868e9d4f1dfc3f9879e9d4b117c2638ea389ea3a8607684789d3f116423647d78fae188a375c6eb0f031f943c0459d8b3a3a7632b866c9d371df474cc7ff0f193a5e0eb85348f0f1ffc3c3472b8fca1caa74ac10b09213a4e3168e5e9d23163c11d89929d1f146c3d0c7e30fca1e82746c54b1d1719fc23b4e89803200841ea427583ea09d2743c4ed03b93a1638287eb0e393a0e0aa80649d031d6c73fc7c10db539f60a781da9cf710f43074e798c4e18cc2524e778cae19c273ac14f03b939ce0ad80649ce310bc7354e6f829239b605e80fe89531fac3ba44a3895218a42514e6b9836138c6104e69843e154a733c42d0945399623284670c6e398e17e8e618452085c0124e5f89ee1a0272ec3f10b86139c33c878d1cb71ffc3f7427383ee09ca72cc6790e361f3c3fb4e5789de1a0272ac3f109d5394e3ef8e518ffe1ff2727ce4f173a12c45db4e4f896a12ec5cb4e4d88c2118c012436d85be0db41aa834c9c9707dc11f440d8b8e1032724cafd096a2c02723ca6b096a29ba335c63b0cd5) (ReplayFast.packedGroup 6 0x1a7e7ad8091115e00240038cc30572014c6358f5d19aa07b47b08c15014a327c78d830d190a08b405b870b0d3e1b6c7b3c13502193d860038cc3001222bc7ae8cd503da31ac7ad80910572014c01d8f61061a3c6c1168c850e1602dc34f86db021a3d9609480649ec709945794f618c62189418f83a106f93d7e1d4848d07c13d6e0038cc3001222bc7ae8cd503da3d6c15c80530c6218b43128383060a0c7c1168edb0e12321434e86c9013606ec6798439086a162c6758ced0ad216d4578817317993d76318862504ee0a641bf838304f6006c18f83a11dda09527adc06900d6321466a8f59830a3d2e00f827a9e73014c1168ee103ca09ec66a4f319e36327a457c383000e00244578cef19863bac13b8cd503da0ae40298305045a1c1c34c87630c621894798831e9e6733b42198cea9e633b6c6428eeb04ee335461b8067085e33cc762c42b085a33b467585b50752138c1fd48c1885e33ca457ccc31dd609dc66a81ed0572014c182822d0e121a743648c3700ce028c04d8ec51db632140dd8cf300ce1c1c34c8763086a10e46768ceb0b6a101c1fec3a907ed001e004867d0cf60ff477588af000e0dfc1c1831504760e844608c3718d63ce40df8181033233cc0e98c53085e04bc677843519da10942da8407115923061d0838501220ad403588c105060b0c38e871f0d2a1a6438886bb1e6210bc79e8181033210ac0c38073000600c413685b518b13cc633d8613136217d42f98c731a5206dc1228c8f197606040c38f4a936327042f089c491830e8433d8c2b036e06fc6168c430302066421781d31852184c61f812f0bea23042f088c2800f002445782b500d60ff477582771d220dfc1c18385060a0c547998007185626c413f8c3104863d4460249b19856014415a806b0c5e18947988c3f085e310c215842d187a30ec25585b5091a26c2003c385000d3cce61b8c6b056a01ac7ac8c1504863ccc6598185030206640588f2d18a53d660288029013a04d47904f3384863ccc741c03d1d05001e03582830142001a79bc4331a2d22be1fe8eeb04ee002466a8c35115e028403382af06fe0e0c1c28305062a31a40038f51051a304c1218cb0915f0ff47758277186a3354004867d0cf60dfc1c183151d2231a479b81bf0302066467181d318a210bc097861319be10d42fa842519ba101c4574f578db204327aac0b1016e06146414f53816e3b7a7a8c051014e04d404d8f4f8d8a1b2434a869d0d5a1b647a6c05900020432798c0af1e610b26164809a9e970284019807305861aec7a4c7ed0e3d3d1e527896304ca2aa27a2c7dd0db13d0e59a85e116613d0605583931da93cfe36c8ea18fba1b223dece7f02190ff61fe8edd00120dfc1c1838507420c5478d8ea104fa1ef2798c09b0bea0b2636682c90e471a8c39147bd8cf63cc404880991e6e3ce4161871d0d2a1ef479e842f087210d43098f3f036e31cc63885f50b6a2bd40b98bd29e7f323c6468c8b0bea16d42f382450ab2325279ecf3b192606fc6304f3b836e06ec63b4f31860a19ec7988c8519aa31ac05b8f3b086610b421c8ced0c2633bc67985b509c62f4c2f8824519e93cee0288ceb0486091460a8cf5026a156408686d50db61a5434f86ad0eb6017c79ac00507b93cc679480071e6210b41218ef49e63029c33d8243048a08ec6058c191dea1844611842b1ce217cc2ac8bce800f0abc1618ed50e3a001c02880550d2a31a46378711086609b42da8c709e5301a40358c829deb02bc0538c1c9d4307cc022867b0c6218bc31680871e5e033c01282450792152a1fecedd001219ec31882a11d420dfc1c18385060a0c5417e83a11e363cbc77a83fd1e620bdc318862f019e314c6238c49055e06dc7944f31929e08ec2f0894c9e5301a402880b71daa02bc0538f2d0c5e18b46038c5b007610ac2168087004a106c1e043fd98fe3cd41fe4ef58cf60a841d08f2f070a3cec7998ef50c26113c0438f3118ca31fc05b8f289e6309fc6418c691e62314279dcf351e6e09fc79ccc85036e31aa79bcc83036e31a279acc65036e31fa77ac67b05420e84797863105fa0e147998ef518fe0ff603483fc9e6732146598c6b18a63cc605b8f2c9e5f06847634f2d80a20bdc0978339021a3c9c3974ef584fe320c6348051016e3cb40418027008600ec6288ef518253cb60d081d318a20bdc097886d0bba21ba1fec67b054218c43178cb318ca31fc6588051016e3ca40438083080206840678c4d004a04bc1d183fd021a32e436b85b50d323cae3b183f69e5301440138043007631346078ef5825e3bd2793c7eb0da93c8602c809b1db33b643564f01891a0452372c7c10dc93a8611b8382801319ec0048f011df63a841508edd83ee09ea750c0091e423bec5da8cad1dba3c0465f8305062a31ec02881331d42043436a86950d5a091c612802d014a016277dcf01197e334c0f38053001209f477d809101323b746568bb519ee0e0c1bf8f25860a0e147894f239d0a0b0a77dc0091df63c7467b4f21859e0df278ec2cf06fd3bee7808cbf19a6079c004827d0cf618c43178625057a0aac150827b0036007c0c28c9700d23c5405580af014e32b46968c25085e39cc1c1831f085a3bec78cc4a102413c56155805301363b5436483850d3a0df4384830504593c367708385060a0df2778cef10e09)) (q (ReplayFast.packedGroup 6 0x10e466385650ab23d746688bf30b6a0abc33d8eef1f2a0a041a18f6912ea1a5415082190bbe1c744f6835d05893de67c28e749ed31b14388826d04de07a40b98caf013609440538c109cb7002441d8edb1e5209a4046836b0ace15a47b48f79050a0a047ca8bfb087230023e9c6230cf2396c3e94f978d8a1c4404d817304e13e567bf868e9f1318ec7588f7f8cf2396c3fe4eef8cf63bba7bdcd150872349a7bcc1ed00a616d4157826d0e221c4c34a86990e3a1c1c770830506fa0e142ef82c49ed309a4004883b0b6a3d8e33d84e31ddf177c7388bd28feb1fd433c483b9db63ca41348009011a0abc0038cc11906014c2b48cdb086610e47778cdd19c606ec271809b0d8a1b1c36486950d321a7438e87630e1220ec1168f61860a0df41c285df059520ee2b48cdb0866337400a85e107f50b06022808284d33b6c004808d055e001c134843305820a646608c8319ba01b477780530872338c0dd883b01363b5436483850d3a0df4384830504653bbe05580a7014232746098eef186920ee21c8ce3037601b40298edb04fa20ec04d80a70142304c61a8e919f0a3e2a41dc0530d921a743848f0f04650a6613b82991dd600ec032814f1d210b0613484391db6002404682af000e0b0441e85b5107e320441d8cce907f01ac02981ed0d3e09b438387ed0e2520ee0048007011a09a4160883d0b6a097c03582af0cf618b431281bb09c620ec5e689b90b061684150821917aa0944514883f06663b5241fc42d1de920f6035843908663b6c6468cc91a3e06ec0f68f150156029c0508ca518363bbc61e42c180d610e42198edb055e09f413f8283107a17d415f82c1107e32346648d1f03763c660298ea19dc61a7a4dbcea10e1120fe2da883f136e014c78c883a936f16d441f806b1ef626dc34e87090d3e10b46654f2b83ae0e824dbc6c9013606ec28281b50a1231fc5e38c7d164e01140eb8082907f01ac6218cbd199e349c0228053010e1a7c200841b0e0e343c34c83a71e5520f621c8edb055e26dc2da85e70f7e1a74384883d199e014c34f483d8cf620fc308859f107a3d845e6483f907e2f4c7b0c69f1e33138c64049b780d610e42198edb055e32346648d1f00a61a7c0dd87090d3a1b2404d80af11b310b468e42699db6002404680070cf618b4312858b1ef23c6413489b711b239c62d28610936f09fc13e806b1eba0abc2fa8f87058209945e689b7085639c404d81730a123d6e2178c929ce301ac7ae86c70d921a6434e87630e121a7c6638cc9195e0ea41fb80451ec126de0358f5d1996323c34f8f7f0e1123667b18be084d319ec7bc825f1f1a3de403580070c4a18b42c58edb011a002433d89b712e626fc7ca82690b6a184c2158cc9191a05cc0b78f1511b2029c7c28e709e333de403580071eba1894316858b1db6002404682af1dd63c647b4828301423d6a7b4c06b186630b4617869f015606bc7714f19811a3da476d862f0c4a02bc05380a1187e3014217814f1f0a019473a80190a563c627b4ceeb1ef2001c312862d0b163b6c04680091f123da27cac9bf136317744d84f899eba3b6c157842f1ef60a0c4c94f7b80d630cc6168c431ef61a7a7adc2af136e25cc4df85dd1eb53de60038f5d001202341578f890532330466d8c13014e3de47c08c349f271b143f586b89ef33e247bc4f91808e021a7c7c67b1f1b086c150429984ee0a647754f899f1209ec1bf801b00ca053c1d04f89800e3d74312862d0b163b6c004808d055e19ec7948cc119063e147c489330c2209441508cb103ce08bc38286950e3a3e2c61a80a1051a0b1a7c5c03b01053e26157867b0be6339412882a11962079c11787090d3a1b247c38f890bba24c27c4c16b02de026c16089b69f0f17745784933979e2bcc0b789329f0b19f47c18065029e052c0d34f838cfa00ec01e81aa9f0300a479a805d045e1ab400a86950eaa0f727bfc69d02e61d9a351cf7f0d3e1c3479a86a318361d747624f7f990233242da83a915e22f341ee81731efb1d7c352c09b0d4a1b3a79ac7050e1a1a5435186ad0eba3cd27bcc00705323d74312862d0b163b6c004808d055e330460980a71ef23b6c6418f2907060c14217823319c63dee38481bb12513de633d86131eed0a6613b829904a93dde77a82af1e52320c66d8cdf182617d45e78af302e63dd604d86c50d921a5434e86ad0eb23cd679a805c9ee7026c1ee86c91ee31f743ac4f5b9db60dfc1c18385060a0b2c38e86950d8a1c1404d82331eb53dbe14c82769edb33943348ce09ed71c343cd875c9ed301ac7ae86250c5a162c157867b0c263bb47b4869f0e0a1c2434a869d0e3a1b247b585f5191e349c0dd809a9ed72f845798265058d3da603582af1996320466785f503762f84579809b04ca1b3439182c69ebb014c02a8cc69ddb01ac1578eed0bea2f845e78af304ca0b1c38e86950d8a1c1404d869f1eb705cc6404eed9996345434f870d0d461d741ee83a9118310d468e48af83ca09ea34fc1ed045d02360038009198622bc7ad808d0d3e3d7466a8f690076230467780ad1dda327a762c3a907b9230676d8c851ed61c1c34c8ec511813dae15c8f0f1e713da66618f5d19aa07b476d8c85011a0ae40298c15015233bc2178cf31d8a1a64383822f0ad233ac2198ced0b6a138c5b24ec58ec63b127b0c401010d) (ReplayFast.packedGroup 6 0x3bbc6284f4783ca09e2170c35905c20dac368835305be0b7451b8edb0c62189418e89dd031e0bfa51bc27d04ee320a368c36b04c21b441ba837906de28da54fc02f00b928de51886310c4a28dc54f824d0482093c605831b190219b464a804f14c23b84555839d0e1a0cd4334879b10fa324436e815102ae3eec6304a9f87362c1251bca370736087c4ff4a378c621894120831b043e2772518c27d0c6218b4312867b18fe09fc1448c85185a0bf45188a6113ba0e7417b8f2f189128c618d88e984921532436c36b073609043c6c30919011b461ba836b06b20dbc3688edb0c62189418e8a6107360e74127866d030a060455580bf03a60bfc43e833513b91b4676d827d0cfa18c4312862f063a0bf44ee8a9b14c218fc1cd839d05aa070c7a381850302172405f81d7153e13f433c87ef0fe21ffc3f9878d0f3e13a428e8459095a11e454642e186b20d3c1a882e105be0b74130825f146e1b445188c0b10da3d946168289050631fc1268c8490db09f44368bb5190a0a0c6168fdb1f1521b633e863110da069c17f8f8b031a23a2436c6310c4a0e0c1bf83a1048e093418f82fd029621b27edc6311e5e0dfc17f81d310d93d9601d8f648da309f46438c171db631b47ec8c391f163f540cd8c55194204ac76d8c6d1f16066c65081b11faa3154028810d0daa1b6c3f587c10da21c2c06d8ee1006a33141218cb49fb30a241418cb5049a33a251bca37190e3b6c6368fdb1942061478d80bf1872315404e812d1fb13f6e76d8c6d014a04c47eccfd7009e016435686af0fd61fb438286d31dc2331406d8c3905120a0c65a824119d1036e7ea8c5501b6061c0c04fd7805200ac61c8c551fab02fc0ce8182946f097c518837f0e6f013c1c28a37072e31f4052814306721cdc39a879b0f821ad438580591dc200b4640824118fd28de13e8c85050609fc6168c7f008a18c41d08f2f0106312417f81d3027e21b2518c67d0c62063c76d81811fa20dfc17f8a3100de06b45da81d318a631ac097886c94633b6c0c786310c4a3f2c16a838305fe0c7c11d8a370bd628c47e9c5df00113f2e7e58c369fa33b6c3188625057a02341c1837f063e08ec1d085eb1e363b041228e5a9f9f0b7c1ba834e9f9b04c40968c4b1e3630a27e5cf1b07413f263f786788ffb1ffc3fe8eb09f8f320c2da8c8c9cd739ac6054ef588860fc468e4605870609dc16282bd011a18c43128305063e0dfc1c283a108763b6c7948f551eba181405080af1f8a10dc218843d1dea332c61f8c8f1a4e347468a8ee10076021c1d484e30e1a10043cd876907e93f162188cde9eab0aa41558cc08c0b3d7476d8f290c5a189416187210fba1c043848f55029e3f147708c810c0a161c1288caf03d201947418027189e0bdc10246058c0a3efa7e2cf5d1982336c119822d0abe079c672825119613d5616187210fba1c243588f5d1e523d54770822d18263f0e001805c9eab3d74640843d1daa06ec6674605837610f466742c5857a02341bf838507060c1411d83150bd617b47608605087610f4122824b1dea0b1416687210fba1a6c36c8f0105523f0a780c05119c6336c7aa81bf1e013f0e028843d087610dc0358fbf1e7a06fc0c28d17184232f468f80b103d200b47e0c3a9002d0b1677a8c6905520b14637872118ca302402a87dd005a1ac402e418f817e06120c6c18d031e30a40c48c2c831f063c0c58c48831b312c63e818d185d3136626812b18c93efe2f585ed05913ef665281b118e13d867b08c61035e318a7dccc9d035e06c46418edb18d11ef63de8fb89f77043405b80b318913ee60298fa38d96026a388c7eb0e21396e7d18e5b18693ede66e843319b53ed613b827b04fa079478a4fb383da15a411a4fb180a63b84119856919b53ebe04d8fad936e3b827d5c7dd0e113ea66348c5118263e9e096810c9f4b029c0508c049f470a341418cb09f431f74358429980a60a627cfc5b519913e76028809b1e7e04527cdc0af01353e662ee82ca9f2f1ffc39c4d198ab615a468c4f698a56078a786c30d15451a6605580a718191a560f6805304da1c4438986950d321c743838f0d05853d860d881b718f93d263898f49058d3bbe097887c9cb709fc618469d9552177c551408d811a001c142429980560162142c6310c4a3bfa046c00705320232134ccc90ad2344a046c2690012001c142808d1992178434e483d8fda1aea41dced3058d1a7600485df0cf610ac3098b78811b00240038edb04d20a142f7883b1e52023415780530ab6396c2198439107a348468f827f037632e41288c1b014e026c36286c90d2a1a7438e87091ec23b8272dc0090ad207b4029808d055e344c72d8eef04da1c4438986950d321c743838ee1060a0df41c282c50bea3d8e2158d149ddf17840044e5b801215a42ad8d19011a0abc33d827f196e094421586131a2a3bd42fa85e103da014c5e98af51f2e05cc34a809b0e3a1b24165869d070a1c241be8bdd860a3b822f7cc81191a15a42198c8a850b20ec76d8269000e002433e867b0b6a0a146408569191610e464985df085a184c5e9850709fa2efc5ee84990a590a16004883b0b6a3b6c7948269011a0abc003836b1cb63d8c66784391eba331c2ac83a919a23bbc14285ef1f320b1c38e86950ec23da41fd4f99815e10bc6654eef9db63ca42da8f63199e))) (q (q (ReplayFast.packedGroup 6 0x26a7f3c7ed0d8e026a0bec349013605f40bb44a98136112c25486c49fcb33541a48ce8852b0a5413c4fe1809e326c61980a5039e00a47f086f69fc718b431282609fbf013c04e8fde9fc3016c3e086b29fbf01cc02d8fdd9f421af27edc0b702193f561a4826a9fa701ac1354fcb830a02fc0d64fbb8cf63e3e13d82a49ecb3b6c0c7815c9e8b200439dc7f30e753b6602780a50362073c0868ec19e8a1bd209dc1810cfa061405f81ad00de3b6c7e68c470276318a74fc37f06393246240850f19253126318862506351b0e3a486c2951b1c5c360c79b0d810b0614d82c094c32ed464246a58d4a1dea518c1c307391a863cd86a093db31dc3448c7a911719e43f087f30fe121b676c805a903f006401d81ad03051aa635487828fdf20043c7c7f30f1d1f8e3f287e28f171b3404d477f990e3b6c636473998c2063c623471f8f161e9440342e18fe61dfa162c0eb05fd036e06d8141058a0b8476d873918da1c7c65081b100a233a40c2801f04f6335c154806b1e811c7e39c871f1db6061478d801f017e09ec31886250cf60a8c4c1831d05fe2584192894e8e3f33a41c2839f030a060478d801f017e061c61c8c5500ce028401880730d761fb438f82c305521da613d8cd68e733b6c39c87690c62189418e47398c62189418e8737870a1ce439b476987361b4a393c5f515e90b86162814101b61c9c1708c808e4f321c76e8f8f12ea0dbc1cd89828da71ce455d42e182820b14115839b028232141628c8705c20b1464386310c4a0c6c39c469580a63b8411688af19050b161bf814101b61b4c64282c519020aac029808d070a0e0c182843708623234647806d015e1a541618c830e4209ec3ee81e50e1208b2162cedd05891b4e31886250cf63b6c1c1818f030a06041bf801f063e0e8413d8f1b03a60b14151885b18d604bc629414181b618c431281410da63b6c1c1837f063e0b3c16a823b138a17ac7e989be8da7036c0a0838301b6050431286d3059e0b5413b89c519061c9c124823b0cda32544df858f138d1c9e64082b1107e15542ef85eb1df51b4e06d837f02830504318862d0c4a19ec3938c870ed20b3c36987388ed31c9c64381410c6218b4312867b06ea2584369c6d306351ce61ba836f14c11c9e76d81410c62189418e8727059e0e744b08375030a060463680bf03a63154097885a8e4f18c4312831d028218b433d872714c20dd4636830d0da63312393c14106de18c4312831d028231b4393896104362a6c5fc83550c62189417e8cb513ba0bdc178833306620d3c555887d0e7219bc26987ff095a2a343be8e9e8e4f18c4312830d064a0cb4662824104920bf47ee41418c6218944ba82cf15760dfc0a08edb063a29341b88c6d061a0c9466289ed04820bf2130c5830876161a0a0c727190d036e318862501b6050413087691db60e0c1bf831f05aa08ec57a8af10bd63f4a3b4c26104fa09dc0a080db103e207464189ff19020ac40f6827107061c5418286d18fba1c2477042618282036c36882608e6f0dc45264261990e09f43938abb04ee320c39b886d061231fc1308c808e6f09f4643872704ee320c3188625149a28c4120831a8e4f18c43128371149a0c6c120824905fa19b44f6833315ed1b4631886251db60c7452686d115760dc46368325065a0c344f68af7198a0bf4122866c8da318c43128edb063a29341ce8185030202fc0e982ff11160c9c4f6414181b60504368827d1dde3b6c318862507360c7455d8a4d06e233a466b839305063eec65046d181b605046438c8507360b861c58aba851717b42f5414184fa09dc1458c83190a09fc1418c7f185a01141bf80830742074c0a0888a851709f413b8edb031e3f440c0837f18d6314c1d0812f03a6222a06dc27d0c621894368827701b63b6c1c18fd1063e0dfc11d89ff011a3f2c66a85eb05123b041228cb282833cbc624813f0282302c7398c9084c318b433d820304fe15341248c8481b709f413b8c8305c21ce43ff87ef06b2036c145826087fb1934280868e84c32fb433c40db84fa1b4413b8c8304c22fb406d82e10e721ffc393835918fe3d941c1837f062a32040298ee10e1a1e6c35a876907fa0e5c1268c7d1816050c052873700b20b7401582f887fb09f413b8f29190602346428283185a01140438401086e10ec64683fd19153d96318862507060dfc18f823b048a090476085eb01191b463688c87030a1b4406d8c871db631b4028827d1dde335c1308f65198a3b84386879b0dba0b8439f8751101202c405f8c55025e043408881bf0c9a1a3a7b2c27d1dde335c76d86310c4a0c744ff8ce907360a0c5308c3907263c6c65049ff8c5a19ec369c24111d1036e36883051eca3b6c1c18c6d0da63f6c06d46d3860a0e0c76d830d18d9036e76d8305070631b4028827d0c4a33144ff8cb5048607cc1228241182e09e43368ce91fae04d466b80a70506016461c86af1faa1fb462a86d30166036c1928329166d27fe0c2863104060bf4182838304fa189400f80bf04f2315466b82f704fe27fc674832d04923f763368a389fb70c141c1827d061a0e741cd8cc504823c6c13b8cb518720a2466b4fbb9e3630e27b2c3050da20e0c64346d186ea1b42777c279146f007c0c246d18da20dac13e86310c4a0dbc51b8edb063a29841ce8185030209dc05f81d318d2) (ReplayFast.packedGroup 6 0x30ec84ec5691ee9105e0348ce704ee09ec13e802303ea0ffc65f8401082e00b403b8c44a0fb0294053907d194942560b884e31a46425466e82b5037601a4027909d013602940538ca519da2ed484f50a18492160284ec17109c6348c84a8cdd056a06ec02786c90fba1b64384909919fa0e0c182909b19924274003509589c64254053809d19da0a5c61e509f8d1233f284ec315176a41848198ca4a137013c77050998d12348a690c2491a41425e1848cc8a12b05c42718d23037601a40278edd04f6332400f81e503ea0ae465c809b005a1b1436487eb0fba1ab43848059045a04a4182811f070641841888cfc82e310dc21881709d8b029c7ba4e8585963a147704d0f809e3b12571c04f07b905c65718d1f1a4e02a4027843b1a2e0ea484a8d0507060dfc182838502e2338c68780991e7606bc18a8ca9199e2ed4679908d9dc21c1479a90198fd6155438e908d0bd5343e1bf838315c6347c1d480a9203201a4027909707ba15542f585ed1a1e0aa416a8cf29a1f026c36286c70fd61fb43ba87131a1d425e18280a900d2013c3ac875b0fba1f0436486db01360aa41588cf3199e2ed418a8ca9206641820b8c383060a0dfc69380a900d2013c76e827b199e07940fa8cbd005a017435687eb0d26005c0b89080a12b2b8c21d8d17075202a480c8069009e06e48498ce30566026c36286c70d921fac3f687dd0eea1c4c3ac83dd0aaa17ac2f68d0f888e10041f88403080e09bc6878c431f2309f47c85093809e3b7413d8ccf03ea0adc8298cbca11f029c04e8c36a1070a043e9507b81361b143f590798eea111a571c431203241e483d84e3037601a433e86250c5e10ec21b8d1319fa420c68e8383095641840548305016e123427e8f9d15c60aa4298907d976a33b283dc4e3037641f283cc431086e41e4159908f09c606ec80c8069009e418468e80b70152026c36286c70fd61fb435687750dc61c4c0bb8d1d01523f0c83d826aa11f10c48475091987a0a8c817c283205d423e80c9079056610dc03484e31a3a02a40dd804f01361b243ee87590d8e1fb438986e30d8a1fac3ba86ad0876344c7e1826b20f605dc058801300020f6c02d907f890204a40904fc3809e3f0a83dc1870cfa19ec13e907b01060224023841ea0f7347461e807109fa111283cc1bb20f140660b9816f02ea41fc83d8c7700d23f04682838306fe0c141c28ed9195240645da8edd19e64224671508d8bda0b2a83dc43720f5422e13f8604a0f741ec271907f02ea05bc0b9806920c233f41c1837f060a0e1476c8ca5050a2ed476e8ced19ba42261548f50a0ff05d40b9907f1f8234141c18315199e10c4843c383060a0dfc0278d270152420603490872102338a843c06904ee3ed41678cf29f8301a41a48ce31dba10dc13d8ccf1a3e07940fa82b7197a00b47e090858862349a7e0c04f0152026c36387ed08761a5c7e08d16a0ff10c40b984e320f641fc034817309c610dc841c04f19fa34740548383060a0c54664908185623eba83fc43120fb10dc78ac06919ba33f468e8edd04ee0dfc054827b199209f40f28f15059e33b283dc34902e610c483cc4e300d210dc83bc04f19ba347476e80a904f633240fa82b71972414e04d802d20a541d676e9070a0e734d42468c7aa0e3335c837d01b19c541b62158d26a0d710ac69650699a461a2468f50319a0a33fc2719030a0cf338c66f84e308563372832ccad1a163b2c1a4827d02fe004413550638d9e026a824c3490b6a138c272903904de09c41fb8c010d0a0d9c824506198ee138c638505f9a6a138c4d6469b8fba1a6a82cd00120b1417667d8d050866138c67e505b9f6e138c671505999ae0ad468549ed9e5241640bf80b713d941667f7834920af1a2467150558136414e36287eb0d5a01720c4cc9d03123142828c12d00b5413e2008444a09b04b4087504b809e009c02e504983e207bc823c5cb0fa541162468c70a087036c7e38c96a08330f462284e3207f16d41fd503d868e0d043e9500185664002254c517095140ee1b387d2a0730acc1a48013002a05fc1f98270a06f1a246794f75809e3dd281ac48d1f393d5e09880b70fba3d5a76cc1311db140ce0988fdaa06310ac67e502f871e0d244b3502da00a0ab466b502ba0560ae415d8cc4a057334c15b8d0aa053050c8044f379e6e347a813c48b09121f4a812c27b03ca08ba811c68919ad40862b4869ea03f16d4575501d9dc608ba80dc68919cd1f563f987d50c4540661428d04a02f04d47ed46c180e61b04386501583da0d2413e826a9ff70dc47fd501394b60dd455a5009809e4022808c34906f5403e7d08720a01b013c030500b890214442875009805a0162803cce7052a32fa41cc67d0c4a18bc035806d193a33747db843308561234255853119be145c41c486d809e21b2802c2b3055233a2801c517091a2b8a800c2bb19cd3ffe1c782ca9e9b0c2c67e4ef38a2e112a36ec04f0dba1e6c386822d0022000c77946dd809e1ad436e8f4c9ffb26dc1194cab9956181c6564ffb86de291a7fccc9d052a3262782c09b1e0a07427fbcce9062231aa7fac73715751c5e3cd87169fe7181c2f5408f9966023c66a4fef9fde325a14ac1f505293fc624a81209fdf0d246734feb837201a47f54fed8e921d7a14bc29704ed3fae1bd81770e8e1e6c3734fe99f26)) (q (ReplayFast.packedGroup 6 0x10041f88407209609bc13e843d010e311285cc42f087a34b2805c04f07b6402c22246fd82e210d437e50a59fba01da37ed0a5057606e40b88069009e026c36286c90fd61f743ba87590dfa3b7466e90af216f3b7402783a9085e42dc66f8cd50bea112c80583daa16f3b7468785590492339237ed0a502e242c485b8171037201a437e4cb78872331a37ec2bb009e026c13b827b04fa07940fa84390d8a1fac37e8cb7005a082285bc2bb03720fbe034804f01360fbc859c6c50fd61ab4027827b03ea32bc016805c87df013c2b4827b03ca40720b6c069009e026c0b88295052e09dc13d827d03ca05b421c8d130d8e1fb434b86c50fd61ae4034804f196e30ec01683ee82db01a4027809b0d8e1fb434b86c50fd61ae4859802d216a332461983a902d942d60278faea1671b1c3f686970d8a1fac35c8069009e32e461883a9005205b60b68072a1630aec03481b9009e026c36487dd0eb2337466090ad215f10e466d50ad8ad2343a852c171087a339c76e836b205606e4034804f01361b143f586ad1edf013c02e8029005a31147b78cbea12b1b243ee87090d8a1fac3568ce71dba334c1b5902b009e401c0f3900904f608b4094801f060a0c4408f8c7aa0db0ab415b8cc2a04b013c663902519b52b961d483da882f10c483b4389816e0c3e1888f9c82e305c420b830f0866345c1c48ae50c1a341481881af19522ed404650319a6a0ad4034804f01361b243ee86d92062333c0038383176a0c1418a9049995240cc63b5031856a01a402781ed1f5f15a480e460d95ca01a40dc83490c192b96054906c8c1b34d415a84331a2e18346798f7520da24ce33d84410bea184c2f08af48c1b10cc69a8d17056a013c04d86c50fd61ab436487dd0eb21c2430686c70fda1c4c3ba842b1a4e24cc5718559049234ca499c2b5074600541ff827108021774223460d9a6a0ad468b804f199e07b42b4823507ba0f7c1828311000a120463b805b025204921c4c171082e34d418784331a2e01a46718edd199e0ae42b48933071234140dc860c92674294187460d88663dd468b430f82e2105c69a80690c5a189468f830f014a029c04e80a9195233cc6218d27176a341414b8ce30b6a0d24306842d1a2e09242c08d330ab22bc2306c0a719e60274621829719c602a469380931a6a333c0f682710e2a1f7438489330bbe156c57a860d1a6524ce049804f0d3d24a66678d350c5a189468b85678b1615862b48af0861f05c420b8d351a3e01a40b4804f061e34141c48ce3056a1584667800707062ed418283151952050c79e8f5320c115860b884171a6a0e2467182b5011a01a40278bb5070632a418281af1f5d0e26034804f1dba09dc667827b07060dfc13e82b903ca0c141c2822d0e1a1c143cd87eb0d9a1c7404d82c3035e33cc5da8ca8861f05c420b8d3500d2013c0dc82bb01361b1c3f686e30e261d8c1878edd19c616d41a4904904e200440bb430f82e2105c69a80690372013c15d809b0d8e1fb43898ccf061e338c2da834903da09c2187c417199e05c469a80690372013c15d809b09ca24a4679828f0bea349c027827b03ca10b480e85691a2d0a3e15d809b0d921f7438486c50fd61c7460082cb10760e2413e827903ca07d480e822d197a159c2b0830f051e1f4a494c6c70fda1a5c36287eb0d72105c034804f052e09dc13d8c4304fa079401483efa14601cc1f7816d82da005a20bc171212a105c5728933125202940549031213e001a494c41702e2425457289331a160ad40dd8069009e026c36286c90fd61f743ba8759215a001c82e8929206142b60b880690376105c84a8ae51266342c15a804f01361b243ee86d90eb21b143f587750de210ac8568cff0706427c1828315214f050c7ed8c72a0b7013c82785db20b5413e027904ea0b7112c22384fb08020f6c1d183fea09f2b8c1ef83a309f6413c1ff4ae5a12a2b9482d80a5014e02a481890a7213f10ac5da8ca6a0b7105c0b88ae51a160ad484a8433037601a4027809b0d8a1b243f587dd0eea427c85787090eb224a4215905aa15f023467d509f82e201a40dd841715ca342c15a804f01361b243ee87090eb21b143f587750de24254219842b213e42b621984fd125233ec1bf8bb5070a328c855c14303a1427e82d8d14a0d733141bf8bb5070a326c0a181cea0b70ad40278ccb19fe07b42b48383060a08d2572c171212a105c499c1bb00d21a2449980a920d524ce159804f01361b1436487eb0fba1dd43ac84331a3641ac494c04f0a0e13f41ed8445074610041ff4417a12a10cc0b881bb00d2189431784171a1624a476e905b19ae0e0c1bf8007214a0c1418a8385176a31a42558c9d016e123476c8f9d02de178c5724929925205c420b8d0b212a429413b893320560abc15c837f059e330a499c27b00460ffc200842b04ee09f431284330c5a162c0dd8069009e19ec04d86c50fd61ae43ba90a3213e0a5c040861309fa42a44998449199615a468a50a98bba177c7c3816f1261342e0048d0a9253105c84a843302e206ec034804f19ce330466b82b9214a24a438482b907060c147d850a7885633ba54fc04f153e344220bd09502e2429420b8edd20354296053809d0152419c2158cef052e30fa20bc17106d640ac84a81bb00d2013c04d86c50fd61ae43448416a14700a403b509f9866) (q (ReplayFast.packedGroup 6 0x6e4027809b0d8e1fb4371816d02d227b4839909304f612340f290b518cd0e8e36487dd0eb21b1c3f686e30d8a1fac3ba86ad037205b4034804f07b60f7c1d1800500260ffc02d817f02f210040948349030e111484a8511038e15a40ee8c9a831306e4034804f0312105c2408fc101360acc15b8ccf19821234241827b18ce333400f90a382a204827e0c417090210dc0dc816d009e1b1436386c90fd61fb43ee86ad0eea1b8c3ac817115c615542f585ed0c0e112c63c875f0252016c0008ac50a023f023afc6310c4a1b0e18d8124882f10dc0dc8069009e2e2404d82b3056e105c66083a9052e09dc1ed8c3304fa1d7c20386c321452e2602786c70d921fb43ee86e30eb205c41ed4189886e06e4220816d00d2013c33e867b0a62062404d82b3056e105c6678cc119360a5c28b84251866101c5c44189886e05b402786310c4a1b1c36487ed0fba1b8c3ac817107b62b8c24085550bd6181c0c48c7998f2157c667848d18cd31e6699848d18f109be31886250313062418d8126831306e4034801f016202f413d817f02f20d240c44171837205b40348013075205fc1a4841682db05c4137816d014a029c0548eed21762ed4835c42f194d3ec604d8f3f021d3bb62178cfe959705a40d78f61194224ce18a83828acb130c1ea4175885e2ed467f416d84de05c421c843d02ea33ec046826f02e210e40ba8cfb07060c1421e8d0b00d2013c5da8ca3035e050c0b68edd062a336c4998c6e82db05c421c817504de33ec5da8ca3035e0e0c182843d1a1610d4034804f198e0ae40b6809b136e3ec20bac26f02e210f4217817519fe02341378171085e05d467f8383060a10f46858069009e2ed465381af0286159476e831519be31cc499c2b51ea515960ba8171085e09bc67f8bb5194e06bc21e8d0b086a01a40278ccb057215a40b6901d03da337a0bac26f02e210f46858435085e13e4034804f0cf624cc15a81750c262b2c0038cfd17f233a42da85f515ea05cc1a1809b0d8a1b243f587dd0eea1d642238d0f080a15947ca4acb82e210f4217867b02ea184c1378d0b12660ad421a843900d205a4027862d0c4a162c56585b50d46026c0b98ad79f0e177c57a4acb809e33b41348eec8d471b243ee87590d8a1fac3ba804f0752343c1ed85690902330c28785f5217905d61378171087a342c49982b5086a01a40b4804f0d4605d467e8383176a0c541828f6118e204d47a9417582ea09bc0b8843d1a162b2c49941758d4605c421a826f02de05d456b8cfd07060dfc5da8305062a0e146528ed918e12b5e034826f02e210f46858933056a013c0b9809b0d921f743ac86c50fd61dd41d48d0f07b6120428785110bbe112a351c26f02e210f46858933056a10d421c806902d2013c02b862d0c4a162c56b906b04d21a8a835c171087a09bc5658d0a95af09bc0b8843d1a1624cc15a843500d2013c0b9816f01361b1436487eb0fba1bc43ac870920d607b42b48d0f046a3c3c67e493382e210f41378ad712663b740038cd6926705c421e842f0cf62b5c309826f1a1610e40b4862d0c4a162c7bb83ef02e63e1c2b4893319853e1e7c38af287df0fbc856c2af0572330a7bbc04f00ae335466085691eed2b5e0b8843504de013c56b8edd19ba335c1d4838306fe2ed41828315070a32747dc8c69026a02dc76c810d030e062c0c486d50db630d402187eb0f8202143ba875b0802402a56bc26f02e210f46858435087210bc034804f0c5a18942c590c715ae2b54862829719ae33045da82b9215a3ee47be50c584de30e48628bb5035e30ba56ac67d0cf601bc203842515a92b5e66e826919fa09dc7c3837f05a62bca56acad70bc22b52863c26f02e210f46858069009e05cc0b790c72186431414b8cd719822ed415c8c9d02863c2a862c26f02e210f46858435186a431461950c784de05c421e8d0b086a337466490c5857205b2861c0290752101c03a86bd0d761f743f687590eee402a860c3110b6a293285fc42f08723452137c171086a09ba2b3cd1d1a5a16d42b350bb885e33ba7e1c42f1a4330fc14b8cde97e7339c14b8c4484df09bc054809d014e05c421790b91a3a33bc61f829719be0d24565c5b5159507be37187130ec607ba2b3c3d70c5a18942b38cca97e31fb43a983c484df05c421a826e8dfb0e3c55d426f8dfa0acc0dc817100d2013c04d86c70fda1b8c389876304de2fc40f784391a252fc613783f702e10e260dc806907110fde21c843d1a3509be37e82b300d206e4027809b0d8e1fb437187130ec642ec0f78bfd17e6176436487dd0eb21b143f587750d5a0d240b884f9085e34747e1827104d609bc6768933050217d41ee844707563972137c0690372013c04d86c90fba1d6436287eb0d5a07c457185591a4107c6027800500b907be1a482b3037201a427290390b6a0fdc138826f0802172c00881e903e207bc13e868502ee061c1b380710fa62fac5f88ea1808a022a5f9d0bb07ae1bf415980690372013c04d86c70fda1d8c38986e317e633241348ea097e7176431283d70c5a162c1a482b3037201a427290390b6a0fdc1388af104de172c00881ed03e207bc2b2817717e640ea85dc171217610f469150bd8a22112a85dc6fd056601a40dc804f01361b243ee87590d8e1fb438986e30d8a1fac3ba86ad069205c481c90b92016) (ReplayFast.packedGroup 6 0xb540f14cd9809e018402e8129027e00a40ee8c51034230d2374c069009e112c3bc877b0fba1d2435886e900ba00041bb817e915f110433e81c30a2e14c4457402f9dba013c2aa8d0f0eaa1fac356806100ba050c09a8147027e009c014802f1e0e31a46708c51186a33640d084731cdd3ff621b843d03123b740b68069009e1b1436381710fd61fb42aa86ad0eea1b8c2f5904b0bda111c2258ffd1a0a43346714ffd880210dc0b885550bd63fe467e84071e2a30e27fcc50117113c5616880869e0f32841598c9c986734141598ce2915f2b9c5e3826706ee335a0b8c6c90fba1d6436387ed0dc6343c571817119f906260c48bb5186622bc0d7906b117122be6198189115e00240348f071e2a332c2168cc69e2b0e0c1828ff880b3013c02c4f0798660624457800906fe3c1c665842b19920ea481482b5189e3302783c8af03123c540044c3383122ed46198f07035e22e421c8ca29e0f30cc2208189115e00241bf8385176a05b4034804f0cfa3ff46638c9b0872050c2988ccf0a2e2f1c0e885e31e0d3ff61c1830500d23fe602782b901361b1436487eb0fba1ab43848fe100b3050c02c800304593f861c18305176a013c1168ee103ce3fe2619c189115e00241c18305176a013c6198099035e326c2b48f35046530ce31288af0c5a0f5c2c5818900120dfc1c28bb502da3c5464d81431ffa10d466483a920520ad466082971866062c7f0502983122ed464d8143115e00240b68069009e026c78586c703161fb46198763052e40fc6604ffd9936110433e8531199e145c5e385e117893c560c48383060a01a402782b90ad226d2457c18907060c141bf8bb500d2013c21e8431087622e44578ccb1a2a34344da82b119be313e1678276936b3ff404d48af83122ed421e88b9086219f4298843b06fe05b44578d171946145c5738bc7059e09dc4da826519b522e60dd81af195122be2188189176a19f421e85310c4a18c41bf8383063e0e140b6804f115e333c64d8517028622e40e8811b0dea2ea43ee84830d62333402d814d0056313a457c431087a0624457908698630ac477048af8862062421b837f06d601a445782b120523c541d48c311a1d40a62aa855f0bd6181c169827719c930c61bf8385176a05b403487550eae1fac3f686ad0de21d8c1fa840720160a5414b8c31205230ba805cc9d1957145c85548af87060c14027809b0d8a1b243f587dd0eea1d6438488af15c6005411a48af8bb22ed42aa855f0bd632ac2f68ef283130624457900b21333bb4682500b837606244578cff198a01a4027842b085a10c467e8cfb2056342c1d485691ee522be0c488af02da18b4312842f087210f421a90b9217e332c68e858b0ad22f3457485b506de17748588b25179e0b4c13b48af8312402c81588af217a10b4601cd270d1234b2457c62d0c4a0f5c2c590cb037201a4027809b0d921f74384816d180615a4574834906ea1a2467188af0469300e0dc8069009e026c36387ed0e261b8c0b68d35180634b484a842b21320d240f68aeb02f605fc135907f8b5e16dc34380bb017240ea805c1b9031201a40278437086210ec68e8ccb1a2a0ea415b809b0d921f743ac8d0d07b91b0e0a886c29a1b15542af85eb0c0e34a20c4cd0d198a06240b68069087210f421a8cfb1a1633f42b483a91a1e43143ab8fc18fda1d8a686c1b9031205b4034804f087210f421a902b01361b1436386c90fd61fb43ee87750ec61d646868cc71992334c1d48fc12015343603481b9009e026c36387ed0ec61c4c36287eb0d5a189421e862d0872162c21a816d20fe344c68681f107e941fe03481b9009e026c36487dd0eb21b1c3f686e30d8a1fac356816d213a0d240bf8ae90162004c00080b70ad20f6c02d907f18f5427603481b9009e026c84e9094a19f0c2411a50cd8692411e0bf800100b94056027809b0d8a1fac356805d000640720c4c18902da01a402790151a0a2fe467d81bb086610ec67e902b1a16026c36286c70fd61fb435c86e30e261d8c8628005002600541d783b102fe05e41ad90cd19ae0d2c2da826d07f21a0c82350cd852e09dc61c827d080e01da862d03f07ea335c2038297187140560c4804f02da405403481b92056026c86290bc9a231b1c3f687130dc606e403489ad212a40e468850cb999e431e3448cd2a18b10cc36387ed0ec643146888689037205b403490c69a231b1c3f687630dc606e40b68069135a42541fa83490802100c203817b1a2231140c390c9808e0212863d0931a3e40fc67150c58d8a1fac35681f0a17b345c3448d1aa02b06e403484370876344c66382b701361b1436387eb0fda1ae437187130ec634341fa80052072336c14b8277187609f403b4d0d856e01a42008403080e343461d8297008e336c80a80869f8340fc20389ed99820a5c619441786922b120c4c3d702da01a4027862d0c4a06246828cc50376105c685902b0b1615a404d8bcd0d8a1b242ee87eb0fba1dd43ac844b0a020f7a20bc16d00d2013c21b8cfd0752105c68785550abe17ac3038d06882f1d5c3ac87ed0fba1d8c36483f50136101c15883a398720a5c66b418987ae1104034804f03720624815843f01361b1436386c90fd61fb43ee86ad0dc61d641d18481082e27b43af81290292016c002802b15c6317c2b48c4e93db05b4137441780d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb43b186c50fd61dd40b683a91a1e0fec1ed8555090217ac7df85ed04ca0ec4225408f82d60dfc1c28437005e01a4027817504f609dc00f81e503ea09f4565808f05563324657802d00ba1ab435887eb0fba1d543908d0f059a1554145408f805e01a40278ced011e0ea4016805d0d5a1fac3aa869307b6005c240848d090602d46358cf118a605340904acb86fe0e140ba827704fa013c04d86c90fba1c2476a818987060c1479c8cc282eb013c66a8cc10556026c80a90190d8905ae21e816d00d205d4682909302d505d621b802f00d2013c0c4817504f607d45658cc519d232d41559052959700bc034804f20da178e04d86c502e22e243f585550eea17ac2f685010895062621b802f00d2013c802809b0d8a05c43f585550eea17ac2f6844b088e3fe42008cfd19d2101c201883b18723e4467c4175886e00bc0b68069009e335466b8cc1055a026c80a86c50d8e2e242aa87eb0fda120424685eb0d5a1c743718c690bda0174163826f005200ac13e8c351e5e3142017c189005e178c0dc8acb176a05d437445e3805e062476e85e31d822ed41c18305062a01a40278ba919b20ad404d86c90fba1b64783842d1a053c1e02790a7194d3b062f1802f03123b740b68e6fa17e1a0c66c8ce11a231a243064ce199fe10b467d4cd98d0634b42168d1a9753337c2168cda8d0710c421d8d148bc71a0c0c48383062a0c145da802f1dba05b4034804f19b2002468885e3175210bc21a8cdf1a3a0ad467045e387ae189431784f90956178a688c68303120e0c18a802f1dba05b4034804f18e631a421582b518e2338604d8cab1f821b1a2f1c069016e12345d685e31f3933661eb80690cfa1894317843d086222bc29884ab19be31cc1fc80b7091a2eb41338f9c8d0700bc0c48edd00d2013c34188af20b2026c84c86c70fda1d8c01788af03123b740b6806919c2105c2178435217232ac68e48af887a4212341c02f03123b740b68069009e1a0c82c809b0d8e1fb43b188af19ae2ffe67f8d0b085632ac67e4761868e0d0436ac5b10b561f4a341c069086e10c468e8cff17fe1d8466f460d9a2e338c69a84330692407c68f441782da01a469a8ce30c1a32ac68f416b882e338a017c1891dba01a4027802f06d62ed41bf838315960e14182831502d61a0c00486d5125e0ad404d86c90fba1b6466c84391a0731bc8198ca299b3013c82446d580d2013c66c82b501361b1436487eb0fba1bc436c90170da93366027900b193a31a47ab86f48d07013c21e843b1a2e31bc65181350a2e3f6c1d7cec103a105ae017818907060c54182837f070a0dac5da8acb1dba05b4034804f075e00240b58ba9086a1a0c15a809b0d8a1b1c36487eb0fda1f7437887630eb21b6461984810a1e14446558ca518e204c40e84cab875240fa619c3db00260ea408a8c708d0706241c18315060a0dac5da8acb1dba013c64e868318d12ea68188ce282d70f5c0b68069009e189431784f902d612ac15a809b0d8a1b243f587dd0de21d64619848d0dab32ac63143af805e06241c18315060a0dac5da8acb009e10f41d78ca918ee1a0e0988fdb0daa1fac3568060875f18bc017818907060c5431283d7087a12ac2208bb50cfa14c41b58acb1dba05b4034804f02d60ebc04d83f904ce2f1c2808bac87f32b9c1d8c50115c10ebe21b802f03120e0c18a836b176a2b2c02786c90fba1b641d78ca518e204c405b848d021d0ebe36487dd0eb21b1c3f687630d8a1fac356802f03120e0c18a837f02da01a402783a91a1e0f6c1fa8555091a100420385eb209630ac169808682d718bc31283d70956110433e8531193a31a428b848d175100be0b5802f03721ba421c8cfa805f05ac0c48edd005e41640b68069009e026c36387ed0ec633645fc8cd719f6342c219843919fa34142da90c515d60fe41d783b106960d0c34184050fa533660c48edd005e4164034804f013605ac220816d0cf63444344892f06922bac2da85dd0bc22bb4574860f0aea345c21a8d12925f42bc671416b805e062476e816d00d2013c66c81b915961ba466b8d0b086a33f41d485b5218a2bac3b2816b0fba430c49786b11872068478b8c5499b3062476e802f20b205b4034804f0136336436387ed0ec6340c6828d0b086a33f41d490c49a07062476e802f20b201a4027809b0d8e1fb437186c50fd61ab466c816d219a338676e8ce3086a1b243ee87590d8a1fac3ba8edd212a42dc66e4cd9805e062403488af1a163dd42ac82491a0d30ce5d685e107bd22be034804f013605b420b8689212900be0c48edd02da01a4027843d086e10ec374802f19f62fec66d8d171a261d861a482b315d6026c2d785b70d0e1b1c3f686e30e2605ec0bf8011017602e481d826a8dd306e40dd8d04805f10f40c48edd00d2013c7fe809b186601a40278ffd013610dc21e81891dba05b44578f07005e0acc67e83a90dd217ac2f68cd90fd61d54370876107b60fec240848d0906099c6368d0302fe0544058812099b3013c356877500c201742258129027e00a42888c55187206840ee46e9875205b4034804f0aaa343c3aa87570fd61fb435686e30ec601741fd800104ce05fa017c1891dba01a40278ffd013605b421e88af1e0e10dc2208cd720ee0ea401785eb0bda1ba4288851319c2336435687eb0eaa0f6c2468c6902a2) (ReplayFast.packedGroup 6 0x20c62f8049197d05d6575867b0c2605d469646a38b66023c5658069009e1a4c017816b1dba40b404d86c50fd61c740b68ce719ae40b41cd838b1f322c9a2d9c08f159601a40278693005e05ac76e902d01361b1c3f687130dc616cc351843119fd1a8e047816d00d20d240bf817b002202d40c3826b04fa0a0c13f843118b630fc65d8049010516ce76e8fc482d716cc0b5816d011e097c73743ab9f3e334a0b5c5b3011e33842d986b102d6334c65b86de82d716cc0478acb00d2013c358902b01361b143f5871d0d2605b454f86a302d617842ef83ab15d505ae3498069009e026c36287eb0d5a05ac4d64a9f8b661ac40b68ce71f6e0fb48588d108d47026c36287eb0e3a26d480e830503ca3fec13c827d058516ce0478acb00d2013c358902b01361b243ee87090d8e1fb438986e30d8a1fac356869307ae16cc3518349198a408468546a38c4a18b42c5816d00d22bac0bf817b15d2004405a81870bc209ac62f8a9f04fa0a0c0258083188916ce31286b10c5a0f5c2c5902b011e2b2c349816d00d2013c2d98cc519ae342c2b48bcd203a07942ee827904fa20ea2d9c08f0d622b2c034804f2056026c2d990b3198116ce0b6802f011e1ac42d98acb00d2013c815809b0d8e1fb43b18693085e2bb413d86a304ed2bb66739023082d16ce312862d07ae162c33d8ccb0c2634b42b485b3179d2b2e0dc8eed0dd11ac63588431005e023c0b686310c4a33fc1a4831b07363fec55a46b188621a4c0478ccb19be33fc15b827b04ee06e4351c1e504fa1ac2349c02f0d461a4c04646a3805e1a4c04783b199de10bc1d84693805e023c2188cee8bc70d241888a46811f00bc2f1808d011d0fbe13e8f4687570dbc165416b80ba01a4027809b0d8e1fb43b186e302da009c0028001000600a41fa81790d623114200818704fa022a047c693088200bc33d85e30c26023c0b6816b1dba41641d581b907dd0eae6858cfb19ae17d421983aa87df01a4027809b0d8e1fb437186c50fd61ab476e8441005e19ec2f18613011e05b40b486a3087218343448fef07dd1a8e68d8cdb0bea0d24576416b8d261104017867b0bc6184c047816d0d4610e4374816d011e178c220802f0cf6184c34986a3086640ac034804f02d6342c67e85f517a620ec2da827d0eab09dc66b416b82da023c2f18441005e19ec30986a3087205ac13d827703ca09f435890ca8dbf1a2466746b180d2013c04d86c90fba1c240b68ed5045a0c147fd416b8bc6023c0b681690c1a1a247f7816a8d4718b43128d1b0b1616b2349c02f0bc6023c6748ceb19ee00bc21c90368bc7023c017806902d21a4c1c183050bc61a8c76e8315087a10ec79e8c6f2112336a351c02f0bc60e0c1828069009e10f421d8cc71a2e0aac0dd8fb501363eb466d4693811e00bc0b68069009e1a4c3518edd205a10f421b843b0dd22fec6898d1719f6336c04d83490d8e2bac3f685af0b6e1a1c371871302fe004405d80b9210609aa351c08f0d2605b4034804f087a10ec3748cc719f60adc04d86c50d921fac3ee871d0e121a8c2aa85eb0bda20ec165827d1ff609dc1828ee119b51a8e663804f0d3e4092349c02f0bc710ec67545b38bba2f322d6c5f505150ec66748171a06e33da0b5c16d1589023e220802f02da19ec0478edd02d6001c30983b102e206e43748d0b19ae10d42fa83ab99fa16d45e9417182da00bc0478edd02d6001c220867b0c260ec482c8069009e026c36286c70d921fac3f687dd0d5a1b8c3ac817107de0d241a583431a162fe42fa8bd30b6616b42f08ae307be19341d587d287df05b4034804f208d0ec67f28cf715d605d62ee8aec82e3110433d861319ae335467385f517a61a242f08ce31a1e10d466e416b811e10f40b586e912663cea0b5c437087a023c76e83d7005e05b402786250c5e05ac1bf8383070a0c1418a84ab02e205d415481f5175a099c5704175805e01a4027809b0d921f743ac86d9186607d40ba8f5118ed05d60ba904483eb33cc2468c6a82e30f5c6718cdd18d20ea4780848d0dbe3fb41ed416b886e10f4017816d00d2013c0b5900501361b1436381710fd61fb42aa86ad0eea1b8c2f5904b0bda112c223840103ea347c68284070692310c0bd8187010907d636487dd0eb2013c7fc8cfd0752062628083da82d710dc21e808f1dba00bc034804f19ae338c66a82ad0bc5023e1eb8441005e05b431686250cf6023c309858b03ea05ac0dc8d0b051617d40c48ce885172f4c2f08bce8313013c66181890ad23cd20b5c02f011e0234017808f03ea05ac12f8069009e026c1eb86250c5a162c220867b0c260ec41458ccf198a334c21a83490d4609a47c343b184be00bc0fa828b218e3312145c069009e026c36387ed0dc61b143f586ad02da05a480a805d0ad200046858fef02fd07d681590ad1df505ae01781690882023c0b58069009e026c36287eb0d5a0fbc7b7416b87ae1894316858b0cf6184c7bb8ce6811f00bc027843d011e02640dd86e9199e33cc1bf8383070a0c140b5908d19c505ae13d827703ca09f4789408f887a00bc034804f02d60e0c182808f199e33cc155809b1f5a2b2a047c02f011e097c0fa8f550562330a0fac08f02d60e0c182837f070a10dc0178069009e026c36487dd0e1206240ba909b199105d6034804f01361b243ee87590d8e)) (q (ReplayFast.packedGroup 6 0x27fe01780db07ee10e421a89ff0b6a344a27dc0a9009e344476d8185003e02c405f827b0d720fb42198fb7198e31bc27d8c568d7300bc06d804f1a4201ac04d86c90fba1b6469285b5199231c435c8c589a4b013c63d8c5f0d72334a690c04f00ae1a8c6608c6900da0c4404d8f3f1f513446054802f01b6013c6458c9708663f1c6468295052e09dc0368c7f185a09f404d802d080e3e4c03b4d0d8152013c0b686a31a0731c462c8cb780d62e26015812d1e410c3e3128693196e3b6c03c8185003e18b41eb90a118f101e60c2801f04f602fc0588edb005e036c03c8435061e1ef60de8c7b18e20eae2da8c68861f4004054802f01b6013c1878cbb00d6026c36487dd0db20eac027856918f6317c35cc3111f4d0c3e054804f02da33243518c7109f6316203ccedb0c4a0f5c316858b030a007c13d9001017e02c40108181030e02a4220802f01b6013c31785b3087e12ac1ff84010f7a0c3c838806b01361b143f586b90eea111c22285110a2e0fe413280791712176c67cccad1e3631125c4c50117551ef601785b32002013c6718ccf18ee317427dc06b062204b43de430fa00202a401780db009e2e2465d806b01361b1436487eb0fba1dd43ac844520b613ec63d830f19a532ee673856919812e2680080a9009e406c0358b88996f00bc06d8c9719763b7465b4cbb805e325c15d80a901b632042b48c33196f3f1c21a8bac986700bc02782971f0230b25e7c02f192e2eb63448c929713026c36286c90fd61f743ba8759209d1a4e21886b10d2600bc3bf8c87030a02fc62a812d1fae013c21b843d087633f46828cfb07522e22349c69308621ac401786250c5e10dc21e843b0b6630cc5d68c8f115e347476d818500da31cc25580b1091a2b841bb8bce986700bc21e85b3087610c4358804f13fe01ac159809b0d8a1fac3568c32975b00bc21e85b3087610dc34984310d6218943178bad0d46323468f806b05663b6c0c28c71095602c42468ae1179f0dd47ce4bad975a3b74017843d0b6610c4358804f179e3b6c0c2801f016202fc63c85551a1e05b43ad82b30f82338c6348c510db632be246904c98f318c4312831d047d2f3e5d68edd005e10f42d984310d62320c15983b102da100420184070aaa322461685eb008e3c525d6c02f087a16cc21b84310d622eb466486a3191a347c15b806b179d2eb6017843d0b662eb476d8185003e09ec63c82b3192b0adc6604c79875201b421886b1009e05b404d85550d9217ac3ee86070eb231e41ed4bad805e10f42d984310d62320415b816d0aaa157c2f5860719291a4e21886b10d2600bc3bf8c87030a02fc62a812d1fae036c0278437087a10ec67e8d05175a33ea349c4310d261ac601780a5013a02a46538c3f1e36323a349c02f087a16cc21d84370d620acc0358431009e026c36286c90fd61f7435686d918661a4c64788af1db6061463980b1017e3126246904d18b530ce017804f19163b6c0c28c6f017e315c5ffc02b20a11a4e017804f0d26323468f8edb030a31c405880bf091a413462c4bfb805e10f42d984370d26323468f8cc9179f3b6c0c28c7101622b2e18890348d6310c456586b11dba00bc6418edb18d2061405f8c51025a00ac06d804f086e10f421d86a319c627fc5d6c3f31713123402d83db15db22fc3564a9f805e321c7ac8cd68d632b2c0178437087a10ec35889ff0d4616cc15b8a9e959702740548d20953f01b4017804f01361b243ee87590d26323c4578d0d1db63d7c63949ff805e322c7ac8cda8d6300bc6408f5919811a8e0178c8d1eb23372349c02f01b60fc41d845b3837a070463b8edb19250ec6036804f02da026c2aa86c50bd61fac2f6907882db013c0368f7d1a1d00be01780a701520ec40b68cef086202320b6c3b1005e02a404e80a50122024c0b68069009e2ed484f8383194e32946178305052e327421684311946002465587650fba1b643848fe119360c5480b8c62876300bc05480a70d260ec44ff86b102da00bc053809d01521a4c35185b31a1610ac67e85b5085a23066628d0b0c5a18942c58cfb0dbf15a45e645b3805e05b4358834901521a4c053809d0d462bac318862d0c4a10b42c58ae90bc216cc66946b1805e029c0548693076200bc04e80a90d263f0c1d19075005e02744f680a91f861a4c5f9816d005e029c04e80a90d261a8c3168625085a162c85e856916c51a8e6778cff1a5a34841a4868915d6349c2da88c08d2710c401780a9013a029c052816d0c6218946778cff194e34841a486830482092465d82fd0cda34a44f38aef05ee0cd43348c5b110e055c692468399fe18c43128ccb0b670c6c1848a46882f013c7424175871e2ad20b5cc490736023e7fd9012805f00bc0b5808d02d61a4c047838302ea0aa420b8431060a01a4665831518e61a0c45780b7036e40d220bc69302ea0aa40b58383060a023c034804f1dc21c343cd86cd013606ec457417582d61a4c047843107060c141bf8385009e337c76e827704f6332c13e81e505563c4a0b5c08f02da05ac76e8e6f0d4616cc0478acb00d2013c349802f02d63b74816809b0d8e1fb43b1816d17fe1a8c2d9808f159601a40278693005e05ac76e902d01361b1c3f687630e261b8c0b6834902fe05ec0098011016a061c135827d050609fc0ba8069085e10ac20b90410d12) (q (ReplayFast.packedGroup 6 0x10ec64984ab0a62400c645430f80b2013c1878185016217bc04d806b00da1a8a2f7c07907060c1402786c50d921fac3ee86ad0db23d9c03c8383062a00bc0278f170e710ec60c280b10302061c03c818f07060c54182837f070a3b740278bb5027634a40358f0b0136312c015886c861f01e402c8383062a0c1476e802f09f63ca46308135061e3d44642430f80f20e0c182837f070a00bc0278bb5086231f4647809b0d8a1b243f587dd0de21b640e881130a22145c648405980f218c4312805902e20a1676d8efe82e3029c0528079005e298463e405980f218c43128059070605c476d831e82e301e404a802f191a320415582b1057232146418c97176a0a5414b8277086231f463f8c2d04fa323c0a1802d2012101c852405980b205b676d828500f1016602c802f190a32040178c8d00da01e4027809b1f6a1b2464187dd0e122f741c1405980f200bc02786310c4a2ed41c18305063e3b6c6468c8118fa01b404d86c50d921fac3ee86ad0e12016203cc02f009e0c3c03c8c8719d21dfc76d818503ea007c01080b1017e05b467e843307fe33ec21b842b086a100454f827b20b2342c682806b037e1ef404d416d805e01e43bf8c87030a02fc62a812d061e07d47eb80db00da05b46628edd19ae23642da8d0b02e206fc14cc43d1a0905c60278f2082db01b401780790efe321c0c280bf18aa04b40c08187061e07d47eb82990d5e1fb435d816d037e06c46828ca11dda3c6c61c840700e905b6187807919d200bc3bf8c87030a02fc62a812d03ea0a6435687eb0d8a0aac036804f013501e6187802f02da01e476e88d9086e17bc1f68171135a10d47424171809e1a4c1d8818503ea008405880bf07fe10ac21a840102e21ae43de809b00d6019c6348ce3186a3c6c41c47bd809e1b1436487eb0fba1dd436c87bd18e6312469347bd8bea111a35cc04f19ce31ec65b8c5e8d273b6c1d8407982da00bc03c85ef886a16ca03cc30f20da05b421983ed005e01e47998c8b198e029c76d8185017e1a4a03cc30f02da10dc2f78079085610d460145efa0da10dc1f6802f009e325c6428c810bde029c80a8f35001a08ba1d8c435179d05b601780db02da0ec476e84fb1db61ef40b683b11dba13ec0c280bf061e07d476d9001009e27fc0b683b11dba13ec0c280bf061e07d476d9001009e01b404d802f01b63b741d5804f0d8a1fac35686b90b6a2ffc62846b98d8a1fac356804f1a490ec61d8816d005e2eb476d86b9037a16cc21c8c6e8d7305b4815830f07621ae45d6c02f192e322c0178ba988722eb21d8c16d061e00bc06d8ba91dba13ec76d81f517f61ef427d8185017e3b6c800804f18ae0ec44ffcd0319b90ec6800804f00da026c36287eb0de21ab401780db1db60eac0c280bf0302061c21789ff0762430c2da8fcd19f20e3c0e74c5789f6061405f80b11db600bc06d804f18ae01b404d86c90fba1b641d58c590b6a41cc8268c5e98b3013c6288caf19c50eae1d58c7a98af013c66e8c7118b2347c035812d091a3ec25fdcced19aa16d467b4ba982da0c3c017902b17522fec2d9807913fd2fee187816d20562ea435cc185017e02c400f8edb03ea09ec35c4ba987ae1894316858b005e19ec64b8c8d190215a45d485b3085e184c1bc8f86975315a4036802f190a029c027830913691a4e637869318ad2e2627087d28d270c4409686dc8a47148c25341f5814a029c798908e82db0c3c017804f086210f421d86b10b6605b476d8185003e02fc13d88d903ea344c6378c5700da2e220fac30f02da061400f827b11b202fc76d802f087a16cc21881f518f2155434948d9a00a40b466a46939a1a337c677806b1d890ec6358804f18a22ffc63441f5861e05b40c2801f04f602fc0588edb005e10f42d984310d62013c8368d2100d6026c36287eb0d5a1a4c0fa8cc918e20ec462c46938d62332c6398c5b076304b414c41f587520c3c836802f087a16cc21886b1009e05b40c2801f04f63b6c05880bf1a4201ac04d86c90fba1d643188625064618bc21d84ab0302036c6868bfb07620f6c2aa8ffb011e101c0fa8fbf073e099478d81d707f2310a0b6c02f087a16cc21886b10876013c6428c8d191e322c156806d076205b42008403080e15546448c2d008e021c13e838b1f7d0c3e01780db009e1a4c1878c870efe342c0c28fd7017e315409688d900d60ad42da8cfd085610d43588d05037e3c8246cc30f153d13ee0179042861f00bc06d830f09f63b746888cd9175216d476088d91a2534463498edd1a223b6c0c2801f18f218b431283d7214134a66348ed91939344601780db191e325c2158fc689f700bc18789ff0b661a4c06d902b09f633646888edb030a007c05880bf04f62ea42da8d291d8310cc7b14d298d721ac42168d129a23323c2168c8a93ff00bc06d842f217210d46478d1d030a16d400f827b19bd13ee349830f09f610ac60144fb805e16cc349902b01b613ec76d8185003e02c405f827b0d72029404e906f19f216d46528f1b187913ee01780db192e32046468fc700da0a5c13d8c2d03ca027485a430f8d2600bc18789ff0b6613ec76e90011a223b6c0c280bf1dba400401785b30152036c027906f00d6026c36287eb0d5a34a42da8e858d123cda694c0a9009e31ec692cbff18bd13ee017830f13fe16cc349902b09f5) (ReplayFast.packedGroup 6 0x19f42988cff0123145c5e340599a6a19f429880bb1a59015e01580950cfa015c05c809100b210e421684990a5a3de202cc0570122053c03086310c5a18942c58059085e143473a81e3030e0e1418d825305aa047c058817119fa332469190970692346452541718c4a18b42c58171198a33fc6858d071a3216d42f88be082e30d247f5816d0b6a2b5a0b6c30919a502e604a802b00ae018479480b9087210bc7ae816d19fa3324689813b1a46026c36487dd0e12425c7d9416d8c4a00ac3168f29012a015c05c84390b1610bc27c806102da331467d8d0b0ad216d44608af102de3e14498416d9eba0d240b8816d15d616d465680ad01361b1c3f686e30e2641940bd41718ace3dea0b6c3490c4a18b42c58f5d02da16d40f78af10fda1b1c04d80ad193615a4651416d8c6218946698cad03da02b404d86c70fda1b8c389826b04fa3b2c0bb80b1016a317c0a5831b023d02e602c83d7085a02e433e853100c205b46828ccf1a6a32a4693860d00a602b47f381ee82db138c73780bb1942342c28b85b5178d02ee1a4868915ce145c6564059887e11041298059017341a467e405980b2341469a83490b6a24a202cc6250c5a162c2718e6f00b223042da8d0a80b30d243448ae919a6157c69b4057800e18b43128c11182e306c61283490b6a2bac73584390b16158460c402b8056001c31686250876015c605809904a602e202bc43b087a00ac04a8061000e18c4312805900ae34146678c210692053c04c83850636047c18480b1017a21cc7f58c5d05fe034c4e540599eba001c60d8cfd1992026402c90970da21d0a04ccf851cf901661c290972021015e015809500c23ca427180570fda1d5c3cb80590122120404c850a81730b542c385ea8123053c3af405989c610ec7ae843d0862001c33e86310c4a305c60c834907520624573850b0a5a1204361405789c610ec21e84310cfa1d8c02b814f00b233fc67d83a907ea10042038c390076021c73982cf0a5a078a02cc43d00ae1d8c38986e309c610c41a490390d060164575817f02f60fd413e85c50d0e16dc05d80b9030e0d9c2038f8b17d61f4a02bc7130dc6138c0038c11182e2fa40f6834904e201640bf907f02f500ae21880610056323c0488c7c805710c404a80611e5210f421d802b025a04ec02b8ca9015a22ba09dcd1d015a329202bc349012e3d7433e85310c4a18bc271805715ce0fe43f6850109421d5c0a98887039a2b94651412d99fe02b465040578e261b8c271834900ae09ac573827102fe05ec34385c50b6e02ec05c836703922fbc3e94097800e30340568c1c812b025404b40998a223de204bc0071826339c6608cd70c6218b4312867b20e213e421c842f125e162c66f8cbb04a60c6c3078ce5061217c4552409599ba320c66b8007182618c43168625087a10ec67184e304a60c6c2c3808f05aa17aa048c0ad0055018603082b305623312030cc9519ad00ae21d8f5d087a10c4794809b00560e7403080910f1a321a048c43b1eba026c36487dd0e1210f40038079182e331467d82530d3e157c6834079860a023c84b84e30612333a030c43b1eba026c36487dd0e12018434a8c8080c310ec7ae809b0d921f74384843d0c62189418d8ee1198a332466784e3011d01661358057802207b40bf8cc909c6333a017cfe30bd500ae36587c10f321b1c3f686e319ae33746418cdf19c6327427185170a161204137400780f200ac02b837f07060e141828315000e00bc5da8f61086a0242017c059000f01e402b837f1dba018401783a11e363bac04a805700f200bc0038383087a0c540158c6b037e33ca017c06100f2015c1c18315060a0dfc1c28edd176a00bc048843d0011018603c805707060c5476e802b1e7a10f427d405780ae01640b68060805f00ac01780db1f7216d47de4091830a02c40c081871db600ac0488ed9037e32a2048cc63036a31da030c0570056024404c8079005e013c6408c8500c209dc13d827d06fe0e0c0f28f2480c300bc646802b0122026403c84fb19060dfc1c18385060a105c04b85ed0e1a17ac3cd843b0aaa1d746878c8a80af00ac048809900f200bc3188625176a015c1c1831f1db6320463e81b5192610e4645843d001213ec2b48c32805701e4015812d00c204ec21b8006827701e4015812d00c20e0c18a830506fe0e1476e8bb5027606040c283b1030e02c421b8d29056a002209dc02b00f204b4030842b176a0e0c18a83051dba00bc06d804f1e52320c63081350276026c15a82670bde325a09dc04f1e9d04b603c80a5015205c484f81f480c300ac02b805980f210dc046405780f200bc02786310c4a2ed41c18305063e3b6c6408c7d0286018435687eb0e0a1a5415c8437192d00ae03c802f01b6016476e837f07060e14182831500561ac483e8171030206140fa818701622ed42188d290b6a0022015c07900b20e0c18a837f1dba0c3c3498181031e061c02b83a11e363bac09d802b012b3f44302402b812a00bc06d8c5319aa30dc015812d04c63f7a09dcc6b055231a202bc693030a02c40c0818700f2063c1c1830506fe0e1401780db00ae19f45da813b1eca34a40d682b504ce098c004888710a210c421e808105a614c4442888d1dea2222349c079005e036c27d8c830552099c6428bb5086217be6478c7d18c219f4312862f087a)))) (q (q (ReplayFast.packedGroup 6 0x30746098c1500a602bc1a481ed01361b1c3f686e30e2609ac13e828304fe3014607804503123cbc6038083016a061c0bb4189869210f403b413b84a6093409d41718b6a3fd209dc62d0cf6153202cc4e30d12016203ccc431952349c0c58407120101de33e8531000e39ac6108c1d181a145c5734057949a291c1f88a408057015c03b8c87192e2ea4015807700ae325c6408c8d190e0a5c33e86310c5a189433d858b191615a403c832318c20c4419f84250d123d6a03cc62500ae18b42c58077192e32046468c8700560a5c33e86310cf60ec4217831b084a0c241fc407780ae001c33d8077182e342c03c83d7087210b4129813b20ba33843078d070be20a2a03cc02b04be01dc1d18295196a00cc662805300ae342c67e8069205609ec0f28cfb075215a403c8c6d016e06dc00b86970fda1b1c3ab809b1ebe028c84c4079998a015c6858cfb0ad21894316858b000e305c015825f074633f413d801f052e19f4318867b03120c6c217811f084a33fc0a5814f080e06ac0c6892080ef01a402b802b04ee09f414b829504be18c431281b900ee0f5c21c842d02e201e4191813b04a6071c7428d22838f19ec307867d084a098c0e481f5038e0c441458ccb0be233420fac33f0bc21a720e4ccd30622072209dc62d0c4a04ea0e4cd2d17e6417c2038a7a82e3001c0b88c1a80f300ac13d80770872007c14b867d0c62189418d811f0296053c0d5839d031a01e41fb4171800e3044029817080ef06e40348057205600ac14b867d0c6218b4312867b0b1607d4191826f09f210bc212807717fa33246388d2304d2347461e831115322a8c5258a7f01460d041c4845b1cb901de33d867d052e109413b827d04f61894316858b1eba079412f807707f207241888c7318560dd456a43f9852e097c19f841713da0fe4665433f867e2a6220bc5691a2a30ec1fcc4070bc22a0219fcaa307e229fa03bc06918f634b45f990071a3602dc03b426f80ae41a40158295052e09dc13e805700d206e419f862504a607d4318832307f2071c13743f98c4a18b42c583f919a6331c6678cd109c6156454c43f98c5e189425583f915322a4c68c90731a350fe627184e51a6a300468c8aa3149616c42d58347868e0d0434287d2867f3d740038c1b02e210bc19f41f58c4a3d74015827b003e09dc13e8297052a097c33e86310cf60ec4217842503ea0c6c08f81270296054c0a7850d03560e740c683f7061227b46668ccb1936146448f8407212d0fde477836f11e10ec602b802b04f6062419fc007184a099e3448c2080af00ac13d8297000e19f431886250cf618bc2188425087a10ec02b8c931916321c6468c0b1902323c6168189080e0c8c63084ab0622123453c4057805610ec21e867b0cfa0a5c218842504f6097c00386250c5e015c60b8cfd19fe0e8c6828cfb0312101c2718c6d095612345c2405780d2015c218802b04ee09f413d8297052a3d7421e81f50312099c6648c711a26347461e8d1f056e0c4405b830f891a028c7ce4267887a189431883231eba01a414b843104f6079413b827d052a098c05b826709c609be167808e84cf349c68b8cbd188601de1d48033080e028c03b80170d361af2131c67b0cfa10948308c731856101c568837514f507d600381711835062600f86310c4a18bc18d811f024e054c2504171800e304460e8c0f180a0adc0198407014602ee7f48076805718b4312802b00ae410c0dc86e919fa331466b8d0b087216d42c58cfb118215a40b98af080af015c643843d0b65015e21e86e8805718c4312802b0646015c82180bb02e2062467e8cc51a1631b42da830d07ae2a6c21c905c8313062469186890872347a0c4c6310c4a0c8c1eb8189039b0c240e441c789c641841888cce83130d245238a4d09c616d41fb8d3482e302ec02b86310c4a00ac191862d0b1605c467e8cc519f6342c63685690b6a3c320b8c62500ae18b42c580bb208618c40158323069205c46648c711a4609a41888a4a82e302ec02b90430c6218940158323069205c40c486250c5a162c0e381c98616319a0e3c31118de31ec1d5856083131894316858b149a292c2da8cd31a36157c1298d3682e3001c6088c092182309205dc057208618c4312802b0646335c66e8cc118d2339c18880bb0872415a09dc2530b0502ee6738bf50c5a189466d858b1976292c54c8aa301730d1c1a084e50d0a1b5202bc6310c4a00ac1918057190e3234641843b1902318418880db0b6e16bc5f686250c5e10f464584ab192612345228a930d0e0cfc1a28b8880af00ac02b843b0c62189419180611e5218bc21e84ab017202ec67e8cc519f63414636848d09c60c3454940bb8c5e189421e84ab08620d2405d817120c204ec6648d131a3e0c442468a4482e3023c5238ae102e20764443810b0612319a09dc62f0c4a12ac33e867b20c2138c6678d170622293452283f1090e29046978425007639ca05dc62f0c4a12ac7ae867d0a6205c483080bb016e33246898d1f02762b2a0b8ca4707f2333c1888c768177138c8308ccf195222bc05b8311015a292404d86c70d921fb43ee86e30db205dc0e3810c817318c43128323000e30446048c171cd6178a02bc6310c4a0c8c66b8cdd198231a4188843b18d21894317843d19b612ac671848d09c62a4a015c02b00ae410a04acd051942) (ReplayFast.packedGroup 6 0x3b7402c839d00ee32a46718349071a02e203bd01b06921a2405c838d195901660158edd0862091c0038c13069201da015c6310c4a19ec0158059190e321403c842f087a325c309831b0736062203cc16d00b23234036802b1926001c6058c851902321c31886250c5e01e41cd831b02d60e2c184850709fa296452e852b0132129203ccc870b663204029906d190a323c7cd86c90fba1c246408079190d05b60158059190a31f40558c87036632040298c8d00da41b404d86c90fba1c2403cc3090d29016601580070cf601a402c8c1719fa33146748053055601e40bc817b085e3bb430981731f361b241cd87dd0db205b4094814f18da0c347ed41739a16331431686250872162c67d85ad0ad205cc7c3417b82f2001c60b8cc50c62189468284e302f60c6c1cd82511d0632d417e8c5505ee275c4fc830d065631b40a7886a82f310f46748cc51a0a138c1cd84310dd2001c60b82ab00a601a467f8f9b0d8e1b243f687dd0dc61b6404c8c6d016e0c340bc810d030e04a40ed418d8082019203cc059198a00ac67482ab00a633f40348ca1035e02ac03c8d0b01361b143f5871d031a0e4c16585f51dd9063665081af00d233a40558cc500a60aac04d86c50fd61c74685839f19fa001c60b8d0509c605ec1288cb503ce0e4c80e82cb0bb62c9a0bdcd0b19d218b4312867b0c22160c68385f3051501e66748ca1015606bc1cf8cc50556014c1c9829900d2138c76a8ab5164e09f4132875480b301a40158007037241b402c818d085e01e460d8cc919da347402980af01361b243ee86d9073605b4094814f18e2425c7ed416d83b63e0c032407980f200ac33d8059031a10bc30986310c4a0e6c0b6817b063606261c58189157a0dd453141898bba1b4a0bdc39b0cf610bc30986310c4a330c5fb831b061205ec39b836f0311015e1b7805682e30d240b8416da0da06e40348cf719a634b402980af01361b1c36487ed0fba1b8c389870904ce05b41c58ed507de08b2133c007184a06e40348ce71fde07b4135827d050631147c58f2f030e09bc62f4263800e304c60e83490b6a1c9a0c6c07920d2063403c802b0c621894138833f04d2333c600831b07160c240bd41c9800e099a0c6c02b073506262ee8a4e82f7023c272828f0da502e655a8abb09c616d469a4059805601e483681b900d201646648ced194a0e3c055826319da32941c780071836348c1cf867b19ba0a5c1a4803b157607242ee842f0c262af202cc02b073e01e402c817b031206341c5843901710a3e2d885ab068e28f205cccad17de326c31686250b16328c2b48b25157202e4597418da0da0e3c1478cd30c5a189433d842f0872184c665858b03190a3e055838f037201a4131c05304ee09f476a4189805601e4131818904e205ac0dc80690156014c836809b0d921f743ac839f04d20e3c2728341085a014c0dc80691a4e17d4147434189ca3004029862d0c4a162c68b83a90ad20f8455c8b2f0c9a1d82138c2691a69098e1348ca882f741b40dc8069198633dc134817b19e507d602990ce82f7014c64f842f087209ec6778ceb03ca02b47d741758cf61aac13b405980560e7c03c906d037201a431686250cf60d0402c8175085e10e43098f5d0b1607d41a4817b1f361b1c3f686e30e26098c00881ed02fe07bc669426384d609c413f85b5197e32b41c78251157a17e469b41f599ce327466f838f031b17d47a1417b8ace34520bac007184a304c60685b506921bf202cc02b00f20e7c0c6826303ea05d4836817b00b2333a1a0d06d17f6330c66a8fe519ee20745758abb0d120dc40f78cf30fda1c1c21c8fb319d501e6015906d037201a403c827704fa0e24218843b19da34747ae8340871300ac03c827704fa41b40dc8069087a10ec7ae833f02d6138c4578341815e0e2c76a426384c606220c6c02b073e3304131818c80f300ac318862500f233b466e834906360e6c84b838b1479072655a8007183619f468f850709fa2acc55b81c90a5d0a5e66e8ced0cf6424203cc43100f1098e029802b20da06e40348297067e05ac2718ca9071e02ac04d86cb0f821d14131433f84d233ca14bc44120ce05aa0fac67d0cf60a8c0d481f506920a5c19f84e3195240bc621433f956a25bc1c78283185d0a5e64f8c3719e6062c271890483eb335461a8c9d19c6062c1c784e3121d05d60038c13182a3034735834902e901e60158079087a06261348cce80f300ac0c48079087a07d2131c309202107d6029906d037207d4131834903da09a4693806919e602bc04d86c70fda1b8c389826b04fa3e2c797818718ba09be05a817684c709a467141f58cfa19ec151842503ea0d24137826319de349c14184e312dd09be621826989c605aa131c40712d62b4414184e319e507d63188625186a338c66f84e3080e2b441ba831b14f501e6015818920da0e7c03c843d02f50726265806482f7014c0dc8069031a0d240f681c70d8e1fb4371871304d609f47c58e91030e05ec0bb80b720c1071e0e38cef194e02ac04d41c7813602bc0568c9e831b19f42988cd5193a338c66f838f09c6145c591407980560e7c33e867b084a06a421e867b054619f4298818d069201e4271890515a22b9c55a896f00e2072c617418d8cfa14c466a8c35193a338c66f8407071e145c5864189a0da06e403480071822)) (q (ReplayFast.packedGroup 6 0x2c2200bc06d005605a431886251db60c7402b839b0276005c3bf8ca119d201440d88035198a3b7412188d919ae32d413f8f40806b0e4c0b4877f0362014403680db061a0aac51e8f4104fa09947778cd6802f00ac02b813b00da0e6c00b8edd0486236401a8185037a23640b486310c4a3b6c18e80db073602c405f8099012a3264625838b06163cb204ac1bd00a20c2c04a4099837a327c6598c53061605e201ac06d1db6318c6358189071e050200bc02b0c62189476d831d00ae0e6c09d801704a200d204ac0ab071e3b5404d8a3d0d9209943ee8c510db2018201acedb02d2036c04a906d039a01e40bd867d0c5a19ec0c08185016202fc0d680811dde152c20d8065025200d40de810d1e7e026201ac17118d1005e1cf8edb0c621894191806d02d2036c04783f31db601e48368189030a02c405f812b19363264625831103ce00d411680170d421c32095c185017e06040c381bd20da3b6c03c81c701560e3c04d8ed50d8a09f43f58eef0de2073c0958c4d04fe31420e3c0791986314c6598ff703ce3be403041899db6318c6358c65036602ac1c78ed504fa09fc7778c688277001c60b8c1502d60ab409d416b80da06040cc81871e363b6c0038c1518123e946028c07055a01440de803102d63fa4039416b800e09f41418eef1825050676e8055105231bc21d83aa82773b6c0038c150d32302460681bd071e063c603812b000e3b6c604805100da06040c38f08813301b40e34061816604ac086405780563b6c0b480070c62189402b8edd02820904123831d182e306c6048c13181e01840de82b30b6a0c2c78d8c250302061409d819901620e147968c0680c3015c76e802b000e306c60980610b6a3092030c007181a06cc0368edd1db610ec21880990aaa28dc63c405780563b6c0b480070c62189419180611e3606040c28199003e09ec02b877f182e331461c8c5519ae09347ec82ff196a3eec186816a80af061400f827b0302066478d816901b63b6c316867b00ae0934129854c82d70bdc49d413b830a02c40b480db1db619f433d8431084a10f421d85b3025a33746388d1d187a347c689806b061d04b60b5808e80af001c33e867b1822306c6048c071826015c18885b503a604bc612887b08620fc4212887880af023c003867d0cf6304460d8c0918260c441f885b500ae309403bc431084901860158edb00f205a406d800700ee1dfc60b8cfd198a32840d8806d049a094c65a8d07061a079c030825f1dde0e8c168809f005e40ac685855b203901860368cc500c2335c77085b50e1a342c3cd84310d9a04b404d4095812a023a03bc02b027601da0bdc03d0cfa207a0bcc38d1e5905c66338c63071a0c2451e826512ad02561f880950616015a0b5c3f100af015c52a409598ce318c1c6830914a901e6028805318cd01de0b480db1db6001c6088c1b181a302415b81b30622016461285b51eb2304a02cc06d00a6001c218809701361b243ee870900b208d40f281ed04f6304a02cc0070aaa17ac303843b1846157c60c402b800e18c4312867b00563b7402c80db17da321c6468c0b1906410c2d785b700ee32141258243087a19b41cd8c7f05420bf4649838b04fe01e449f868709c2259c16e83570fa501de02c802b000e091c605405980563b7400386310c4a19ec02c8c1719fa335c03b8ce90496090c336839b196a0a8417e827f00f2138c682843d02f101e64a489bd0666260203bc00700f1016602c802b1dba18c4312867b00ee02541a4816b0496090c336839b05420bf40e48189085e185c21e81ef04c60c740b8817a84c71894336814f07162afc4f08335110107be67a8bfb19ee42ec2f88af4839333b40f78cb8831318c417e83490392062465e81ef871609fc4b341c999e60626271826682f731ec1c5830b147905ae04a834900ee00ac76e8007182a05ec1cd816b07162ad20b5c00702d505ee0038c15183619ec61281c9085e184c131409580563b7403b88d90372016479480070c62189433d8c1319aa092c121866d07360a8465882fd0716025401d8f2f18a20bdc5018e731ed9025661a8e5b0142205c76a4077805601dc04a82470692001c31686250cf6306c61281c90b6a10bc21c82490c1e160456b40778056001c03b802b00b2025412383490312001c318862502f6090433682fd03de05ac133cab515de0ccc4f341ef8c62090417e8007181e0b3c797843d180e39ac17b89e6831315cc7f9417b800e10c460e867d0cf63014212840715a205ae21e8e6a812b00ac0038edd048e304a02cc02b1dba3ca402c816b19fa335c04a81799a1616d46858edd19ae33a40038c170cf6092c12186111a0e32d415085f304fe271204ac431194206bc67480ab1dba236421d8cfb00aa026c36587c10f32335c5fc867d19fe10f42988d0509c6145c04a8ae70a1616bc2db83430696409a0b9c243054105b608b80ce82d700ac02c839f02d618b433d824b048615320b5cedd000e304c60a8c0d06920e3c55740598056001c03c802b000e01dc0b5805900563b74794824703723b7482c8007184a304c2da834915d620740f787ed0d8e026c217809682d710f402c40b98172329c0518c2e817302b404f8c3e8133001c609809718320acc02a83a91ee50166015800700b201e61238c1680b300ac02c800700ef091c60d40598056) (q (ReplayFast.packedGroup 6 0x29c6d346d187521b3e1ee86cd95da0172365c051091a3d7c74081148d93029c02e46c789e206b2362c03b01091b0e0158de08d83031403b46bd8bae109a303c2d70c0e096235dc0cb03051ae629e8024833302fc0cc81828d6319a42ca45b184fe07a42d846ab80d2014c15b81b91dd11a8e27a868082fb01ac159817c8d430e241ea469f88be11da311c62304611a7617182fc8d3713dc04840758052102c02d8fdd00e91a6635b826b08951a5e04e802900b51a5627986808d271abc0e48208840b03fc08380c105f900c601882048d0f02f40934685809a0f52341c83d0de5081614482048cf30064032460d8c1a0d32311cf6b07bd0ce619c816a816f0c3405b460d9f2e3f222f7c3b307a9178e24681148b673e8402e43398e16098c19c45b185523d2413645ad861a05ac77b80b68b57106c043438987720edc31c420583d20bdc136820507121c522c1cf7f0d1515ce19f851a8acf0a8c0c54321807e019218cc3190c560c822b0cf6b07b9142e029901c89f7014c4da44e580aa3cd2270c06b1fa912161568ffe88e301b4655446f80ce3f7a236c4f51d0d01860d8806080bb013c02e405f809e017a02dc04f00b505de0348176845b014c116426d80d609b20bfc06902fd0f7602a83dc80e7019c03943db80aa0f6a1f0c05507c10f7e02a83de8463014c118423580a608d2117c053045d08ce0298232822b014408a410f80a2043a088c0510221044e0288112821b014408643f580da0fd203ac06700e91036221840c85f318fc17c446b8c7a11c220bc63d08dd0fee31e846c87f301b41fd43f78c7a11aa1f9c7e50fad0fbe3f2878883131fcc0c443b18fe61dba1d5c7f30e310e8e3ee87ac871f1f7439943898fba1c021bdc7510e9d0da63a8873e868f1d4439643418ea21bba19fc7a50f450c8e3d28794861f1e943c142a38f4a1dca14cc7a50dd90a5e3e787b8851f1f3c3d4428b8f9e1dc2142c7ff0f6509c63a487c484df1d243d8426b8e921dea134c79b0f85099e3cd87ae82e71f040b942638f821cd20f7c7c10ded07363f6875283931fb437f41c78ff619e20c5c7f90cf106263f8867882f71fdc33c41798fb6188a0bac7d90c4505ce3a0836882e30d240dc82b306f505ae0298c30816f02dc0288f1e80130fb40044149808239ca003c007183d05060038c1c8277001c60d412d800e3052095c0071825036e0038c108177001c60740b9800e301204dc007181502660038c16812f001c611409580760192048c5d30d01023e0a48efc80f31f3c38d4077829e047a02bc79b0e8d00be18686dc80570c241858dd88013005c3188625050a005c1c1801706fe313c01580170c4a0dfc5da867d0c5a01dc0d4805701b600bc21c843d0b16002416a808f15ae05bc8548936805f036c1bf862d0c4a0b541268253005e160c004807909c6023e14585df179901e66678ce3188632f469982b10512156c41f40778c4a18c418f8e911e3a005a02bc0170c4a2ed433e862d0cf606a402b8439087a162c00490430b6a330464e8c3519b6062c2b4892d085e0fc4212892080af19f400b8bb506fe19ec02b8c7d1926320c8218c2d0862109464785310a2e101c5698265059e267a02bc017176a22e40368057193632a464e8c2f00a60ac427185b51df610c421d80b9194e328c04d840707521b3c1fa80598e921daa02bc017005618941bf83050c5a015c16a8253005e160c00485dd0515015e5da88b906fe138c6678c4300a6027c840402b802e0dfc62780071822014c6058017176a30340d7830500da304c158802b00b2002402b842f0872025c60c809b136e3eca02bc0170012001c6088bb50c5a18947358057085a30642c586de80af001c6108c0d0cfa307429880908057001c6058c0d035e00aa01ac7eb0dc100ae0038c1118260ac42da80591849005e00386310c4a19ec01581691db6015c1cd831d01b6005c60d8cfd19da31c47a6838b147a00d476e8cdd04ca05cc04a40358c6218940158edb063a015c1cd801718e23d346768cfd071628f402882ad02d2036c6648077194a3c6c61e80a1006a05d466e4077802e015c6768cc9073618c4312802b1db60c746388f4d19fa0e2c51e881b037a0144156816901b602ac01a8cdd1dde09f47a040359dc209947914017805605a431886251db60c7406d805700da005c78d8181030a061c0cc801f006a1dfc6748c3918aa0144050803100ee3b7466b85b50506342c039843b0d7a08fc67d87dd087a15543ac8f5f1a0901de01580171e3600d461c81810332315401881690efe014402b8ce9030a007c0c3806d198a0c343b482ab01423b8414186c0806b005c015818103323c6c0b486310c4a3b6c18e80db00ae0e6c33d816b011e0fc401a8edd11b20a8c03c80770486396c185809592ae0dbc4aa407780563b6c02b839b002e3c6c0c0819902d218c4312831d01b6023c1f880351dba236403c867d0cf62fec1858077025901e633d8edd054601b46358c47185631a41c5803101420a0c0a0896706f202ea01ac02b02d218c43128edb063a036c02b839b002e05ac0c280b10032060478d806d0cfa19ec3178079039a41b40968425084e10bc739818d0b6619bc252812903aa025408686db0f821b2c04d8099014200d4620409999e633c42428e47152d0256312866f18d631d401ac38b1c8e) (ReplayFast.packedGroup 6 0x192c5684a7b855a29ea3dcc0af0f711fce02987f28f6319343d846cd81521b3240bc4c7102d1b2e0df86ca83230d6c0c843238bba0c8a0bfc1bb02fd019e2e3806680eb028c03a4bed815a3bca242c0ab09092fae02a8f5e956f13dc55b49e18b822782030c05100c11b6e1ab86da97d315a427246db80d201ac36d4bdd8886146a5e7c2bd073d159e0eb85669117035c4454bcd857a0e825e3c9ff011d2ed631486708b43168474e4bad861a2ea2367c6cf04611a1e092868702cd139636784e49753079c1164a6183da2982486c04902091e663cc835506b624325c4c9a70b922e925c2c4ed08f12cbe2ef85dd16e52c9e4528b258b1e227a591cb2313e60cd44484b2386660cdc431446f805211ba586c1e7056e08b21c4c6390712263e2a1802487eb190c4c7868a874f0e9c20183f495e3050c052805a878b00e41e24aed83e608fa575c047010516ce2b485b295d313dc0d64ae789e611f2572c45907ed1f0e3e1851e8ffb3f4c38b87fc839f027c0e74ae189a2076a087c1bf091a043a56bc4f50e192b562a58ad38c6611f21b6c26506d92b462ef856c959718ac25548178cc2205a009c01307c104ee845812a8013002409d4abd9ac210246a24abb8a7615322c4c6330c4e129a2c2c5890c4e161255cc6430d152ade2eb808108511b3e00a80030d9d2ad62e6854a956719643364aa588ae0fda09cc1391a992a8e0998d46825f35340978d48953f050c09f81351b692a4e11a8ef7022915ce2b98806951b196c3364a7f8baa0894423c74305f91f3e29d85868eaf079c3ab875d03923b9c133820b04620ca42c9402f826a00ba272c4e5045d1b9e1d283da8d7f079c2d9c2b9045d138608180fd09ea11da0bbc5b30ef101ce42688470666210a008c349050601cc0bb800100221f3a039c6e70dca1c5c35f84e1000601ca53dc38b059505fe271817e8f9f0aa43e74a7980a206fc3c54a61856208d20c7c1a9031e1b1a527c333144d1e4e14b8792949719143354a4788be198431c456789e214c2191c5c109fa0c8c30f861b0b723b94345432389fa17041918566948b190c335441386ce104a520c67f146306a40d38043010d1d262a6854b009a1d22209c5cb00e205ec145841293ff198425049ed85ce039c180456789fa139a206c567081927862ed85390b7126de0a181470a3d26d61cd82bd0bf911ee25683c308f526b60ec839c933f37941848ddc93030354445496f8ca614e43e949678c7a0b7c48249319262364c2018d8e9263101c2048de8925f378c1868e1692531f0c28e473f89921cfa490c2d5123f07641d0490f9ca21a32482c37510d905e60bc830f07ed240627b842491b303cc38c48c18c6a0bf245cc1d9107920e641c81c6915f13b4261870c911b11641fd488b88ae12cc1fd4889868e1e12443c17b0d4e17ea39ec2970e7922163e6817a90f70b541cd46ed8dda16ea43ccf7f0d1921b61ac81fe907f05ec35385fe907b0e0c1ce483986d23f3a414c24d0741207e27e84e8903b074c1ce46a98d520fea40dc2bd0bfd1bde37b87f48e831d041fb48178236117c3ffc4a50872129a306c5c50bc2062440087ec83ff1714132860c83fb07f40ff86388ffb01ac154878a8ff70ea42b483e08ff315a41ef47f780da3b423f9c2b703821d9a3f8c0ef06051fb6325868c8fd71ff43ef47e5880e100c6bd47dd8bfa1a9c3f341379b0604dc6b547db8fde13a2366c6cd07bd1f6615582af1b7116c62da85b08f9f0a0c3e747d78092040a3e7c073151a3f4a3e2c4591cb91f0e19f818a8f8301447d8426d855207a413f826c8f7b15641ee47b98bea0b2a30cc0c5024d0c8e19188070f260a5c2ee85b90c321a2a14ec29d010d1ede0d186808f6713dc04081ac8f1b0e443c647b18f2e14043be87af9ca21a2a3d6c4d50ce51ea61b58a308f4b076427687588f4710bc29a477783b21dda3cdc4f10ebd1e66481836115611b0e3c184af0a021e5c1b582e10d851e5e22b84af07f51e0e22b87828f2b115c25785011d4e0fea3c6c4af0a020ff428e8789867e201a3c1c4af07fa0fec3bfc78110051dee0e98777859e0e823b9c62b05fd1dc627686808edf13b423b476b8cb61b8a083c0bf03050406083801902011da62ee868c8ec7089417e47618c66152a1a8c35506a11d7e2ea86808eb314d4217852e8eab18f40bd47538c7a1d0423547518b9a185a3a7c04708321d261da83d48e8f19c4313854c8e8b168c33947438c6a15423a0c30f03151cfe32c866e8e73115c17083f686a30dbc1a84737844a0c0239ac22506051cce08d872d8cc212aa393c66106391c6e22f847a8e33087c18147158a9a1c4e3168680876f18cc2a6854b009a0edc1ea470d88be11e2384c2e306011c161e685508e03075c1ce46ff8532062a37ec53f00491bde3c083fa8de70b541d041cd839a1dda377c4430b8e103a35cc53f0d711bb61428fc88dd3173434046e38b4619b21a9cfc905ba3e5c1a946e1911619aa36dc2dd06a5019e03680670db51b7e3f187b68dbb0b3c1cd46db8886103a36cc1c3073d1b0e3cf8a310a3900ae361802b061a385236ac3c30a9513ae22c84ea8d07014c3ae8f711dce1d9c006822e82eb15bc1478174839f073c3418072837b06f40db86d4837b06f46e581bf1be906f60de81b90382373236ac1bb0372378a369c0a9013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ac3374d3587660faa694c5071a5134ce32386e09a5f0ccc50f47dd8bba1f745224d2988b63a52693cb17065a2a3a67dccfb1f911c7e326871f0d152f365e685fc8fb71934283845b0fb61a2a692c4d50cdd348e1b88f7f18013486400868c9733116422d8b989a3f13d423c47938f263952214c435085134761978862931f197431c8541131d346e2a182390b0d34661e3847c8e3f1c7c24843898cba0e22274c62109d11bee13586fa9a2f02b483d4aa1855a3b5a4ffc9ff1625207e3308eb28fdf13f440f87ef1d5128be5508a2e987f30fc4ebc33313ad30fe61e89f893ff27fc50d4a91987e0cb454889d2987f30fc4fb47fd85521ff2574c0af0bea0abc41d490f921e1f1a03ec07d15d11f0e22187c2975f13f42808bae99db193467643f388b60fca68ac0ed09a611e258dc4fd16350e7e0e1839e9a270d8c6464d1181a211aa643c5c5190d33d667a851a9a1b0fb4766483f857e0d7c41f4c698f3e20046344d078786341610f854e9a07119431c4cff8c860d7c4948cfd871a3e5267dce9909d133e633686730cb21362634c64d0a0231a267bc501174933d619f87d099e7110c5a84cf18c962d62677c2bf0bf920761b5881c99db17742c14ceb89f22f4a674c53b0a9d31660e986f296ff17346284a178b9a154a4b0ca170b96170c4b04a17950217144ad49a7942e172c2e189a6942f2dfc2e2899a929f316450b894e99cf006c01183d499cb2b9474d881e99c7186c3a0481f88b2207a670c5a50442154a66fc3c90aa132ae6558a0306be254a25ec4bd1149337625d84bf11392e265c485c10b8a26a2545c6490c8a2a2a66dc53f042615425ffc4f70ba601f45ff44bd897a2dc266cc08f1ccd2fce5068bf3140d304e5918a15114a0cc45844a3b99b228ec6098b5299b32d2c5b884b116ad335e2218a0499ab18ec0c44cd3896a2822668c5390bb616ea667c94106be27ca656c477195a11f2511c50109fa288a666c61902b9285e2e58a169997130425a88989993227425c8b56998f37ec71985171c6932c629f8200885310cc65844278852109a623c5cd188d2f4e2ee8ab886470fc419149a389a619ca4d0c9a10b8617142e089a2972301447a949bb97222f4c2e289ba972317042e489b893932e442e285c11391331666285c30b8a2692662c9c70b962e4a661c5010c9a160a660c5c50b82258a2b9c501096a15cc55c4c9381da324a58dc50116350e7e40d839e997f141c55c4cbd8bbe163c2fd4cbb95420ca41998a5c9973140425a83f4881f110c038840e97232f9c2e489c6938b140475a49a193422e442e589c4996f055c1ce4cb5876a0ffa3d7cfc90c96177c28087ae9343171c2e489a08f230fbc3c84cb38c8a1b82658c11f095532be1b188da995b03b426e4cab86ba0d8c4c34aa195422cb25dcc50709fa2ee2654c32d1c8d329e0768ad48dc318ec37047a589a21e92652c53f04261532651c5cd0a7616642a54ca18cba18e2570c53115c214b264fc4370c290efe2e683be993b178462d8ee50fd931862e68c60992f171464b4c818b9a320264dce8f1489326616882a6992f316c7728c8e992b115c5d8493f927e23241af88e2919b0d741b283631199324e0e981ac98d31a2c634851a9923062c3e9830f05e60fea647c5e10c961a2a646c4590e81322e17987d2991312ec5b04c8786be062a642c071032d320e194895898db13bc6364c81877e0ffa63fc2670eb931f62568c2098f7188417c4c798a021a2a37ec5530a9a0f4437e4c778b4a185a3a0c63d0e8131d606b88489843308417c4c738cc2046c2524c7188a614c2637c33312ad31b6229852c946b178451a4c6b88a6183a634c4410bb2183a633c1d90a5d3196315866c98c705ec14b8c5a98c3168c3074c5d8b4a183a62dc5390bc216e262cc5c50b86250a62bc071082124fe1b38361127d3156038818b054610421dfc3bf076a311e2d2854a98830f542a84c1f983e28846238b18983f310460f4aa1864a2a82629c2d11f1927fe1928a848e5b1cb44ff811b09bd314629d85990a99313e1b5839a989b12c45ad4c4b8cba1602624c50112512a461998a90988f0c945484bc7978e128a622c9e10dbe30c2214c42b08511e8628e87a10cd5310e62189e306aa27ca621c35d06ae2aba0c7c1d7031d31061998c3f8652295a61ec32914b530ee16782a698730cb44fe4c1f93ee0cb44e949fb983e27ea4ebc32d13ad30de3128680986b132c2504c3389762db2618c58f149530be25d8b6e985b18cc31384a0985714ec2cd8580984b177c2c78e5298470ccc58a4c218c420fea60fc32d13b130761b2835d1221306e4768361140530661b5868c974b192c2ef868a973f2e942ef8b9e982f17742f08b74974317742f08ba0982b17742f08a32982712d45a34c1188ce18e2275c4ab0942046426f43f788b213ac74d83f69767141c5d94c0f97be13f45ea4c0d815e41ea343c68702c9302e06c879698130c3c3f48a44980f2cbc5bc4c058bba394a58fc333163d089e1e882270aa1300e31d863d144130062ef87ec97ff0f442144bf7896a2fda5fec1890fc229125fdc0bf020928ee25d84af16bd280650089df065a28ea5fccf450d190d4e1ab835297ef177c28083f497eb0d841aa88e097e712ec50a4bef939e0cb450a418f89e2063a008c2ad002105f60dc817c95a3) (ReplayFast.packedGroup 6 0xd4428e879f0f3a0b847288ae502760ca454c40c3802227ec2e685a5194a0f2401280dd0a9a13dc06280c309ae288c0b0819b089e1092061c01113f617342d28ca50792009406680cb018a05a406e89f70186381427b837d002e1a021a8c4fd13f10a262f08a35064a2a9a061c5a500220f0c4fb84f707da1d3c1448433086a06b415e843718962cdc39681c307ee32ac0bc8b2b14a20e543a6874b0e760b8472880c30d1e0d441328c0e87ef2a441fb8c3e93f3296c19489f8963718a431580ce944703742d2874f051206ac12680c502c527ee2e683d119c127de2d285ef8b9a3afa008c5cd0b4a00441688ebc871314ec130c65f037b08ec13040a194462c6a008c5cd0b4a004427a8ebf190238cc34040318a7a0f2c2a540118b9a169465283b70062328c628853b0bde08843a4801101420df400b8d468143075c379401187aa0ecc744827b1d7e0df417680170712061c050850f09ae37941be8087024e06140de80110c122ec2050c2410bd21612018c5cd0b4a00c475f8c811cdd00c62e685a500623af2008cdaf1c4e38b46fb8e350142004230eccbb13f500c62e685a50c3a3afc1db89f71b5200c41ea83b3179617342d28da1147636a41e18c431cfa0dfc72d8109192a0ccc09f8e671c69325672e836e97973684396461d8b9a169475f861c958b154c2a6853d07a927de2e685a51d7a17342d282d513ee36a430e49f785aa00c42e685a507aa14f42a682411c561876304861d16e11826237832d0666273a237c9f30652294a018c5cd0b4a0884670804104ba0b54701803086df2bec57e80b51b4904fe199836f13c502d658185e1160900c62e68ce10082012c2d282210a9a18d412e8259194a08fc16a8ea704e6011c00c83b7030e368464080b50c1210b41bf872d179628ec09489f71c4204fc64a80311ad211bc6d9403185761a242da8daf0062371205ac60f08761cb451d837f030a04fc5628daf1c4e390471d8dc51bee028c02a80b49d4f137c70e84d69d3717341e98ce0999b33340d24da98aa6152c1208da89cb70c64120854d1c7f18d4313831c992f190c64b457b8af618e271ec1d70d8d38c622c84169c0713c42e686810c5a1d24719487386de21ca2f7c5a50b9a314429d823b1c0608842f74e2b89be135c1bf8dfa9c3b046c702c37f0e4d380e32f85869c030f4c72d49f79c0a27dc7074ddd88c606126ecc53f042a1532511c333144536a631a86271bb9369622b871e817f06b40d480bf0fad2f2e0f18dd89773012c0814bb197722ec45e54da1885e39ea681cba30bc22e9a275c53f09d52a6e23283c095332a646478a9a993f1984681422981ba05b2071c22901c532762208ec2852309941484c1195f612c457e412d87e23272095c12d025602e2515c3cb08c211f24d5c65d182105e64d589bd08b205e2275c5cd14550efe22b8b54851b14fc2754289877e0ffc2278c9e85070a0c70e8da90512380a141c28304fe0a346d242839b420a0c7004e219c4238f2705c36f069d27de3448e0a827727dc57289f8817704b400b813b0175388671f86891c6136ee132834c9b5701342a5460594a60cbc448412b84ee1814141812a98833f2c0d44ac7876a009209fcdbb1c0a36ac6ab8e21027e11be144846e95832b1c25d8ac095bf0ffc29e83b50aa125c61b1835712e128ae00d802318811876601899915be18745158aef19962f5256fcacf06ea29da30eccc5133213f456783591f2a187432581ff17c5030e0618ade827709dc09d4d458c6e0bfa435c6330aa11a3e3478ea910d5300e31f8c02992f19346a24c959c561a247134b37895a128c51d44eb8c4e18cc2758024966729944c34b2b930e2cac59b8c971665296e52d84fd14b92e6e216843b0c292e665cc8c9517353a665348a6f097629da071ce611cea038a73ecb5316f62d1473e8b689cab294472a4e9586de28fa532ca6516312b1672e836f15892afe1d9802482fb0ecc73a40b5816a05f2532ca65157e259c59b4ccb85ba21b2664cccb19913a462e28740947327c41328a3881c7038c17f4e8f8cc23042460c8c10a993a1e07180249d0b264425d898a9ceb0b9417380249cb70f2c72d49c785d239d22d5c0470b55270e330811b0ffd05e64e389c312f2254c4d585390c960b7431f81789cfb170c6464e7585d60092737ce331a8d39ae66e889709822d2a733ca231419397658d8b009cb703e470b4e55957e0dd45324bb18a022ec225ec4bd16a538ce1bf80169c2f27b418082e50049385627a8e4d004a039423c4bdb97e60ccc6f047ed830a06aa348c6910fda2f4427e8bda920302044804dfb82360c626fac0eb060537a631b831a8e67137c39984d6958b2b142838ac286a718fc1a94de597e637846f1c333064a29da6f0cb09165b2bec25d8b0090d7192c553486990d6141c4344a5186e20dbc5284b2b965613f459640c395ca2bba060c0c1018618e235ec4f70d7937761bf831a9bb306140d24a4985ba0b6c5244d2f8666250258bcd2f162d1e463c88b4e9b9b2d4c45284b316bd372e4c584bf10a536e65a784bf114136d64c684b910a531366268b4e9a532d242588b548f2322842598b5a89cf195422d83f10a0e34a43c884e69b4f047c2534d9386c625ea6c7c32914cd358630c81a69a93141c5e94d4789e21a026a2c64b177934de0ea85348cdf)) (q (ReplayFast.packedGroup 6 0x35c26e8c2cb072635ba625cc4b1ae135562b483a507c12c6624f8b138d12361250dc0a90bea1a6480645238a4612aa4fac4791d46041a25ece6b0979224e44989f5066a0cc458949f593ea0cdc50d46918d1a190c34841ff86b20b7c0ff449d892e124c31c449b8936127475b41398272355409a8dd08273051c09c4a039632244406c8a028e4f271c3934dc39b863acc46980d711913ace06980d51289370e42b884101b2213a6c9c35d1b25224e45888650666224a6e0c7e51b8110267598dc308123602759c40b080635fa754c2ad14b505de0548177125d3a9e1d287bc9d3f14642254e958236135a528c04b020924be201844690eb2944497487390e621d2747c3711d291f6e0b787da99e30d841aa88fe953f1934678477f86be0d84467413d8efe2b92097ca9f027a04ba650c45f194139f60ec83989ce30f0c733451f8886147a737c36300e203640cb4e5f88ae12c41fd41918dfe0642308c2d10c2137a62eb8e5e813b0b3c6f440298052165c04e826f0d6d1dce33981590ee619b237ec5d30df90bb6011802105d9399e2e9854a9cbb08646fa4ad389e60f3456987049cb7170c0c442a5810a0a9210ac53f042a1c12720c367031138ee28b81b503a138d60f382309c5b12fc4314e2b83ae14ba713c2530741388e503833315f5388620d90c89c3308fc12a4e118076059a703c3331411249e49380d711d9381608f801f047d380e0e98166990302bc6404df78c9e0dd41ad887885230d641484de9843617541534de5843617542a64ddb89e60f3423b40c38186009262ec5cd18b937660db81af1a99371605385f918e536f633f81a885870b0c8044daf88be36a6330811b094d369627a8b1a807700ec0434d4f915e13b42618d25809611da68dc11b02c534562e985529a0713d423e4ced8c5237a2672c55f0d05338632e8d1b0b0e009204ec09d00b9331e11d8256997718f40c44c95848e3252653c133028605146a742c3a01e0b0a04dc18101351b661b586d8993319243238a6a954733b45be413d827a070c54f8aa2992b0c541cc4c81855e3b4c3dc43af836204cc1d7810c98e70aa41654c679c2216d470c4c65818a0482628c2e300920bfa625c55b0d7e1c3c13785908eaf157c3ab83dc8d071a0c1ee800f002a142a61fc5c90b8a179a555c5cd15552a6629d8a98987b025412a4a55817a048a4e8cc3d14aa0ccc4e84c3d865a0ca44fa4c33857a180a60ec11b02c9306e0798302981f087c63282fc9813087c5efc5cd11812f3673a802501be0bfa2c3c54107ce161a5e5c457096230241fd43b98b9a087c6528e690a9a0c041dc804b01be00925d8c0f91d5d2cde31b862b094926d61b587c913692cce31582fc965724fc3b44b1b9c9a11da550c1c115412c363ee893f86d624fa555c2d51ce12a662cd854c9523169475e4a8d9c96095a532c5dd0c860e741b58769100a1a9c5e64a5b809e41521e2c40307891a561d483da8bc706fc2f1445d8b9e1a52206c5c7081902ce059845d092115860f3856094a30c2c1848dda947303642354a358c6a189c18f4a2385c626ba4fcc5a715191aa622b86a90cd527762e882d30c21275e04282a6927f0af41cd48cd8baa2b4c2a841fd83fa09ea3ffcc1d18351ee615787b88993196426446bd81021af23f7c4f51a291fae2e68ce08e9f233449f42278bae089a382c5d30e091d362ea8dd88cb7196c692442380a23b7a210c4230cfe10823a5c30916191bae156878b0e4629ea2b0c5690ac216ca264c4c90ce11a3e02583d48bd3049c2a2c2e705fd0fde2e685a50a990e562688b8486df0d7c15f839486a3116406a83fb0dd60642146c4d118cd0a266198b4e8337066c5f385c71725066e2e085c3172905e63f58a44814313f475440118b9a1694008821f118100462e680110142020410d8c98814317342d28011014227dc229860f086e39ba09fc06504b9046608e87fe8213197c11d80cd823a0c7a061c9c71d1d02864fb8c13002213dc2d285cd01420f3465340a18b9a1694061854b0a7a18d43198ca504f200444fb89fb004a03741fb80cd019e045c08c850f09ae0df41a8861d0142389c6fb8e35069204fc55740cd81ba17342d2854b09ee109c062819b019a135c0b040cd8c4e18cc2e685e9089e107a061c0c30a8a14ec31a863300220f241e185cd0b4a329413c89f713f61bf406e83f702f2033c084811702320df426b850f019a070c1a881a50836070c28784d70c3a0284663838d06dd05e63138635018a3a7c0b4853b06fa1a3c599817914a20a243a5828d176210f426b8e34851b10ec21e828c8513340c1448bdf15561fbc5ea474b9c4636f470382f714711a3e548861d19ca30fa2f4c433086a12aa1fbc6270c6612b451d81190ffd0eae08b831e8197046c63986370e4d030e00889fb0b9a169465283c9004a03742a68203078627dc27b80c30356069c03781c30196135c51d80cd138e045c58d816304860c7a066c50f06fa03341a8cbb11666294471a40cb8386009406e83c308ce046458d80cf0ffe271c2568149019604ee1f485e9189503366018a910c3a03341a8851d0f3e0b8409d8ae51879032e0658cab02f2299452883ab057a0fb611f825a87570e543a6874b07563944149868f0b8a303a065cc031522187406580cd86660cb44eb893b13ba13f42e28cfe8197) (q (ReplayFast.packedGroup 6 0x155401686b10d6607bc35781c90d5a00d461385ed0bee0f7c0a88d6f074e0e141c882d70fa609f40f5820887bf309c0908e0518ca02c418a8d6d02fe40f46bc43a78152050c71d43738882092c12482451a7235dc3698d71005a10ec6be86b10d6607bc281843d1ade36140a181b50726145c0e8426f849235da0e6c247049635dc1348d868293002c0864039861635aa009c1cd04de0e9c1b98d83029235ec1378d730026361c2af83a507ba3dc43bc8431086e36046bf80391aee02bc2fc892e86e709bc0098d8706e636041ef83a7887635f21b9c43104df004c6c383a70292360c3348d731b12156c1b98d710d7e1c3c137859286e70e9c0a48d830026361c6b98d890ab60ae41268d770be60dca1d3c0131b0e35cc6c4855b05720e9c2248d8306e719a42ca87ab1e220dcc11744499b120e9c0098d871ae6312c0ad8320874f35ec0098d871ae6156c2f885f31b0235dc1268d710d7e1c3c7f6842d1afa0e9431140778cd2164a009c077002635f2163c42d1b01004e0098d89039a35cc12882531ae20e9c6bb41cd8b2e090c123824b1ae235dc6c384491afa0b1c2188d81039a0f7c2b042c79b120b1c2ac85f31b0210bc739842b1b0a360c6bf866909061a5463f85948b2f00fc0208d711af6091c1258d771b0e11246be83a5039a360427fc4310eca3622224c42d1b0210ec6c485f1086635fc21c8d850b1a091c6bb8615015e11246c1814908421f945a144498cd2144c22583a38ef20e8c2cb43a788620f146c040778eae10cc21684390876362476282b904a235c40f3822b00a635fc0368d851b0202bc2fa8ed91af61f9403b822d0e0e1c3c7d58fc104d61d9c1d384ff08913b666b881e7045606340a780771ad608b47738a789527157c2ad8d7d0cf310ec6c44077860a35cc1868d6b00ee053c33c400d801600345494c0d8bea303276bcd6b1dab0c546bc4ed39de20172098c1290262047c6b542338902123411946c1837e06ec0da8d6b1ada35bc36085031a71044e09a81128fb33b746ba462387ba157c3114495836206bc6b58d6d02a612546324271815a015403682531aee3aa413887790ece06d40d881af1b0a35ac6b680c50fb23a7c766cd8302a63fc23ecc5f51d951dd618a8d7284e33dc4056805500da3aa41388d85036a145c76887750fb109c61d482711d9710f46c44ea985561d5a1e2c1e705560154057843d086e36146bf806d078a35bc0da85171da21d9c3ba8f710fb135561c981d08fb3111434a87e5091a120c0c6876d9ad6054c6c143c580da01541e2875d1ee23b9c3b3822d037e06ec1828d6b0d8235b21e2c3a9078a0f742af8d868a0701546bb80af005a017435688bf1e22140c6b982ab03ce0eb41168d89060a10f421b8d851afe1fdc34a81bf037612046b586191ad9140e6bb80af005a017435b826b0d5a22fc281855503e2362421e84371b0a35fc0368695090212342418d6b1b0605447028c65062a35b46bc81b91d51140e0578d0f1afe10dc6c485f50a06112a243c02d0da108ce0938d6a82231a543b640138bb2121c3ec8d6b04a635dc6aa81290eae0abc2b4830d04661c2c3878e7f1fda004c0884d5580ca06346bd8487007e35c43ab8ae39aaa15a43ae8ee70d7d1f666c48487029e06346bd825100ca35c400c8253049601dc6bb8d730fb20c146aa8f6b1751121e24084871d9635aa243c487091a360c6c28253085e35dc5718d809d97053c33c81209d8b094c6bb43c587521a541ee83c51b1215a43abc24b1ae50f16240843d1b0a120c2468d831ad6056c09080191ce507361d282c7007235dc05785f9086e35fc49781cd07891ac6054805c80730f7c6c181491af60e941268d7100721d5c311c2471ae50b1e1ef8d83029235ec1d28d890be20b1a1efc623075235fc21b8623075235fc6c485590d620f7c2418ec08d6317c42ac86b08c47188c6c485590f7a17c4358c75d04ce1ac2311c62307b6120c761c43d1b09188e7b887790eba3b9c21e8d850906144c61f8d77049a35c41238d730abe1d2c0f386231af20c14759c397070130fe05785f908952b8e0a48d7b074a09a41388d868ac3360c0a48d7a84e31584138450395c6343c1ef800f1afe140c76047658be60b1e2ac82c70f7911c61d484710eca3dc43de4ae980d63c623dfc06d0edb10ac6bf45e78ad23dc47d583dd002a16ca2dec2691b0e0eb4282c2511a710eb605782b917d10dce0f281ed059309ec6ba42858a0a112a140c06d202909c67598d38801f0e946bd800f04d2361c15785f5015e0154831878b20f609c438b82810bce15a46b985491ae209b46ba827304fa2ba2140c3a9074a0eb400a800f015e015461385c308221db4145828502f616f414082c906aa1ff2134cec30f7215642fa826907ba0b1e75a875c84d317d415780af1d860b1c1af855900aa003c3df83df0eba3dc413382690ef21d9c2ca8c3f08960dcc2828f888f7f003c2fa82af015e3b0c163835f0ab201546138ec50ef21efc3b3844b187e140c32683731f293b162fa855907461642761c5590bea02bc39087251ee209ac3de83df08960ea42808d7f1d8310d46c241f19aee17d40578eb31b0e3b043ae86b503e21ef2760c5591d6b099c2c84eb3855e02bc5f48d730bea09146b8802d00ba1ad439182c704fa09fc1398d748ac3092c1288d730ac2) (ReplayFast.packedGroup 6 0x35f4017875b1fda39fc35b806b021d01de2ab8d77014a35bc1cb81711af101ae000805e80b301dc6c1402f815236042188d89085a35f421587bd075235fa00aceb50d6900363888edd1aea16d4137826d056900160068d85002a01646be80051ad600bc6b9800d1b0a08bc03581b11ade004c21e8d3917d23622035c0051ad600bc6b9830d001a3614765802f1ae601646be822f0ad206e427d402f801a3614765802f00d634e402c8d7d03e20904124859280d701640e68d7c805f00340b54015815210bc6c0400d802a3c3c0068d73000a35ac0df80591afa123411780b1005e3e7403587d8805f01640648d7c802b00346b980591afa35e400a802f019302a42ab8d811aee10c46c4817f0ab201a61248d86805f35e402c8d7d016200146b58015037e123411781b91f39003603480591afa00bc6c48569000a35ac0df848d045e02c40bf800d1f3900be0178d77000a35ac0df80591afa123411780b1019206e47ce81c5060a0c446b78eb31af1071606480051ad606fc02c8d7d091a08bc05881c4805f00146b581bf00b235f4246822f0162155c0178d39002635bc0dc81c582661f020dcc01f00d60b22017c557000a35ac11781bf005d05fe02c8d7d000a35ac05880a91b0210bc2158d850d9635fa0b5cd81018b10bc6c2405980b2031400a8d78818b3c3c02c4069800a0c346b54059887236140028d6b037e10b46c080a9016208bc2198d7f00da108c094801900ca101201cc03900b9015e3648039800608b200ac039000b015c6b980051e9635d40f68053018a35b4034822f002a35f421c8433087636146bf8d890376138c2da878b0a163b9c2ad816b1b0e1c642d38a2906522f5200ac0571ae600147a58d7503da014c0628d6d00d208bc0588c27002a362421e84371b0a35fc0dd84e307523e8c3b390630a161b947b880590ac615ac0bf869507f20d0c1a584890b5e1f4a00ac1ed018a35b411785b30ad21c3c5748fed03760f746c283a9086a35fa002c0151af2015c6b980c51ada02a40648d811b1210b4217842b1afa36146bf856909c606e469c80a7014a35dc6b783970b2e360c0028b62837335b40548d81085635fc2178d8509c610b46c480131ade06940558d770372094c2c241b9802635bc0558d771ae602a46c0842d1afa15a449681c5049a22ec0a48d70802b03146b680b1003e00540dc86e5087a10dc6c28d7f02fe0d2416441b9802a03240628d6d0372015c6b9805300d208bc7d140c9815210c46c040159b12005405482b0802b36240628d6d0372015c6b9805300d208bc140878b0ece3b9c7b880c909022c646be856907c200540fa40c980ae35cc01080c90ad20fac6be42818aaa03260628d6d00ae35cc117801f04f635d418481b900a601a47718a6080af032418a8d7900ae05c60548d81086210bc5898d8880af0a046be8055018a35b406483151af206e41828069045e1e2c02b8171071635dc12082471ae234e40168a5a82e3007c0b882c8856336042178b128503032418a8d790876362421c8b1281930324063801f185208fc1408d7d0af215fc31c428198520324063801f047e0ac46c480c51ada08bc1eb82811a7211c418b81bb1b0a10d42178d7f1b020acc0f84471803e02a40538d811aee10ac21782491afe36146c384e308e20b2218bcc2905620a0469c855500d23dd2140cd8900aa0f5c03480130b2a092c6b78d771b0e06bc1c980ab0f161c8c14042b5848a35c2159cd7d047e09042aa85951ae2121c69c422f845e0acc6c482b50fb1045624d8114856708bc058801f087610f421b8d7d1b0a35fc159823f060a0c5c6b5848d0bc6126e7408694862f007c11782b3047e30a40648317062a35e40fe85f68567155421b8d7f087a361421d8d7d045e02c400f827b1aea0acc6bc838312660c143658d6a856315dc2bd422f9ae60ac47a58d7483f710c46c441f9845e30a424d8d8503f207ec24e8d8303ee36246ba82b500d602a42198d7f0b6a14241258d388a13144c0278b2f16ca112c28486a4845f008c1f542098ab60ae4117870f04d6082211ac01f046a35ac1f48126846b155411a82391ae508d636782350da701b42198d7e846b0ae402880a903ca1d9c7d5830d04691b3e0df86af88723612311c05100a61dd46b545f7856635d22aec2411ae105266b981e71afa16cc3878fed0ff205246c28483091a1db20a4cd731afa079c2d9870b1cfe3eac15c812900a6004c6b7842f1b0202a41ef8d8302a612546b58767061a05221efc0a91ae635f40f385b30e1e09ac0098d6f1d3e17d42f883de800b17641eb85851ae615540098d39028e001435f855c800b1c3c7888fed0d5a0f74002805e8b2f05447b4459584a6091c2c245939b0e00d46b845918b2209246b945918ad23b2a2b0c06b04fe20ea224c1851ad902a605480ad089115761278d708aaf02ac05384499ade004c69c4281855e0a02223c0a72011101609a8d3887bf3b146c34391826a35aa142c24b048e361c6bb82af0be602ac1c98a790e460b2a140c5f30595082615c8439085a10cc6c28d811afe02a4142828083d7157c3674035805a1ac435a8267006a36242f885590b2100d601686b10d6e09ac3568035117e02a421b843d1afe361468786950906123424485550aba155c2408d831ad607ac2238bed080a35bc0a883de83d7)))) (q (q (ReplayFast.packedGroup 6 0x9f40284055825201dc6b540538a261a64358405183ce00b434986b0806b10c46c48569005f10b46be402780d2004e0058d39002615540138d73048235c40178d7d0ab236242188034805f002c02e8d38804f2a4c00940159c6a00b476940138026362400a80511ae5005601780131b12002c69c8005002a35f40138d81085635fc1d487bd1fda1adc11d82411ae200b402a805f00d604a408f4027815201542ae4015800a10b41f28d81002a009c012823d046900560058d39085a36042f880150d6100be0058d3900a635cc1208d71005e01546be805d885a01746c04055801634e401686d11afe10ac01ac0351b01014e0098d8900a30ae40058d39005e13946be842d1b0217c410481ed1aea0a540f38d70805f002c69c802f00d5004e0058d3908623604054843b086e10f46be8d7f1b0a343c036875d1ee23fb477386b70da200b46b882411ae6002c69c80050fe607ac8068d79060a04c41c0800f872e35ba005c013015236042168d7d001e35dc1268d71048e35cc0058d87002602a46c084311b12156c35f870f1fda0014215842f1afe36143fd8beb090235ac0a481208027003c6bb824d1ae2091c6b981e70016361c00982b9056e36246bc843b086e2a4c6be8d7f07520f743ae8ee71e1e08c2009c00b1b0e003c6bb82471ae6004c6b780511b1210ec21e8d7d1b0a157c0da868280a3002c6c3800f1aee091c6b98053049a35c40098d6f0ab61afc7d580510ece06d46c2842f092a10e46c083df1b0501466c38d730ab6176403688331afe10cc2c2400f801e36042168d7d001e360402a85570016361c0098d6f0f7e10c46c485f3055e014438e81111da1003e0098d6f001e35cc1c981451ad606c4099816b02a635f20b5c00b1b0e17e42ab80131ade05ac0e886f90e4631cc0b8c2cd1aea09f4139416b802635bc28b86ae82a7004c6b781451ad604cc0d883930aae002c6c382691b12054c28b8ec282a7074437d8c3e828b004c6b7800f1ae6002c6c385f9000a05ac0a9811f062a35e40a2848482a7004c6b7800b1b0e17e42ab81531b0619a41d18e9e801f002c6c385f90556003c6b5816b00a20516392826b187d01de24c812080a3155c0098dd0801f0aac2ab800b1b0e004c6b781b1001e33946be400f8da6004c6b781b10556014c0058d870bf2155c25486ae8017004c6b7800f1ad601440d880771b0202a4129824b04a235dc6b98d7102663aa41868ba90e163b9c73f810d00161e2a03bcec5001e35ac0098d6f04a235c40d880510aae3aa41258d73061a2ea47d587bf0ecd003e03b8481001e360412884311ae236240a28d8302a612640c68d7d049635ec5718d72828b003c6c0842d002635bc03b800f1b0210bc6c28515028a05c42408d7d02ea01046bd86e70eb607bc76285571aa905d62188d8904a235c4032824b029105c60098d6f022306d40624077800a04840888d81001f004c03b8d7d1ade09c46bf800f1ade06d4760411180ee35f40a98d830252004c6b7842f1b0a06d428a848304a635dc2ab839303a21bd47b8811080ef004c6b784391b0a06d4163800f9d8a05ac75482bd002635bc0548441000a003c6be839300ee04a40a9843903a214cc37881710866049c6bf87f70c460e644124171802635bc1c9812903a21bc475482bd023605c476880530ead05c6413815187060e6203bcd6f0152110400281210932127c6c18533028a20544098f04801f004c6b782711afe05ac0a8800f00ed05ae0098d6f000a145c28c8ecd1b0905460098d6f072609c46bf800502a235ec0208ac703ca0ed402a8ea902d63dc47d583db0902049c182824b045a35ca0b5c0a9000a1bd43bc876703a211144188129028a100409085651b05054602a8ea9002635bc0548005074a05440a982510242047c6b88481060a0f6c3ae8f711dce1d9c1c98ba9104632546b94151802635bc1388d7f0152360c28c81450726092c0e88d730dea179c03bc4371b1100e66b980391ae2079c0a88d89075a16cc69c8fab00261c846b783930f7100e61558055015200142de8d89086e10f46bf8d8500da0ea403b86830f163b443b3855f1dce1ab47b88d8707b608cc18280390a0901de00281b5037e35bc6b58013019234e434a875d1fda3b9c35b900d007204a403b415185560af421b8d7f087a361403680a9078a34e4016850314b606d46b74137857a362421b8d7f087a36141d4806d03ca01540548005184e08ac0f981f71ae235d4154827f026e15843c587670ffa17e438b8f7104da0f6c1ee85b70466122c244848d02ea35ac1a28ed4826f043c36041139aee17e4220858d0aae10ec2198d890c2a35fc08981f303ee35c42d88d74822710cc6bf806d0872361421d8d890bf2155c002823f021e029469c80131ade0a141c98d6b19023254415410f837e070476b40a5809e01b41578c0d14b61f940138abe80bb10e46c280a9185209046b8802d087610cc6c48d7f0492361c2f8805d02ee1ab435b8d7b1e4e09ac1d9844b0a26360c1f584810932124c24b8d6b1d6e06fc11f83050225015e1558557000a3e847d5900d00ae04a409b8077860a047a02cc557089617d433c402f81523604218842d005e36246be875d0ab2099c02c80a51ade02a46c080770b2d03260028481090604840a88d8280d702a46c080c5072235ac0548d81085a) (ReplayFast.packedGroup 6 0x35440d88d4a835f06dc6e981af1b9d06de0db81b11be5122e61886df00a1106620c8e78862b0c5411f4489814a212c06c886e890f0d9c4b6448592ca254c193885c834b3b6c0d24481890233245b884b7114911d633f8d3688e313bc229841e889718fc37f8196884b33245af441f884a2bac20f44499bb618cc38244458886180a1b9c5c30ea5015e22f8057098e0dcc1d483b308ed10be10d82d1142e0e8c71082a6884717042e18a18883310e42c44407939623bc06c8a4283cf07a40f38e12880b3a2452843f988be1dba1f5c3eb124e03540698a2087d722d442680d910e10f9656e858f15b501ce03983e511da0cdc47143e580e60cd4198891087c3114c30b43df8b4e37921eec1cb0f410f6e1248edd053d0f5e4e889fe879f222417c43c58c5618c431b81fc876b0ca450840c7818e049a1d6ce0715f90ea607080f100490e9e2e48cee84d3192c13443a58b5218421d1c5cd18ed0e463268c7885231714148438189e63462095ceeb02550dce2638dae869b19742c3434b88be353a1a4c5a7181d0d162e4883e863b18ec5fe431b86aa382a118c2311b990c662ea8c52862f2d542808b608623012401280fd0fae0f2c6d242d399c60522166c5d50d450b2e2698bb50fdd0b260858dec858f0f0c20941458b8e051215cc53b087a160215bc63d0ded0ad627887a28567134475142b182de33ea155c4f11d2d0aa61c587cc852b0f0c68840a98c7a02a2149c4f11c550a3633b8c3307410a161b385c90fe90a06276828c84ff13bc63842718baa0b3c7c6426f8b821f72136ca0104da298c1998aac84db0c941948b3884d709ac5f285e117cd09ae2ee85df17c509a629c85e10add099e0da81b302f108f61b380711cb20a4a11ac5cb1c8108ce48785fa846308c425c84bf168d08c644b84b1113108be2968cd90a5d08b625380bd1b4d040e02584731d12040a115c5a30b9a1532111c66f05f90826267867283f70fc43c985b883f300ec0ae41f786d613e406541f58a262e920f8c8010e761e3c274834e83df0d9c1ad897883db357c2038d5c83d724c46f341cd8036007c07f414f829e0c620e2c26500a106fe2868533085a128a0dcc5bb0e7a0d320c8c6b9044a013a0bfc35b032105de33f82d518ed0156112867f00aa05d63a1830082e31874517416b961229dc1928a1482a71564247414989761b820a3c6b90a9d051622185fa8273173c72b41378ba20b4c30b41319cea0c0208ac54f0c6a0c02089c3cf15cd0446628869c821f012401f816281af18ec44240c98bae0a9a062c4410a6502a606a86f6814b029406a80d711d5029649280d3143d01de5d58501178901b65d78bc880d718a431b831c80d335946b486891aad017e653813880bb16941dc405988be376a02bc4c70e1901561e583d308ea385a029c3670b963152028c5c119a1013e2ea85508073099416f837506b20d3201ac4f5195900be1ac89e8804f35840ae4015844603ec18040138bae2402007c6350c4e0c6a006c5d504362a62005c41919690016439837106ea2202000c00b1a720014007800d1afa004c6c08015087210ec6c28d89036a06fc6b78d6b004e00048518d830a26286a000c015001a35f421c8d85037e00046b54027802a00346be84391b0a06fc6b5800b1a7200140948147024212646c14001802636040068d7d000235cc007800b1a72126424f8d831b0a144c02b877900b100560058d39009e003c2ab80011ae60aac0068d7d086635fc3fb871d0026360421d8d890bea0b2c1c2801506fe35e200ac00f000235cc1558557001634e4027800d1afa10cc6bf87f70e3a004c6c0843b1b1217d453d4013805e00360008d73001a3604009800f0556002c69c855709c9004e2b481fa801b000401c800e800300046c0842b1afe004c0068d7c80270004163400d80023604062806d000236040078557001634e40098d8708623624157800d14b600b415a400d801634e4002810f037e35ac006811f0d5a04a48064013875213fc0074001801e155c15e800b1a72013c00a8d870bf2004c0898d7d04d2362409b843d086e08fc6c28d7f060a043c03680011ad60c543758d788003123408a869500023fb435b86b08027002c69c8d87001e155c00280271afa15f421c843307d236246c28d7f047608e409380130149009e2aa800b1a72003c2fc855704d2362421e84371b0a35fc687875d1ee23fb439187790d6e30fc5f6900d0a2235bc09481e3070a37140b84015802a35f400782bd001634e40f883731b1100560078557001634e402780050aea091421c8d711b0a00b421d8d8903f20abc2fa823f00a60c140878d83086635fc0368f5100aa3c82009c1bf1ad5003e0098d811aee00d400740139aee10b4007cd7d001e004c6c3800b1a72093c1248d711ae600b400a8d890d7e1c3c7888fed0d5a2bc46b786b11b0210bc2158d851afe2fac3fd80c91ad500560058d39005a0014218843d1b02361405486cd04660c1400a400f8026361c0058d39004e35cc1278d7100ba35f42b4800f1b1210c430380511b0101761638035801634e40098d87049e35c401680271ae610e4219843b1b0a35fc6c482b900da02a40058d39000a296c0dd8448801f004c0138d73006a36041c2800b1a72361c1278d71005a16443588d850d5a1acc78881ef0e960e9c0078d7880a3)) (q (ReplayFast.packedGroup 6 0x8840c0829f07562ad41e186690cc600441df43ab8cc6189c35c83ab18250ee6330858d0b9a02d41d68c5d0cc600440978181053e0edc21d843d0771113e2e680b50cc600440978181053e0eb422786690901131e0c48e5b0b8a2622240c663002216342e6855307860efe3a78e23077e04664a7833302310efe3a08c8d077d113e05a8c5d0cc600442c685cd087a04bc2a6843b0c4e060414f83b7077330d459143ad88a202d20dec53b037904be2c686b4816b173409780b50303163465282e3043e39a42a683010a7a1a4c34740b5816a0a7c591411995f2170c58240cf8cc2046205ac663002216342e68ca5016a00c474d8025022e39341d489c70302033a05ac3b90cc604bc2e6858d076e131c4e18a3b04c204bc14f8663002202d41dc85890c8604a418286630666281c5028a0d075a282405985c309010eb61dc811b089d02d632183b90c76163405a890b15f62c0458189f30236054c1d643b98b1a0b8c1dc44c78cc60984097829f0022198c26b811b095a113e32185cd0b1a0edc331863b0b1202d41998a05141a283c2638ab51bca113c4a083b30b961cb427c8cfe898f38fc508836b0bc2131a05ac58915f2242c57d89f301b202d455a8de5078625ec2e58752816b38fc05a8b0506d6131e72d8d20889f173455a86850a9909ce2c685530a9a0f4c35c412f8cc609cc14f812f089e087c609444f8b9a198c3608c12825f16342e68663002209cc22784c7053e077c365821f02021b3c190812e8d9f224419988628d9717342c6854d1c7e0a7c1bf46c188ba02f438444c7879a1d846ed445d8b1a154c1e486fc889f09cc33185cd0b1a137c1e6854b0c5a117220dc1e102c109ce139858d0836093422787508837198c00886c107a2173430a858d0792131c26b829f194a009408b86ca853f17342c68ebe84e71b041e883c90b1a17346528025022e271c1dc8663098e185426b80110a9a27dc31383ab0d96091c2e6858d0c2a1d443318a3b09ae106c139829f05061b36697897a8d9707840b246c98b1a04de4ee8431026d1b062e6858d1a2a152c31387eb0d720eac120844f0c2d18562c68031079a13a42a5853f0751131e30a8059898e016230ac11b0b9a163430a8419156a0f4465286c10939185633185cd0b1a18541e483d1194a009423386c10e66113c21e8c5c8d8310b421d860e8c2b1734331858d1a2a152c3198635103e09045cd8733089e10f430a46bf885a10820b6c3a9030205b2130c53b0b1a09822b5c56b16051ade2e183f118c51ad635185cf086e11c2358c36501b20ada0a9c50102a51abe1998a248d5b0e3428e46a58c8621e2187c019010d06ce39c88008167140431d8fc903163e544948e510f0e0c3c0d980b3072112461e18aa48167397c22b8aa50166123c248810d1d023a9a349c0fb0d251a8e2e78c6a88f3349423c4699949e2c8234ac5cb04791a4e07380248153115c05443ab85d60eaa332c5c70f85054e332866901b2115c3cb877d1ca21e1c0a98ab8879f115c06c83cf07f516262c4890b06ca27ca344ca5306ba273a341cd93199d19e65f983291d31031627c80c48cdf225c1978a688c5311944c7462392320d9c4c9461d92320d9450741f18bba0512050c35b06ea028427e816f03e118665bd8967133118466448b4887c3173c1f0422f88be13b411743f989860fe2117c8af098608ba303ca6f1c8e1304302cea510ed0c5e18b84fd0a0e2d5a2fcc2cf187a30ea2fbc32f110515a62b48a688beb0cb46f0455d8aba0c0a15ac16f10710a4e0eb82b5052517ce1968afa8be33a3c5298e8f06ea2aba2bbc5e30aee278a2bfcc83128111be429832f12b1102e19a88a2866f0cdc3028b08880733c42bf8aae82d711bc0b541ed83d604d40f68abd0806102c6a145e79ace04d46f745e386ae0d8c4b445bd81da13d40ea84d1035a14d42d5847e8b77285443184b9141116e625c8b3c8b231644192833110ed16464e7832b10c511be2c8846e8b6f0ca44f945b3857a03222d8c18d04b1158e2b18aaf06be25a22d7c0f91a89165e06a8c74839b0734180459586ca164e1b389408b230ccc5f740d581b20354431458986ba2fd22c3c77f12160d9c4bd458596120d7450a449389262c1a2c0c561160915fe1aa835b121515ee2bd857d866a0ca443b457b9a3a273a2bbc35906ae25022b7c649029115ae1998a0e8ad30ca4503456584320b3c181825d1d060e822b1c35906aa25ea2b0c333142112065828a1106662dea212c48108490f1e1e38eb88abf03d4743455d8aba2c24529832f0652224407589f28abb15745f780eb066f0cdc452832b14ed0cde196833710ed1576177833302d5156e05e812083db07b46a0455987061c022abc457056d155611285d5118114662e98e568a2f074c1d045158c6e2e121d3c5db074d144e07c847e81930204064450b8b8a25ba284c4ed0a5914162e085db0bf5140e46e836512a113fe079873489f70d641ad88ce83f318640fc44e98ba60f342798ad487270d941c9447f89ea11fa139c2a704e513961948a7489c7133473b44a980e2000224fc3d5075f174c55d4393947203641e740ab81560e4c1d7449d8cc2129c2c4862f0c6e125a24dcbf10dad1266726847c892f327c06141eb926207ac6c8840b1bd512564868a510aa1124e1998a12891b392c12a41b79bb2) (q (ReplayFast.packedGroup 6 0x127e27d836711fd014e5bc863b00a60fc45b34047808e00740eb8f2b053a06146de40ff8b1a33a4181804b117203fa1d7c21f075d11d633185f51d3111760ea84750b561b1a11ec23d089d011e24f868f008e38f211ec66904790e4e1c98b790b8a265a1c9c5c10b92265211ec57708ba04ec29d80350afe08f42818a1114261714321863b031220041c9857a8a0700d41948a7314ea1714194864314e618ec0c48335100221dc1c9c81d0ed108f601a82030afe18ec2c6823d07860e4c50889cf11ca284c2ee85c51bee278a1c9c329072629cc2e08502847b15fc31d8e67134206244008503142223945028a130c862cac11e45038c76071c1a3832911e6036463d86b087270e4c19486211552258c47d85c50d6111762bb845c892f1654467836311c9117609d858d19d22aec2df83c30c76125c50889411426177422e89e2892f163467483c3157616fc646803508fb0ca4536446792a20d644f744078a0611f41b388ea87270ca41c988fa82772dfc10f813a876b296419989d4827700d43048b7f006a1b2409d821f0ad104ee3348b7f043e328c2c682d50ea2110455585d904060f0c3318011006a04ec1da8035080e0ca4504857314190f3e1b283ce876b0f84203849708ce0ed224bc329129d119e31d846708ba125c1ad83571191125e1948c8d1291119e2338497065224f224bc36706c62382233c329191a279a203c40708cd04ee2c6853b0275101e31d840688cf2934508846711f1101e24b85c5080d125e24b8954880f101c22e84979276232c233c2dd072511761ac82650e82187c37644079396255420383630ea5113e01a86088847163c4cb43e5964e228a1dcc3c91ccd0e262118a1084c3125c1dc418188ce033a0a9c5d308b902d61e68e66806b00d405a8a2304c204fe509858f141d02ce10f844e806b0cd42f1813f0b1e02cc2c68035079a0e245ac8b3f02a60d5c56441538b8e18ec7e48e510b1e2cbc65f8b62806b178c09f858f05de02cc331863b0c2e0604130889f02a60f9401a418184c22d6444f8b2f0c3a0604661815316d6088410984ed09a22c6a30bc58d0ba61854733853b164d178e09f858f01661b2c19a8817113d11f617783630a0504fe19a813e87cb11840b6c4630da104fe09f80b5114602d417780b307ca2de45ae816d079a2d0c24985c3016a1784059863b0f4a2dbc1c8880103120d5c566416d816a0f945bc80b30cc618ec0a9821b0442084c4cb8e4d06c600d40b685d316861adc5b343e5816a09845ba4035856600d20b6c15304260884726858d0062271c0b686d082a716342a785530c6614f429f867f075211f209fc0b3016a205c45140c385ae04fa059c0b304c21b0405a85e301670cd405981530b1e09845a640b382a602cc1ab858f05de2b2400685768167054c13080c301650e7e221839f0f8502ce2c78643060a2cbc5ac8b730962115c2e080b316d618ec19981890d622c0c400891918321c020a9c335016a09840a9836306ae0d7436a861707c91b5605a88a3132e1ddc583461782a602d413080c316de2d745bc8c1705ea1ec20a9c0b504c2030c0a98b51016a185c369c4b116b9185e30b80b50c862d745bc84570a721b545a185c30da51b5605a85d309de163436a85c5132e1c4c6f246d588ae12c436987410a6e1b520a9c0b502a62d42369c63b1921054e05a80c31c9e098430b80b50c860bbc1828b6f16ba2de405981530b8a170c48d89971686020404e84928c2f02d45ba40c38d96030c30b86c18b1e288c5074617816a030c2f1ca231425102e1678f2a81870cd4365840b01862c92205c0b50186102a24bc5c10b9226fa1d5c94d06b227aa0c0c5c10b8e2e3a09ec36306ae25ca096c36306ae25da061c13d0426088410d821f023602d4365863b0b1a04b42658419093a030c2a58e670cf61b0424b8b3709f2124c2c78b7316c62d3459f85630f89030e76483b3018504b609e821f016a1b2c1d585bf0ba604b41b58dfb04820e6c0c043ab816a04f410d821f02361b2c2c683ab0786152c31a8e3f103e0dac2f186d30b1e2dac27e8b628757185c2c78a0f16d62d8c5a68993075612ec689461796ce2dbc5a88a1316f2265c22c84bb06c63a422f1c5e30b1e283c4c983ab06c63e222f1c63b0dae18ec5198be11382190c1b185c51f2904f608d86610b1a04f433d85d30d3a178c26584190a9e339c30b80630d42271c191c3b3093904b61918b7516ce2de40968b428bc704f434e85d50ba61b2c2f183238b1e2dac59f8b7306462d8a2f1c0b50d9618ec5ba8a1316ce2de45a185e30d6d0606249858f0ad504f609e81810e12037c22e413d8b1a1534365811b1c7e106425684cb0aa618d4331836b103e0f0c369858f165e2d345b1813d0d211b4e05a86cb0c76124c76e82710da61b5e2bb89970c1a2de2369ca3317c22bcc66589c08da3088410980248d9f163454c8ca504420092365c58d0cc208ec1f487ce825f393409746c18cfe1a160ec8758875b2aec33f83ad0a61185e265811b183a058c0ea84048903153c2a986331d15113e2c6854f022a0efe29e853f0d250ee65f085c513810eb621c82b8825f0ea41ca40b5825e198c00880b50b9a16341d6860f053e13b421e8ae087572dcc2e28992825f198c00885cd0b1a10bc05a866300220eb41dc844f0b1a173430b8241025e) (ReplayFast.packedGroup 6 0x150446c8047001a08b4243866b0fc20b842cd8d05052a1c62019ca23006612b40068563018204846e58e6b06ce0d6414988fe824300cc25681210a7604cc2cd8d048267087c4f6871908c60f4c1ca41218ac600cc256800d01820ebc1498cc88067288c2b1812101c600842fb86630066197423283e71b4e156426f4033801a158c09080e3004609e42fb83850182011c33185af09b6166c7148def043e061c17783031c1a0a1c0f482070e0605cc1a18df9033206746ff8db1026606c401981ce8bef15fc090c1210beb166c29d821f1a0a17ce38c804b0409121e2f9835b090d17ce481835911a508b6323864912be0d9c47b41219446087c090845f0cba0bf418182e50d260f9c11685e388e612421cac65d045a0f9c1ca45af94aa151409141218b5e197c171823b1d5e0c7c07381208b5f030400683ae8b5716ac1b38359120d0ebe2d7836706b20eba2d7c5af12aa0d6c46545af8b5e0d6c19788508b5f0cbc42045ab92ea0d6c46d459381f22b5a2b1c0c1001a158a2bfc0f90b5e340c10f8e008923166c674447581f216bc68f443191e20d9c4ab43fb947a0d6c47843af91de0cbc42243ad8b360eba15fc5d30a9908061708490818300340604043808600f41ed8254818718c43b140c1808e198c2cd853b043e34145bf8abb078616fc2e98a230182306c4d78b33060618dc068868f076630ac2ec80c305720e0c4d6839b196e0e7415e8bc714760802061c59b185617640688abb0cfe16fc5bf804701860ae4218852d02ae0eb2100c63b02f61f341fd40c38c7605ec23a87530d4e1b841fd86490bfa0afc52b40c18b36087c55d867b0b7e14ec682804701861c644d78b330182012c100817d079630ac15c82050862159c735831c8187166c10f8b7f0a763414181804b0185080673a82010049150e1c1887a89f713ec370413b8a8604ea2bdc04706390fee31d87f50dc21e0430d864907f62a3a2b9c663095a33245c282308ad32c34602439582fa398a1c0c0f31a8a0e52089c6370702044a27dcca91c910afe15f895c898f1a4c730830282270b9434981131ce90ce671483391c3511fe2ee87c910022cac2fe44239cea108a231c63708c611762308e62885f0d641b189ee804f009c27b842e825b04b4233444f889e24241ac88dc889f0d6c1b38976804f074c0134217842e01ba217c1d3010e3332211cbcd003e398a207cb3516222ca435b8b3085370a6c04343e583b21a1a10ec21d0fe10db62c988c906b22382151c9d90976274a107c0d91cbd05960b380bd02c9006e00d820f13ad0a7e322829e80ef01dc27e8bb2847308e41948c388473297c19989da839b0b5412e8aed04b5041e35d810705fd05a60b4835906ae24ea0b4c95506c6272a071c0e3027d054e31b82e71b4d04fe17e830301ea39d2059c0b306be0d544aa40b3947a0d644ab406f85ca0732029cc6f1275011e2c6813f0aaa011c217806f027e198c029850306d9014e2178047047202cc2c78423085e04fc0a98b43027e10bc2c689af0c6a341c02940b3808e10bc11c839300de198c31d8b7516e6264c3118169167e071c0c583690546103c059836d865e0f92059c06f0c7602cc16f836d10da2c0c1b589ac881f2dac20783f116c505a609f8153843e05a40a9442f827e1634604439f8cc60cda14fc6470c922a520b4c2e7135d04fe023829f02d204fa140c5d1085d08e648c858f123506e61ba81b882d3011c194806e81672b342c78ac880df00d4538858f14e9011e006806f0166011a037c44f008e13ec0378281008e00d42de857a80df11741c9863b0aee05ec3538fc91ca201bc023858d0aba0e7a037c2810b1a011c01a845d0aba0e4c53a8a67139e01bc11c857a80df18ec4ac836303160a8c53984f514de181c51f87c304ca0d4c0e18169035229b403783f10ddd0a0602384fb0c7611741c984971f923944263804708fe00d4194857b1422284c6758280898f1634023845d0aba18ec24b839302f61a9c7e48e5108fe0e7e324863b0cd20ca45088a0d142628142ee876906d60e7a23fc58d008e00d422e855d072618ec539895914ea23cc5338367098e062c40082a309f611fc5378bd309f20a042bd447f80e21bbc1f88a6c88bb011c65183d316fe0a7c10b858d0b9a00c411e429f8cc600d414f816a85670acc4c485c313290ace2e285cb168108e62c6845d056600c423186ce816714ec10f80b307a60f2c70b8e750d26080611c82770401117626880ed08ba11fa2aec53b0169140e10f8df489f702cc38c849f935e11be1e582e50d2507e627a8ea501da074c0d681f9034d08f673a813b8d260bfa07fc6430d19011e0068035008e29a42f98047047a087c01a80ff1bea19ba07fc23d008e04ec29d858d1a0a087c55d85d31d122cec1e1898b006a18ec07f8913169633cc209423d808e00d42b44047847a087c2378047047a00d4331855c88df08f410f80470b0e04ec1c9823d0b1a33a424f863b0fea1e042c68ce907860bf41818b330c6e03440258753082e08140be84591a520ae461a4047847a087c27d823d027616346748abb0786174c7448047072600d46fa830319ba03443a9850306b211ba281c5f7147d13ee11e821f006a08f409d83930b1a33a455d85d31d1203fc24fc3c30606034428184fb093e25a2281c63b0fea1d4c3c08e310c21))))) (q (q (q (ReplayFast.packedGroup 6 0x9441118159060502de69d8d3f016e34f2169cd4d1aa602dc6a842c38642019407d8302856f177411942af8a8e14ac1d0824f13da0bf431b863505ca131c21583c080db2ebc036413b8c6a150409d42a3909a21fc6fb888e84d309943764239923e196c26a8223049a0f92036cbb70a0e01b2050cacd14ea02845b3422799ea180a10ac2fd05fe0124736419188ae06420dac8d9056e2e9a0c8c35b056d05d65ad8b4f095e2db20b9c9c901be066a0b8c1551051057e2a4846f05f9005653f8473002904e653f82250be5010e16787350432010c1024113985e2d42079c6b9138e291a078cad3079a13cc2e98427008a126410a808281c314e42f08c8f090615b2029c6450c8e2c7201dc03b00a629ca061c647096a1b82059c38b0bf9014e01d8139073e18ec304816b00a6037c0898cc1031202ca029c16b0c1200ec31d805302260d54059c7c9027200ec0238563072a294a029c03b0272030c0b5860900a618ec1128a7f06060bf41e1815f01a20b643fa8fc90f023e5c059841708b229b2029c053073e0e0430440c38b820d7a059ca5711ea290c543816f06350176569870501c203c435c4053836a00ec1cf866300a603cc74c80c3073e06d402980df007602cc023805d0dc205c432285631539017602e8cc082e3174c0b986e10786186c15b80d1043e05d2061c39f036a014c06f803b016603cc023895d0546171413486e080a706d401d80470cc606440b8848b183e089c06182390b8a014a11cc6e102e619141e182390a76166c73340c38cc6030c006826d04721704659422780761a220c8c1b500760e7c023866300b206440b883b50c8e12d437085c50b8209b4061805283230f340c886830d7a10ac55b41b58076198c1138e9903690a8e3318e98836b00ec0da860905460d0c02386e10c8a00ec2b18a70854700ec11381b50c12089453f8303078603441518a8906e629f2151ca7f078600ec1cf82a30b82170c02e8a828547011c370817304d3158c54541b580760e7c0da80b382be397405941b5844e00ec023868304d20a8c4e8800d036a08e43e587e314950a8e13482a309760d7452b426994ba0d744ec4227873e236430441b58cc6030c006826d074a08e20c8c11309fe0d844e6836511e1057e16983fa82270b0c21840f381e6044a01dc32d00762c120a2c4430b8e051428f8bdd0c060abc0da8f0280770cb4304803b02d604e424485630c762c1c597890b1bee2aba09cc39f00ba182201dc39f0076182406fc225026203bc06f81910792165a098c2250bae0c04098863519bd04c61128301026218d411340c3801a086c02ac2d106321694546403b865a011c1dc83f9018619244d0803b0c763f24728817b051e158c2078769061209a4581403b80aa04e41dc839f0186161c26581d509e203ac36381a700763b6c0af43f9873e01741dcc32d0b6d030e19683f900aa0e7c09c863b0806182411280c3077206244008a7f1cca0bf41818b070d1e18ac1d98ceb1869030e09c839f0c12140c061440388060e7c72e860887f304e402a83f90baa0f2c1ff877106fa005a09cc32d0272198c6f084fb0bf60e7c02a81390b0e118c256863b065205ec14589f301e61c6c1e185f7121517ee1968139073e01547528b2c89f70cb430481390cc6378427f839e8917198c0b884bb183d04e61968649008e04e4231848b0b0e1b82245c39f0a0604e42318649008e0f5e34186e082730e7c1eb84ff02721924023863b0cd6122c3f043d78c92011c33183d70b1204e61cf8e5d0c92011c331866b0fc2310c09c8cd487af1b8409cc5c307ad015619680548187030c09c44b1941212c450343a78b8a254202ac64902d601542fd860909f60e7c6088563008e18ec33587e1091612241d38587197517ee1cf805d0b6d17de4bd8aff15f20fc462b44718b9a169423884370d4504e62e8873504320b4409c80ef13ad13ee1c0839e80ab05ac324839f008e182402a8e490c7619ac3f0848b0b0e13ec02e848889170b841128a7f05fa0c0c1e182e705ca0344077802508d60f243cc8e5b16150156304816b0c920e7c02380f3002a01542c384fa80bb017410f863507ed015600a811308c5005602a8225002a1cdc51583d31ce90e9e1d38d2709162c520fdc19d1cc207ea0b5c39f0cc6140c0b5411382260bfa2cbce7505f915a61f3855d89be369a07bc0f701ca1ae2009cab7158e004a1b0c36106ba237a2a1c5c10bba09bc6028bd3154217ea244c5c50b822612231c5c50b8625f2052c489014a22ca1dfc88d13750ee62e083af8b862c421d3cab104ca25fa1d2c5db02890e565388959074e29d206ac0d50b2e23921afc5c315050d560c483438b8a170c4ad43138b4a285a169c36106aa23ba161c36106be232a14ac2a1054e392c61e428793420a0638283bf15a500564f68191009e18d400a422d8b4a0a020fdc19d0df907a62e98614839f17441d241b18cfa31020cec53d0771031e18980c682e712ec16941518b8607ea099cddd13e9029e05382c282433a144cc40c18b361572019ca230182158c01988d90242003445c8ac106b23a12090c0330ac604840998df503a63b3c0e98df5043a108c1a6824102a104ce2b18543018219dc023800d0b5615a422741218066158c46c866302420b1407581d31172135c0638160824300cc10e80c10846) (ReplayFast.packedGroup 6 0x444171811b02ae0452091c1dd07410456330831f03e612741228b9a81eb023c2a2811e800f164c25e8006812710a401083fe80eb26ac3148024806710246e08dbe805b01d4019802d060609341d081d3064101d6019802d01d603d4032406f8d3a0e0a019c349006600b403a870100de136c5d8838280eb135c46c84dc80670d24016807500660f240714033843e01d4016847519ce3a240938231022a024c34e8123052604d4019823f0b6104d622a8134822b01d401681150a920f2409f4115805a049c149842500ea163423a85470a921a7418180d1022a229444b820b1131045603a802d08ea049c34e8e8902460c0c1498425000e1edc02f407580ea00b410f8114826b05c445241158a9e045429f853d0abd01d60168127144600b42898147055628ec003869b005a038c00e80230b5e144c0a382ab1476024c0c3821f0b36211c70c829d0bd6016c6b48e391c8637c46d9813500e905c65af8a77013e0b220a3c02d052600b42898a3b000e024c34d8454824f03ac701409f96fa2d142218b70812700b403780930b9a168c2bf866d19f218946a34093802200b2041c047179501be0e980eb02e9010e45188950886227201fc11501f6051a016c02d11b20b0c016821f05fa0c0c237803f086e027c037821f005a0bf40db8255007e10cc27686310d020964305858d0c6e1dbc26784ad0b7e18d4315858b0502010c0938216808709ac567891d16be1f6c5b4403f83d606dc10f8255013e00b427682fd0c621a0412c860b0b1a01bc18180fb010618dc3b784cf095a1a74172823d04f218d446c85af13da060c1e0843b0b3610e41c18421005600fc0b88875065e024a015c421024e10840da81ed00560c3402141ed88422a140f6887e83d706dc10f809f005a13b417e86310d02096431b876f085a0aba0dbc21f05fa18d434e81b703cf0e0c1cd41b78492153a0dac1eb12462b644d28b8d04ca05bc6e44171918a07b45c9409f805a087c17e830308de087c17e86350c6e00b404f815588ee19fc2a8409f805a23641a484dc810b2d040f688a080df00b411285d505fa0b947c782fd060603ec31a87050109016e60b8c06805b00b410f805b0de63a0c181405b80b6087c037869d005a0b5412e859f1c31016e016805b02aa09340b8839b1d5e0e0a02dc09f005a2f7c04f805b05f626ba02dc2ff0c5619b40ba81d909ae016a0bac1b70739055618181550de502de17e82e51c31027e2d2802c80b73abc0f3404b813e3c12021cc670616267c2da8dd6805b010c025804300b600b40ba821f060605541d080b716f505d6021825103dd016e16c8772808700b402181750f2215942d5834909b6090c02d88b7118a08546994175808600b40ba8239135a07643bb81b701a2064410f869d05fa096417285ab047e00cc5e08ba7139206d20c8cc4d16f505d6021802d02ea0d2410f869d05fa0c0c12e825905ca0344167823f006624e45e08ba715ee27240c84043805a163410f82fd0c6207f43c8804304460d2428c89a1042e2dea111c21f060607f4016879101a21a742c684d904462d6c5a78b7b0417326435441fd843e0c0c068869d0b1a00b410e842303fa08e41f28777095a16ac0b9820a84af0a7c37041fd843e0874211830301a21634016817504ae088c0b981fd0b56082a0fec2fd0c5618c431b82cf0baa07f212bc34909ad090e0238b7a80b7016c2f342178b560c7210ac8c30b92216a105c9a1063a2f045d381b588ae06d20f3c5e902c5024e45b8507117900fe43e81ed150100b601f802d00970c84049402d805a198c01f8231042e00cc10f87191446081402588470ba6386402381278c7629143f087e70d4e079a083caa51365031e3f082e10fc611ac24387f4807f00b40638107007e0bf434e82e5006602dc11f8256816f00fc181869d02b2052c09480470cc60e141778247059e09dc05b88b9147500fe09480470cc60e14177803f049a090c48f8a3b09ae086410584230042386c13a812706720c346f7420b848604a41c282ef060a09d419c4107818e041c0f7c30302aa389a083c251018f087c18180ef005a011c331863b018e076451d81070066108c52287e10fce1a9c0b9839b03cf0af416789a10312188c22785db0bf905ce2e983c9108d041e063821f05fa0b9434e802d072e00cc70c40c7805a087c34e88b90d3a198c169402d805a087c17e83030c6a031c102804b0a9d031e10f802d0692155446081730ba6031c0e181d9147624745be8b5316e22d140f7863d0f85031e34e883c816f37bc70d830d0671016e2d782e3042900b61a4821f0d3a0c0c016820509b608c42d7803d0bea22942f5826b1be204d46b4402d843e1a7417e82e506060d242cd802d0742055470c402d870a0bbc094833d0e62072410e82fd05ca0c0c1298249059e09e4041802d02ae076451d81e6805b0e141778129067a098c359838f0dea1cc40e482fd041614444d68107018e02dc02d8697005a365c6ce8d9f0b5a3632105ca3b09ae079e13585eb1c1e35a40f3802d04150b4e26b868683fb07f415041d192d62674468899b06a22152050cb6f0142246a0dbc2ff018e0572049c303007a081202dc33d0e5e098c78886b315e2016c34b80931b32362c5d68d9a816f06dc19e872f1e4e0b4c05b809f03a104ae095839a8603012c026830285b3)) (q (ReplayFast.packedGroup 6 0x4b40c4411f800a04ec02f8329129e19240b580470cc627dc08f8bf3026b253c370866b0fce1a9c09a413f939e391c19a8604827b041c75288628277017c2ac816a827328441ab8af4825709ec6738cda805f00bc1ab836312e204f44ba83a512d500be508802f02560e941d54135942200bc0f8812a811b0b3c04640f789ea013c07b88cc8257250c1ac89e4823f119c08f402f805e252a088c11112a2172c50c4115822a0d941b18ae511ad048e66b8a0c8223171c2e48942818b04441cd836b1809017e01d80c50baa30ec138800d059e017a062c03b13ee031208fca1f145a15bc4ef4115826a0d941b188d2818b04540028663024619e4002811f0246268408a8005008e04ac24b84ad0c760ca40c481c714e623cc5338a6912b220041a085dd1cde2f4c44381c3018904ae4d0803b000a011c5088643092e04aa09ac94506ce239a095c63b031211fa091c9a1000a125c2bd4115807627dc0028115023f13945094115800a048c00289a1022a125c08f4115892e0452093c12706ca0d8c4204127909e0d9c42141158c76049c08a8329031220045368bd31a9213e41178a6a824f18ec50881891002282c5e98d4909f208bc50441239b1e2812088ca1106ca044208fc005023e001431d817b05160a5c09183f113c2049c24883c3081a10444c88071122d049e507832914e1048e23e8a0a823f284408ac32914e504466578a10820f334c50640f596ba12e445140ef81c603d455280ee81f7304419984b081df03bc5c340f98b92171c4c440f58b9211ac55288d501b2251a077c0e30b96041a05bc8a3097e2d4203bc6e1016e269c572899d0b8626e2036c0770bbe01b2073c4b71389022e045801903050116022829a81c7038c5c085cb1351038e2e485c71335037e0b7845b02a1031e0638a970ca22a9a063c6530caa2ef205bc9a70b9617145728b8a8143133c756400594460012049c6d316a1023e2828d0d1889021642c888d10ad01d62d28ac480df134c3a2402d895a1a7c212401597422e7a001c20700060832002c349000a140c00a4005800a00b410e821901be1754152876305ca09ea02fc6c5091900b61a4802c807f08fc12c402d805a00fc53b8b530c322b3a01fc007007500b646c8005805a001c0ed871906920014003837d043e0bf410285f30c6a1fac24885510bd616fc01d8e5504d634246fe8d5b02860a8a002c005007e017c28a82fe80bf00fc00284ed01ce017c24f847680bf18dc22e403f800a133c00ac007066d00160028139000a1d8c10c873500de0054002c03f00ea1c64016800706fa00ec0ef8efd00be00141a484bd10ba223c43f88c51a0207fa03ac03f0692137a01fc21f06060bf401f806f8c6a18dc2378154807f0c0c23989ed000e00fc2d38336807b17ac046824f049a025a016c32100ca00f41814007800e00b44d7821f0e32399431586351d0601bc0ac814b094e0454713854e80df00f4032402b83420e82003ca230056001c01682930996038c0108465135e047c28683e31595001e016802b00de18c416282ff01f2001c55982fd1d9e0684127812a800f137c003406f805601bc11285d506061a040d1883c80df0d24037802d005615fc0e984df01ea26bc3158b370872054a037c3a10056038c00e8021005a399403a81fb00de03ac6fa815d05360692037c02b0afe00b4037813e80eb1c6401580e30a7a0084016857f01d6137c12789af02e618ac0a981150aa20614520406f804219742b4402b8142288c049802d005601bc48f83a101ea1ba42e685290a4e1484309843b094501be16a802b843e024c016806f059e00aa037c2fd0c5618dc18183a1016e023c03a8522805701bc1818ec705fa0b9413c80930c5618dc016873f135a0e7404781990a460fa42168433022a10ec21c823f01f62cdc2c684ad0056108404240938126028631889ae81270d245118093014204d203ac0c700920bec10880750ae215e412d40c784ba15d412a4093818e024c21680ef06060bfc16082e7022a10841dd8e6081df024c06382cf1d8e087c21982fd022a1afa063c0c7012626bc01686370c560b9c2ae821d0846087c0b940c78126087c14040a1875a024e51183490126028410f802d06060bf431b862b05ca031c07783e31799031e26f84391dfa1292050c21f005a117c46c813b0126048c16782bd0222115417e80fb0c6a04542c6843b02aa12b414380a100b617f43e587d10fc60cfc522809f16e222944db8d62812704ec09f80930276048c16782bd022200b42c6824f06060bf473280d10c560b9c2ae89a1024e13e40a383c300b6031c74c864f0d16201435385fd0141031e063809f16fa089c5b840c78c76031c52241478606399417e862b024e0b940778bcd0c6a10d454d4127824e12aa049c13b0246024c09fc21f01f70bf412c82e5047d024e016845f11b2093c18182fd02be03ec31586351cea024c54d413b805a04fc1f3813b043e0c0c3478490827704ec65082e705ca131a09fc13f0b36087c016865d06060bf431b82e70aba0ae41c18cb7094104fe091802d0276328417382e5098e007409f8241049e338209fc02d0276328432e88d902a6178c1814135843e02da093c14d0941048e38c89af05ca0bec12a823f135e0bec2cd825c82230b540884115860205f2088c02d0742048c0f3869d1d5e) (q (ReplayFast.packedGroup 6 0xc72070c1d50236132c0df405b801e0014591805b005a003c02f800501f60384035405b805a003c00280470cc6004402d8c43063903966118a1c81c3075467384cb023630740b0804106461a3a057c5d5059a2b7c719407b8baa013c29f86b900f63e3a016c005001e2c8c016800f00be001407280af00b600140238817005e03cc03a40af801e0394002805f005a014c02380ef0b12016c017863b02f63f241478e5101c20ccc5088a13015e0e2c3b440e195fa2c140708b0281df003c072805f000a016c0168053005e011c03a40e5805a003c02f8005008e205c077858901ca03ce7248333020d03be01684ed0b9a169438a40e5805e1b841168118819f21ac3b74053902e053a016c005001e00b402d8053019700bc02380fb00e9031658f8a1080eb1624370402d845a00b2029c02d000a003c0238589045a016c18e806b005a003c02f800500a62c8a02dc3890666016c1d78b3480b7171c2e08b0e80a7175408f804f19ce101403286c51f1d00b6016800f000a2c8a017c6470c8a1abc029402d801e00143a78047005e01ac0a9802f005a173427580750b4a0c4c0208259062a016a035c66317b5016e0078005080a173403a804103c20572017c02d06d6003c002874f008e00bc4d0831d00b6199c4d0863b10f100be007800500be00bc07d8313000a101401685cd09d60dac02380750b4a010412c831502c605742958c5d0bb2394a017c11f07ed00b6007800500be011c331802d00da00bc5ed806a81771d3c18e406d81f601ae32189a10e9e1b82017c4cb0a1a032a016c313001e00143a7805f008e0f0c2028ce71d1200bc4d0802d023601ac0a684ad063900be0178005080a003c02f86630b9a01d402081e102a100be7448ce7000a10141e1800f00be011c017802d0236132c035814c80cb046c2658162805f003c002805f008e0fdc08f86430e9e0acc07d86e0805b03ec321866b0fc20b843a780ef0dc100ae29c8268801f00ac167802f095a00ac007866300220a4c02f8047134209dc03284f502563324016870d07a60f2c07289c71c2a031435c8cb10cf623a2032c66302260a2425e81d314c9003e01582cf005600bc256805f000a019405d8497056601b466480f3025a03f433e80cf001e0dac02d8142819f117c06780c481e70b5401540c587a60f2c079406d805e02ec1598005092e019401584ad00be0b5409684550bd6205c287806d06d60314007c481049233b40078154818b34d465a843e8177019401582bd005e12b402f8005008e13b43d2849705aa04b44d080fd01ea016c06b406580560af40178005008e0acc24b80651b7202bc16a80b680cb00140178497056600ac15e804700ca0a2405782d50225019601782b3005612b402f8005008e07640328c4d05aa299404940af8bba035a032c1d9023e045460e840504a6153a015c02f095a001405780c509ea01942ea82a7017603dc664802b0e1903de2ea82a1020603da05dc4f501da074c09981a680cb13d401784ad00be198c0958f2b199200b438683d307960394079867b15be019405d412b81da074c7088138818b0314057802f095a017c002812b02b2332407e846d07410566002802f0256125c057805f008e198c31d84ed0112053c09d8db5026a172c03889f700ee03d40e3834102b2016c44341598bd612b4220853500b616ec0e18da305ee065a095c0af00be001448f84970566205c4fb8077189e01b2057c12b005e198c0578f2b0a2e12f2057c02f0566017c18280050cc618ec24b89f700ee17ac0ac8289097a28ec5f981211582044c22a81c70252046c16e82650bba0da413b886d06a638946ef8e1f0db60ddc1bc80af172105664fb802f0c76247c6dc80b70c8617746278878827313d46494033861e063a017c033059e017c017812d8cbe166c0de402f8cc604b400889a1000a011c01786630022268432181390639055e0eb84f1146104e6380836b03ae19ac0bc8e530fce13e4353856708820a3409c842f136104b601982cf000a125c023812d02a7268418e415182ce3a540ae412d85aa00ca081c4f503ae247c149827b020628dc0d3403380be00cc03bc59b198d00ce019807709ea04b42ea82a1054e3b7412a809501da074c7ac81a6825b198c03b80111e56268409640fd88be1c3423c80fc829f22bc1a5845f098603f606780fc806700cc095c5d502560a82019c66300ee00444d08033025b0014023802f8c7629143f087e70d4e0624017812c827f04fc12a407780ee03162ea82a1054e3b74362825480ef011c00280c5134201da0a6c11b02c636a40208abe818b173454840339e56001402380330b7e17342ea80778af60314203403380ee154429f8033028f09ec150403380ee247c0448adf0aa214fc13c862d000a040434083a10386149c29482831b8600cc0e8411f8236132c20c40779e5601dc2ea811e80ef00141e1804700ed04560ec84cb0236058203bc643148a1f841708077022a0db20a1c63b0d4901b6321863b10f201b47c4413f829e0e6209dc8490972245209ac5b91129047e86482a680bf017c0b5811f0baa017c00682cf0a2e0a5208fc05f000a011c09d811f026a04fc0b48961063904d609d811f0cc63a64002811f02d225842bd411f80be04ec00280470cc60cbc194811f002204f419486490c7619ac3f08135129e) (ReplayFast.packedGroup 6 0x62405283be80630b740254015808613bc01580350ba600540eb8f2b0206351c0cc8c370c620c7c1238249012d00560158043002a00c44598335143d005602184ef092e00ac01a863b009e053c09680151712221c0c484410fc22914256866701fa14b2027c043005600d43318643006208c424b863b0cd61f841708189014a17240428335128900c62e984ef079a109c0788f2f027100ae015803100a6166c084804e80a7022c2d285cd194a00c402189f90056004402986b500e6132c031c11f0302018a045c04313f200ac0188cab01160454265811b023e015c0c08c0301422c244cc80ad00c607540df40ad93f2132c33f826b00ca0d14220850d0a5901965f28bd7172a1adc5f3406380ae046c265849500ca018c012849d07661544128854a8143045402b84cb0ba601ac68d8c1d03aa1252035c5d300c600940ce83c904a21542018c06b036601ac018804313f200ac0088471142a00446558c0316a626640508b7716122dec1c6860c8143300c5848999168a24745bd8e6f0532321a039c89302d601cc08083eb0159022e01589f9182500c60158043014201ac2d285cd1d363294018812f1825015e27680568057010c07b80f302061cfc0b0812d00a605a460183eb0202045c48e81210002022c13585eb0056044c6db4121933201c45a24117820604b4029816902021cfc1f584ef0ba609ac2f58c5f0d0100ae13589c917aa2f444de802b15dd044e0b78ace82071434019844d0acd03de021806b01e70b5422883a2815b01c4044800080ef07640bd858310f21a9c27c836b0a6239f4220881a80d701ac4fc89c880d727e450a89f902c204b45be89f9192e18fc0bd8297133209ac2c1806b177a141c5e8406b959e07145bd404380d6010c08b8a0d066627dc580406b8086045c5b78991141a0d8c2e48335113a04b45b5864500d6177c31d80770286160c25681f680d704b45b58b6f13220d8c5ab89910b9200d431d831d031203dc29c8b6c8087045c02180ad036a27dc01a89f90022304c366856b102e191403580750b8a1602056c043022e27e44fb80ad006a00440798a0913e62394321850107b902b608b833313f2010c4fb86430bda00d431d801101e606cc3668afd10462084581890b148a140465c87e10f42326c2f28235036d010e056811713f2010c50989410b9201dc2608bf3102e218a03bc0350aee0c72021c0ad025a045c4fc83350086228c4cb881706c6044c0bc40438c76010c2bb8179097604845608b4d0b9201dc0814179806a0e4c18e4043806a205c429889f06c6172402140ad815a045a061c66b0fce1a9c04740ad825a190c01a81d10aee18ec0568b5d16b2172418e8189020502b625a8501018605e41fa87a1193617242e582bb04ce02b441a883720f507464cb898d17ee264a0e0c899114633dc44f41b784ce345a08bc9f916e2045c0e081b513f2266450a8b7716f60d8c31f864b0b8a17842c1815589fa2da208bc9f9142a07044fc899913ee304c58485a506c62d7c31f8011123a045c0a881550b960b845a281b718162d4a08bc4ad022e28ea0e0c9f9142a04b44fc8b7d13322ddc5bd8acf0a72177c1b185c90c7e09a20dec5cd0b4a32944fd819d004906860d081a506660e9a084c221021106de0d384dd01c1069e0d3853f016906d6651859916fe0134084c23b069a271c08486d08367197c2cc81bc822f17342d28ca51d3600c401283a9022e106a0d3c19d075213a20abc0350639010e31d85ed063a055c25680e1008506962b081a082db29143f386a7184a177c1b58bcf0c010386070844902da376a08ec5010239068e31e863f140d047628d87891749006600c8021023a0dfc39341a18912260c2e48b34814b370c2e480a4833f2a7c43c41999db6156c0d3419587920f444e3418f96f60a445674187927203645d341839746036449a417f8f060e343ca4175895e05d20bec17305ea1b0a0bac151070e1e320acc35d02b105ce280864d18921ea47ca40cd85d603320b8c5dd16f5053e002814e8273113409c8530829f130c149814e82d721744a98331130d05a600284cb052603ba0b1cb5f15462dea0b0c16112a60d644f8416186c60d5c4bc415f83660e420aac79f100205520aec4571916155a0acc64b0bbe05ec154887882af177c44341558a021ab41fe41518c9a140467e8c48829b0a4c019844d0ace143426d413d827a13045064145895a13bc342411585d2045209cc435083d04ce60a8a1081ef1e9c40080f682572e5c5ce850107fa1b6428e40e99772109a03ec0e900f901de1ab818880cf1fa419f87e70d4e1f841d88067028900ce0ab80330309012e0e38369068205bc03b817f069e06540e083770095045611b881e820720043e481f5197903f627c858281ef2e942418ad081eb38b450340ef83b2132c08a8c1d0302018c08240e188c20f1a057c365089502a62e08a6480f712cc054407786b60ac202fc24507b500b6016800d00b7017c007802d009f2dfc16b8076805b00b4027805b001e02ba02dc00f000a2c8c027802d1d4a003c002805b0b7a03ca02dc005001e013c0168ea5005e011c08c83d6809f003c0028b23009e00b4007805f000a03ec070806a809f003c0028b2300b600b402f80ef009e18cc31a853f0baa18b43af8f8f00f6067c11440ef800a003c02381190d06)))) (q (q (ReplayFast.packedGroup 6 0x1845ae85df0b92067c1ba8ac280c301844fb8afc80c3000c1928a6a80b71d142d486f302b6073202bc5a9026d00e601c837517f1014e0028a09000629ac19485a116bd012e29d859b057e00b2021c5c318b500f6421884f0d2a219201bc8fd12ca32145424035800a304a019c003007500ae22b864b0a0212bc1c8815f0e3e2004401880705c20fbc19f8797091e147401b806107b2126a00dc2cf04360322001c0050005006666b8a128013177c0af40038056002400c801b000600cc2ea84cb0236075420c80351bc900ce00180190e7e002400d840b1825006e00180190012175400d84cb022a018a00dc01b0006006439f8c128037000c00480330035006601e80090006086c01680331646045410d85d500323e3c03f86b919be0092019c21b0baa0b3c04e807f008617e40198255022a1ae4035403d8012000c006803d00963aac40b8053013e300c584858504d6066c0c480650f9220042ff838b0d21014e10d81150236175402985510aa628d4124814680a700f40ca8e1c807b09c401e811504f5010e11b8042806b3074129825104960a841e2881e80671984066402f819200b2001c003005700243b580110459000e004821b001a012c0018777005600b402e84ef01f600bc01680350baa00cc06286990b8209bc2d980748067124c01a8a450fbe39443f082e1005a18ec01980e5154a397c22b83c30aa214dc3ea82f3026627f450880ff071609ba019c035148a1f9c35387e105c2388c55283c3011e1602015c04b0006196c5be804b0006196c01980090eee1754006821b00ae066c5af8c030056154c2c68b0900a62dda02bc04b0006196c01980090eee1754006821b16be325c601802b0aa2345429b858d00d206445848b770b82014e0ac8a14805717ac1358c9718060f0c69a802b03222ddc2e0853916a6115c50a858502c61f4c24182f11c1100ce004800d04361754001804b09a2033c32d8c97006618fc50a40338012196c006826b0066066c3bb85d504360f4c027801f04e616140c4887916121f24059400393f20024006821b0096016c51d800300da2f0c5cb8bbb144e00d401686991496014c3f0892b05c228e41e1805680db01b401a800313f2016c51d800904fa29143f387df0d4e3944416882f14122d6c199854280db000c4fc8b5e800727e402d80090006135c10d802d013e28ec22a800d04d617ac7214069980628545a9858516f617040ae402b96a62dec22b85c10b0a1d02001c9f900b628ec004800d00062df401a8c970cd61fa419f87df1ca21f84170802b0786124c02bc5d519b6010a015caa5162e0b3c095400393f200240068c9700b6135c51d821b0096000c01a866b0fbe394402b836b00d215ac10d82cf04e200ac09f4069806a19ac3ef8e5100ae17ac2ef8cf7174a34c472284f900d237a403a85c116d901a6707836b025209f41c282cf027e38bc12582ad014e01a2001c009001a17ac4fc805b043609ac0018a3b09ae383c5a98a1516122dc417b817e800727e402d8a3b09ae002410d8e0f009604a413e8305070a0b3c04e8053067638bc03f87310e5e098c0e48f270d66000c22382f71ad2371c0a58e83020a2fec6f881af0162043202dc9f90096002410d805d005a2df44fc805b0012003464b804b04360174016809f08aa066c2f5826b1a5a34ac16687ff031221e458487c9071617fa02dc04b001227e410d805d00da00b402d8b7c80db09c43a6827a80b7003464b82cf04360174016809f0b1a066c1358c4f0465015e32683fd18021da45ec405389ee02040e987b3035203740c2401b8baa0b3c138801b04f5012e4fc8009182600562ea8014808709ec138403d8436175413885f9005708dc13d4015843609c476e85f8801300f402180150012046c265802b005a043c08a849d03020f8c368403d8086002400a84cb0302047c0504009808600f400480150056198c2d285cd03660044652847100b608840278119019500f6004802b009600240158043002a00f42de80fb025a00d401783d6807b002400a802b006a010c01e802d0442084c036804f89da13440978e4d079611da01ec009002a00ac01a8043006600f4025c1a10b82069201ec0fb017500ce26880e08013005402180090206045402b80ee8013010c00a8921008600ac01a812d00963cac38080330ba61a6c2268e93007a159c2a684350492094c004404b8086005401587a503b200d4025804f012602a4626404f892e00d40a9404b808600540a28043002a04b4277802b0c861e940ec80350cd61f843ef82e11ca2012c5c48261009e014c2e28bbf1422083c49b405391ba26cc1078950809f05b464e8ba48097125c0ab4015802a2c8c01540318c76062440085df180224fc06b4015808603cc0218015006600c424b802b0086053c00a802d040600d431d804b0cce02dc07c818908fe36e2018c02b002a125c018802d040600d433182310097190c33586e10fc2038c08880a50e520b846104031808600ac00a802d092e084c1108ea1040600d431d8511060a393432189a10dc212b46da8573026a04ec3b781c701a20c4434a80710a920d0405880bd1b2a02ac0cb4015808600ac331801508d2053400a84690056010c24b8385006a18ec288804b097e03d406a88111136203c1c9884911061164018404b88d218ec52287e105c2) (ReplayFast.packedGroup 6 0x171c025817b0d4e027c15e85ff001205c4030404b806200240318019135a009a018c009005e018c00c8027000600c44cc800d04e20274167821b1c9609543bd86c4806300bc0048b4500c20dac2e38019000629dc31f836303122004327876916f500be0188643005e000c00c8031065229a402588f306ca018c0048027009e000c00c8031065201842e08a72809f0ca4001804702921b840a28a6e8097000c00c80310652018c004802700c2074c02580a914e5012e023803180c6002400c80270c7e000c0308a77006213dc00d89990b920d8c0bd81890c9e01e4400804f0a2e2dc400d89990ba60af40258b771532080c0c7404f82e201da025c155174900c6004801900c224741b280311332012c2e08b7a80970184004801900c609c412f800d16ee18fc0bd829700a22dea018c02f00122d4c48e801901b20d940018a7705b6174c31f8061050a1cac17c820315322ddc5bd82db06ca18fc285845916d100be031800700120064013863f0006018402e81e900b2014c01780c101c2086c2568393092e00c453b80c713322dec5b4891d16ee0b6c142853907e500c60018256805f01741e684f303a601f407682130931009e001857d000629dc19388a4803300240318007000601844e78a15065e192400c8a0f0b1e009c472802f128200c42e984f7009e28340258065079a04f40478a10809f018c003802711ca01840018009142a273c1978019141e00c4380851906d62cbc2f58d0a8097001c50389410b9228542c7806d141900c60038a1511ca00bc2c78863139e192440c8385140a003c0fc8a07006228345f98067186100c60e9891f09e20a4c02281ad095a132c06886a900a5009e0048063000e28540308019141e163c00189cf065e218c31d8027140a00b42e38203043625042ca869503120af43e4891f0246141450840278012018c0038a1500c20064507858f0006273c32485d3004e13cc1e680e1142212b4061402780c6001c0308009142a000c4e7832f10c6006450780270c762fcc61887e10fc61ed4142894104e2097c0288a10804f163c0038777128216542e480308033000c0048063000e28544e7832f10c6018431d800d1282172400c8a0d004e239424b89e3056a282a013c00700960884109804f140e00347958293049a132c029802701a2020a00cc063000e002450a8003139e0cbc0308019008e001c00689410b92218c4e786490c7619ac3f08e4111ca01a4503806d8aee0522034c00d0b3614ec05a81f88033144403180070012285400189cf001a25042cd853b065e218c31d84ad17e6041c070845f1d463a345028019058e2392032c5110b92285431d87c90f9639043f188e50cd604f45f940098b4e000c03086730cda12b4313865900a6002403280691002201c170833f00da0c9c0398209111629a2039c003064e33e4537850117ba02d4533406d8c7e19b432c80530c82189c33984ad1d3a21dc44f82db00da082444e850117ba02d444a406d912e115c3ea8539114101a6032800900c619b432c80530ce612b474e806100d2227c0e08c01113a0dac38082090dba212444b885308ae172435840698cda19640298e9d000e000c1938a71180233dc1b58a6f0dba1c04104895911e6125c53485c900f5019600480630cda196402986270ce63a74003800300c2273c50788630bbe042c032806900da3944600837513c501b61098221000e19b43138de51282172474e8a0f0bbe218c32c80530c4a1f1c03688e50d360c8404383ed057a17fc09181d7041213c405f406d8f3a1df40738981141a08245034069800617ac0928dd480cb018c0038003139e218c02984ad0406153450885d3140a139c505400980c619b432c80530c4e19cc2568e9d000e01844d187ad0012283c5038a0d0bbe04740af8e710031002633686271bca018c00389a303461eb4336865900a6190474e806100122d345a5898b0bbe14042e483630b0500263d6866d0cb2014c3138673095a3a7403285bf0b92152c4c9899107860022032ce9d0ce612b4336865900a61eb400389a3034601940be8b6a80cb19cc256866d0cb2014c22b87ad000e268c0d1800302fa26441b18b6d14de29244b7406380c20014015c02b00ca01ac2d3800314a60c9c44887ad1602193c16d863f1d56014c28080631606177c67b880100da01a46f286830b0501a629b86270faa19c422b806880db1704582406380ca1684035402b80ca01ac2d3863f000616441ae83250f5a29bc7558053005629c4031800d0b922562015c5df0056171c3d7402b94ce00ac0d38a6880d7000c6f1800314a60ca4584406989a62bea032c9f30006273c1968a150b22169c03287ad141901964f98003139e0cb450a85911d56014c2d380650cea19dc2c481750596281a032c3711d56014c1fe880906f614042d3864f00ca25040068de51422283c31385c11a4619c426981a280cb17241b78f950396068c16588e480c739dc27184ad02a2014a030c00300c629d45098061000e2c1a031c06316fa000c2724063800629d40308b07000e284c31f85a70cda189c6f2899706c6018c4518eab00a619cc1c984ad09aa05cc5b7406380c60014509406380060c9c53a4061800a0c94509405380a60014504402f859e086c01740538c7e014c5ac800314d60ca45af85a70cda189c6f2898d06c6)) (q (ReplayFast.packedGroup 6 0x198c00085ed002a107418b85f10031006e2d185cd1d7900666d68d59005238da00ac5cd0035004e2628cf8801f1694007400b8022273a002c00500160c9c197801900121674507800b064e004c19780190012284402b8941003a278a009c0310017008c0058025066a04a4009859b16ed002e0118003004a0cd409480130b4a2ab43258035002a002c2e483630c7e16342ef8020804b000c4e740238252169c009402190f206244da401f800a0044431401d86b2008200bc5ed001100460088009002e27dc0354017801216940098001000629bc2e686e30e8a01bc7558627095a29a40298c47040231a2008c2db064a00242e680010b4a004423480170dc61d1467c86270cb212b4623854d00a60f0c1018aa5079e1df41708e51003a31a4580401d80022aac62c85d90722245a00bc009001a0ca416d863f159e26644828b7a802300242d280110bde01aa008c0090b4a0c9c19285cd00223afc448401180121684001806f00b62bea007c5d1039e0b4475d400b80061212000c5a50002000c00784cb09a2002c2e680110c4e15342a589210076135410d8cc5000a32ac5cc83c3095a0092008c9210b9a0044005800f09a21d24719800f0016173426883b70022152c002802707aa18e400182ec80232484008853f0a7a00cc00784d500d6003c26a8bcd142900463f5853b009a14fc00f8016801f008c008801d001e14bc276801f001600ac50b868f02cd00ae011800f003e01240b340279b561532011c011001e14bc278800b09da1734562801f02ca059c002890c803f0044005800f0b9a007c2d280230a9a285c31686350c4e010435084ed09a214ba011c5cd0b4a093475e401f8b4a0c840c68a16802317342d28da08017003c13f8453003e0044007827f08a613bc2e68681001610d4011400f8b4a1734007852b0c1e149c00081d9086e38cc374400f8b9a003c2928e7a801f1734228800f0c1d00963a08b528047173c20f400d843600340018054803304a400280428027004c2f780088027004c0018019066200144e740198006294a009c00310ed0006001803710ee00dc0158849006e000400984c9041219b432b8019115622a4453863d08ae008c42a8367115a1834183850a8047008c0094019802613bc33686250121004e01a8007006e009400088b1006a00fc43882db06ca004c44788c710ba193c1ba88c51b763d143b440018002006400a80348033008c000c03710a6000401280371149000601584010112001403882090202006400040258cc600d400380250cc6009a012c037005a004c001885f10c20b7c427863b06ea0092016c0370056198c01a863b005a2194101821b024e213c2e58045007a0af41cd836b10d23e22022c0370056000c016884310ca198c10d8127109e172c022886700e2080c42f8649101a202c01a83850c7600f465d818b057a200414c83a10736070c1b5819302863ac42ec81bb155632040238a11056e21ba022c00310be08bc27c8f8906ea2182021c027142900fe16a83e0806f000c01f8005006e0cd44e74037806e000c53b803f806e0cbc1938039800a285201bc02b000600e44798039041200dc74e802b000e04040018009003204dc4ac82d5039a0f8404a84a914cd00e60158209006e001c0808e9d00060c9c004801911ca0b5409b81cd07c2250404a84a9140900de0028003006216445294031864e0cac4f9402b806219b431284f1005500c60018559006900ae37480088037168c00d402590da2842011c66d0c4e0f7a010c5390bc2171413282df0371007e21e8c60803730dc336401981aa225c48980d3140d005e001803e8027004c11680088017004c2ea862f0c4a18b4318800d045a086c6f285eb0032006c00b800b082a0a9c7c7805f04a6079406d809b0172050404c80a306121aaa00dc08d06fd004e0408013036237a2009c013003603ac098401b803602042ea821b0b4e1d347c7401b8006006c008802b04d9004e04084f70062001400f8023004200741e480130d7a14ac1de84e10fd9007e0028031089a086c012801f010200c47dd879a804b02042ea8bff09ee2adc1e6802501d228dc0d540318036078a017c64f007100662a8867b0c71003e002852d001e000c0bb803a801f1d1450a8509180614b42788c6d0a6600bc1e18ca316d2003c1f5818303b21ffc00c80d9123900665c186b7030d003e636852d005e2da41e18ca3001e13c4299891d16ee0d9400c87bb18da2d145bd83f1008500be29684f1006200bc5b4403186ca2472017c509001e14b42788c6d0a6600c41f581d9140600bc06c8325000623f2018c4f100321e14718802f800605dc60f40198406070c1a0834705f2000c16d821b006d003e29684f10cfe31b42ec85a50e8e153421d8537185a2d7c5a2891d16d22dec06f8ace8013018400180630012006431f8027005e00c4194800f14ce080c10d85c712b20d8c02582bd008a1a5447981f914d21d543fa86a70e561e040278a6f1c7a0a4c0688c7c809f171c02384448097003c10d895914ce084c110804b0a2e23ca025c3a10b8e0d8c31f818b053201c40e181d9015e39bc53780d114d2110c3328e4d08f6104a018c02f00c6002400c8027000600c40258999001a09c404e82cf0436392c1cc825503a61b12025c03100c60e6c00c83630c7e01840178009168a) (q (ReplayFast.packedGroup 2 0x600085a30b9a3682000c5a3000219cc00284cd00250016002801b05aa1dac1be4005800a00540de85cd0002168c00d866d0c4e009c115824d001e198c2f68087003a0c5c00c401d80360b543b585f0800b168c33984d3000a007a00ac5a30cda189c6238e890036168c336862704560934623876b05aa) (ReplayFast.packedGroup 1 0x6005c00080608007001400680090006004401d80071556002c4a08a110bb200bc4f1400d801a0022002c0110071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36232 : (runProg 6 (evenMask 217) (s36232,get4 s36232 0) p36232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h84 h87 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36232 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z5349,Z859,Z859⟩,⟨Z1924,Z5942,Z1924,Z1924⟩,⟨(R Z2903 u64 64),Z7508,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z293,(R Z4813 u93 93),Z293,Z293⟩,⟨Z1078,(R Z5460 u117 117),Z1078,Z1078⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨Z489,(R Z4968 u93 93),Z489,Z489⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5591 u36 36) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u63 Z2407 63),Z6585,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3491⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z5239 u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5714,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2660,Z6896,Z2660,Z2660⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4421 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5380,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1972,Z6020,Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z7656,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),Z5492,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2236,Z6316,Z2236,Z2236⟩,Z3325⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5007,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1392 u92 92),Z5622,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2484,Z6668,Z2484,Z2484⟩,Z3547⟩,⟨⟨Z689,(R Z5264 u117 117),Z689,Z689⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5780,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u84 Z2701 84),Z6955,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4734,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R Z5420 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2030,Z6088,Z2030,Z2030⟩,⟨Z3018,Z7843,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z4895,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1198,Z1198⟩,⟨Z2261,Z6404,Z2261,Z2261⟩,Z3378⟩,⟨⟨(R u28 Z562 28),(R (R Z5196 u36 36) u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1450,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1450,Z1450⟩,⟨(R u121 Z2547 121),Z6723,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3602⟩,⟨⟨(R u7 Z725 7),Z5304,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,(R Z5812 u117 117),Z1706,Z1706⟩,⟨(R u62 Z2774 62),Z7147,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4785 u93 93),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1025,(R Z5439 u117 117),Z1025,Z1025⟩,⟨(R u121 Z2117 121),Z6172,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z470,(R Z4938 u93 93),Z470,Z470⟩,⟨(R u57 Z1254 57),(R (R Z5551 u93 93) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2306,Z6480,Z2306,Z2306⟩,Z3441⟩,⟨⟨(R Z595 u92 92),(R Z5218 u117 117),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1516 62),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2626,Z6869,Z2626,Z2626⟩,Z3661⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5327 u93 93),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R Z1791 u39 39),(R Z5863 u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u63 Z2836 63),Z7259,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5354 u36 36) u100 100),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1931,Z5964,Z1931,Z1931⟩,⟨Z2914,Z7551,Z2914,Z2914⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4819 u93 93),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1082,Z5466,Z1082,Z1082⟩,⟨Z2200,Z6264,Z2200,Z2200⟩,(R u63 Z3231 63)⟩,⟨⟨Z493,(R Z4976 u93 93),Z493,Z493⟩,⟨(R u28 Z1346 28),(R (R Z5596 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2417 63),Z6597,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3501⟩,⟨⟨Z653,(R (R Z5247 u36 36) u100 100),Z653,Z653⟩,⟨Z1608,(R Z5725 u109 109),Z1608,Z1608⟩,⟨Z2664,Z6900,Z2664,Z2664⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4453 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 Z910 114),(R (R Z5393 u109 109) u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1976,Z6032,Z1976,Z1976⟩,⟨(R u121 Z2956 121),Z7683,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4850,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5503 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2240,Z6340,Z2240,Z2240⟩,Z3337⟩,⟨⟨Z546,(R Z5025 u117 117),Z546,Z546⟩,⟨(R u28 Z1398 28),(R Z5629 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2495,Z6684,Z2495,Z2495⟩,Z3564⟩,⟨⟨(R Z702 u94 94),Z5274,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5789 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2710 84),Z6988,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4739 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1003 84),(R Z5424 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2054 u39 39),Z6108,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z428 65),Z4921,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1206,(R (R (R Z5527 u36 36) u93 93) u100 100),Z1206,Z1206⟩,⟨Z2274,Z6428,Z2274,Z2274⟩,Z3385⟩,⟨⟨Z573,(R Z5200 u109 109),Z573,Z573⟩,⟨Z1461,(R (R (R Z5664 u36 36) u100 100) u109 109),Z1461,Z1461⟩,⟨(R u114 Z2602 114),Z6733,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3613⟩,⟨⟨Z773,Z5310,Z773,Z773⟩,⟨(R u114 Z1744 114),(R Z5820 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u62 Z2787 62),Z7176,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4790,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,(R (R Z5444 u36 36) u100 100),Z1041,Z1041⟩,⟨Z2136,Z6188,Z2136,Z2136⟩,(R u28 Z3091 28)⟩,⟨⟨Z477,(R Z4948 u117 117),Z477,Z477⟩,⟨(R u121 Z1276 121),(R (R Z5561 u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6500,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3449⟩,⟨⟨Z599,(R (R (R Z5223 u36 36) u93 93) u100 100),Z599,Z599⟩,⟨Z1521,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1521,Z1521⟩,⟨Z2632,Z6880,Z2632,Z2632⟩,Z3668⟩,⟨⟨(R u1 Z817 1),(R Z5333 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 Z1808 103),Z5874,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2857 103),Z7267,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4003 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1949 u46 46),Z5980,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2926 u128 128),Z7569,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4826 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1098,Z5471,Z1098,Z1098⟩,⟨Z2212,Z6280,Z2212,Z2212⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z517,Z4989,Z517,Z517⟩,⟨Z1358,Z5605,Z1358,Z1358⟩,⟨Z2454,Z6628,Z2454,Z2454⟩,Z3517⟩,⟨⟨(R Z675 u46 46),(R (R Z5251 u36 36) u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1618 28),(R Z5747 u117 117),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u50 50),Z6911,(R (R (R Z2689 u20 20) u36 36) u50 50),(R (R (R Z2689 u20 20) u36 36) u50 50)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4487 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R Z5408 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6048,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u121 Z2960 121),Z7783,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,Z4857,Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z5511 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z6356,Z2245,Z2245⟩,Z3353⟩,⟨⟨Z551,(R Z5047 u117 117),Z551,Z551⟩,⟨(R u28 Z1406 28),Z5644,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2504 u128 128),Z6700,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3582⟩,⟨⟨(R u7 Z710 7),(R Z5281 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),(R Z5794 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2731,Z7032,Z2731,Z2731⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4770 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5429 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u103 Z2064 103),Z6124,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u57 Z3032 57)⟩,⟨⟨Z440,Z4926,Z440,Z440⟩,⟨(R u84 Z1221 84),(R (R Z5534 u93 93) u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2281,Z6444,Z2281,Z2281⟩,Z3412⟩,⟨⟨Z579,Z5205,Z579,Z579⟩,⟨(R Z1471 u61 61),(R (R Z5669 u36 36) u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6764,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3620⟩,⟨⟨Z783,Z5316,Z783,Z783⟩,⟨(R u114 Z1757 114),(R Z5830 u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u126 Z2813 126),Z7198,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3831⟩⟩,⟨⟨⟨Z267,Z4797,Z267,Z267⟩,⟨Z1049,(R (R Z5449 u36 36) u100 100),Z1049,Z1049⟩,⟨(R Z2162 u46 46),Z6212,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z481,Z4953,Z481,Z481⟩,⟨(R u28 Z1290 28),(R (R Z5577 u93 93) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2390 126),Z6520,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3469⟩,⟨⟨Z612,(R Z5228 u93 93),Z612,Z612⟩,⟨(R u63 Z1560 63),(R (R Z5691 u36 36) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2642,Z6887,Z2642,Z2642⟩,Z3675⟩,⟨⟨(R u1 Z830 1),(R Z5338 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,Z5898,Z1879,Z1879⟩,⟨Z2884,Z7289,Z2884,Z2884⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4265 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),Z5370,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1957,Z6004,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7604,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4840 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R Z5483 u109 109),Z1108,Z1108⟩,⟨Z2224,Z6296,Z2224,Z2224⟩,Z3320⟩,⟨⟨Z523,(R (R Z4997 u36 36) u100 100),Z523,Z523⟩,⟨(R Z1388 u92 92),Z5615,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2472,Z6648,Z2472,Z2472⟩,Z3528⟩,⟨⟨Z679,(R (R Z5256 u36 36) u100 100),Z679,Z679⟩,⟨(R (R Z1653 u92 92) u94 94),Z5759,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u114 Z2693 114),Z6932,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4595,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z5413 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6068,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7814,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4876 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1148 7),(R Z5516 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z6380,Z2252,Z2252⟩,Z3372⟩,⟨⟨(R u28 Z556 28),(R Z5052 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5650,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R (R Z5288 u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5800,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2740 u61 61),Z7106,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4776 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5434,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u57 Z2089 57),Z6148,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3047 121)⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨Z1235,(R Z5540 u93 93),Z1235,Z1235⟩,⟨(R Z2290 u100 100),Z6464,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3425⟩,⟨⟨Z587,(R (R Z5210 u36 36) u100 100),Z587,Z587⟩,⟨(R u62 Z1509 62),(R (R Z5675 u36 36) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2619,Z6853,Z2619,Z2619⟩,Z3645⟩,⟨⟨Z803,Z5320,Z803,Z803⟩,⟨Z1779,(R Z5843 u117 117),Z1779,Z1779⟩,⟨Z2825,Z7221,Z2825,Z2825⟩,Z3839⟩⟩,⟨⟨⟨Z271,Z4802,Z271,Z271⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5455,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z2185 u122 122),Z6228,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z485,(R Z4962 u117 117),Z485,Z485⟩,⟨Z1313,(R (R Z5587 u36 36) u100 100),Z1313,Z1313⟩,⟨Z2401,Z6572,Z2401,Z2401⟩,Z3473⟩,⟨⟨Z621,(R Z5233 u93 93),Z621,Z621⟩,⟨(R u63 Z1569 63),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2655,Z6892,Z2655,Z2655⟩,Z3691⟩,⟨⟨(R u65 Z851 65),(R Z5344 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u39 39),Z5918,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z2897,Z7393,Z2897,Z2897⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5350,Z864,Z864⟩,⟨Z1925,Z5950,Z1925,Z1925⟩,⟨(R Z2904 u64 64),Z7518,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4814 u36 36) u93 93) u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1079,Z5461,Z1079,Z1079⟩,⟨Z2194,Z6248,Z2194,Z2194⟩,(R u63 Z3228 63)⟩,⟨⟨Z490,(R Z4969 u93 93),Z490,Z490⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5593 u36 36) u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2408,Z6588,Z2408,Z2408⟩,Z3493⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5243 u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z5715,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2661,Z6897,Z2661,Z2661⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4423 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R Z5382 u109 109),Z907,Z907⟩,⟨Z1973,Z6024,Z1973,Z1973⟩,⟨(R (R u57 Z2948 57) u61 61),Z7659,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4846 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u94 94),(R Z5499 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2237,Z6324,Z2237,Z2237⟩,Z3326⟩,⟨⟨(R Z543 u67 67),Z5010,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1393,(R Z5625 u109 109),Z1393,Z1393⟩,⟨Z2487,Z6672,Z2487,Z2487⟩,Z3550⟩,⟨⟨Z691,Z5265,Z691,Z691⟩,⟨Z1659,Z5781,Z1659,Z1659⟩,⟨(R u114 Z2703 114),Z6958,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R Z5421 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2044,Z6092,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7845,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4898 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5523 u36 36) u93 93) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2269,Z6408,Z2269,Z2269⟩,Z3380⟩,⟨⟨(R u28 Z563 28),Z5197,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1455,(R (R Z5660 u36 36) u100 100),Z1455,Z1455⟩,⟨(R u121 Z2548 121),Z6725,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩,⟨⟨Z758,Z5305,Z758,Z758⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,⟨(R u62 Z2780 62),Z7158,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4787 u36 36) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1027,Z5440,Z1027,Z1027⟩,⟨(R u121 Z2119 121),Z6176,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3071⟩,⟨⟨Z472,Z4939,Z472,Z472⟩,⟨(R u121 Z1265 121),(R Z5552 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,Z6484,Z2310,Z2310⟩,Z3443⟩,⟨⟨(R Z596 u92 92),Z5219,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1518 62),(R (R (R Z5682 u36 36) u100 100) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2629,Z6877,Z2629,Z2629⟩,Z3663⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R (R (R Z5328 u36 36) u93 93) u100 100),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u103 Z1802 103),(R Z5864 u117 117),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u63 Z2840 63),Z7262,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3985,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R (R Z5355 u36 36) u100 100) u109 109),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1937,Z5968,Z1937,Z1937⟩,⟨Z2917,Z7561,Z2917,Z2917⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4822 u93 93) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1083,Z5468,Z1083,Z1083⟩,⟨Z2206,Z6268,Z2206,Z2206⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z503,(R (R Z4979 u36 36) u100 100),Z503,Z503⟩,⟨(R u28 Z1347 28),Z5598,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2423 u39 39),Z6600,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3503⟩,⟨⟨Z654,(R (R Z5248 u36 36) u100 100),Z654,Z654⟩,⟨(R u28 Z1611 28),(R (R Z5728 u109 109) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2665,Z6902,Z2665,Z2665⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4457,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5395 u109 109),Z917,Z917⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6036,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u121 Z2957 121),Z7684,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4854,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5504 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,Z6344,Z2241,Z2241⟩,Z3341⟩,⟨⟨Z547,Z5026,Z547,Z547⟩,⟨(R u28 Z1400 28),(R Z5630 u109 109),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2498,Z6685,Z2498,Z2498⟩,Z3566⟩,⟨⟨(R Z703 u94 94),Z5275,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5791 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2722,Z7005,Z2722,Z2722⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4748,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1006 84),(R Z5426 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6112,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z430 65),Z4922,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2275,Z6432,Z2275,Z2275⟩,Z3386⟩,⟨⟨Z574,Z5201,Z574,Z574⟩,⟨Z1464,(R (R Z5665 u36 36) u100 100),Z1464,Z1464⟩,⟨(R (R u114 Z2607 114) u122 122),Z6748,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3614⟩,⟨⟨Z774,(R Z5313 u93 93),Z774,Z774⟩,⟨(R u114 Z1746 114),(R Z5821 u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u62 Z2792 62),Z7179,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4791 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R (R Z5445 u36 36) u100 100),Z1044,Z1044⟩,⟨(R Z2157 u46 46),Z6192,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3092 u64 64)⟩,⟨⟨Z478,Z4949,Z478,Z478⟩,⟨(R u121 Z1277 121),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6508,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3454⟩,⟨⟨Z602,(R Z5224 u93 93),Z602,Z602⟩,⟨Z1553,(R (R Z5688 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2633,Z6884,Z2633,Z2633⟩,Z3670⟩,⟨⟨(R u1 Z819 1),(R Z5335 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5878,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7278,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4021,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z5360 u36 36) u100 100),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1950 u46 46),Z5984,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2928 u128 128),Z7574,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4827,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1102,(R Z5473 u109 109),Z1102,Z1102⟩,⟨Z2217,Z6284,Z2217,Z2217⟩,Z3317⟩,⟨⟨Z518,(R (R Z4992 u36 36) u100 100),Z518,Z518⟩,⟨Z1379,Z5606,Z1379,Z1379⟩,⟨Z2459,Z6632,Z2459,Z2459⟩,Z3519⟩,⟨⟨(R Z676 u46 46),(R (R Z5253 u36 36) u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1623 28),(R Z5748 u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2690 u20 20) u36 36) u50 50),Z6912,(R (R (R Z2690 u20 20) u36 36) u50 50),(R (R (R Z2690 u20 20) u36 36) u50 50)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4495 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z5409,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6052,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u121 Z2961 121),Z7787,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4865,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z5512 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,Z6360,Z2246,Z2246⟩,Z3355⟩,⟨⟨(R u28 Z552 28),Z5048,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1407 28),Z5645,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2505 u128 128),Z6704,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3583⟩,⟨⟨(R u7 Z713 7),Z5282,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5797,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2732,Z7033,Z2732,Z2732⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4772 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5431 u36 36) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2070,Z6128,Z2070,Z2070⟩,(R u57 Z3033 57)⟩,⟨⟨Z452,Z4927,Z452,Z452⟩,⟨Z1223,(R Z5535 u93 93),Z1223,Z1223⟩,⟨Z2284,Z6448,Z2284,Z2284⟩,Z3413⟩,⟨⟨Z581,Z5206,Z581,Z581⟩,⟨(R Z1472 u61 61),(R (R Z5670 u36 36) u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6780,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3633⟩,⟨⟨Z796,Z5317,Z796,Z796⟩,⟨(R u114 Z1758 114),(R (R Z5832 u109 109) u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7201,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3833⟩⟩,⟨⟨⟨Z268,(R Z4799 u93 93),Z268,Z268⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z5450 u36 36) u100 100) u117 117),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2177,Z6216,Z2177,Z2177⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z482,(R (R Z4954 u36 36) u100 100),Z482,Z482⟩,⟨(R u28 Z1291 28),(R Z5578 u93 93),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2391 126),Z6524,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3470⟩,⟨⟨Z615,(R Z5230 u93 93),Z615,Z615⟩,⟨(R u63 Z1563 63),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2646,Z6888,Z2646,Z2646⟩,Z3677⟩,⟨⟨(R u65 Z840 65),(R (R Z5340 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z5902,Z1888,Z1888⟩,⟨Z2885,Z7306,Z2885,Z2885⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5371,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨(R u57 Z2940 57),Z7628,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z4841 u36 36) u100 100) u109 109),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1114,(R (R Z5484 u109 109) u117 117),Z1114,Z1114⟩,⟨Z2226,Z6300,Z2226,Z2226⟩,Z3321⟩,⟨⟨Z529,(R (R Z4999 u36 36) u100 100),Z529,Z529⟩,⟨(R Z1389 u92 92),(R Z5617 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6652,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3531⟩,⟨⟨Z680,Z5258,Z680,Z680⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5766 u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6933,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4633 u109 109) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z5415,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6076,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7827,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4878 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1149 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,Z6384,Z2254,Z2254⟩,Z3373⟩,⟨⟨Z557,Z5193,Z557,Z557⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R Z5653 u36 36) u100 100),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6714,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R Z5289 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5808,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2741 u61 61),Z7141,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4780 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5435 u109 109),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u57 Z2095 57),Z6152,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3048 121)⟩,⟨⟨Z461,(R Z4933 u117 117),Z461,Z461⟩,⟨(R u57 Z1239 57),(R Z5546 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2292 u100 100),Z6468,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3427⟩,⟨⟨Z590,Z5211,Z590,Z590⟩,⟨(R u62 Z1510 62),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2620,Z6855,Z2620,Z2620⟩,Z3647⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z5322,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5845,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2826,Z7224,Z2826,Z2826⟩,Z3840⟩⟩,⟨⟨⟨Z290,(R Z4805 u109 109),Z290,Z290⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5456 u109 109),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z2186 u122 122),Z6232,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 Z3197 126)⟩,⟨⟨Z486,Z4963,Z486,Z486⟩,⟨Z1322,(R (R Z5588 u36 36) u100 100),Z1322,Z1322⟩,⟨Z2402,Z6576,Z2402,Z2402⟩,Z3475⟩,⟨⟨Z623,(R (R Z5235 u36 36) u100 100),Z623,Z623⟩,⟨Z1574,(R (R (R Z5703 u36 36) u100 100) u117 117),Z1574,Z1574⟩,⟨Z2657,Z6893,Z2657,Z2657⟩,Z3696⟩,⟨⟨(R u65 Z853 65),Z5345,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u39 39),Z5926,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R Z2899 u64 64),Z7457,(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),(R (R Z5352 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1927,Z5956,Z1927,Z1927⟩,⟨Z2910,Z7535,Z2910,Z2910⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4815 u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1080,Z5462,Z1080,Z1080⟩,⟨Z2196,Z6252,Z2196,Z2196⟩,(R u63 Z3229 63)⟩,⟨⟨Z491,(R (R Z4971 u93 93) u109 109),Z491,Z491⟩,⟨Z1341,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1341,Z1341⟩,⟨(R u63 Z2411 63),Z6592,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3498⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z5244,(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1606,(R Z5717 u109 109),Z1606,Z1606⟩,⟨Z2662,Z6898,Z2662,Z2662⟩,Z3715⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4441,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u114 Z908 114),Z5385,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1974,Z6028,Z1974,Z1974⟩,⟨(R u121 Z2954 121),Z7681,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4847 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),Z5500,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2238,Z6328,Z2238,Z2238⟩,Z3328⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5018,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u28 Z1395 28),(R Z5627 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2489,Z6676,Z2489,Z2489⟩,Z3551⟩,⟨⟨(R Z699 u94 94),Z5266,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5783 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6978,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4737 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1000 84),(R Z5422 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z2052 u36 36) u39 39),Z6100,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u57 Z3020 57),Z7851,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4899 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1204 u20 20),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2271,Z6416,Z2271,Z2271⟩,Z3382⟩,⟨⟨(R u28 Z565 28),Z5198,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1458,(R (R Z5661 u36 36) u100 100),Z1458,Z1458⟩,⟨(R u114 Z2596 114),Z6726,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3610⟩,⟨⟨Z769,(R Z5307 u117 117),Z769,Z769⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5818 u109 109),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u62 Z2781 62),Z7167,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3825⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4788,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1032,Z5441,Z1032,Z1032⟩,⟨(R u121 Z2123 121),Z6180,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u28 Z3080 28)⟩,⟨⟨Z473,(R (R Z4940 u36 36) u100 100),Z473,Z473⟩,⟨(R u121 Z1270 121),(R (R Z5555 u93 93) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2313,Z6488,Z2313,Z2313⟩,Z3446⟩,⟨⟨(R Z597 u92 92),Z5220,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1519 62),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2630,Z6878,Z2630,Z2630⟩,Z3665⟩,⟨⟨Z811,(R Z5329 u93 93),Z811,Z811⟩,⟨(R u103 Z1803 103),Z5866,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u63 Z2843 63),Z7264,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3987,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z890 u20 20) u50 50),(R (R Z5356 u36 36) u100 100),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R Z1945 u46 46),Z5972,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2923,Z7562,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z302 7),(R Z4823 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1088,(R Z5469 u117 117),Z1088,Z1088⟩,⟨Z2207,Z6272,Z2207,Z2207⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z514,Z4981,Z514,Z514⟩,⟨(R u28 Z1349 28),Z5601,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u103 Z2432 103),Z6604,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3505⟩,⟨⟨Z657,(R (R Z5249 u36 36) u100 100),Z657,Z657⟩,⟨(R u28 Z1612 28),(R Z5730 u109 109),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2666,Z6903,Z2666,Z2666⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4477 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z5400,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6040,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u121 Z2958 121),Z7727,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4855 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5506,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z6348,Z2242,Z2242⟩,Z3351⟩,⟨⟨Z548,(R Z5031 u109 109),Z548,Z548⟩,⟨(R u28 Z1401 28),Z5636,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2501 u128 128),Z6688,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3570⟩,⟨⟨(R Z704 u94 94),(R Z5277 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1675 1),(R (R Z5792 u109 109) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2723,Z7006,Z2723,Z2723⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4749,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u103 Z2058 103),Z6116,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z431 65),Z4924,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u20 20),(R (R (R Z5529 u36 36) u93 93) u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2278,Z6436,Z2278,Z2278⟩,Z3388⟩,⟨⟨Z576,Z5203,Z576,Z576⟩,⟨(R Z1469 u61 61),(R (R Z5667 u36 36) u100 100),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6749,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3615⟩,⟨⟨Z776,Z5314,Z776,Z776⟩,⟨(R u114 Z1755 114),(R (R Z5828 u109 109) u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7185,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4795 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R (R (R Z5446 u36 36) u100 100) u109 109),Z1046,Z1046⟩,⟨(R Z2159 u46 46),Z6200,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z479,Z4950,Z479,Z479⟩,⟨(R Z1282 u93 93),(R (R Z5563 u93 93) u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2386 126),Z6512,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3456⟩,⟨⟨Z606,(R Z5225 u93 93),Z606,Z606⟩,⟨Z1554,(R (R (R Z5689 u36 36) u100 100) u117 117),Z1554,Z1554⟩,⟨Z2634,Z6885,Z2634,Z2634⟩,Z3671⟩,⟨⟨(R u1 Z823 1),(R (R Z5336 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5890,Z1871,Z1871⟩,⟨Z2878,Z7283,Z2878,Z2878⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4023,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z897 114),(R (R Z5361 u36 36) u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1951,Z5988,Z1951,Z1951⟩,⟨(R Z2929 u128 128),Z7599,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4838 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z5476,Z1103,Z1103⟩,⟨Z2222,Z6288,Z2222,Z2222⟩,Z3318⟩,⟨⟨Z519,(R (R Z4993 u36 36) u100 100),Z519,Z519⟩,⟨Z1384,Z5612,Z1384,Z1384⟩,⟨Z2461,Z6636,Z2461,Z2461⟩,Z3521⟩,⟨⟨(R Z677 u46 46),(R (R (R Z5254 u36 36) u100 100) u117 117),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1630 u64 64),Z5750,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6915,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4501 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z5410,Z943,Z943⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6056,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u121 Z2962 121),Z7791,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z6368,Z2248,Z2248⟩,Z3357⟩,⟨⟨(R u28 Z554 28),Z5049,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1410 28),(R Z5647 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2506 u128 128),Z6708,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3585⟩,⟨⟨(R u7 Z714 7),(R Z5285 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5798 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z7038,Z2735,Z2735⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4773,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5432,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6136,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R u57 Z3034 57)⟩,⟨⟨Z453,Z4928,Z453,Z453⟩,⟨(R u84 Z1226 84),(R Z5537 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2287,Z6452,Z2287,Z2287⟩,Z3422⟩,⟨⟨Z583,(R Z5208 u93 93),Z583,Z583⟩,⟨(R u62 Z1504 62),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2613,Z6789,Z2613,Z2613⟩,Z3642⟩,⟨⟨Z797,Z5318,Z797,Z797⟩,⟨(R Z1760 u100 100),(R (R Z5833 u109 109) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7214,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3835⟩⟩,⟨⟨⟨Z269,Z4800,Z269,Z269⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5451 u36 36) u100 100),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2180,Z6220,Z2180,Z2180⟩,(R u62 Z3190 62)⟩,⟨⟨Z483,Z4956,Z483,Z483⟩,⟨(R u28 Z1300 28),(R (R Z5581 u93 93) u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2393 126),Z6528,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3471⟩,⟨⟨Z618,(R (R Z5231 u93 93) u117 117),Z618,Z618⟩,⟨(R u63 Z1566 63),(R (R Z5699 u36 36) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2649,Z6889,Z2649,Z2649⟩,Z3689⟩,⟨⟨(R u65 Z843 65),Z5341,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u39 39),Z5906,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2888,Z7367,Z2888,Z2888⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4405 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z5377,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1968,Z6012,Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z7639,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4842 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,Z5489,Z1118,Z1118⟩,⟨Z2232,Z6304,Z2232,Z2232⟩,Z3322⟩,⟨⟨Z535,(R (R Z5000 u36 36) u100 100),Z535,Z535⟩,⟨(R Z1390 u92 92),Z5620,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6656,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3545⟩,⟨⟨Z683,(R Z5260 u109 109),Z683,Z683⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5771,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2697,Z6946,Z2697,Z2697⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4693 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R Z5418 u93 93),Z958,Z958⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6080,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7837,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4879 u109 109) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5518 u93 93),Z1182,Z1182⟩,⟨Z2255,Z6392,Z2255,Z2255⟩,Z3375⟩,⟨⟨(R u28 Z558 28),(R Z5194 u93 93),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R Z5654 u36 36) u100 100),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6715,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3594⟩,⟨⟨(R u7 Z722 7),(R Z5290 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2744 u61 61),Z7144,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4782,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5436,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u57 Z2099 57),Z6160,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z467,Z4934,Z467,Z467⟩,⟨(R u57 Z1242 57),(R Z5548 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2293 u100 100),Z6472,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3428⟩,⟨⟨(R Z593 u92 92),Z5212,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1513 62),(R (R Z5677 u36 36) u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2621,Z6857,Z2621,Z2621⟩,Z3649⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5323 u117 117),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5847 u117 117),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u63 Z2827 63),Z7226,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3854⟩⟩,⟨⟨⟨Z291,(R Z4809 u117 117),Z291,Z291⟩,⟨Z1076,Z5457,Z1076,Z1076⟩,⟨(R Z2187 u122 122),Z6236,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3198 126)⟩,⟨⟨Z487,Z4964,Z487,Z487⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5589 u36 36) u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),Z6580,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3488⟩,⟨⟨Z624,Z5236,Z624,Z624⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5705 u36 36) u100 100),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2658,Z6894,Z2658,Z2658⟩,Z3707⟩,⟨⟨(R u65 Z854 65),Z5347,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1898 103),Z5930,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R Z2900 u64 64),Z7460,(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z886 u20 20) u50 50),(R (R Z5353 u36 36) u100 100),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1928,Z5960,Z1928,Z1928⟩,⟨Z2911,Z7538,Z2911,Z2911⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4818 u93 93) u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1081,(R Z5465 u109 109),Z1081,Z1081⟩,⟨Z2198,Z6260,Z2198,Z2198⟩,(R u63 Z3230 63)⟩,⟨⟨Z492,(R (R Z4975 u93 93) u117 117),Z492,Z492⟩,⟨(R u28 Z1342 28),(R (R Z5595 u36 36) u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u63 Z2413 63),Z6596,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3500⟩,⟨⟨Z652,Z5245,Z652,Z652⟩,⟨(R u28 Z1607 28),Z5722,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2663,Z6899,Z2663,Z2663⟩,Z3716⟩⟩,⟨⟨⟨Z35,Z4443,Z35,Z35⟩,⟨(R u114 Z909 114),Z5387,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1975,Z6029,Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z7682,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4849,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),Z5501,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2239,Z6332,Z2239,Z2239⟩,Z3335⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5019,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1397 28),(R (R Z5628 u109 109) u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2493,Z6680,Z2493,Z2493⟩,Z3563⟩,⟨⟨(R Z701 u94 94),(R Z5273 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5784 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6987,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R (R Z5423 u93 93) u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2053 u36 36) u39 39),Z6104,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z427 65),Z4901,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),(R (R (R Z5525 u36 36) u93 93) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2272,Z6424,Z2272,Z2272⟩,Z3384⟩,⟨⟨(R u28 Z566 28),Z5199,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1459,(R (R Z5663 u36 36) u100 100),Z1459,Z1459⟩,⟨(R u114 Z2598 114),Z6731,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3611⟩,⟨⟨Z771,(R Z5308 u117 117),Z771,Z771⟩,⟨Z1743,(R (R Z5819 u109 109) u117 117),Z1743,Z1743⟩,⟨(R u62 Z2786 62),Z7169,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R (R Z5443 u36 36) u100 100),Z1038,Z1038⟩,⟨(R u121 Z2125 121),Z6184,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u28 Z3081 28)⟩,⟨⟨Z476,Z4942,Z476,Z476⟩,⟨(R u121 Z1271 121),(R (R Z5559 u93 93) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6492,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3447⟩,⟨⟨(R Z598 u92 92),(R Z5222 u93 93),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1520 62),(R (R (R Z5684 u36 36) u100 100) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2631,Z6879,Z2631,Z2631⟩,Z3666⟩,⟨⟨(R u1 Z814 1),(R (R Z5332 u93 93) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z5869 u117 117),Z1805,Z1805⟩,⟨(R Z2848 u39 39),Z7266,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4001 u36 36) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R (R Z5358 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1948 u46 46),Z5976,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2925 u128 128),Z7563,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4824 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1089,Z5470,Z1089,Z1089⟩,⟨Z2210,Z6276,Z2210,Z2210⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z515,(R Z4983 u109 109),Z515,Z515⟩,⟨Z1352,(R Z5604 u117 117),Z1352,Z1352⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6620,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3506⟩,⟨⟨Z663,(R (R (R Z5250 u36 36) u100 100) u109 109),Z663,Z663⟩,⟨Z1614,(R Z5743 u117 117),Z1614,Z1614⟩,⟨Z2671,Z6909,Z2671,Z2671⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4479 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5401,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6044,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u121 Z2959 121),Z7729,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4856,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,Z6352,Z2243,Z2243⟩,Z3352⟩,⟨⟨(R u28 Z549 28),(R (R Z5032 u109 109) u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1404 28),(R Z5643 u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2503 u128 128),Z6692,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3581⟩,⟨⟨(R u7 Z707 7),Z5278,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),(R Z5793 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2729,Z7031,Z2729,Z2729⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4768,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1009 84),(R Z5428 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u103 Z2059 103),Z6120,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z436,(R (R Z4925 u36 36) u100 100),Z436,Z436⟩,⟨(R u84 Z1219 84),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2280,Z6440,Z2280,Z2280⟩,Z3390⟩,⟨⟨Z577,(R Z5204 u117 117),Z577,Z577⟩,⟨(R Z1470 u61 61),(R (R (R Z5668 u36 36) u100 100) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6760,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3619⟩,⟨⟨Z779,(R (R Z5315 u36 36) u100 100),Z779,Z779⟩,⟨Z1756,(R Z5829 u109 109),Z1756,Z1756⟩,⟨(R u126 Z2812 126),Z7187,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3830⟩⟩,⟨⟨⟨Z247,Z4796,Z247,Z247⟩,⟨Z1047,(R (R Z5447 u36 36) u100 100),Z1047,Z1047⟩,⟨(R Z2161 u46 46),Z6208,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z480,(R Z4952 u93 93),Z480,Z480⟩,⟨Z1288,(R (R Z5564 u93 93) u109 109),Z1288,Z1288⟩,⟨(R u126 Z2388 126),Z6516,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3458⟩,⟨⟨Z609,(R (R Z5227 u93 93) u109 109),Z609,Z609⟩,⟨(R u63 Z1557 63),(R (R Z5690 u36 36) u100 100),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2635,Z6886,Z2635,Z2635⟩,Z3672⟩,⟨⟨(R u1 Z828 1),(R Z5337 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1876,Z5894,Z1876,Z1876⟩,⟨Z2882,Z7288,Z2882,Z2882⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4201,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z899 114),(R Z5369 u117 117),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1954,Z5996,Z1954,Z1954⟩,⟨(R Z2930 u128 128),Z7602,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4839 u36 36) u100 100),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1105,Z5479,Z1105,Z1105⟩,⟨Z2223,Z6292,Z2223,Z2223⟩,Z3319⟩,⟨⟨Z522,(R (R Z4995 u36 36) u100 100),Z522,Z522⟩,⟨Z1387,Z5614,Z1387,Z1387⟩,⟨Z2463,Z6644,Z2463,Z2463⟩,Z3524⟩,⟨⟨(R Z678 u46 46),(R (R Z5255 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1640,Z5758,Z1640,Z1640⟩,⟨(R (R (R Z2692 u20 20) u36 36) u50 50),Z6918,(R (R (R Z2692 u20 20) u36 36) u50 50),(R (R (R Z2692 u20 20) u36 36) u50 50)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4503 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R Z5412 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6060,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u121 Z2963 121),Z7794,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4872 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z5514 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2249,Z6376,Z2249,Z2249⟩,Z3359⟩,⟨⟨Z555,(R Z5051 u117 117),Z555,Z555⟩,⟨(R u28 Z1413 28),(R Z5648 u117 117),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2507,Z6712,Z2507,Z2507⟩,Z3586⟩,⟨⟨(R u7 Z716 7),(R Z5287 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5799,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,Z7067,Z2738,Z2738⟩,Z3805⟩⟩,⟨⟨⟨Z141,Z4774,Z141,Z141⟩,⟨(R (R u84 Z1018 84) u92 92),Z5433,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u57 Z2086 57),Z6144,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3046 121)⟩,⟨⟨Z456,(R Z4929 u109 109),Z456,Z456⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5538 u93 93) u117 117),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R Z2289 u100 100),Z6460,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3424⟩,⟨⟨Z585,Z5209,Z585,Z585⟩,⟨(R u62 Z1507 62),(R (R Z5673 u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2616,Z6852,Z2616,Z2616⟩,Z3644⟩,⟨⟨Z800,(R Z5319 u109 109),Z800,Z800⟩,⟨Z1765,(R Z5835 u109 109),Z1765,Z1765⟩,⟨(R u126 Z2818 126),Z7215,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3837⟩⟩,⟨⟨⟨Z270,(R (R Z4801 u36 36) u100 100),Z270,Z270⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5452 u36 36) u100 100),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z2183 u122 122),Z6224,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨Z484,Z4957,Z484,Z484⟩,⟨(R u28 Z1302 28),(R (R Z5582 u93 93) u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2394 126),Z6532,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3472⟩,⟨⟨Z620,(R Z5232 u93 93),Z620,Z620⟩,⟨(R u63 Z1568 63),(R (R Z5700 u36 36) u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2652,Z6890,Z2652,Z2652⟩,Z3690⟩,⟨⟨(R u65 Z849 65),Z5342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1894 u39 39),Z5910,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2890,Z7392,Z2890,Z2890⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4407 u93 93) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5379,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,⟨(R u57 Z2945 57),Z7642,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4844 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R Z5490 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2233,Z6308,Z2233,Z2233⟩,Z3324⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5005,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1391 u92 92),(R Z5621 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6664,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3546⟩,⟨⟨Z687,Z5261,Z687,Z687⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5779 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u84 Z2699 84),Z6947,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4709 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5419 u36 36) u93 93) u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u103 Z2024 103),Z6084,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7839,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4880 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5519 u93 93),Z1197,Z1197⟩,⟨Z2258,Z6400,Z2258,Z2258⟩,Z3376⟩,⟨⟨(R u28 Z560 28),Z5195,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1449,(R (R Z5658 u36 36) u100 100),Z1449,Z1449⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6718,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3596⟩,⟨⟨(R u7 Z723 7),(R Z5303 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5811 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2772,Z7146,Z2772,Z2772⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4784,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1023,Z5438,Z1023,Z1023⟩,⟨(R u121 Z2112 121),Z6168,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z469,Z4937,Z469,Z469⟩,⟨(R u57 Z1248 57),(R Z5549 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u100 100),Z6476,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3430⟩,⟨⟨Z594,Z5213,Z594,Z594⟩,⟨(R u62 Z1515 62),(R (R Z5678 u36 36) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2623,Z6858,Z2623,Z2623⟩,Z3651⟩,⟨⟨(R Z807 u79 79),Z5324,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R (R Z1790 u36 36) u39 39),(R Z5848 u117 117),(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨(R u63 Z2830 63),Z7237,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3858⟩⟩,⟨⟨⟨Z292,Z4811,Z292,Z292⟩,⟨Z1077,Z5459,Z1077,Z1077⟩,⟨(R Z2188 u122 122),Z6240,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3207 126)⟩,⟨⟨Z488,(R (R (R Z4967 u36 36) u93 93) u100 100),Z488,Z488⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5590 u36 36) u100 100) u109 109),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2405,Z6584,Z2405,Z2405⟩,Z3489⟩,⟨⟨Z625,Z5237,Z625,Z625⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5713 u117 117),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2659,Z6895,Z2659,Z2659⟩,Z3708⟩,⟨⟨(R u65 Z856 65),(R Z5348 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5934,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R Z2902 u64 64),Z7484,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36232 ok36232)
