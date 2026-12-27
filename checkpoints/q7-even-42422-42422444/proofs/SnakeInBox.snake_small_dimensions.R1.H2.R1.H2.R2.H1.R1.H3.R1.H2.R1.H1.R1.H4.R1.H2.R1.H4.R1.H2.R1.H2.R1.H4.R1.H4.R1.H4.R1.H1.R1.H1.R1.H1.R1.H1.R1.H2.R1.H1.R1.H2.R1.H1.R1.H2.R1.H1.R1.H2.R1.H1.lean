import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35146 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 6272586616372495335436) (lf 155653)) (node (lf 12013854883) (lf 6040485912) (lf 891817192172601406) (lf 12013854883)) (node (lf 13624688778) (lf 126457528238156) (lf 13624688778) (lf 13624688778)) (node (lf 679987) (lf 1130493676490096662) (lf 679987) (lf 679987))) (node (node (lf 1138699) (lf 102263641554996) (lf 828752501322055700) (lf 1138699)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 9371846814931498893376) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 138001058676774) (lf 2105581) (lf 2105581))) (node (node (lf 12013756563) (lf 105562445086784) (lf 1044917583901753366) (lf 12013756563)) (node (lf 1126004372998013082) (lf 8265060173910305767468) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6913040483) (lf 9150593979034708475980) (lf 6913040483) (lf 6913040483)) (node (lf 3522841) (lf 1103500669249847366) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230797) (lf 1035913683047514136) (lf 891813892295540772) (lf 121506572230797)) (node (lf 125907571875973) (lf 112157300195380) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608659657) (lf 1103464381204840456) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457357) (lf 8560027915313891016712) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597575) (lf 1138712) (lf 7453232280287582666764) (lf 1597575)) (node (lf 125355399856260) (lf 1035953265466703896) (lf 1071978769453793374) (lf 125355399856260)) (node (lf 8707854107422429315212) (lf 17046683738) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 1130493676758532122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017453136398098442) (lf 9329000500) (lf 999880487445331988) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 1026906484061798428) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 105560230543424) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358887615) (lf 1130525563669954602) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10000416900) (lf 1026932871938015243) (lf 8781623039076013375510) (lf 10000416900)) (node (lf 864796144299262110) (lf 8486511174787770613804) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108474425509) (lf 1035953265466703956) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457321) (lf 5903588682303826657288) (lf 3457321) (lf 3457321))) (node (node (lf 6375596059) (lf 426008) (lf 972868784883105830) (lf 6375596059)) (node (lf 126457260597382) (lf 1026943867054456884) (lf 126457260597382) (lf 126457260597382)) (node (lf 893035) (lf 1103489669972656136) (lf 893035) (lf 893035)) (node (lf 3490139) (lf 972852292208689160) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 136347495104523) (lf 8781559983183671934988) (lf 4630683653)) (node (lf 3288637449) (lf 1035913683047710748) (lf 8781695136252470034526) (lf 3288637449)) (node (lf 696403) (lf 7379562422871689527354) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 1130496975696117792) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302673) (lf 15033491552) (lf 7969903248337021779988) (lf 1302673)) (node (lf 532529) (lf 102266124582956) (lf 532529) (lf 532529)) (node (lf 69825364451407) (lf 9150503904843137646664) (lf 69825364451407) (lf 69825364451407)) (node (lf 3219847) (lf 138003608223792) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346057) (lf 7114276875) (lf 747685502295261216) (lf 48929945346057)) (node (lf 141300197695649) (lf 13690830900) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608643239) (lf 126450951569498) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522869) (lf 8191020976244990836744) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 737304) (lf 8191246172719034187814) (lf 35736342732825)) (node (lf 13490512069) (lf 112162668904506) (lf 13490512069) (lf 13490512069)) (node (lf 8523735147) (lf 1130484879725854732) (lf 8523735147) (lf 8523735147)) (node (lf 3457383) (lf 8191246156226359771144) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 837764092583575559) (lf 6272586620770541846548) (lf 581639)) (node (lf 6862972516324592599178) (lf 837755298638151708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5570617367) (lf 1008908578226700346) (lf 5570617367) (lf 5570617367)) (node (lf 9445854497302812360888) (lf 134702523777060) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805715085) (lf 918836583665713163) (lf 738672805482364950) (lf 10805715085)) (node (lf 2031801) (lf 9150422824656682041388) (lf 2031801) (lf 2031801)) (node (lf 193520556769312) (lf 1026930673317609544) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244301) (lf 134706147819630) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 126453166194790) (lf 8191327234213792120864) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 1008911876090232884) (lf 14161600707) (lf 14161600707)) (node (lf 7047274597) (lf 9150621013826612281444) (lf 7047274597) (lf 7047274597)) (node (lf 3547567) (lf 7231817306008113594376) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079196) (lf 1026926274868150296) (lf 127555697705008) (lf 1008911880453079196)) (node (lf 15638012041) (lf 12885770304) (lf 15638012041) (lf 15638012041)) (node (lf 1657385143260479536) (lf 1130488178797658132) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3252619) (lf 828743704692031500) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 7453178237092054122508) (lf 286739)) (node (lf 1351717) (lf 7114227736) (lf 891820490707484740) (lf 1351717)) (node (lf 1495254455082893324) (lf 737364) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007267) (lf 138001058545686) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 109960223064116) (lf 8560027921910960783380) (lf 614411)) (node (lf 95119165653132) (lf 85769021194268) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426865689) (lf 918839884214009920) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 1130512369261789222) (lf 1941725) (lf 1941725))) (node (node (lf 29139004465171) (lf 1116998269764829248) (lf 999900282413105174) (lf 29139004465171)) (node (lf 69823350956091) (lf 94564040474668) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 9371972922318135263308) (lf 15369789635) (lf 15369789635)) (node (lf 3277083) (lf 1130534361642156102) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 94561490010136) (lf 1071957877390688292) (lf 720662262378037388)) (node (lf 8412634141899923931268) (lf 123151745450036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 1130491476527284232) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424597) (lf 828753600028393480) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 105562444922904) (lf 7969759128750899150860) (lf 1335443)) (node (lf 127005338427555) (lf 7527046286976412385308) (lf 8191327250706466537534) (lf 127005338427555)) (node (lf 6375989319) (lf 136354475212896) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 138001058578458) (lf 958517) (lf 958517))) (node (node (lf 112711552835717) (lf 139646432870411) (lf 909828289731313684) (lf 112711552835717)) (node (lf 11745452199) (lf 9372062967922403770396) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844702937114) (lf 8486511185782886891584) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445881521099733975230) (lf 16443179056) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2080579607) (lf 1144026463994478603) (lf 828750302701420570) (lf 2080579607)) (node (lf 1144019871287591070) (lf 8486529189186280128556) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9003074085041039229124) (lf 126450951569492) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309867) (lf 630578717843881992) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 6040223768) (lf 882806693175001126) (lf 10805829787)) (node (lf 57729259987013) (lf 1144037459110920244) (lf 57729259987013) (lf 57729259987013)) (node (lf 893029) (lf 1103492968507588616) (lf 893029) (lf 893029)) (node (lf 3375457) (lf 882806691161735176) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074084997) (lf 85771235524636) (lf 6124994653782087483412) (lf 11074084997)) (node (lf 1333122667527831560) (lf 105563585773596) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6107586579) (lf 9150449853951027707962) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583272) (lf 1130507970812559392) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302663) (lf 15436144742) (lf 8560289130689348747284) (lf 1302663)) (node (lf 3557187619) (lf 11543461932) (lf 3557187619) (lf 3557187619)) (node (lf 17047486687) (lf 109958277005384) (lf 17047486687) (lf 17047486687)) (node (lf 3285391) (lf 134706147213360) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233353) (lf 139646433181707) (lf 891800691847594016) (lf 48930482233353)) (node (lf 140750441873568) (lf 15301640244) (lf 140750441873568) (lf 140750441873568)) (node (lf 135805324288167) (lf 139646433312858) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473723) (lf 6124994647185017716744) (lf 3473723) (lf 3473723))) (node (node (lf 87045020344130017658339344) (lf 868376) (lf 8560289140584953397286) (lf 87045020344130017658339344)) (node (lf 15638012103) (lf 125356808634426) (lf 15638012103) (lf 15638012103)) (node (lf 69826438324303) (lf 1130493675819008012) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457387) (lf 8191327221019652587528) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 94567328858156) (lf 6125039689778361270292) (lf 1630343)) (node (lf 837765199679471754) (lf 7379562406379015110684) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12618104422856315781142) (lf 9150611983537613340730) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2056315) (lf 1103490771363348516) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 102263910252602) (lf 747680004737122326) (lf 1319057)) (node (lf 34638576050203) (lf 864785692092792876) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 1144024264971468872) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211535) (lf 1130514569895690302) (lf 3211535) (lf 3211535))) (node (node (lf 837756402512576650) (lf 139647037456490) (lf 828753601907441700) (lf 837756402512576650)) (node (lf 1613893) (lf 1144019866924613684) (lf 1613893) (lf 1613893)) (node (lf 7047274569) (lf 1117019159479009382) (lf 7047274569) (lf 7047274569)) (node (lf 3162439) (lf 720650710391455752) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 918844280247222296) (lf 999906875724562480) (lf 1335331)) (node (lf 50033081294923) (lf 13422461000) (lf 50033081294923) (lf 50033081294923)) (node (lf 974965) (lf 1130494775867523092) (lf 974965) (lf 974965)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 9059893259) (lf 6125039685380314759180) (lf 1106053)) (node (lf 6778429477) (lf 125351037190168) (lf 972886383511928902) (lf 6778429477)) (node (lf 15906480331) (lf 868436) (lf 15906480331) (lf 15906480331)) (node (lf 2023635) (lf 1103490770423824406) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 9328820276) (lf 7969741118750436147220) (lf 1663115)) (node (lf 129753983254668) (lf 1026906483659063324) (lf 129753983254668) (lf 129753983254668)) (node (lf 103972048137830297449857048) (lf 1008911876090396736) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 69826975227967) (lf 1130531060959739942) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 46732801155093) (lf 109960223162440) (lf 8191210135125922136086) (lf 46732801155093)) (node (lf 11732696719070832476190) (lf 94565114216492) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1876069) (lf 123151745499220) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1130525566756962392) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489035404) (lf 918828887084204056) (lf 7969885242734605287460) (lf 990879889489035404)) (node (lf 1630279) (lf 136347495596084) (lf 1630279) (lf 1630279)) (node (lf 59930564976683) (lf 1130494775062216712) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359063) (lf 8191102041038283653128) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 9328820248) (lf 972854491231944716) (lf 1089541)) (node (lf 126455515504774) (lf 774704904928591900) (lf 8191327255104513048646) (lf 126455515504774)) (node (lf 13758963857) (lf 136354743648356) (lf 13758963857) (lf 13758963857)) (node (lf 8523817079) (lf 909811795379175450) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 12886007872) (lf 1071957876316946452) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 918828887084269612) (lf 16040452263) (lf 16040452263)) (node (lf 14832738461) (lf 1026926275271098432) (lf 14832738461) (lf 14832738461)) (node (lf 17249067233) (lf 138001863180336) (lf 17249067233) (lf 17249067233))) (node (node (lf 10134634630) (lf 126452897726548) (lf 828753601236353050) (lf 10134634630)) (node (lf 175926223028272) (lf 1035922479409578028) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041038983332) (lf 1144050653250650196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440941) (lf 5903624711100845686792) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 7113965592) (lf 999900283486847014) (lf 10671579287)) (node (lf 57729259986953) (lf 126450951569460) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 1103503963624030216) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 999900281473581064) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 85770967351324) (lf 7305586274501646270484) (lf 13221601413)) (node (lf 58827831861283) (lf 125354795368476) (lf 58827831861283) (lf 58827831861283)) (node (lf 12544308436063486623764) (lf 9150503897146556252218) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956299993) (lf 1130522264463933472) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1187857) (lf 1106026) (lf 720658406972850198) (lf 1187857)) (node (lf 102266595197074) (lf 11543593004) (lf 102266595197074) (lf 102266595197074)) (node (lf 17047478430) (lf 1026930672914874440) (lf 17047478430) (lf 17047478430)) (node (lf 3383707) (lf 134703329247300) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 1117015860944044043) (lf 891813892027105312) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 17046683700) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 9371972933313251541088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277119) (lf 7305586267904576503816) (lf 3277119) (lf 3277119))) (node (node (lf 106113677910173) (lf 102260219002904) (lf 7969885246033140170794) (lf 106113677910173)) (node (lf 128106595147913) (lf 139650460008506) (lf 128106595147913) (lf 128106595147913)) (node (lf 139654017630382) (lf 1130507969470382092) (lf 139654017630382) (lf 139654017630382)) (node (lf 3375473) (lf 8781695088973470040072) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899086345) (lf 94565113888779) (lf 7231844334202947633172) (lf 4899086345)) (node (lf 59926672416811) (lf 8486367050803601473564) (lf 59926672416811) (lf 59926672416811)) (node (lf 8120901717) (lf 1116994970223198266) (lf 8120901717) (lf 8120901717)) (node (lf 1007675) (lf 1103509463061299236) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 1116994970222804999) (lf 7969741119849947774998) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 8486367059599694495788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890961569) (lf 112157300260940) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326223) (lf 1130534361105285182) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 10469212184) (lf 7969759141945038684196) (lf 15944730714125)) (node (lf 55531042054213) (lf 1008916274136809524) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258185) (lf 137998776573974) (lf 7047258185) (lf 7047258185)) (node (lf 3408201) (lf 7969714090555602108424) (lf 3408201) (lf 3408201))) (node (node (lf 6644097059) (lf 109958276907032) (lf 1044943972181000240) (lf 6644097059)) (node (lf 58829979607107) (lf 126457259802696) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 101165002874900) (lf 974947) (lf 974947)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 94567060045848) (lf 7969714092754625363980) (lf 1597573)) (node (lf 125905692565637) (lf 1026943867054456856) (lf 999917876880851032) (lf 125905692565637)) (node (lf 13758931085) (lf 15301640282) (lf 13758931085) (lf 13758931085)) (node (lf 2056371) (lf 1130525562327777302) (lf 2056371) (lf 2056371))) (node (node (lf 42334217805837) (lf 123154631229492) (lf 7969759133148945661972) (lf 42334217805837)) (node (lf 4228259887) (lf 1144000075715526684) (lf 4228259887) (lf 4228259887)) (node (lf 16644833497) (lf 1144019866924777536) (lf 16644833497) (lf 16644833497)) (node (lf 14093884496544902398014) (lf 1130511270018580522) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 83418980732527781374738436) (lf 109960223342664) (lf 8191246163922941165590) (lf 83418980732527781374738436)) (node (lf 140200686117039) (lf 94565114265644) (lf 140200686117039) (lf 140200686117039)) (node (lf 107598678058756990325784612) (lf 1026943867054456916) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244321) (lf 1130534363252768862) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 1026915279751708696) (lf 8781695104366632828964) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 126450683035700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609002) (lf 134702523547656) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359067) (lf 828755799051681800) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 123154631229464) (lf 7453376395475658784780) (lf 4630585349)) (node (lf 7046750245) (lf 918820090991247388) (lf 8781695125257353756746) (lf 7046750245)) (node (lf 123158994157712) (lf 139653412798566) (lf 123158994157712) (lf 123158994157712)) (node (lf 1040503) (lf 1130531060154433562) (lf 1040503) (lf 1040503))) (node (node (lf 647199) (lf 1138772) (lf 8560172037099036901396) (lf 647199)) (node (lf 4362477613) (lf 1026915279751774252) (lf 4362477613) (lf 4362477613)) (node (lf 69825498701915) (lf 1116998268758081600) (lf 69825498701915) (lf 69825498701915)) (node (lf 17248821441) (lf 138002265882672) (lf 17248821441) (lf 17248821441))) (node (node (lf 13745439023113) (lf 136347495596043) (lf 6125057710773940551712) (lf 13745439023113)) (node (lf 175926222913568) (lf 9372062976718496792620) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 1117015860944044122) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 828743704423596040) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 12885426200) (lf 7969876236634862157862) (lf 14966579351)) (node (lf 57730333745161) (lf 139646433312820) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 1103512759717183496) (lf 15906480301) (lf 15906480301)) (node (lf 3457381) (lf 8191237149027105013768) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 85769020735495) (lf 8559964871516177481748) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 139648446742556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376071239) (lf 1008908577555562554) (lf 6376071239) (lf 6376071239)) (node (lf 141303956185305) (lf 1130494776941264932) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214731785) (lf 16643981323) (lf 8191075027137100775446) (lf 2214731785)) (node (lf 1387172460461588500) (lf 7379535393577343860780) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401457315872) (lf 8412724213885960978504) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260681) (lf 138003608961118) (lf 3260681) (lf 3260681))) (node (node (lf 87421711769747) (lf 1035953267949748324) (lf 7305793446681575456800) (lf 87421711769747)) (node (lf 13624713411) (lf 900825483422728244) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 1117015860944126048) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440961) (lf 5903651732698609958920) (lf 3440961) (lf 3440961))) (node (node (lf 123708011454621) (lf 900825483422728216) (lf 108863999754288) (lf 123708011454621)) (node (lf 119310502109321) (lf 12885639232) (lf 119310502109321) (lf 119310502109321)) (node (lf 139654017630382) (lf 1130525561656688652) (lf 139654017630382) (lf 139654017630382)) (node (lf 3482023) (lf 6051198665889813790732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900799099506311300) (lf 1144008871808172043) (lf 8560009907512451268628) (lf 900799099506311300)) (node (lf 90673421184014633310388236) (lf 900805693018800156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6510288921) (lf 900825484630753344) (lf 6510288921) (lf 6510288921)) (node (lf 2105595) (lf 137999849750566) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 1144016569262653498) (lf 101165136478230) (lf 14161191059)) (node (lf 105015911211163) (lf 900814489514475564) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345441441) (lf 1117004865827717196) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227927) (lf 1130522266879852612) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 918820090991050776) (lf 972867685371478052) (lf 88521223397525)) (node (lf 125907571876035) (lf 112155823800372) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032777) (lf 138003608412254) (lf 8121032777) (lf 8121032777)) (node (lf 3260747) (lf 738665108900970504) (lf 3260747) (lf 3260747))) (node (node (lf 11476967587) (lf 1008918473160097816) (lf 1071975465952673840) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 13690896460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007699) (lf 1130525562193559572) (lf 1007699) (lf 1007699)) (node (lf 3416479) (lf 675616913140924428) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 828747003226963980) (lf 286725)) (node (lf 15235080355) (lf 123151745450008) (lf 972881985465417790) (lf 15235080355)) (node (lf 1679437) (lf 13691076684) (lf 1679437) (lf 1679437)) (node (lf 111830139851395718072385586) (lf 1130494776001740822) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 106507) (lf 102263909990452) (lf 7305649324896429572116) (lf 106507)) (node (lf 130303739125925) (lf 85767947452444) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769429) (lf 918839883140268096) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 1130507971215212582) (lf 2105565) (lf 2105565))) (node (node (lf 14161240211) (lf 1008911878707740736) (lf 855785094336987158) (lf 14161240211)) (node (lf 1126002723126591642) (lf 8412634126500250615852) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181475939) (lf 9371954907919625748556) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 1130522267014070342) (lf 3162395) (lf 3162395))) (node (node (lf 88521223348365) (lf 85769020735512) (lf 972878685588357156) (lf 88521223348365)) (node (lf 125907840311429) (lf 1117004865827602484) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835915977) (lf 1130485978969063432) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 8781388844198808289288) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 102263641554968) (lf 8560036924712169029644) (lf 1204363)) (node (lf 1026915284114751620) (lf 125351439925272) (lf 1071984267011932264) (lf 1026915284114751620)) (node (lf 5302214727) (lf 125359358771296) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 1130494776270176282) (lf 991349) (lf 991349))) (node (node (lf 95118293082253) (lf 136348502523956) (lf 1044916484390125588) (lf 95118293082253)) (node (lf 4228243495) (lf 9371972895929856196636) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 1116998268757950528) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203773386943) (lf 1130531061228175402) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85771907383428) (lf 112157300195339) (lf 8781695096670051434518) (lf 85771907383428)) (node (lf 1144019871287689390) (lf 1008900881645305900) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 130307766132933) (lf 125351439925332) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522857) (lf 6051162634893771505672) (lf 3522857) (lf 3522857))) (node (node (lf 4228112407) (lf 109955995041816) (lf 1044926379994775590) (lf 4228112407)) (node (lf 126457193447558) (lf 1035951066443415604) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315742821) (lf 1130511267736879112) (lf 7315742821) (lf 7315742821)) (node (lf 3539291) (lf 1044909887320358920) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 139647037456408) (lf 8781695091172493295628) (lf 4630814725)) (node (lf 7046832165) (lf 1116978477548339228) (lf 7046832165) (lf 7046832165)) (node (lf 6107603027) (lf 864793389076840506) (lf 6107603027) (lf 6107603027)) (node (lf 139654621749478) (lf 134700912214048) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1433745) (lf 15033171979) (lf 8191327227616722354196) (lf 1433745)) (node (lf 401425) (lf 105564659515436) (lf 401425) (lf 401425)) (node (lf 8523604047) (lf 109957203263560) (lf 8523604047) (lf 8523604047)) (node (lf 3227907) (lf 134705744511024) (lf 3227907) (lf 3227907))) (node (node (lf 18143619751945) (lf 9329000538) (lf 828753601639006240) (lf 18143619751945)) (node (lf 140750441922744) (lf 688180) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407277777095) (lf 1117019159478976602) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 8559955857719852957704) (lf 3359035) (lf 3359035))) (node (node (lf 53328528777241) (lf 15033171992) (lf 8560181054193896308774) (lf 53328528777241)) (node (lf 119310502125765) (lf 12482936890) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523735143) (lf 1130485979237498892) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 8560181037701221892104) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122439) (lf 900814492534374444) (lf 828747003763834900) (lf 1122439)) (node (lf 783720904639398026) (lf 8412553052910864777244) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375923735) (lf 9150593969139103825978) (lf 6375923735) (lf 6375923735)) (node (lf 9445854497302812229816) (lf 138001058660388) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187981) (lf 102263641767994) (lf 7231862349700968775702) (lf 1187981)) (node (lf 16644571321) (lf 9371783753541599313964) (lf 16644571321) (lf 16644571321)) (node (lf 15101321437) (lf 9150611991234194735176) (lf 15101321437) (lf 15101321437)) (node (lf 3260685) (lf 138004682702958) (lf 3260685) (lf 3260685))) (node (node (lf 711654513434574986) (lf 1117019160754192486) (lf 8560262115688654241824) (lf 711654513434574986)) (node (lf 15235342531) (lf 1035933474257109044) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 9371981942711529554020) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 7305604282303086018568) (lf 3178821) (lf 3178821))) (node (node (lf 8265006124671624773776) (lf 1035933474257109016) (lf 130854232637488) (lf 8265006124671624773776)) (node (lf 128107668906121) (lf 136352327729216) (lf 128107668906121) (lf 128107668906121)) (node (lf 202317522370608) (lf 720657312494387220) (lf 202317522370608) (lf 202317522370608)) (node (lf 3375481) (lf 7010429357724455305228) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3473791) (lf 7969687071156861091852) (lf 548883)) (node (lf 29140078338083) (lf 136347495596056) (lf 972885284000301124) (lf 29140078338083)) (node (lf 1495254455082844172) (lf 15033172052) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2007219) (lf 1130507970141470742) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 112155286732811) (lf 747678905225494548) (lf 1155211)) (node (lf 129753983303844) (lf 1116978477548601372) (lf 129753983303844) (lf 129753983303844)) (node (lf 53332287234073) (lf 9150503900445091135552) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058959936815324) (lf 1130514568285077542) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 46732801122323) (lf 1144019867529101376) (lf 1071957876451164182) (lf 46732801122323)) (node (lf 69823350956079) (lf 1008900880974118956) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789603) (lf 1035940071595622476) (lf 15369789603) (lf 15369789603)) (node (lf 3293467) (lf 1130522267282505802) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489084564) (lf 11543085080) (lf 7969849213937586257956) (lf 990879889489084564)) (node (lf 1026930679425286276) (lf 125351037141044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136355080093896) (lf 1103472077786349576) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473749) (lf 7305658325498614562824) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 109960223064088) (lf 8191120057635816423436) (lf 1597587)) (node (lf 95668720124038) (lf 774704903452196892) (lf 7969885260326791331908) (lf 95668720124038)) (node (lf 7449731143) (lf 139653010145376) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 1130507970409906202) (lf 2040053) (lf 2040053))) (node (node (lf 112711552966797) (lf 12483354682) (lf 972878684514615316) (lf 112711552966797)) (node (lf 12819226795) (lf 11543150636) (lf 12819226795) (lf 12819226795)) (node (lf 12765696388194831515674) (lf 1008911876761583680) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099197104318) (lf 12349038640) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10256524826167014998022) (lf 123154362794068) (lf 7305631313796454940698) (lf 10256524826167014998022)) (node (lf 1144019321196232862) (lf 1026915280154820652) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074085041039229092) (lf 1144040757645852756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326251) (lf 8559919828922833928200) (lf 3326251) (lf 3326251))) (node (node (lf 10805829783) (lf 123151745187864) (lf 891813892429758502) (lf 10805829783)) (node (lf 40136939708425) (lf 125351439925300) (lf 40136939708425) (lf 40136939708425)) (node (lf 893005) (lf 1130514566271811592) (lf 893005) (lf 893005)) (node (lf 3408225) (lf 891813890416492552) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 10470088732) (lf 6272568606372032331796) (lf 13221568645)) (node (lf 1400875) (lf 109961632350236) (lf 1400875) (lf 1400875)) (node (lf 14161559698) (lf 9371810782835944980538) (lf 14161559698) (lf 14161559698)) (node (lf 1693419988264583256) (lf 1130511269347491872) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 15435874315) (lf 8781695095570539806740) (lf 1433735)) (node (lf 3557187603) (lf 123156845821996) (lf 3557187603) (lf 3557187603)) (node (lf 15034212510) (lf 1117002666804412488) (lf 15034212510) (lf 15034212510)) (node (lf 3293443) (lf 138004682096688) (lf 3293443) (lf 3293443))) (node (node (lf 10330573015638421438472) (lf 123154362876000) (lf 972865486348222496) (lf 10330573015638421438472)) (node (lf 1597507) (lf 15435874356) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 8486529217773582450784) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 675614714117668872) (lf 3522875) (lf 3522875))) (node (node (lf 87046200935750735069642768) (lf 16643981336) (lf 8781650069469870669862) (lf 87046200935750735069642768)) (node (lf 13490512009) (lf 126456320278586) (lf 13490512009) (lf 13490512009)) (node (lf 110621361574202983892762670) (lf 1130494775330652172) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539307) (lf 8560262102494514708488) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1122313) (lf 1008900880973791243) (lf 6272613642368306118676) (lf 1122313)) (node (lf 1417261) (lf 864776895999770652) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 9371972912422530613306) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1130514568150859812) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 1008908580441292858) (lf 828753600967917590) (lf 1204243)) (node (lf 32439015923739) (lf 864785692495446060) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821471) (lf 112156226519116) (lf 17248821471) (lf 17248821471)) (node (lf 3244303) (lf 1130522266477199422) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 139646433312779) (lf 7305658340891777351716) (lf 1286173)) (node (lf 46734412128323) (lf 918844280247222324) (lf 46734412128323) (lf 46734412128323)) (node (lf 860263) (lf 1144040757645885542) (lf 860263) (lf 860263)) (node (lf 3211591) (lf 828750301493461000) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 109956800512024) (lf 1044942872669356080) (lf 2885984291)) (node (lf 58829174317131) (lf 13422510152) (lf 58829174317131) (lf 58829174317131)) (node (lf 958563) (lf 1130496974890811412) (lf 958563) (lf 958563)) (node (lf 3473785) (lf 7969660049559096819724) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 85770966892568) (lf 6272613637970259607564) (lf 1138821)) (node (lf 29140078338053) (lf 7114276888) (lf 999907981276201030) (lf 29140078338053)) (node (lf 13758980237) (lf 16643981396) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 1130512368188047382) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 9060433972) (lf 8191102047635353419796) (lf 1155085)) (node (lf 1433647) (lf 1035913683048022044) (lf 1433647) (lf 1433647)) (node (lf 136904298930377) (lf 1035933474257272896) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826438225983) (lf 1130534359494672422) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801187861) (lf 1008916276754251848) (lf 8191237156723686408214) (lf 46732801187861)) (node (lf 106115691405487) (lf 1116987273641623596) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731139018789) (lf 125351037190228) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522845) (lf 1103509466550960216) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 94563637493784) (lf 8560181053094384680996) (lf 1302559)) (node (lf 5302198343) (lf 139646433132596) (lf 5302198343) (lf 5302198343)) (node (lf 61030076801099) (lf 1130496974085505032) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424599) (lf 8560036922513145774088) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 9060433944) (lf 1044912086343614476) (lf 872488965)) (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 8560262136579375169606) (lf 1035923583015338118)) (node (lf 15101173905) (lf 139653278580836) (lf 15101173905) (lf 15101173905)) (node (lf 8121147495) (lf 1130514567479771162) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 13422878792) (lf 7305793440084505690132) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 94563637559340) (lf 16040583343) (lf 16040583343)) (node (lf 123160135041180) (lf 9371972915721065496640) (lf 123160135041180) (lf 123160135041180)) (node (lf 17249067201) (lf 134703462531120) (lf 17249067201) (lf 17249067201))) (node (node (lf 10604437638) (lf 7114227723) (lf 765696602269892634) (lf 10604437638)) (node (lf 175926223028256) (lf 9371981911925203976236) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 1026943867054456922) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 6051198663690790535176) (lf 3457325) (lf 3457325))) (node (node (lf 12819095707) (lf 136347495333912) (lf 1044936279760633894) (lf 12819095707)) (node (lf 57730333745221) (lf 1117019159478976564) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315497005) (lf 1130525561388253192) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 1044936277747367944) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 85771235786780) (lf 7453160227091591118868) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 126454307012636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974708232082422267924) (lf 102260621869114) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775456473) (lf 1130525562998865952) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140957193) (lf 868363) (lf 828750302432985110) (lf 1140957193)) (node (lf 1387172460461703204) (lf 136350985551916) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843297) (lf 109958277054536) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 134703463465030) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 1117015862219309152) (lf 972878685319921696) (lf 85232590831888008332066826)) (node (lf 5570650179) (lf 900822184887795764) (lf 5570650179) (lf 5570650179)) (node (lf 9076870068535266394310) (lf 1035951066711900256) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 7969669054559328321544) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954589) (lf 102260621656088) (lf 7969903260431649685546) (lf 123705863954589)) (node (lf 14564270277) (lf 109964048269376) (lf 14564270277) (lf 14564270277)) (node (lf 16040902830) (lf 1130511268005314572) (lf 16040902830) (lf 16040902830)) (node (lf 3408241) (lf 5534689831825006821388) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4899151881) (lf 1116987273641295879) (lf 7305631310497920057364) (lf 4899151881)) (node (lf 24741897609229) (lf 864776897476165660) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973385241) (lf 1144016568390074426) (lf 5973385241) (lf 5973385241)) (node (lf 2089211) (lf 1130534359360454692) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 1116994971498381370) (lf 8560036930209727168534) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 9150449846254446313516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101304993) (lf 1117004865827668044) (lf 15101304993) (lf 15101304993)) (node (lf 3195157) (lf 1103490773510832196) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 837755296490422296) (lf 101166076002340) (lf 18143888187405)) (node (lf 55531042086981) (lf 1026930672914726964) (lf 55531042086981) (lf 55531042086981)) (node (lf 860261) (lf 138000118751274) (lf 860261) (lf 860261)) (node (lf 3457353) (lf 8560009900915381501960) (lf 3457353) (lf 3457353))) (node (node (lf 3422904355) (lf 1117002666804314136) (lf 972888576092618800) (lf 3422904355)) (node (lf 99739700883462732043010058) (lf 13422641224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 138001058529300) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 5682272791614206427148) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 9060122648) (lf 7969732107153134878732) (lf 1138823)) (node (lf 94569074278532) (lf 1035951066443415576) (lf 1044953873154637912) (lf 94569074278532)) (node (lf 14832738445) (lf 15435874394) (lf 14832738445) (lf 14832738445)) (node (lf 1859795) (lf 1130531059885998102) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 125351036878859) (lf 101165002260500) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 16644776136) (lf 1008911876090445888) (lf 16644776136) (lf 16644776136)) (node (lf 14093884496544365527102) (lf 1130512369530224682) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85771907383428) (lf 1117002667811340360) (lf 7969903249436533407766) (lf 85771907383428)) (node (lf 140200686117023) (lf 1116987273641672748) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678076771388835266596) (lf 123152416637012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 1130534363923857512) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 94565113888792) (lf 828755801064947750) (lf 6375612447)) (node (lf 109964519030918) (lf 7114276916) (lf 109964519030918) (lf 109964519030918)) (node (lf 109412288176133265261412394) (lf 138001058430984) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391835) (lf 7305676339897124077576) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 125353386082328) (lf 7969885229540465754124) (lf 1409392645)) (node (lf 3288653833) (lf 85767544537116) (lf 8560289168072744091736) (lf 3288653833)) (node (lf 13691846800) (lf 16643981418) (lf 13691846800) (lf 13691846800)) (node (lf 974951) (lf 1130534358689366042) (lf 974951) (lf 974951))) (node (node (lf 81605370723245044590002182) (lf 1106010) (lf 7969885233938512265236) (lf 81605370723245044590002182)) (node (lf 401453) (lf 94565113954348) (lf 401453) (lf 401453)) (node (lf 8523620447) (lf 1144019866924957760) (lf 8523620447) (lf 8523620447)) (node (lf 1157564758855778496) (lf 134704670638128) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 48929945346069) (lf 136348770959444) (lf 738678303040503840) (lf 48929945346069)) (node (lf 106115691389089) (lf 12482723892) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 1144037459110920282) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424565) (lf 7231790284410349322248) (lf 3424565) (lf 3424565))) (node (node (lf 14966841503) (lf 13422362648) (lf 8191237165519779430438) (lf 14966841503)) (node (lf 12101532535098123534404) (lf 1144050653250650164) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 130307430383788) (lf 1130534357481406472) (lf 130307430383788) (lf 130307430383788)) (node (lf 3506533) (lf 8560172030501967134728) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 94561490010123) (lf 8781325800401094754324) (lf 73735)) (node (lf 102816082665643) (lf 7084387479601361141788) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376071191) (lf 1035930175722438714) (lf 6376071191) (lf 6376071191)) (node (lf 141303956185273) (lf 1130496975964553252) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3288473609) (lf 16644137080) (lf 8560009908611962896406) (lf 3288473609)) (node (lf 1573049) (lf 837764094731173932) (lf 1573049) (lf 1573049)) (node (lf 1585320401457315872) (lf 1008916274808094792) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326217) (lf 134705745166440) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 125351439925259) (lf 8560172043696106668064) (lf 102815008792731)) (node (lf 14161584323) (lf 918839882200645684) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266164902) (lf 1144037459111002208) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 6125012661583527231496) (lf 3473729) (lf 3473729))) (node (node (lf 123708011454609) (lf 918839882200645656) (lf 111063023042608) (lf 123708011454609)) (node (lf 128106595131529) (lf 123158187999296) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944113) (lf 1130534357749841932) (lf 7449944113) (lf 7449944113)) (node (lf 3506545) (lf 6124985642184786214924) (lf 3506545) (lf 3506545)))) (node (node (node (lf 900799099506311300) (lf 1105972) (lf 6125057704176870785044) (lf 900799099506311300)) (node (lf 11068532859376786292748) (lf 900805693421453340) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8120901705) (lf 8265042170506912530496) (lf 8120901705) (lf 8120901705)) (node (lf 2056429) (lf 101166210785318) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 900825487650652224) (lf 891795194289455126) (lf 10403111059)) (node (lf 102816351084699) (lf 900814490588217388) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821409) (lf 8412724216084984234060) (lf 17248821409) (lf 17248821409)) (node (lf 3277079) (lf 1130525565414785092) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 85767544340504) (lf 1044925280483147812) (lf 88521223397517)) (node (lf 125907840311491) (lf 112156226453556) (lf 125907840311491) (lf 125907840311491)) (node (lf 991337) (lf 1103458883646619656) (lf 991337) (lf 991337)) (node (lf 3293515) (lf 828752500516749320) (lf 3293515) (lf 3293515))) (node (node (lf 12013838499) (lf 1026932871938015256) (lf 1044957166320730160) (lf 12013838499)) (node (lf 112163810721930) (lf 13690945612) (lf 112163810721930) (lf 112163810721930)) (node (lf 1007667) (lf 1130534358286712852) (lf 1007667) (lf 1007667)) (node (lf 3441021) (lf 7231799293808627335180) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 7010456379322219577356) (lf 155655)) (node (lf 12013887651) (lf 125351037141016) (lf 999903583229689918) (lf 12013887651)) (node (lf 42336231399437) (lf 136353133035596) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 1130496975025029142) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 105557411659787) (lf 7969732111551181389844) (lf 221195)) (node (lf 130303739125901) (lf 1026906483659014172) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332377) (lf 8265060184905422045248) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007277) (lf 1130511269750145062) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 1008911876090232843) (lf 891813891356016662) (lf 7748434236364146507923)) (node (lf 1564735) (lf 918828889097732140) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1026932872340865100) (lf 7181492323) (lf 7181492323)) (node (lf 3195163) (lf 1130525565549002822) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682645) (lf 1116978477548142616) (lf 999900283352629284) (lf 121506840682645)) (node (lf 1026932878649893058) (lf 1144026463994478644) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835899593) (lf 1130488177992351752) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375445) (lf 6272640657369000624136) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 102258473893899) (lf 7305676342096147333132) (lf 1335435)) (node (lf 125355869642884) (lf 1144039658134208536) (lf 7969885257028256448574) (lf 125355869642884)) (node (lf 6375989323) (lf 126458870415456) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 1130496975293464602) (lf 958565) (lf 958565))) (node (node (lf 112710479126669) (lf 136347495333899) (lf 882806691967041556) (lf 112710479126669)) (node (lf 7449468967) (lf 9371981903129110954012) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844703002698) (lf 1144019866924826688) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099734106334) (lf 1130534359763107882) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10470203524) (lf 1117004865827602439) (lf 6125039693076896153626) (lf 10470203524)) (node (lf 1144019871287689374) (lf 9150593961442522431532) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 128108474179749) (lf 1117018059967332436) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162411) (lf 6124949611188743929864) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 112155286732824) (lf 1071947978161651750) (lf 6375596055)) (node (lf 1646665) (lf 123152416636980) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 1103490769484300296) (lf 7315742797) (lf 7315742797)) (node (lf 3277151) (lf 1071931485487235080) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 85770967089180) (lf 5903633724897170210836) (lf 9463472261)) (node (lf 7046733833) (lf 1144000075715215388) (lf 7046733833) (lf 7046733833)) (node (lf 745555) (lf 8486367067296275890234) (lf 745555) (lf 745555)) (node (lf 2039929) (lf 137999447097376) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 15033524320) (lf 8560262109091584475156) (lf 1302667)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 105785658228184424664121374) (lf 1008916274136907848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3252619) (lf 138004279394352) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233365) (lf 136347495645195) (lf 7305658338692754096160) (lf 48930482233365)) (node (lf 1153027620231119008) (lf 737332) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407277777063) (lf 1144040757645852762) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391803) (lf 5903633718300100444168) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293661) (lf 15301640216) (lf 7969903258232626429990) (lf 53330676293661)) (node (lf 128106595147973) (lf 12482986042) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438324327) (lf 1130488178260787212) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 8781541966586139164680) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 918828887084204043) (lf 7305604288900155785236) (lf 1237127)) (node (lf 837765199746654346) (lf 837755299711893532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7986733079) (lf 8486529196882861523002) (lf 7986733079) (lf 7986733079)) (node (lf 9187586568371679461560) (lf 1130507971080994852) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805715081) (lf 102263910203450) (lf 7969732112650693017622) (lf 10805715081)) (node (lf 1531963) (lf 7379562415175108132908) (lf 1531963) (lf 1531963)) (node (lf 123710025212065) (lf 1035937872572366920) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293453) (lf 1130511271360757822) (lf 3293453) (lf 3293453))) (node (node (lf 837756402579759242) (lf 136348502524010) (lf 8781695102167609573408) (lf 837756402579759242)) (node (lf 14161633475) (lf 105560230330420) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 1117018059967381604) (lf 7047274597) (lf 7047274597)) (node (lf 3195205) (lf 6051252706886319079432) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453079184) (lf 105560230330392) (lf 891820483057057840) (lf 1008911880453079184)) (node (lf 8560262138234951729288) (lf 139650862661696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 202317522337840) (lf 1130491477332590612) (lf 202317522337840) (lf 202317522337840)) (node (lf 3408249) (lf 7231790286609372577804) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 3506559) (lf 8191048000041778364428) (lf 548899)) (node (lf 3557138469) (lf 139646433132568) (lf 999906881764573252) (lf 3557138469)) (node (lf 13758980293) (lf 15301640276) (lf 13758980293) (lf 13758980293)) (node (lf 2056439) (lf 1103489670912180246) (lf 2056439) (lf 2056439))) (node (node (lf 1269899) (lf 9060384820) (lf 828753600833699860) (lf 1269899)) (node (lf 129753983303820) (lf 1144000075715477532) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526963769369) (lf 9371864829330008408128) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 1130522264866586662) (lf 2089087) (lf 2089087))) (node (node (lf 29139004497941) (lf 1144019866924613643) (lf 7305766419586253045782) (lf 29139004497941)) (node (lf 11732417495893935505438) (lf 1026915279752036396) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 1117004865827848268) (lf 15504007363) (lf 15504007363)) (node (lf 3375389) (lf 1130525565817438282) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084556) (lf 864785690750451736) (lf 7969876235535350530084) (lf 990879889489084556)) (node (lf 1026932878448541828) (lf 126450682986548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080077512) (lf 1130493675550572552) (lf 136355080077512) (lf 136355080077512)) (node (lf 3490133) (lf 7453232278088559411208) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 112155286503435) (lf 101164465389580) (lf 1597603)) (node (lf 1035923583015338118) (lf 774704903854850076) (lf 8560181070686570725444) (lf 1035923583015338118)) (node (lf 7449862223) (lf 126459138850916) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 1130512368456482842) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 12482723851) (lf 999900282278887444) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 837764092583641132) (lf 16040452267) (lf 16040452267)) (node (lf 15101305037) (lf 9150593972437638709312) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 138001460478000) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86871553228934) (lf 123154631229524) (lf 7969714100451206758426) (lf 86871553228934)) (node (lf 1581121) (lf 9150611975841031946284) (lf 1581121) (lf 1581121)) (node (lf 9003056068993060733092) (lf 136347495776340) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375405) (lf 5534689829625983565832) (lf 3375405) (lf 3375405))) (node (node (lf 12819112095) (lf 125351036878872) (lf 909828290939273254) (lf 12819112095)) (node (lf 57730333745223) (lf 1117018059967332404) (lf 57730333745223) (lf 57730333745223)) (node (lf 892973) (lf 1103500665089097736) (lf 892973) (lf 892973)) (node (lf 3440993) (lf 909828288926007304) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 10469212171) (lf 675621311187435540) (lf 10000375941)) (node (lf 58827831877675) (lf 10469670940) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972254741) (lf 8412616119798322495546) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988130267224) (lf 1130512368859136032) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433759) (lf 15436177510) (lf 6051252714582900473878) (lf 1433759)) (node (lf 12550824099) (lf 125355869110316) (lf 12550824099) (lf 12550824099)) (node (lf 139653010940062) (lf 1144024264971288648) (lf 139653010940062) (lf 139653010940062)) (node (lf 3482023) (lf 104465953628222) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 1117015860944044039) (lf 1044923081459892256) (lf 1269787)) (node (lf 4765294659) (lf 868404) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 1026943867457142880) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162431) (lf 828744803935240200) (lf 3162431) (lf 3162431))) (node (node (lf 87046201075363972919820304) (lf 17046683672) (lf 909820588183650346) (lf 87046201075363972919820304)) (node (lf 128107668906183) (lf 12483117114) (lf 128107668906183) (lf 128107668906183)) (node (lf 140203773452463) (lf 1130496974353940492) (lf 140203773452463) (lf 140203773452463)) (node (lf 3285391) (lf 8781623031379431981064) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899020805) (lf 1026915282100977708) (lf 720657307461222420) (lf 4899020805)) (node (lf 26941055131685) (lf 864776896402423836) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510288981) (lf 1035930175990972474) (lf 6510288981) (lf 6510288981)) (node (lf 1007723) (lf 1103500666968145956) (lf 1007723) (lf 1007723))) (node (node (lf 1543675923) (lf 1026922976333217803) (lf 7231871356900223533078) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 8265006130714777223212) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321377) (lf 1008918473160163404) (lf 15101321377) (lf 15101321377)) (node (lf 3260687) (lf 1130525565012131902) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 1144050653854679160) (lf 7969741127546529169444) (lf 18143888236565)) (node (lf 46734412161093) (lf 109956800512052) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274569) (lf 9372063008604333998182) (lf 7047274569) (lf 7047274569)) (node (lf 3227975) (lf 7231844327605877866504) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 1008916274136809496) (lf 972886377069330480) (lf 2886000675)) (node (lf 58829979623499) (lf 123158724870216) (lf 58829979623499) (lf 58829979623499)) (node (lf 958547) (lf 137998641790996) (lf 958547) (lf 958547)) (node (lf 3506553) (lf 8191020978444014092300) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 85763786211339) (lf 828750301761896460) (lf 1204357)) (node (lf 55528894341157) (lf 136347495645208) (lf 1044943977549987910) (lf 55528894341157)) (node (lf 14832738501) (lf 17046683732) (lf 14832738501) (lf 14832738501)) (node (lf 2056419) (lf 1130514567211335702) (lf 2056419) (lf 2056419))) (node (node (lf 42333143965709) (lf 6040223755) (lf 8560036929110215540756) (lf 42333143965709)) (node (lf 3288719403) (lf 85769021243420) (lf 3288719403) (lf 3288719403)) (node (lf 136354476007624) (lf 105560230494272) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544902529118) (lf 138000118186026) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801122309) (lf 1026930675263766600) (lf 8560172038198548529174) (lf 46732801122309)) (node (lf 106115691405471) (lf 1144008871808499756) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076773038304280644) (lf 7114276948) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 1130534362850115672) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 94564040146968) (lf 8191327236412815376420) (lf 2214846491)) (node (lf 6912811079) (lf 123151745499188) (lf 6912811079) (lf 6912811079)) (node (lf 61030076604459) (lf 134699301601288) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490135) (lf 8781397851398063046664) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 6039994379) (lf 891813890684928012) (lf 1409359877)) (node (lf 3288653861) (lf 10469408796) (lf 8560289158177139441734) (lf 3288653861)) (node (lf 15101141137) (lf 15435907174) (lf 15101141137) (lf 15101141137)) (node (lf 991351) (lf 1130522264061280282) (lf 991351) (lf 991351))) (node (node (lf 7527046286980775231620) (lf 1106004) (lf 7969876226739257507860) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 94564040212524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1826911) (lf 1035933474525855808) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 138001997414448) (lf 17249018081) (lf 17249018081))) (node (node (lf 86871553228934) (lf 136347495596039) (lf 7453250302382673575962) (lf 86871553228934)) (node (lf 1441187619047604256) (lf 1116987273641803820) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616135) (lf 1035951066443415642) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522861) (lf 6124985639985762959368) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 139646432870424) (lf 1071957877524906022) (lf 14966579355)) (node (lf 48933166948361) (lf 1144040757645852724) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 1103509461182251016) (lf 15906676941) (lf 15906676941)) (node (lf 3391845) (lf 1071957875511640072) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 85767946993675) (lf 7969669061156398088212) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 10469851164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308434414017740820) (lf 102261695610938) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775456441) (lf 1130534359092019232) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731789) (lf 1138794) (lf 7231844335302459260950) (lf 2214731789)) (node (lf 1387172460461703188) (lf 139649520484396) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690018337) (lf 1117002666804461640) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 138002266783818) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 1144037459715145824) (lf 999900283084193824) (lf 85232590957989897477251082)) (node (lf 6644392003) (lf 1008908577555300404) (lf 6644392003) (lf 6644392003)) (node (lf 9076870068535266394278) (lf 9150621011627589025888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375425) (lf 8191029983444245594120) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454623) (lf 1008908577555300376) (lf 104465953177648) (lf 123708011454623)) (node (lf 15638012101) (lf 112163071557696) (lf 15638012101) (lf 15638012101)) (node (lf 17047609518) (lf 1130512367516958732) (lf 17047609518) (lf 17047609518)) (node (lf 3441009) (lf 5682263784414951669772) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274916986924) (lf 7453205263087864905748) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510288969) (lf 9372062984415078187066) (lf 6510288969) (lf 6510288969)) (node (lf 2056379) (lf 1130496976098770982) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 1144016568994218042) (lf 765694403246637078) (lf 10403094675)) (node (lf 105015911276715) (lf 9371810775139363586092) (lf 105015911276715) (lf 105015911276715)) (node (lf 17248821465) (lf 1035940071327088716) (lf 17248821465) (lf 17248821465)) (node (lf 3227925) (lf 1130512371275055172) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635348) (lf 864776894657298456) (lf 882795691481890852) (lf 1279039888305635348)) (node (lf 97926090784102505085681668) (lf 109958276907060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032805) (lf 16845283376) (lf 8121032805) (lf 8121032805)) (node (lf 3162443) (lf 6125057697579801018376) (lf 3162443) (lf 3162443))) (node (node (lf 6644129827) (lf 1144024264971190296) (lf 1044946171204288560) (lf 6644129827)) (node (lf 99740291179273090748661770) (lf 136352864600136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 1130507970007253012) (lf 974899) (lf 974899)) (node (lf 3375485) (lf 6051207673089068548108) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 9328558104) (lf 747674507178983436) (lf 1204359)) (node (lf 125355869642914) (lf 1117015860944044056) (lf 1071975470918910040) (lf 125355869642914)) (node (lf 15906480269) (lf 868442) (lf 15906480269) (lf 15906480269)) (node (lf 1859763) (lf 1130534358420930582) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 126452897726516) (lf 891794094777827348) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8486511165991677591580) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007624) (lf 1026926274868363328) (lf 136354476007624) (lf 136354476007624)) (node (lf 141304358953183) (lf 1130514568553513002) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 85771907383428) (lf 1144024264971190283) (lf 8191327228716233981974) (lf 85771907383428)) (node (lf 140200551866543) (lf 1144008871808548908) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304034852) (lf 1117015860944044116) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260711) (lf 5460866824533992112136) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1116987273641295896) (lf 101166210220070) (lf 2080595991)) (node (lf 1035937878814244998) (lf 136347495645236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288167125515646877738) (lf 1103486371437723656) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3440987) (lf 101164196954120) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 126452897726488) (lf 8191264172823892541452) (lf 2483134469)) (node (lf 7046832167) (lf 85767947190300) (lf 8781650096957661364312) (lf 7046832167)) (node (lf 15034056848) (lf 17046683754) (lf 15034056848) (lf 15034056848)) (node (lf 17114800375) (lf 1130493677161185312) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 737291) (lf 8191246162823429537812) (lf 1187979)) (node (lf 4362477613) (lf 1116987273641361452) (lf 4362477613) (lf 4362477613)) (node (lf 6510338079) (lf 8265060189303468556360) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 138003205521456) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 139647037456468) (lf 7969732118148251156512) (lf 18143619768329)) (node (lf 141300197744825) (lf 12885426228) (lf 141300197744825) (lf 141300197744825)) (node (lf 108203214782563847118798918) (lf 125351439925338) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 7305577260705321746440) (lf 3473717) (lf 3473717))) (node (node (lf 8191210140627843104918) (lf 13690830872) (lf 8560172046994641551398) (lf 8191210140627843104918)) (node (lf 12101532535098123534344) (lf 105565599039546) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1957999) (lf 1103463281961631756) (lf 1957999) (lf 1957999)) (node (lf 3539301) (lf 7453376393276635529224) (lf 3539301) (lf 3539301)))) (node (node (node (lf 188423) (lf 11543830572) (lf 5903651739295679725588) (lf 188423)) (node (lf 102815948431523) (lf 7379535384781250838556) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973270551) (lf 102261695660090) (lf 5973270551) (lf 5973270551)) (node (lf 136904835801273) (lf 134701180649508) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288604689) (lf 17046757502) (lf 6125057705276382412822) (lf 3288604689)) (node (lf 16644571321) (lf 8412553061706957799468) (lf 16644571321) (lf 16644571321)) (node (lf 193520556818464) (lf 9150593976835685220424) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178765) (lf 127555697860712) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 1117018061242564708) (lf 7969885240535582031904) (lf 102814874558611)) (node (lf 15235326147) (lf 105558753935412) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 9372063005305799114848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506497) (lf 693629112627183624) (lf 3506497) (lf 3506497))) (node (node (lf 864779649745649808) (lf 105558753935384) (lf 118759604551728) (lf 864779649745649808)) (node (lf 15638143177) (lf 125357211287616) (lf 15638143177) (lf 15638143177)) (node (lf 7315726385) (lf 1130485979774369812) (lf 7315726385) (lf 7315726385)) (node (lf 3539313) (lf 6272559594774731063308) (lf 3539313) (lf 3539313)))) (node (node (node (lf 109960357789828) (lf 425995) (lf 6272631656766815633428) (lf 109960357789828)) (node (lf 11068532857727317475340) (lf 918820091528314908) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5973286937) (lf 8412616123096857378880) (lf 5973286937) (lf 5973286937)) (node (lf 2056413) (lf 134702523793446) (lf 2056413) (lf 2056413))) (node (node (lf 12013723795) (lf 918839882200645643) (lf 972859988790083606) (lf 12013723795)) (node (lf 1126004372998078634) (lf 9371846803936382615596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9445746397716005191840) (lf 8486511192379956658252) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408153) (lf 1130534361507938372) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682651) (lf 85767946993688) (lf 1071946878650023972) (lf 121506840682651)) (node (lf 125907840344261) (lf 1008918473160097844) (lf 125907840344261) (lf 125907840344261)) (node (lf 860233) (lf 1130480481410842632) (lf 860233) (lf 860233)) (node (lf 3342667) (lf 7305649318299359805448) (lf 3342667) (lf 3342667))) (node (node (lf 15235063971) (lf 112157300195352) (lf 1071984262045827120) (lf 15235063971)) (node (lf 13691871370) (lf 123158993305676) (lf 13691871370) (lf 13691871370)) (node (lf 811091) (lf 1130488178931875862) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 7453160222693544607756) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548871) (lf 3408255) (lf 7305604284502109274124) (lf 548871)) (node (lf 15235113123) (lf 126450682986520) (lf 1044939579503476798) (lf 15235113123)) (node (lf 1495254455082893380) (lf 139651667968076) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2056437) (lf 137998776008726) (lf 2056437) (lf 2056437))) (node (node (lf 352267) (lf 105562444922932) (lf 8191093040436098662420) (lf 352267)) (node (lf 130303739076749) (lf 1035913683047972892) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972287513) (lf 8412634137495366893632) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007261) (lf 1103490771497566246) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 1026926274868150283) (lf 972878684648833046) (lf 1220629)) (node (lf 35738356244527) (lf 9150503889449974857772) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504023779) (lf 9150611993433217990732) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 1130531063107223622) (lf 3244315) (lf 3244315))) (node (node (lf 121506840682637) (lf 1144000075715018776) (lf 1044936279626416164) (lf 121506840682637)) (node (lf 918844288368394372) (lf 6040485940) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080093924) (lf 1103469878763061256) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391829) (lf 747672308155727880) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 102263909990424) (lf 7453250294686092181516) (lf 1597579)) (node (lf 10847144907794593103878) (lf 774704901304713244) (lf 8191246185913173721150) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 15033253984) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 137999044444186) (lf 958549) (lf 958549))) (node (node (lf 112710479093893) (lf 139647037456436) (lf 891813891221798932) (lf 112710479093893)) (node (lf 7449600047) (lf 1144000075715657756) (lf 7449600047) (lf 7449600047)) (node (lf 12765696389844703002650) (lf 8412724209487914467392) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445881521099734106302) (lf 12348989488) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1237015) (lf 1117004867103031372) (lf 6272613645666841002010) (lf 1237015)) (node (lf 9371810785588751483038) (lf 9371954890327439704108) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497435301) (lf 1144039658134208596) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195179) (lf 6272523563778688778248) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 5637570584) (lf 855785095410728998) (lf 6375858207)) (node (lf 48933166964805) (lf 1117015860944044084) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 1130512367248523272) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 855785093397463048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 85765396856843) (lf 6051207677487115059220) (lf 10000343173)) (node (lf 7046832137) (lf 102265050841116) (lf 7046832137) (lf 7046832137)) (node (lf 6107586627) (lf 864793390150582330) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 138001058627616) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433739) (lf 15301927012) (lf 8781623037976501747732) (lf 1433739)) (node (lf 3959857203) (lf 11543412780) (lf 3959857203) (lf 3959857203)) (node (lf 140202833862815) (lf 1026930672914825288) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260675) (lf 130849736343600) (lf 3260675) (lf 3260675))) (node (node (lf 48929945329673) (lf 136348770959450) (lf 8560036935707285307424) (lf 48929945329673)) (node (lf 140750441922720) (lf 15033172020) (lf 140750441922720) (lf 140750441922720)) (node (lf 135805324288199) (lf 136347495776346) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440955) (lf 6051207670890045292552) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293657) (lf 15435874328) (lf 8191327237512327004198) (lf 53330676293657)) (node (lf 14564270279) (lf 123157785346106) (lf 14564270279) (lf 14564270279)) (node (lf 61030076833871) (lf 1130491476795719692) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441003) (lf 7969903241739952013320) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 94567060373548) (lf 7969687075554907602964) (lf 1368199)) (node (lf 837764100167843978) (lf 9150422815860589019164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12618104422856315781190) (lf 1026922976736215098) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 9445854496202495295672) (lf 1130511269615927332) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1187977) (lf 102263641817146) (lf 8560027923010472411158) (lf 1187977)) (node (lf 34638576115739) (lf 7527136367765052981292) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321433) (lf 9371981927318366765128) (lf 15101321433) (lf 15101321433)) (node (lf 3162383) (lf 1130512370872401982) (lf 3162383) (lf 3162383))) (node (node (lf 837755303000948874) (lf 136348770959466) (lf 747687701318516772) (lf 837755303000948874)) (node (lf 15235375299) (lf 1116998268757737524) (lf 15235375299) (lf 15235375299)) (node (lf 8121032807) (lf 1144039658134257764) (lf 8121032807) (lf 8121032807)) (node (lf 3227973) (lf 6125039683181291503624) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880453062800) (lf 1144019866924613656) (lf 972885277557686320) (lf 1008911880453062800)) (node (lf 1663051) (lf 112163608428616) (lf 1663051) (lf 1663051)) (node (lf 202317388120112) (lf 1130493676355878932) (lf 202317388120112) (lf 202317388120112)) (node (lf 3424633) (lf 7305577262904345001996) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 8781343810401557757964) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 123151745499160) (lf 909835988728627270) (lf 6778363941)) (node (lf 14832738507) (lf 15435874388) (lf 14832738507) (lf 14832738507)) (node (lf 2023651) (lf 1130511268676403222) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 5637570571) (lf 7305658332095684329492) (lf 1400971)) (node (lf 1062944631225090188) (lf 1008892084881145884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426767385) (lf 105559156752448) (lf 66526426767385) (lf 66526426767385)) (node (lf 69826975227999) (lf 1130525563401519142) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 46731190542357) (lf 109956800512007) (lf 7969849206241004863510) (lf 46731190542357)) (node (lf 96114251527134608856825886) (lf 1035922479140995116) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 9372062994310682837068) (lf 15504007331) (lf 15504007331)) (node (lf 3440925) (lf 1130534361910591562) (lf 3440925) (lf 3440925))) (node (node (lf 990878240020267148) (lf 900814488306286616) (lf 8560172045895129923620) (lf 990878240020267148)) (node (lf 1026932878649892996) (lf 7114227764) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61030211084363) (lf 1103473177297993736) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539285) (lf 7969741112153366380552) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 9060384792) (lf 909804095509233676) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 8412490002516081475612) (lf 8781695121958818873412) (lf 126455045701766)) (node (lf 15101173961) (lf 15301689444) (lf 15101173961) (lf 15101173961)) (node (lf 2023543) (lf 909811794976522266) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 12483387450) (lf 1044936278552674324) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 900814488306352172) (lf 12819226791) (lf 12819226791)) (node (lf 15101304989) (lf 9371954901322555981888) (lf 15101304989) (lf 15101304989)) (node (lf 17249067257) (lf 134703328297008) (lf 17249067257) (lf 17249067257))) (node (node (lf 86871553228934) (lf 125353386082388) (lf 7969732114849716273178) (lf 86871553228934)) (node (lf 35738356162593) (lf 9371972904725949218860) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 139646433312852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391789) (lf 5682263782215928414216) (lf 3391789) (lf 3391789))) (node (node (lf 14966595743) (lf 126450682724376) (lf 972878685722574886) (lf 14966595743)) (node (lf 48933166964745) (lf 1144039658134208564) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693645) (lf 1130522262853320712) (lf 7315693645) (lf 7315693645)) (node (lf 3490145) (lf 972878683709308936) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 837755301926486044) (lf 828744804740546580) (lf 11074117765)) (node (lf 58827831894059) (lf 10469720092) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544308436063486623812) (lf 8412634134196832010298) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303956300009) (lf 1130514567882424352) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 783713206245867654) (lf 868359) (lf 6125039690877872898070) (lf 783713206245867654)) (node (lf 12550824083) (lf 126455380754476) (lf 12550824083) (lf 12550824083)) (node (lf 139653010940062) (lf 1008916274136957000) (lf 139653010940062) (lf 139653010940062)) (node (lf 3514795) (lf 138001461477438) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 1117015861950873696) (lf 882806692772347936) (lf 50031738724379)) (node (lf 5033730115) (lf 16643981364) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 9150612004428334268512) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244351) (lf 7231799291609604079624) (lf 3244351) (lf 3244351))) (node (node (lf 87046201075363972919787536) (lf 864793387331960856) (lf 972870983906361386) (lf 87046201075363972919787536)) (node (lf 119310502125705) (lf 136351925076026) (lf 119310502125705) (lf 119310502125705)) (node (lf 17047609574) (lf 137998104920076) (lf 17047609574) (lf 17047609574)) (node (lf 3342703) (lf 8560289124092278980616) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1677860873) (lf 1026915279751708683) (lf 828750302298767380) (lf 1677860873)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973385289) (lf 9371981919621785370682) (lf 5973385289) (lf 5973385289)) (node (lf 1007707) (lf 1130525563267301412) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 102263910383674) (lf 7305658333195195957270) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 8412580083304722071596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305049) (lf 1035940071327039564) (lf 15101305049) (lf 15101305049)) (node (lf 3293455) (lf 1130531062570352702) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 774704900767711256) (lf 8560036937906308562980) (lf 18143888236557)) (node (lf 55530505183301) (lf 109957203165236) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032805) (lf 1144050653250650218) (lf 8121032805) (lf 8121032805)) (node (lf 3342663) (lf 7305631303900850290696) (lf 3342663) (lf 3342663))) (node (node (lf 3422871587) (lf 1026930672914726936) (lf 999907975236206640) (lf 3422871587)) (node (lf 58829979639883) (lf 125357748158536) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007735) (lf 134702523645972) (lf 1007735) (lf 1007735)) (node (lf 3539321) (lf 8559955859918876213260) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 85771235328024) (lf 7305631306099873546252) (lf 1335429)) (node (lf 125905692565667) (lf 139646433181720) (lf 1071965575314260038) (lf 125905692565667)) (node (lf 15906480325) (lf 15033172058) (lf 15906480325) (lf 15906480325)) (node (lf 2056403) (lf 1130522263792844822) (lf 2056403) (lf 2056403))) (node (node (lf 42333143932933) (lf 123154362794036) (lf 765693303735009300) (lf 42333143932933)) (node (lf 3288719399) (lf 1116978477548650524) (lf 3288719399) (lf 3288719399)) (node (lf 15034163400) (lf 1116998268757901376) (lf 15034163400) (lf 15034163400)) (node (lf 14093884496544902529086) (lf 1130507971483648042) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83417800140907063963435012) (lf 1035937874518523976) (lf 7969885235038023893014) (lf 83417800140907063963435012)) (node (lf 140200686117051) (lf 1035922479141044268) (lf 140200686117051) (lf 140200686117051)) (node (lf 107598678076773038304280612) (lf 136347495645268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 1130531064717836382) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 1008900880973791256) (lf 8560289139485441769508) (lf 2214846487)) (node (lf 6912794691) (lf 125351037190196) (lf 6912794691) (lf 6912794691)) (node (lf 109412288176133265261609034) (lf 137997836484616) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277145) (lf 765686706665242632) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483101701) (lf 123154362794008) (lf 7453340366678639755276) (lf 2483101701)) (node (lf 2617548809) (lf 900805692213329948) (lf 8781650087062056714310) (lf 2617548809)) (node (lf 15034056904) (lf 136354877866086) (lf 15034056904) (lf 15034056904)) (node (lf 8523800679) (lf 1130525562596212762) (lf 8523800679) (lf 8523800679))) (node (node (lf 385041) (lf 688139) (lf 8191237155624174780436) (lf 385041)) (node (lf 4362477615) (lf 1008900880973856812) (lf 4362477615) (lf 4362477615)) (node (lf 6510338139) (lf 9371981922920320254016) (lf 6510338139) (lf 6510338139)) (node (lf 17249018049) (lf 111058526748720) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619768341) (lf 136348502523988) (lf 891813891624452122) (lf 18143619768341)) (node (lf 1441187619047604256) (lf 1144008871808679980) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616103) (lf 123152416637018) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375413) (lf 666607514862911496) (lf 3375413) (lf 3375413))) (node (node (lf 12819095703) (lf 12482723864) (lf 7305793449980110340134) (lf 12819095703)) (node (lf 57729259970569) (lf 136347495776308) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 1130531058946473992) (lf 15906676909) (lf 15906676909)) (node (lf 3424613) (lf 7453367386077380771848) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 1035913685531148316) (lf 8191029990041315360788) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 136349911810076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308436063486509076) (lf 1116994970223018042) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905775325369) (lf 1103473179177041956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 16644104312) (lf 7969714098252183502870) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 7084387488397454164012) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818520) (lf 1144024264971337800) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227913) (lf 134704671424600) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 1144037459110920203) (lf 1044936279357980704) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1116994970222805044) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 9371981940512506298464) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408193) (lf 8559964864919107715080) (lf 3408193) (lf 3408193))) (node (node (lf 106113677893777) (lf 102261695397912) (lf 107764488110128) (lf 106113677893777)) (node (lf 13490495625) (lf 12885590080) (lf 13490495625) (lf 13490495625)) (node (lf 139654017630382) (lf 1130514566540247052) (lf 139654017630382) (lf 139654017630382)) (node (lf 3457393) (lf 5903624713299868942348) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79174032212100) (lf 1144008872412823596) (lf 7969714097152671875092) (lf 79174032212100)) (node (lf 11068532859376786292772) (lf 9371810766343270563868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8120967257) (lf 7527172407557188288576) (lf 8120967257) (lf 8120967257)) (node (lf 208915397509228) (lf 134701314867238) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 12013707411) (lf 1144016568389681163) (lf 7969759134248457289750) (lf 12013707411)) (node (lf 105015911276699) (lf 7527172396562072010796) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272225) (lf 112157300310092) (lf 15101272225) (lf 15101272225)) (node (lf 3211543) (lf 1103500669115629636) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 900805692213133336) (lf 891802890870849572) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 1144024264971190324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258185) (lf 138001460928574) (lf 7047258185) (lf 7047258185)) (node (lf 3195211) (lf 6272631650169745866760) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 112155823800344) (lf 999917870841004080) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 139651399532616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007715) (lf 1130514567077117972) (lf 1007715) (lf 1007715)) (node (lf 3391869) (lf 6272568601973985820684) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335431) (lf 1105944) (lf 828753600296828940) (lf 1335431)) (node (lf 1026915284114751620) (lf 1144037459110920216) (lf 1044957171689521246) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 16643981402) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 1130491477735243802) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 7113965579) (lf 972858889278455828) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 9371954881531346681884) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007624) (lf 1035933474257322048) (lf 136354476007624) (lf 136354476007624)) (node (lf 141304358953151) (lf 1130522265135022122) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10470203538) (lf 112156226453515) (lf 8560262110191096102934) (lf 10470203538)) (node (lf 140200551866527) (lf 8412724198492798189612) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474425541) (lf 1144037459110920276) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408169) (lf 5682227753418909384712) (lf 3408169) (lf 3408169))) (node (node (lf 4228112411) (lf 1144008871808172056) (lf 891803990382477350) (lf 4228112411)) (node (lf 1035937878814244998) (lf 139646433181748) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 1130507969201946632) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 891787497708060680) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 136348502523928) (lf 8560199054298754662412) (lf 4630618117)) (node (lf 7046750217) (lf 1026906483658752028) (lf 8781695132953935151192) (lf 7046750217)) (node (lf 15034024080) (lf 139654620758136) (lf 15034024080) (lf 15034024080)) (node (lf 16712130791) (lf 1130494776672829472) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 1138778) (lf 8560181044298291658772) (lf 1187975)) (node (lf 4362477585) (lf 1144008871808237612) (lf 4362477585) (lf 4362477585)) (node (lf 8523604059) (lf 8412634141893413404744) (lf 8523604059) (lf 8523604059)) (node (lf 3195139) (lf 134705073340464) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233367) (lf 125351037190155) (lf 8560027928508030550048) (lf 48930482233367)) (node (lf 141300197744801) (lf 13422362676) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777123) (lf 1144039658134208602) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506485) (lf 7969660047360073564168) (lf 3506485) (lf 3506485))) (node (node (lf 1318945) (lf 688152) (lf 7969885243834116915238) (lf 1318945)) (node (lf 12101532535098123517960) (lf 109963645616186) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449960551) (lf 666609718919331852) (lf 7449960551) (lf 7449960551)) (node (lf 3408231) (lf 7969885227341442498568) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 11543085067) (lf 6125012668180596998164) (lf 319495)) (node (lf 102816082649251) (lf 7527109337371195686940) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376022039) (lf 1144016568389943354) (lf 6376022039) (lf 6376022039)) (node (lf 9445854497302812360920) (lf 137999715532836) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 9731940489) (lf 864793392365174842) (lf 6272631657866327261206) (lf 9731940489)) (node (lf 16644571321) (lf 837764095804915756) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457315872) (lf 9371954905720602493000) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195149) (lf 138004280049768) (lf 3195149) (lf 3195149))) (node (node (lf 102815008776339) (lf 1144039658134208523) (lf 8560181050895361425440) (lf 102815008776339)) (node (lf 13624729795) (lf 105559156588596) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1035953265735155812) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 828747002958528520) (lf 3522881) (lf 3522881))) (node (node (lf 1008894837821505680) (lf 105559156588568) (lf 122058139484208) (lf 1008894837821505680)) (node (lf 14564270217) (lf 126456722931776) (lf 14564270217) (lf 14564270217)) (node (lf 202317522370664) (lf 693635714730115092) (lf 202317522370664) (lf 202317522370664)) (node (lf 3359091) (lf 666609713886167052) (lf 3359091) (lf 3359091)))) (node (node (node (lf 109960827576454) (lf 1138740) (lf 738671705970737172) (lf 109960827576454)) (node (lf 11068532859376786243596) (lf 918820091930968092) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8120901657) (lf 900825485704495168) (lf 8120901657) (lf 8120901657)) (node (lf 2105589) (lf 101166210834470) (lf 2105589) (lf 2105589))) (node (node (lf 14161207443) (lf 105562176651328) (lf 999881586956959766) (lf 14161207443)) (node (lf 1126004372998078618) (lf 918828887621337132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859683) (lf 1008918473831350348) (lf 1859683) (lf 1859683)) (node (lf 3424537) (lf 1130514570432561222) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 1026906483658555416) (lf 855785095276511268) (lf 86322065875085)) (node (lf 112713432342661) (lf 1035940071326974004) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835916005) (lf 1130484879457419272) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375437) (lf 7969732104954111623176) (lf 3375437) (lf 3375437))) (node (node (lf 11476983971) (lf 1144026463994478616) (lf 882809992917844030) (lf 11476983971)) (node (lf 112163810721930) (lf 125358016593996) (lf 112163810721930) (lf 112163810721930)) (node (lf 811059) (lf 1130491477466808342) (lf 811059) (lf 811059)) (node (lf 3506557) (lf 6125012663782550487052) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p35146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100c0b58007036e4d8a003c029267e07a400b867b055e4d6c1458067010e0a849b4805d000e4db47138ec11d7203c421684a10b2a0fdc9a981528e131f34384536d848209b49b580771b554dae1508087084e165458c82550e4e1b0437480bb01ba387c2508e52800f397c7108e3d1cde39ac07880dd000d4d1e1579346a6d319ec157935b051619d4339832b26cf00a499f802d037606dc2008e071c0237f470a8e1904da16542508b18a6c738147208e951c4a3a8474e80dd053602140788007885a1284003535b8cea4da2112c67b0cea08949ad808b26c64d9c157828b26d307fc1345367a6c639cc9ad93111d2608dc6dd806326654d96157832aa6c74d6c765804f26224c3c749823b252e36ea9b0c19d02554d7e0bd934ca6bb4c4403b535ba6ae08929acc7f30e094d5e33d8675051a0a4404782ab0ef14d56148877983f209a23b4c7f10ed11b263f986e8800f054c38287090d821b2437487790176001c1f94225844a3b8a9a9c7090f9a1de29a8c71503954c1e33c86750ce64c1a9a7d3210e294d3633a934b811a059298fd31f02de022c6ed533d8cf219d4339932986920c8a112d3371d4a089400d801d00c602fc06480cb25d236ec9a48e3b1caa4c7c9948eca844b4cf49a482251d954d2633a8673035a0cec1934225a66e3a94112826d1ce609bc6ed804f01164cf472a93431b764ca40b5931101594ca602d80dd26520a540439347037606dc0d98f191c3a38ec98d813d01e202ec37386e90d7a1b0438a8705039612dc0a953478cea4d16339832aa687013c9a0c0df00ed4cfe0d992e8a67b089499b8ea501860abc7498ecb04da09bc7398ddb009e08ec03b8dbaa67303cc09653138df61f3438e4efd8e2e21a63f986f2844b089433a867310d20caa112d33d044921a698982af1d263b2c11a821d1ce508964348225018206ec0db81b3035a3c6470e8e3b01e23bf499c533d837606dc0d98f191c3a38ec99dc4a126733c3c96184631e114cde33a932f811e4cba99ac41307f94cce0228076a663201c3e2c7f90f894c8e33a9322a65f0aac1324225a65239549968ee2843b087400b8224a65b19d4339932b86760c8a994c1930cea06540cb8e3b1c3a4c9e0469322a64b134478c5313a62e4c4a991c0fb02d14c863f886e69dfb38ec72a931f2636021433e84a1145a054c0c6818b0e12013405886c908061de41f9834f08323bf298fc16b02da05bc6fd8ddb263b0134056531b8852109498ccf0925863c3a98bc6750ce60324065832aa6274c4498b82af1d263b2c11d93131b754c5e98893131b763b2c11d82411d264c569868e72a6274c1403b53118cea19cc06080c306554c3e03382af261b07dc115530b84763b2a984c06300f91f5e2f086cd8d9a1f5a983c0c306920c9a982c67b0c2a181c024804b0a5d49469288646873b01a41ce5303803200b410d5301809649da97fc63710071a5c368c8030da21fd63fa8676a5fb039403b52e98cea0c96046816886470c940668322a5b74ba43a142038402080c31047ed89624b6a367c6cf0fd94bee0e184daa5f3053c0ba47398ff21ce2976c6270882114231dc63b072a119a26ec67709ba4bb43fb52f789b6189c22087ad0f12114297ac1c706654bce160926ea5e3135c977c78725db1fe43d552eb8cd61a62974c8050e6d4ac616a873b8cee4ac439d464b8c46192a3c4c7e90f114b9e339863d0d4d4b96039847d1ea54b8e3c28799900a1e623c8c8050f214b8633a82ff06020b34131470f8e1e4b7e3f4873aa5bb081c1568262a5b7075c052818ca5b31854304926ca5af0aa413152d58cd61a542ef8803100a1f42969c4d70fce1fa43d652d18d5e1982967c62708de110422752cd802a00ac1c341fb83f607e418152cb85fe0c0c04781f90556098a964c31705fd4b1e03183e300f94b161af83faa58702441af84008ccf1ad433352c1823600a411043038cea0c0a95fc0c109954af695686648e9b1fc43a652bb8ce61acc34552b98f9a1bea09ac1b902694ade2d492b58c4a1474959c6770f6e4ac63f487fa83fb07ec0fe8620a55f01a41cd52ad8c7a1322955c0690cbe18fc1d1449f8cba127a954c06301d24a9e1ef8078a54b03e42255057a186415c22e90bca54706bc26552a18d6e199a94fc63f0cc94a760158122a53703940d581dea533039494bc06300ed079e079811c83c3079c06081e0a52b018c1f0807aa527124c33352918c56199a947c62b0c7a198a946c4ed087d4a2e339867518e54a262c685890c7e198c33c8620a50f018c1ed807a87f702441fd44fb89f613cc34544eb89d6138c3455285887e4a0e06084cca50336ac2508db2a4ff06bc0ee81df0d721394345527581220d6493a527d80d20f041cec357073949ee0d784ed099949e603183cb073949de03180e707ae01e293ac40d07f549ce1e5839aa4e30f2c21f526f8cee0cc43fb87f90ead49b6258868aa4d719bc1f685a524d31294933c6770f32499640287f4a4c70ab413252618cde16941f6859aa4bf188c32485170fca1ed63fc87b4a4bb19bc2d9925b84ee496633b87330fb21ff292bc4ad0d15495633783ed0955494e21a80cea4a31f8c927c80510054936311863508fe192a925c2b1045549262d682bd0bcd491e0ff82a90465491633784b7088a1292921c2bd0b5a09da323c6230c8d) (ReplayFast.packedGroup 6 0x2f844e48e091c523c5c0d993d91db2391a3a1cecf169a35dc9458673187a181c30a86690cf60b1c1778743100a1cdc3f182d305aa08241088c2f0a56157c9f08c3b0cba272409d8eeaa7c318c43244f079c4e08ec6c28f0700614f7e03e8e78a7bb201c3cdc7f90f354f6e1e4843aa7b3307433984bf18791d563348b4d058e0bbc3a188050eaa4f5e16083308fcf1fa43f3528b9c564c8c7054e099c124c8c71447958f2a1ec440647878ff21e1a78bc1371c524dd46f94c718c520b1c16a4c6d88023ba2633c2691d2d318633a928b18ba31c46308c6718da12e42b18f16a7a70cb433a93d317994f5633a8c4727a719cc61e830917c14f460ec83468d3318e425d8698a79f0b1c16953cd9dd2109c77853c9811a19d413382650052033497453bf83524d7a991c1b126454c1e0468675260d4d8e0468675006600d46e88df5260f03d40bf81669dbf03849b146f38de61fcc36a4e639c4a16547194725a77e001c3928e81046a08ec11e8e631b363b7c9a480c101ca4c1a9dfc6730cea0acc9df832aa5034a046c253bf8e4a06b499e53b3885210949d953ab83660caa9c8c2411cb14e2e06f938aa6eb03d499f47258e4a4ccc03e531d8182031498e535da6ba4dd46e0816d1b894dd60b9816f1bc14d766f28e1f02e2371a99bc6750655399e3148e668e4b1c94999c2b3265b19cc2ea412d80ca06dc09645d18ce61742392c03103261c940318f0725d2005497e80310e4a3c1c0c992e901ea0054046867502ca018c33e934103213c1e031819326ba00549c38f07025a2a52783c33b01ca0772733c2c7275d1c960188193265a1c9454a92e90052005410d93c0952b4dd46fe81951bfd1c96018932d032619cc9919333034206542688e528d83095405d86c90e4d1af63f887248063089403e805f05362a5406e86c1279a3c1c04480bb0dce1af436e939100620114024804b26ae4cdc9d082351b92399c202809ea7434efc9d08dcca7231b049aec06326b93c1e36093c91e0e01f2963c049258d3c1e003860d0c2a1574031822501ce01dc03f80130032011402483e126ae3c1c9c8840127554f36339842d08564f2478293cb837613429e4c06301ce0f2c03f46c1844a01f411d86c1084e10ac42c46c1844a01f454a823b01ba017c14d80072792364c04380bb0dd21b0439393cb05360aec0f680870c2a183412a85951b562164961853b0aba4e429e5c1ed010e0a6c135935704aa165499a8daaa79319d404782ab04ca4d5c14093c0a77b3a749618e9a952b01f49de932d15294f1e1fe93a5080600cc04e53c5827204aa9e1c0db01ae35f29d5d3ab1cd54f0611a823b1b194efe13a826f1cb54ef603193bd035a0cec07281dd00ee4e1c00a92e8a77b018c9de80e700ed4ef602493bb846a38f29dbc1b726554de638c86d78fc21b5a999c23b1b094cae0328132952b08ec6c448599b564b0c6d3407d844a0a6c00386750ce64cac999807d00ca06dc996832306560cb406382ab1cea04b49918e231c7e06549da867d0ce600ac07984011bd2062c745816d0b2a216454a80bb09421b9c74786bd099a1c5426981cc80fb001c999932b0ce6380c03e8197034a38fc93d8e8ea66719d40408085010e388c73a81b326f14cae06880db1b22018c999407d800e380c02e8225276a0a6c33a867301761b9c35e8715276e39d403e932b1c7d01f69dd813d026e04fc6c88de91d1a018c023807d079e4a5c74480c127614eee33a867306460cb40e784d309923a3c23184b709763a246a492c32773165474553b78cea023c155826504d24d5c00b801f03f2396412093411b214ed6213842b27673a2c9618e88a667036c06b8d912666372a9d8c67308c6134474753af85a64b6c17753ad900a1d0a783c5370a763c1a9d5c26b04da4cdc74e53a981d213dc0f253a781b6035c99a8d7ca74b024496183fd082637529d1c0dd01b636229bac197033a387a76cc6731c524dd476c53a184da37229bad37526994e7e3f986dea73b4cd46e552658c0619dc93287dea7371b4434c5399a49e1eca9cbc0e3009e02b29cac7f30e4d4e4e0ec8348a72319cc59885c116654e3e0ca816f017602749c6c6e70fe21b729c5c08b008a02b29c4c6750ce631bc2e08c6ca70f19f40228047031d4e16213842b1dfd1b1636293838dd602ea9c0c0bb07321bac9bfc7e10ed94df602f80611d114cd60459334a6f719cc2685379a5d20aac0148268a6ef4d7c722537583b213329b6c42708564dae75c92c31d694c8e0469322a6534b0c7824a2d8ce610b493d8ea0800f08940038a2d26514d9e33a8673035a0caa9a4c04925294c460238076945b4d5c99b82af00ce19f433a867326924c44195822b018a064c0dd81b3002e00b40f481f7031a10049b3936b1c8a389c6e78e5f1d2a3b0475c816f094209cc516536b80ba4dd49b6936b04da09bc6e4536d80ba4db473553758cfa06346e68e5b1c4a390474e8ea104ea05bc2508a2ca6cf06dc062933726ce3812003c2af00ce4c3400353298cf219d43399347035a4ca29b8d37101754dbe9b780baa6e71f8437c53718df21f84375536f8dda4ae40955369810a021c71253638116060c98e532181764c843694007800e4d6e157935380ce08aa003c67b055e022c9ad828b044a005c014802d267e4d1c0608193037606b405880ad0802)) (q (ReplayFast.packedGroup 6 0x542633c0cd018a19d40f481ed18cd4dc633987050fe61c5c71481caa60f04f406c82330326016c38e8e23010a4fec37d87cd0dda4c1c9b880baa7cb510472c5371856e39e2983d3b31d1e06ec9b88e828e3b08cc11d8e27032608ec09e80d900b602149fd86fb0f9a1bb438e823703260334339877903da0a7405d822726da14cc6f2c5d91d95171e11d8e268467064c06680c50cea06cc0da81a90b8e08cc6f28e831d1e38fca1c8e75279209a41358029005a059c200816b1d1602249839371865e39e2983c13d287a50140e493e10e36500c3e68de90dc64c1c04d8dca9bcb033433993d9288a4d8ca1b8de4a6c7021c04180891c7b373471ad3351d3937969ec81a90366064c02d8de51d2e390406c8e3d1c6a02ea71ed3d9019a19cc15385d51d4938d611981a927b2390406c81b31d2e1b9c37587f10fc21c5437c941b065e3a526f2c233035206cc9918193018a016c33a93e526c638d409e8e49288e379414f803301ea02ec0b386e702d61fc436e809b04d609cc9f58e3ca6c74f9411981b30326016c9ff800126c604ac14f9370a7ff4f94a2282330366064c06680c9018a016c33a93ff02ce00a4075812b0df61f3437680bb053e0a841168ef10aa250c29f2c0d327c94ffe0d4806b284e06cca24816b288a05340b281a90326016c05d86e70dda507c3f887cd27fe1c543a8826f049a391475681cb09760c42a24c29f052a3ab2a0fc2330352064c02d86730dce1bac37687f10fc21f3438a86f9025603b4a23941f039612ec61054479b8e4c1c6f253e5829a05940d480cd0ce603646e3933527ca393a9f5c1f727d6086a9ffc0d3288a08cc0d981930192016c04d93ff0dbe0e943f986e90176118c14f82a11dce3bc42a883a0a88b4f6411981a9036a06cc0c9805b1dda394c75080d9010e0a7ca2280bb0dce1bac3f887e10e2a1be4a0d832f1d8151160da80cd0ce6511478692c31e0a10ac2ea8f18a88b03343398423084e3c1478c94438aa21762a20c2411cf150e62e3814d02ca033433994391d161654a1fc5d51d2550f601980351b964c1c6f4543b80b600e41db8074a873171c11992c308c63a22a1bc42d0baa4c6aa1ac2a71d494f962ca93e49cb74f6498a8e5aa8673ba4961943188c63b9a98ac0cd01924c3270dc0cd01924c52119c5c7029a05940d481b503664c8c0c9805b1c0637fc7058e1927b20364a0e8e05010e0a7c05d86eb0fc21db41198e150b2a3874a158e1b048e381a119c0cd0192031402d92c30802384c016834b06b208cc7078533285f0eac1cc542d8a6608b2a15c0cd0ce615142ec45c7a646171ca14c23b1c0d171e0d4806b0b8e509e06c93a31c89171e0d9814d02ca06a40da8193019a016c11d82371d5a3b0472287790b8e1f3437d871b283e508ca0d5425885a4c6aa11c6730cea30841848bc4a843393c9618e4ca83f1c6c37d8193018a016c33a813d025603ac25b816702d6072aa0dc193018a016c33a813d02560724075941aa69f02ec9a781cea83b10942148e152586384aa0dc16b02cd171e14e81ed010e19cc376871d0176089c29985c70bb24c6c78c47a7a7a6311a364c00f01761b2435f46ef8dde094c394c7a70e511de633a8e5f1d2a023c3bc5417a82e38eaa0cc4011cd504d60328134a82f0ba4752541588023ae2a09c06501e6503a3b3c7e10ecd50460fc828c82630194098540f835604ba3b7c7530edd5036079812083cf060c0f3538da71a02eaa05c04f050250260fc821aa80f1ba405d540581b2034c71f93bf1b95500e07780ed1c464c8c70154019d2a0ba475653d9811e391a71ac13927b1385e71a8e16a7ff016c069809b00ea4ff636b86e0a7f703c409553f985d2094a9fbc445096e129a9fac4b71aa14fce2ea8ecaa7e3021c1294e519ca202ea9f7d2e901ea06429f6c2b906714fae046867d0cea0054029804f02ce05a40d48190a7d30c2419853e78cf60a42723c6751c8d4f962ea8e54a7c7201c3a2c7f90e894f8602d80d9032e072409593730e314f660a18dfea75f1974171530580d20d5c1cd528b80a60482372c7290f4e1b92723c1ff055209a2544ce47021a04445444e479412044c4c14e2989a613226fcce190d2638726f0c6490e8719dc3f287f90fed1c863ec872082cb391c46a8c1d0ce630f4714874327a64f5433a928b1bc206a40b281d9184e12e42668df8a5171d0c4e4928b11a24f4c9ea8139260a37f40d58132a60b235460e8673187a19d499181a902ca076461384b9099a3862945d28b0e8619cc61e88d5183a4f4c9ea86751b0a06a40b281d9184e12e42648db2a51738a407288d1139201dc0249305185e2d3460882110222379a723ce470e853c5e00a80450322059a714c7430cea38a404680f502ce05e4723d3d327aa0c147234e518f9a1bb271ace351bfe05246c14e35828204fc6c44e179c2e394409e8dae9c531d0c9e993d5060a19e476c8dfd139238a46c28063008e01dc07283469c5305047148e351c4e091c71c865d05c13c1e06080c926213b6603280f30261391e33c83469c13175470e46cf8d9e1e323aac2411c411d0e33a8bcd0cd21d0c1048e6716991d0e3a186730cea1d5470481b306560aac334867b05162d345688629058e08349d74e099c120abc1598f0727bd382660e8673187a19d419581bb097e38da3aac7430eaa) (q (ReplayFast.packedGroup 6 0x1b49ec807d1d2a0a7c1198e2705d235d49b48193019a016c33486730cea02ec37487f30e0a1c9c3bb822b1d6a4b0c75c835306aa3b2c2ca8c7318ba096412b83f50d22128c0f9c1f503e616cc93243558ce6510a1a9c29f05d2002c006815707e20962115c23300da4f649b4807d1d2a0a7c0c9805b01761bac3f0876d018a08ac76283b106a60e641a5835128290d4e06686730a6614d46f2422b846601f4713806d27b23a541748193019a0324062867b28563b2c1a98e4504563b040dc8e07027a4dc40b5816d02de37b46e7931505164c72115d3d91d2a0ba433986750d26317c2508eb9080200b41154353835606bc138ce0708c63b0203ec0cd0ce61754704823300da4f649b4819300b619a433980071bfe01f4138806d27b2001c6ff8e0904664da40c9805b0ce619e433a835506a602ec22f86eb1c3e39041a387e105d2312c623876d0b2a11921a9c42706a5117e0d7806d06aa117c3499315048239ba22fc23300da4f649b480071bfe064c02d80bb0dda1f343a88271061e117c1208e5a88bf08cc03682e9262a1d521aac06d0482386a138c06d27b2001c6ff8e0904664da40c9805b04e20d5471d8e55282e06ac0d78e1d1e3203c498d80bb0dd21fcc382933b02ad0d5602d823300da382400393d91bfe09c49b4819327a60d542ca835301761bac3f0876d08ca117c70f933d1c6606ac9618dfd08c638b2232c353018a016c34985c508ca06bc72792c3080239341a5835907320eac7254465818a016c78692c308023c141a583591ba90d4ea0d842d06a5117e174823300da4f649b4819300b602ec37687cd0ea20c421aad369032619a47208e251ae628b40d581af0176381475086e90fe61c141aa846327790d5607884a10b26163c0ab82e708ca117c9324353885606bc7004271a7b24da40c986690ce601f69f58e491c5635dc7788e971dda06ac03e8e0b017603c437487f30e0a1c9c3bb94330b2a12841fc83531a9200340ab83550d1e0954175827124c93826160806d0ce603342ea80070cf206fc1a382bb27b208cc33d86751c124c7c71d8ea515ae0a2c0fb806d019a0324115531f80da033406480c5048208ac72d93d5005a07dc2ca94189c1301b41208e089df74e1478484231e1d384e37380ba9c1f4cd47744ad7865e0ba456b4e09a62a39926ffd44905323a5a036c0cd0ce61754036476b9d8a150c75a407d884a10a477492c31dcd01b603e81b700da1c7638e82a5054e3a0a38ece9305463bc2036c76b00fa06ac0db871d019a031433a806d1d2639547788f191bfe3a9413481f9046e39ca6ffc2331c7602140c9805b263602ec37487f30e4e1c1406080c505d207b4129826b263e05440aa800109423c3c1fe8403271e319e99a8dda80db1dac03e81b70e3a08cc0368e8f1dda38dc6338ea105d237fc213842b1c034ca47864dff98ce3a840f682331c6e02140c980c500b602ec37486eb0fe61f84393876d04b2165478692c308023c141a583590a763756a178efa98cf0334062867504d207e411b8e6e80db1dac03e81ab036e064c02d86730cf210b41a3806d1baa021405d86eb0fc21db46338e011c7e3a0c7458e790d2637fa700c0cd047608dc3bc4dff865e12846524dd58466171a036c23300da171e2e38e229b9308dc6e44c67819a031402d867507ce1004016834b06b209a474c8e751bba4ef2036c42d0ed6064c02d808501761bb43e687510dd61f843b686e90fe61ddc39386e70fe21b7403e81ab036e031463392c307fa1004201834b06b24cd46ff8dd300da37540b793c69ba702147428dcb007205bc04e406d810a016c29d839900da0eac9c78dd29bff016c71f8e4d1c96377629d942e98cf021421681930cd219cc33a8dff1d06319c6bb8ee90942165462e82551a920fdc1fc82eb0d1e37726ffc69305d20c426b8c59518b91dae03e81ab037b036406d8e4480fb01f406680c50cea380c0de8e0504d207e411b8e00837b01f406686731c1201f4701829d0e3a3864a0e81bd046637f40428d710326033402d86690ce619d43b58e15094216546a48c5d0d1e1a4c1758e0b26ce37fc06c80bb0dd21fcc393877704aa0fdc1fc8ddd8b660d4c1aa92648ed706f41198dfd010a064c062805b25861004709802b00320d2c1ac853b1c1e00e41d583990ed61db43f987e10d7e1bac00780bb01de03640698ddd1bfe370c0c1811c8e3b01f40dc94291c0506f606680c50cea07a40f682691c0901f603e81bd0e3a4f92a0dc4270856508238ec2330476389c11d8e45046e08ec0d793e1019a1c7417487788e3b19d438e8bc4a80b08ec75653ff819a17529fdc5951d2d4fae0d781bb1c914f960de807d019a08ec75693671c894f8611d8ec0a67b38dc0d78e1ea60f13dc6f4c3c7087d1c763398675097e2f420dec0cd0ce650fc03e8e3f035e3a3c06693671d0608cc71186730cea1a4c0de8e7505d22f420dec0cd018a19d413481f927c901f60de871d037e03343398e79267a175403e474f86ae0e1a0dec71d037e049c11981bd260e04f40c9805b1c463a0c07893fb27d64f8437c8dcb02d605b43f08de90e9e4c749ff8e75053e0c36174830ca807033499653ff85024f929f5c2331c460214983813d01b2064c06680c50cea05bc0e493710e360ba43e68e750dc60994135803301354dc6078808526e2) (ReplayFast.packedGroup 6 0x244a1281a1010a016c05d86e70fe21b740038ead07fe383a362c1a1010a0ba4552809108020d641a5802d053e092c961942500b619cc33d867501761b1437586ed0d261f843e6876d0ea20c3c99a828d15c62a6447a82bd1d692a660338533045d23d602d8399057a0eac75846c5a84a0a7c02d80bb0dce1fc436e8ecb0122319c1ffc26f15322a9a188c07d154a398c03e80a107fe0c440c9809108020d641a58293258650940d0808500b602ec37587e10eda23d472d86c50a761d8a47ace630326016c70d8e831bba3b92188c2930c1a4b0c30a855d284a0684042805b0ce619d417483110176034c9d28c670d2631bc29d939c86230a4c0d086ed0f9a1d4425f831087ff01f455280a11cc60ffc0c982a100fa4b0c048942503420214036805b01761b9c37587f10fc21b7472d933524ea0ff4200840300420d2c0678e8501d214ec6e98e3e8ec74f7c74043ff9cc6183403e92c30c2a157405086730cea0ba447a86931b910e6e6e18400814301b4339867501420e6c9ec93651d2d0e6e0508f1507360aaca028e8287373c5403e80910cea0e6a0c9c2251de1028603e80911cc650940d0808500b619ec0c9829307fa1004201802d00320d2c1ac80a127b2382474c8e9500720eac06d8e350176024c373828d0fe21b743b1809f06ee4e84288821e814301f40488193080200b4149867507fe099c0508aa5a66a4c1a050c26b1cc6183403e92c30c2a1574a1281a10ce619d447a8693266a3724042805b01761b9c3f886dd01220ff4201814f0142372c11d8dce91eb4c2c74943ff9cc63a946ea80d31c69064e03e80911cc650940d0808500b623d41ff806727b2382411580bb24ea3a640c984008463019c11848f5812201b433a80d101a638d4134801f019d0ffe73183050e3a183403e92c30c2a157404894250342021402d86730cea02ec37387f10dba23d43498dd504ca09a401681f907fe2a940a78dc998e616fc6374aa78066027a552c40304d6016c05d86e70fe21b7430686150aba19cc0508dc901562a9c2df8aa49b9337246e54dd58d26398ca12808503420c1438e805b01761b9c3f886dd0c1a01f496186150aba024433986751c1239d429d8c6f029e38d40198a99013923d604880850cea3a94132826904d600b40fc83ff1ce6100c2098037013e376a03ec4a100fa4c6c73184a11e1e1a4c47a8e9d05d219cc33a8bd091eb01f42508eb9018e391c705407d9cc61284787806d0ce619d403e88f51bf123e606d8eb891eb3a74339867505d21a4c47c88f51baa033a03ec4a100f94c6e77482af1c9501f633a807c9cc7398c99682b126333b0498ac23b1d1d398e99682b10526031c25081a1010a398c96183fd266a1034200834b260e19cc2e785331cb61b1602d84290d8a3a12983c0db01a6373a742c05b0eda0e641d58e8504763ac278ace951dd708ec73a4e638562392a72dce8904763ad2725ceb91c1708ec7454df986563ba24ebc675011e09a400f89d69bab3ae474e83050cf219ec33a80e901c6393c1a38dd7051a37161378ad693af19ec33a808f04ca09a406781f913ad01f60478e4700f9370e01080ce98b30acc2ea49d781c60a423aac67507e3023c156839b84d200b420042338ce606f615685d480fb09a474581f9046e39aa036c673019a08cc03e80d300da371499a85d50ea901b603e80d3019a19d40de81ad035e0fc49d289d7265a01b41cd8eed1e1a3c641748d70873701b44eb807d01a60fc49d281bd035a19cc33a839b18ba317c62c86931bf1316633989d70cea0e6c62f80cd265a06f40d58e1d08b612ec78a84f718b10e6e03681bd035a06ac1748e0b0736116c775439b837a06b41f8806d05d23754773406d819a01b41f8932d13ae06f40d781ad03564f6406486731d2e3a6c7028ea11d4a1a4c22d8e9f078e335c1cd83a106ae152c74c83b71d45275e03e80d307e24e940de81af0356370c4eb8f0d1c96116c7854e4b87e206f403e80d3274a275c6ea8efe93af0fc40de81af019a01b403e80d3265a392c9ec8e09035a386c17481ab1b8619d425085951e0a3754788814113ad3756060930694bb13dc21f43f1837a06bc0d681ab00fa034c03693d90ce619d4a018e6307e237541748c5d18be39bc2ca869314ba396c70c4e6f9e32118c70e4dd59baa3bb2731d403037a06bc0d581ad00fa034c06d806d27b238d46e18e0f05d2396c52e84a11d81396e2318e4da66a376252ecf0f1e1a1a4c52e4e0f9dda37442508e0e9b87396c99a8dc29c6b3a846e684a11c6906f60de807c9c3f393470f8efa86a70d4c1fc46f187360e9403a42598de202ea0f9c2e90cd219cc33a85950942128c1a98c7304ae09641fa8d790d2207ca72dce1909423852725cf1909424c626f2c22b1bc9387e0b793a49c373b9c77692c309423ba2704d3bd09423a826fcc5951dd1379674b82a11de137562318e0a9aef4da433986751aee317c0ab80f11bf135de17483f09533100c1fe4a5d8ce619d462f84a1145b118c70a475580da4f64119868f82ca398c71d43f98b2a0fe2232c2e724c9117e339869309422a621f8ce0506ab118c750422b853e50d20c9c6eb0fc21db41a5802d00b60eaca16839880fb01b4066807d03263ab40db81bb000e381c760835508c63ad20c9c07d019a19cc0c9936d27e507d60b78a5c8327)))) (q (q (ReplayFast.packedGroup 6 0x34c03844c580161a3a03ec05b00f90ff60d18e1d1c2a04ce2ca8e0480fb38749e28dfa80e339549af8dda80df1da4369400d8346069c70c93231c6d002e036807d0016034406d800d260e022c99a88f90266089400387791cf23ad458b8e950b2a01c411f806f19a504ce1598c66801b002c06d80d900fa00340998aa51cc63b020fac7dd0ec21d7c19c413380fa002c06d800d01b24c1c5528ead1d963a540458ec11c8e1a4c73c8e8d1d6a002c06d807d0ce601c411f8cd700df0f24762400d8016036c036800d1d5a0ba4005807d0cea01bc4e9400b801604cc0fa8225000e055411d93b483eb4ccc099c00b00fa19cc33c8675026607d4a12815507fa0ba462e8c5f0b923c6493d83471caa0ffe1978c4287fb002c0fa9425279a064c77692c308560ff20fac8f500da4dec1ff931503e90ffe00581f504764eca1fcc26f15b507d67568133001601b40fa936b084a3bd21fbd42317b107d6005842308523ae40fa8ec08267002c0368133284a0554188842b084e4dec7004353865e2f62188cea5011e391c72d4155a6da3b2a099c00b04663a5c09993bd084a0284750413388520c443b68ea0801b3a5415689d680170d4c005800d000e1d8a006c67300160acc036933680170d4c03e808500da016c6e184c527b237fc05d86e90fe61c1439387770f4a04cc1ff815503263b9c9618ee9128616541fc83f700160034201815304aa05ac135826f1ba2038c05941559bfe370c042867505d223a40ab8155001203bc0b5825304d609bc1368d771c9a35c21ffc1330f4a370c042805b06a613149ec8dff01761ba43f987770dce1fc436e807d0d8a064c70d8ee901224cd41ff8dd08d8b04cc3d28dc3010a016c1a984c527b237fc05d86e90fe61ddc393870500fa01b4339867505d223a40ab8155001203bc0b5825304d609bc1368d771c9a1b126bbcdfb1bb639cc0298df882671e941a984c527b23a940998e9b18b6176c7514c5b80ce0f242a583a0826713149ec8e970f4a370c042805b06a637fc05d86e90fe61c14033807d029a01b4339867928462f641a3927b026635da3d2c8f5098b370c1a9808500b6316c38e80bb0dd21fcc38287271b921314742807d0e3a370c042867505d231740ab800904a609bc9d2823b27723a4a262c3531d0a37246e1808500b6316c38e80bb0dda1f343d2807d00da3bac7498e891cea028474789d70d263c0c2624df981c602b26e4c60d18b618541c8855d00fa19cc6e4807d18b6183430a83910aba19cc7758e93014237e47474eeb84760d4a62dcdc318b539663398ef09b87067c0ca8dc314f5316e62d944906a601f4042805b0cea02ec37487f30e0a1c9c11d8e8305d223a40ab8155001205ac129826b04de09b46e593971cb1316e1a982331dd5239e201843a86a701f4036835311ce3b2c0038e790ef23ad49b58b171d2a165411f8ec50792334c0398a12962f0aac4eb4779800e39e476586150c1a19ec33a83910a7615746a08c5b046e1de41258595049a3ae458b933505191de674a82ab0ef1239e999835380fa021402d8ead033e3bec76582a701761ba437687f30f9a1c1439387770f4a239c75a936b26164f641a98e94a6173ab4765819f00fa01b40508ec11cc61a4c74a84c513ae3c0e26980c30ce6352430a860d087e16fc1e485551a89239e756819f1df601f478193d911cd3c0e0508e8c9df73ab40cf823311cf239c74a4ef985d22f123b1c23b0ec53bd69bd8ec09de31dac2e74e8d8722183430a855d0ce63ab473c8ecb1d821a4c29d8d449d0b08ec74148e7810a016ca2480bb0dd21fcc382824b00fa01b433a940111ce055c07580f1025e381a731cead1c9a3b2a72dc23b1d253936339867505d21a4c62f4e3585ce387e2c9858f24c935c633984d10cea3c147508f1925860ba46b88f0c8d8b134403e80851e323a843628f0d1c370d441fc4e0f80aa047253dc19f03423bb24a1c08f27f6250a1fec67300da133403e814d0cfa3bec04883fd266a49d493d84e7085e063477a8e1f1e060ed453d4e0982de117a6fcc6931a8a11641ca85351d1a335c1ee8e909bbb1fcc3bb4dd581220ff26e9c5c11a6d372674181930a7635142e08d409b8719cc93d8e4898e719cc93d4c6f81221002633d317019d310633986752712170c6394ad98b2a2f32552c67324f639120fac09108020d64339806d099a0ff4174824b060a19e433d8675266a49ec273842f051a0d1c0fa8aa515b20af46204aa5875e0eac77c41f58cfa05340c686751d62373c72283ab03e92a661978c4691eb19cc47a476b847608fc3b548f5856217523b6c09108020d64339806d099a0ff41f38305029a19f433c93bd1d320eac99a927b085e37340c68e41068e05bc74a832f14d101f6050807c8623108c1198e9c83e70a641518e78814319cc03684d080fb398c03e80a103e61b1477693e106211b163b68085033e1b123b6c0d31c991b1678c82a125863c14215809100b602ec37387f10dba3b0499a83ff1bb107ce03e80a11d4202447239318814301f405080db1d810286731807d1e1a028477681f30623001c74741f380fa4f82050ce6300fa3c64213808500b6067c15380bb0dd21fcc38287270eee02849ec81f31d41028698c807d9cc601f405083110d8a1db406980071c1d1db60508e6300fa0c4436281930542) (ReplayFast.packedGroup 6 0xc342ca85930b1e35cc5de8be50c721192186c19f061a3a921ffc6750ec650043d343538cf20d1c1ff83530ed5073633a8c43188e12842ca8f18814319e41a3807103e619cc3b48e8b1d72393c02f832f01ba02840058dab00c6393c787819f010a19f43398675284a1a4c05d8ca518961b9c0a787f114ee1c549c3818d039a037c26a92a71e151da63bb877926f60d4a173c5930b1e2ef41738be480f3134c06f804500c607340b580af085e01e222fc2351ce50d4e33c834700e2117c3d2886106a61da474748618cf20d1c3b48e5286a7037c0228679068e19cc197835310c232842e08ca490c319e41a38769065e018c12984a31af2185430686690ce619d42ae8f050a76311465b8cb50c7238d21a9cf1909420d4a3d2c00b0ce636ec6c492811b660cbc262c6931949117e33c83470cfa063437780cb01861e9433e818d098a3954729845f26224d723d2c6690ce619d419787a50ed235e46ec807d82de29b452d8a7700fa29ca3d2cf191bb612840b78a6c898b002c6dd8d89098a36ca3bcc679068e19cc3b484d11d811bbe047867b0cea4d5413246eb801619d46dd8d931b1216541748a9880e319ec038808f055a19d4132826903f20a4400f80170dd64d0433a82ad011e09a40fc84c08dd7002c9a08d968d8b08d473544c180164f046c840718ce64ffc03843f989820fe43d244c18cf60a340058d931d2a3a8425086c51591094e1e5807a80e307cc0cf8085001601c46d58e8b1d3a017c0f682e90dd61be474e8eb90ce619ec33a828d1bae09bc06b8adb04a62b8c39387f30dd202ec260927b1e191bae74e82e91d7219cc33c83471c9e0cbc2688675188619cc62584bf1e1901c6339877724f61de43d283f90df219cc93d807087f30ba40f9819f010a19ec33a828d07f21bac13780d715b6218456f84a107de3a3c05d81ed0ddd0fe6005867525020fe46be47a585d219cc93d800b0cf619d46cb8ec109421a441458e5f15b609cc6e780451dbe49dc9548ded1d623af42268c528ef3002c6c980630ce649ec75080e90ef2077c27b8e9f08b611647028e9b025e00ac9394779a70e4a623bbc67309a20ffa3b6c19f010a3a546e68e4102de035c19781cd14e629b438d83ef1ca11c1637680ba87ff19e41a383ff00c60034382476b9d821da625083f68e0b19f433d8675051a063438282e90ed21dac2508e531b8a37623b5c67518862b6c197826f1b8d1da633a8e451b9e3b040b784a114c11c1674a8dcd1c823a840b7832f094229b21ffc00b0cea364c6cb8d8925020ba41ff46f9808a4a62378c04500c64d02375c67b051a19d46e78dd909422b6c362d3a10d23012494c45c78b2a1e9a0aac00b0ce636ec94081551b6513167048d7c880319d45e68bc507da2f021fec2e915b10b9e173869124c90d56339867514b2291c1848a488623005c03b4271a71a027a115c04500f505563498c2080fb0b9c25186911c3d01c600586751b3e4a0477c406d8b2a3102006c0452681002e006800b00da4d1a005c07d001a01b4339867526ca002c0b2800d00e20aac1598763044a3c542ca8e0a80e319d40369345001b002c0368675001a38ac0468169005631b4005800d1c5619d4046806d02d20074014816500e23a0c9ec8e970b2a492c0c94071a80a0036006815500ce4b0c048800b00da19d4362809100da19d41158071001601b43398dfd08c6134471b422b80da31bc015812e82ab003403ec09100da19d42e3807182d200ac200400d80160594382800d27b2131499183fd0e0a00349ec84c50cea0234036816901ea00ac3b69323045609c402d867300e23bfc70a8df71d3a00d409c808700fa02eca1280a189a23c3203ec06700b61b9c3f886d30de101c6382800d27b2131433a808d00da05a407a802b0eda4c8c00581650ec608ac138805b0ce6022403880bb084a109c9924071801605949ec813300ce016c37387f10da601c42ca8e9b1bd600d409c86f080e31b9c3f886d300ce016c6fd8f09006a04e403a8247074a3c6c2a5839e801b002c0368673001a09c40388e0b26d501c6382871d0b8e01c4125807d02aa109c188407da79209ac0448675011a01b40b480f501d64d340b5876d2646016c05d86e70dd61fc43f086dd0df201f411d943d0136372c140939080fb016c70393c51bd901c603e80a100e109c6382827127b202841aa45c9865e07221aac4c52646002c0b285c902660d542ca8e6e826704cc70e47639d723a542ca8eca84e301b433984d10b8e4c8c03687690b8e4c8c11d82708e0b23d43828763011a01b433a8169003a00ac3b58e791d120e8c2a182471d211dae3828763011a01b433a8169003a00ac11d8eb50ed60e8a3b1c00b1cb2388a382c8f50e0a1ddc3b6932d055a1d8c7254777801601b4339800d89a200323b6c06d01b2036c9bb93068ec70d44211808903e601b4991805b01761ba43f986bf1e2a1d8c3b4d3b11c051d8e33a808d00da05a407a80eb00b607b40078035047637b2382c8f50b8f002c2e346fba89237fc74a46c5880238b4015816880fb19d4046806d02d203d407593230016059402d8089084e16546f58e05027204ac37d87cd0dda02ec06c80d31c824d7c6e640718016003433a808d00da05a407a80eb2646016c7528f1900fa021ca1286fb0f9a1bb403880ba8b9328b4786407181b2)) (q (ReplayFast.packedGroup 6 0x1a4939473381ce49c2393c0e9251902d604580b48163022c058452b8c5a14aa117c067045d08b6033822c84d3023c1344261811e0982131c08f04c51ab633986ac8d5719cc35546a78ce61a9a17fc67505fd1a9633986a48d5319cc354465f8c56197a03fc06300fd02be04580ae815b022c05640b3811602ca097c065025d14a631685288a6318b4298452d8c5a14b2297c62d0a5d01ee031807a8cc318ac33046658c561992331c62b0cc50c0633a830085fb19d417e4163811a058a0b0c08d02c1059e0468166873f01a41cf43a180d20e82381c00b10b11be61af92ae8ddb039c9a446eb80ce491a374c00b1b751b9e0058db28dbf002c6d746c5801636aa347c00b1b4d19a60058da28c0f002c6cb45d18016364a2e3c00b1b21164e0058d8c8b1f002c6c444c58016360a251c00b1afd11960058d7c88bf002c6c244018016367a1ffc00b1b6d0ff6358868a87f30acc06743a38b6a1a2a1aac06526710d4e39e83118fb21cca186c41d09f50b9e0d5932a84cf0194a0742538b720a2a115c4ed254505a627b81e082cb060c026812480fb01a41d14079835e133a03bc7530ef901b63f88702801b01e476a800d00f23b3a006c00d029a01e40b28679068601dc03e81a926be19f433d806d2602108203bc00d00f201dc05040bb8106035c13a803d013501e6006808d001619d403c81a902d2007400a92fd1b56367c03ec08903524d340bc816b26be4c8c00586731b2e360c9e18d7d1afe0a6402e81a3007601f404d86df0fe61ba405d842524f636ca03ec00b04d609bc9e48d9280f319e41a382da80ef08ac03e80630cfa01dc9a080c100f108ae07a8f0725d104ce0768137025501b603683f68143002c6cd407d808e023433e86751e2d01e60c8934c80db0fb40508bd4801b00349ec806d0d1e0ac4033930d1c4e0ac471085d10486151471c407180ce4c32036c071001a01b4756800b1b3e03949ec8e971dd2019c33e867b0d2201dc732828b008e01149c3804b04da37d46e8807d1dc901c6099806d001a019c038822b04a623d403c8ee284a70394303860d0cf201fc03b938703c20b8c24983e10cbd08ae036807101ca00340338679068601fc03b80170456019c30386150c1a19e4170822f0b06197c1e78552845701c4006806700da039403b8017249501c6036800d27b223d403841f383ee064a038c00b0ce636ec93d807083270ac49a9413380da00349ec80670016364c0728e9d1d2a19f433d869100ee0a2c0238045270e012c6f58dcd27423a6403ec42102e21014514407982663b52036c00d27b2019c005867b00da367c7748ead1d2e23d40c9859501ce01e403d8047009201149c3828b27424d74518407983263ab40058d9f07c2099a036c679068e00349ec86730cea01b475c8e4f1d3a0cbc1748c4b188e23d42e08f0e80db19e41a3800d00ce07cc18680e700f20ba41738253001a19e41a381f3061a01e417482e700da022c0f982e905ce039c9ec80670c0e185430686730cf649dc03d83e107be154c294807d039a0a2c058842f099107360fb822080fb183433c86070cbe0ba433e81cd09fa31843b18595065e3952036d3d90cf60a3417480e700ce181c30a860d24ee01ec1f085530a5201f4036867b051a19d47658e5527422b5a03ec1f7043d01e60738679068e4f6437d80671d2a3a94720832f00f20f2c1158e411ae619f433486730cea063403e8dcc80f34f6474a8e41065e0c4475080dd084e067c9b486731d36018405d86e70fe21c541a9808b00f213221a9ce951c82018419783111d4219f4339818d1c521db2188c67309421312186c8f500190b9e33e867b0cea011c022938700964d742108a6114ca0fb452f41f3a7b2002c6cb88f50dd505560479262801b00347118e27001636140738235047a38849a48e38801b00340aa8e831d5a002c6cf8691046a39920aac00d1dd20214724819502aa4f341738ead1c920374741805f052e02ec37487f30e4e064c0058d9f00c6039c1f0830d00f63a5c00981f2861b0a5c0058d9f00c607b42ca825504da09bc73293431ba10b9e0c98ead04cf176c77741f381ce018c33d867507c24d2403d8017008a0a4413341559d0607cc0aa4265855a1762119c063009201ea0f9c67327fe4dea0aac679068e3bb425082331d5a0b0474b800b1b3e039c756867b0cea310c650824d15d60a2c11e93491ddd028633984010612301a006c0a118e60032099c67505d2171a038c00b1b264a047268db2801b0284005800d1b563a2c75c86910d8900360508071001604cc0f98d9100c600340aa41f383e6055437c940b27810556047867b0cea1bbc06580c302aa1a44148831104cd07ce047800b0cea365c072869103e6005c02293e704cd07ce00592971b2d04ce03880a102661be40aa413387f2028603886730cf20d1c0508eb91e1e393c197830d27a9028605080cd018a19e41a380710cea0d4c25a81b902660994377828103e638fc9dd8e4483e707cc19782e727aa19cc186c5c117c90b9e22f8e9283e70fdc25186730cea35d476581f327a649ac17385c117a10b9e1fb8673029e0c241aa80ab180d07ce1fb84a30cd219cc33a82e727a904ce33c834703e619d41ff81331c820ff472a413387ee128c0cf80850cd219cc33a832f01ba4f541f7813300ba02ec37687cd0ea2) (q (ReplayFast.packedGroup 6 0xcc03a93fd0fe53bb636687de9c3338643654eeb9c92113a774c17120313b9e02880b09dcb19ac2d385c525fd3b8e2d3824d0fea4eb41764205840a081c3104ed583ee08b2767c4cf1d97030421e4ec5811210943ba4ec1848e46ca75ec1b305f2058275cc6370d2d3ad62d48e6a9d63110c2534ead8a06146a625c05718953a9615e926e9d471b343f54d839b063a8c09c81472242165487b4ea39d460504825859520b53a8e84c8595218d3a867f581411fa53a7e9ee84a69d3b0b6c3314e9b89420fca372c26f01361b949f84e998aa208b21fac59507e903c60ce80f102a13a5e3d787fa95af010456b4e95811e0aac06746f3876a113403a86f302313a4e08083248d7f1afc36a4e9180ae149411041eb83d609cc9f84e8f8a5e16d42db80b49d1b0a540f5826d04a93a2e0d880fb025d3a262cc8e85860a092c17e4e838f4220343cf87c90b82165c2f886949cf34b7c3ac4e75896202ac0c84e738af615cc5d64e6f8ad617826edc3051bb539ae28085169ccf110423684509ccb1ebc40641258d6e1a2a08fc125002a047a731c5c10d2d397e15583289cb7189c3ef4e5981c610f272ac5151ca71edc3e34e5185ae17fc28d438f8c521f7a1c2c38500320e3a727c7df0d9a179a726c0e30161392e32f860f0a5539263c687fa9c8f12e426d4e458b4637b2720c7870f6a14542fe844e9c7f11043c3844e9c5716847154e3986120bc26fac5ab1be938de2d387f50f86166a71ac7df0f9216723a3c74725be31c2715c5c10b3538a63e1877e9c4f1e1c25d8e218f56135a70fc50b005d387625c84a89c3702140448dd108861e7470cc78908a13856318864a9c270aac1934e0b8b561022704c50b0a1200ba703c2bd04f5381608981769c0711c46f54e018f921f7a2f7c6770bde192a6ffc7f5058e4eb41794dfd8e86191a6fdc7810f3d37e616382f29bef07e41314df58112020c2044ded8112021c6ec4deb8e86192a6edc1bf06893766281859c9ba3110c2554dcf85560be49d54dcb8112109c3ba4dc9802a086a3f6c4b10fda033c045818c9b8f0d5c1e192ae9b8b01440574dbb80a608826dbc1af1b6703a40674daf82e6026a6d5c62d0441369e06b8405007e09c26d1c4af032101be01c83ab073201bc03a4d9f9b3647b41da91e49b370eac1d791e69b2f0114057426781f6099a6c9c1b101f605826c8c5b90841363602592869b1301340904d8587be01fa474c3dd11d1153e2a6854f0c41360e6c18139028e446a6c1d053028243021b0c36306c218826bfc4f7086d35f622184a49af313b40f24d7780a6048c3f04d75a7fa02726b9c3cb00f535c6150938298e706ec190449f89ee127a18ac315019d31b60dd83f898cf06dc03283f898c304bc01592ae98bf072c04e939f0e2d312e1ad838a988f1bd43704c4580520482523c6d70dea291c03a4c41858e0bb25eac3d926112f4606180c106412f060739294977b00b41104227a626089a186c0e106192c5e143868a95c70cf434541178fe2045a56fc77526a12b6e15985d695b3139c21f4ad7889a0462553c1fb043529965328320954b007c10d4a998b560d72539c049252d299615986a494c316a43d84a5f86fa16d496c852894b714941c54a598f321292091c0290245292607184190161291e237811886bb19dc3af833286b70d741ad862094630acc3508328945b1abc9474a298da21a524ebc0e513a7011c94b49438ff623e63d784d691eb101c3c187fa91d319742c5430d887e0c3421d486180324a72138c08304e12166335939a900b03549c74801810e4fe23ffc62b25551ff631592bc8ff3014c96047f78cea4b2a099c19702651fce0418aa68fe319c473347e980164a023f0c05304351f6633a92c88f9f18ac949407580b601d22cdc66d0b351676336859c8b3319b42cc45978cda165a254c66f0951129633784a48a33189428c451b8c4a146a0a8c08502a1027e041809e84ab021c12a4153810a054a0abc08502ad0e6603083988137020c04d43f581120fd2113c05f044d04ae02e812a87e702241f9409d8106027216bc62905ad0b5631482d485b318a416c44538c4e114a22bc62708ad1156313845488a3189c22842d38c520b4a324c6230c911a56335869485db19c417644ab8cde12aa253c66f094d0bce33882f285e319c417842ef8ce20bba326c6230c99113e313844e8d2f19ac34b469b8cd61a6a12bc08704ad1476312851c8a2b189428a45178c4a145a3e6c06526211e4e3f487928dff1fa437f47b78fd21eda3d8c7f90fed1cbe3fc872e8d871f8436146f58fc21bd23bac7f11c251d863f887748ebf1d843af474b8ec21d2a3a0c7610e811cd63b087348e471d8439147138ec21c4a380c7610e011ebe3d887ae8f431ec43d0478d8f621e323c1c7b10f051c463d887108f931f643e447c18fb21f023c0c7d90f011dce3ec87728f731f643dc4603900a180a3e1c8050f851d4e3a987ce8f2f1f343cb471b8f9a1c6a35fc7f30d7d1d963f987648cef200433b47fb8ffe19da3fbc7f70ced1f7e3fe86768d971fec33b46038fbe180a007c6cb001d1b1e363800e8d871b0c00746bf8d7e003a3d3c0f100ba4d823d2c05302351df631493ce8ef319bc9fb46998cd61a623bbc08f25b91db604792d68ed718ac96846678c56199a3b4c62b253d1d8e31592a08ea3) (ReplayFast.packedGroup 6 0x43a247dc2c111f54da69b4847511814da69bb8011003e0884034806526d208dc11d917708ba43829bbc58511654da60318011003e08849b48f7926e30b04458536990f608444635361a6aa4d1426c93650d5e197c0318011003e45342c2822126d24d849b6c235046e3e829b5ceb511f3418416947db91f21f6a9b4c011003e08849b3c06700c645b68b68f8ea6c3018c7bf823b26c14d9606484cea6c3004400f9351044245e29aecf3302763d1a9a6c23b028e41fa489cf4b02763cda40dd355268a136403380630022007c35b865f1226206c7c79351044245b68b6824123414d26033806500c64d247a4814720914d260338063028204ec79a483b80ce0194031934c903701a403380650022007c41b858504424d2440d883b0422437422e916aa69b3dd40a090dc92274d349ae4837906e11e423e8912906f20dc23a882aa68b03249a2535d8d6e4d5426c80c9017e018c008801f26ba133c31e865f1f4208d47bf82210b0a10fa9aed35509b24d729afc23b21f94d768a686b701924d749a2865ea6bb004400f8585044208ec11b9178a6ab13640338011003e3d549a691c7047e08dc91d919504424d462c2914ca69b207c9a4c47911813d56034806500c63f247aa845d1f814d1e03280692432484c22e9108a68b18f426753439f5e04fc7a65237a46a48dc79c806500c64d0609b8f4ca46f019491a80631ed548d691a813d0286413a91ad06f0272434a8e5c01d0022048226cc4d92299455609e9154a3933ec488481392159136606484d9099e0f748e4934111914726065806900ce14cc2eb91c1a46a47248e08535239548d69a192350a6e48da9a1c5390a764902910d2130a7648829a0c0cb00d2019c31f933d8baa156a99dd32d25d54ce62e18694a65b23e4406480f86621d7c407531d846a3e8a471c011003e16d42dc82229103071c4584851a6360e2a26cd14d265a197423583d309b121167b3823d1ed1206611f824722811366357863d01920b6c40c84d9062e238a40cc8c10d5e06fc40c8823862e0d1a40cc81909ae1eac39c887b0efa22aa40cc01d002204841048823108a206440d484590f6044498e48238412019c0318881046e08e47a144df908a214226cc2db003a0044090933910461364446892b263a1df439f87af09bd4c76104820d0422219c98e892ea6731abc31e80c926720cec471c4cb0d51220684a907b0486422a26cc82309b2225c088883689b313643d5873910f604443be8209103308341088819263a20ea411c8e311020444411533980ce018c83c9069047e3cc299bd0a31e6e08fc84553319e1e31c2996c63d0ed60f7424b483d907a0e54415532980ce018c7c49325a33a09048b4531f847608dc8b9531d8b6e14c298dc06900ce4c662838558a62f08ec8ec53158022007c1105311a54e38823d4c4d70f221ea28a6c0bf087d451e0888e6697ab005c9a94801808a4c42385c04b17a91b968a6823b228d080e14d80d72705000e101935280030ba4137800302a2000400486e480071c2c38487290dc62004001809a82af12840ab46e5852a1b921b3c3670c414c4e02a838ca623037c03d42c3811216540f682bb04aa4e541619406a61b1f7c3e48596a6171f243cf5307a60e4c2c4bf811115094c2e086811314094c1e4d68a3f021e2e2a428c813105e044c40d4845a60e21140888850a60f043c086888ca107420c842845d208d4bfe3f287b50a294bf633a868aa5bb190435252d98c66191a96bc6b90d15394603e83e48a37011c984445386e2394422985fd0c02146c83082d49ca31e2c3c787b90e823942968c5ff05ad4b2e1b892c98a06145278bc5f30bea3c5a960c68127a14ad62d084b9256a17f42f9859726621a5295ec67315b6089295ac4b90b423a0c94f52ab8b52084416b873d0e7e1ee43c685170bfa1142953c5a9090215c41b88e408817189420592b50f6209d43e985e6a5431a240c6818b009a02c2925c5072495102e3ef878108154a7e25c84a4a53b16fc2828596a52b16e4055828ca5270de41c0802ea51f014405a505b8c52416a946cf8923520eac8d55287a33646b42ca91b4a5031edc3ea52778c7e49ce35b8660a4e31b2c96f82d2a4c7043c78c524b8b0214a2923c20f0a39479e06391e5804a4d4a893ce9709b544863c6844ea237022c0118013011a43de090818e9fc341bc831816f1fc1431e16a90c18e821fbc32550998116023c14682890b6e3c12835c51720c31ee439e489181160234448505b8e761df2809c5030a2d3c1e0478f07202605bc0b8906aa0273c1c045808f1fba05b480950538c461d0c825c57b0c91224625781d9031920864488f0d03b2208280cc3ed0b2d3c6e2b98516918b0fb425248bf890a22be2218450904322bc410887f118a0b1c78d82d50e7e1e3445c848508a2110c45f4f1b822222e2448c81d115e208443f88b9058e20c616a873f0f1a3c6240ecf1b1122207408988309123043c08688909e37205c424811110a53c66220847308a13c5e2288f1585aa3c3e3a0878e9e1b022c0118013011a04840c44f0b8026009410d4f098fbe1b342ef47d78fae1f7a783c08b011e0234800912702e64182782c013004a0882781ce010b313bfe3ef8efb8d9a178a77cc6710f613b8e3388ee29deb16ac3fd46bf86a21afa778c2c725613bbe25c84a68fe7))))) (q (q (q (ReplayFast.packedGroup 6 0x21460f88137107b0a5c40983bd074a0084008903b0cae214441e503b874a126c14b500b807620da780c5a90a393a5e74b84e09def139c2654ef3887e384627793ce9b37086c297481188c647a21c9c44b0c410a5e14b83bd07560ebc0338811077a296c14b846307260e941d783ab1dee002c85e84ea91ff05cc0b6900a9023366c8dc4393877a0ebc03391c7047647da14bc29708ba0ef214bc3bd072623fc03181f11c223dc4408819700c603b402c829726de03747d0429780ce018c7c782971f4138461de83a5017e384421f475d8f5e1d72708c0631c2123fe03183bd03e20e9406480bf026e3dc447f81e51c2313b4523c4631f9123fe523914c90270e9405f843f00c601944098f4d077a11747d7846309ce3ec2409c3bd0756019c40991a90476475a409c81322564ca2436c40d0875204e1de83b100ce127e8d9823b23c10ef647f806500d20ef48828813074a48448a684ed08b6484a1dec3bd00d2127c47f886d23da0ee48f8806900ce467c11b912b22ed21b647f849f077a01a4033886d1c220ee4743c23b2385240e206838691ff0e94871881290db44ac481486784ea026a24fc813077a01a41d2849f21c63c0224fc3bd03e2204c03483a5019602fc00f90e31b3e296c24f922d087616d42dc8263148e23fc436886706e211bc91548ff80d223fc23791d12075291e0ec84de893f296c279806900c61a3c24f92d7148d127e1d2849f1de5384603480671d0d291e0348067148e367c7088e87847646fa708c06900ce0ed48db4a4789ee4e52409c069102645241de881300ce01a411d91449027291c0cb806500d2066c88c8e11077a07c40a180630d1e041c1d28a5b09d6138c9b4922d0322204a523c3a5017e291c21f4903a76601a44814a47877a07c49ea871927d642dc0a180d9006a01a4031868f074a019c03293f121de3a1c0768a4726be46fa9f8c06900c61a3c1d280bf047608dc9f8935f087601a420c8d9ea6bf13bc9af53f180d2004400f8dab1cd14fae1de81f10286041c6d193691025240e9d88902954b004455253d589a60ef40f8814301b2072c9b4c1f1216f05ac26f4c5f82e6035404e4c478dea1c1a41bc17318bd0ef61de806900c64da21dec1f100c601a40328f5114b620dc7b78137077a42dc7df47738076035462343bd8abe018c0348fab08d60ef43b987eb0c9a197446b483780c601a40328f5109da13dc7e0845b1f7d07c641b806900c607c48e58f3ca6bf13d4345922d817e427620e843a83e307c441b806500c6472c916508f80ca018c23184c49d473a8c2ef5051874a019403184c51b023d3c1d48f5709de13d432e9050906f01a40338837213a472c8475051a0a21a2a84ec83700d2472c11d909ca0a302fc82850ed84ea027a871c4f72299238e2838528906f07c41d2935f27aa0eac41b8463001602fc03380651c1a43b421f84ad09ea1a2c11b88e321c54f561d2802100220e1c00e801102424d7c9ea8a5aa7cf08ec7ef53e58476090483d53e1846e41fa9eac4ad00c6128c1d293d4a7bf19749eec3a5093514f62e1853ca7ab4e8485e93cea7a71d0416c53cf89ea1a2a9e2d3c51f560ed490453c5875e0e9c7d453c18c6a192a9afc1f100ca4f049e283af279e4d7c0f8846327894f3e0338065279b118c87853c583e201a40338065278a4f1e8df845b21dd4f169e0806900ca4f1411d90faa78b07c403493c508b647b28e8c26f23a14f1611d93c0a78708ec8ee53c183e201a4032806327823efc2318f52a78307c4034806500c6116422d8f50a45b118c7964f019e0248ac1dc922c9e030ed41db92329de73c041da8ef29b3708ec6cd53bda1fa08ec87853bb8b6208549dcc2d9276b418428e4837874a20da77bd3a11ded46de11d91b691ff0af447f53b38476240a9d8c23722ed4eae11a8f9ea74b18f432f53a180420044316838aa6c300fc137827083e3472c0f850c1a18231c285ec02100220e2c2da8386a0a310ec2da858c83e3018c03481f11e7a42f4032905114b6139c85d8141216f11bc4174a5b874a45320f8c3a5017e07c41d883af14b6431456c90c894b70e948a683a503e20eac1d790b709ce42d40338a5b26c142de0339093216e296c11b9086906f02fc21d41f180c63d041d281f109b220dc24e8f3e83e3018c0328f2d08ba139c79f41ef83e207bc301539d8d9e191a9cdc5030b46145a9cbc5070a554c7698e8f92900b0214402455b8e720b622abc55b0c1e155a9cac0c9017e079252dc0210022296a994d31f265144ae2929314988f05cc6235017a72a44ac0b89016a72b05cc0b69006a723167c3d84f5986a20fca797c73905a53c86108877c9e3f3c7c7988f1d02de3cba78fcf1f1e4205c47ac4f1f82e605b478f538f842a16c428e538d819202fc0f29236988f027462381188ed718f43b552478b62491a9c4c4410c754e161ca90a6a46f01940319236a6f716a489353778b6e4aea9b4c57d1f854d962db868aa6c3424411b9084a6ab044422b534585823e828b5c441089d43761608338925f117486e406f869a01ba481c06900ce018c7c5881ba2d609048cf44d989b24d549a2881b26ca1abc32f936126d2240c9a293650d5e197c9a88011003e088403388ff111a24bc160821122cd240e9a293650d5e197c9b49377058211b4481537780d2019c032919f08ba) (ReplayFast.packedGroup 6 0x4e545c752d98ace4b629f8c37d24954fae0d880fb02c538ee32587e50e721e1c71d53df8c0211429eec0e9087d4e569ca8b92a7ab15bc32653cf8afe141c2a953b39d5a1142471c57f11c54ec67248454a74b1f4c2ef53a18cba3daa99cc63726714e567128b88a6df140c42d45538c7e154a9b5c5c31a514da696f82d8a6bf044c0888986a653110c94f52e388863744971844ea5ff044c0888974a5cf39e419c52cb8032088295bc6050d154ad60d48346a53b15bc92f41258c560492928c0cd03c948b66fc92db0ef948ae2df8d2aa3d307e429751d18226399a8ddc55d0aaa160c95751b78b0615528a4c383043214ba899c5ff05a944ae31186271721444e2e18eb8a1db06a4067508f842215cc95b50538a7228ba71ac66d1c69412e0f88888a07718c4829500b8582393a78dc1c313c13ad622b8ead9e1e0b62488c1f1122135963128d649c4715c47114175838a05d274cc1ff055209a2741c63d0d512a862d08aa09cdf06a40f14d658cda168c6b24e3b88a2180416a4dff8ce237fa550c5a9154135962818e348e8716a46b2464d8e86193271bc3711111158e2b0936a80030a6400043bd8ac60ef2408c0dd1021206606a900a8a7b18dc29e46e590321b92101c0830405216e2d4885a9c67168c81d40df8116037a716c03d21d938962e092b482af06840ab4e238b464b2a700c5a11d0536be01d8dae8ffb199c3fe4201840208ba6f6c1b502c5317e01d8c5e9243168c75649078b424a7247ec5611d691f3e1588e988267017409947558d6a1f3a13ec085011238cc9618e2d010e38949ec8e230eaa38ec30a860d04f923b633a816700564d2c63781b300192386064806300d21a3c339908f09a21b9a44dc6af2749223e35792e690e300641fd486f8bfa12aa432c085010e37e23e3c2ad019d09f629d855d119509e613c827d0c52167c0428089128219bc3fd87a11ba224ca398c089248a2502396c6290ce21f7a367c61305f90bce44586cf249909f62cf82f304f910262bf865f0aaa154c1578dc700e214b2179c66d0c52022404187df0f02102213ec6290d02167c0448083010e09f42db85b5124621943368e010b3638ac94e859d0b7a24a446585ff0c821a9c179925904f50bce18282bd11fa3b8c396427d84fa18a4340859f0106021c49085b910de256c336873104f60af44838e010cda021404480870b3638ac94e859d0b7a257c46585ff0fea19049d686a705e60c5c47647318cda496213ec59f04fa21c42dc87c7124509f62cf80870106085413e873125be1cd431482d30bf619da438c59f10e21f1e6f685030f8e1edc42d488b82223c6242dc2111e351cb64708317125109e613c872d111616e442d472d911e226c2cf8089010610243bf87c30e59227e3368e36911f09e42db885b8576216a397c6390d291cb66f6889e84f3227c82587cb0e6a412c3e287d30e5e2294340859f111e232c31f82791152170488985e110b6157c3968660911f412c3e287d30b3e16fc7374279a0961f1c3db859f04f2216c2db85b91136222c2818573111e145213cc72f114a167c04180870e5a09e43b5820f0afe226a825c72f114a167c0448087253a38ac6f688cb1152226c2bf85b70ed61cb442d488f86e6223a397c89f0e5e1f1c3f3863520951cbe2cf80890106021c6f6859d113617c42db904b0e5e216a396c59f0112020c043912b114a09ec398872d0fce1f0c82585f10b391cbe3f2872f04f544ae135859f0106021c16d912b0f961cd413d512b8d02167c0428089010e166c94e8e2b1bda16742de88cb1152226c27f857f0c7e4b74353855503760c5c18c876d26a644cc88cc0290649444e2cf85b71136227c6f685730f8a1f4c2f050ef8052005411050e383ee08ba85ec61d0ab142de07180b2a0a31ac4354503b86e63ab27fdc5a10b5616a46824ee98b5a2c4247fc8ff1dd244b2672cce519ce16fc6744ce58b86170467243f98afa15ec67140df80c6037c1fc4e0d87be20026cbc0df1b2d36060fc821e94b718841ad850f8a1e00ba517c63124a21a52498c303065524ae2a1839e8edb07fc3b644158a4a015c10f858d05061964708868b082a10da40dc81b04764ec244ec89d144e0844517489d841a083c51f41b7836e0ca2433c47308f211fc68e483da612006495746338b5e14521dec6330a024bfc324429788e211dc49541f180ca07c40338297077a20f41d793bc907b019403180671ea63d241d383ad1e9e3d5c7a5912b106f08d47a34813896206420f8c1f114b520460b9886683e30a5c1de81f1074a20441d58813006a13bc27384f509ee134c0328063098a02fc345935f217a43548898ffb01b2050c0cd88e7106d204e03293a11c1920460328063052e131440983bd1b0238441d290bd20a1127611a8f48852f0ef414b83a5093a22741de83ab107a0a5c03384e7126246ec11d88109263118c1de489d907a0a5c0f88813077a227409b93dd074a018c32e90e3216e0ea47b6489d852e0ef41d2889d093b40ec24e489d907a0a5c40983bd00c6227441f865d09ce118c7dc83a91f9d227614b83a50c8a126a41ec29710264f7c41e48518886113a41ec3a5052e204c1de81f110a220f409c802100220e2c44e931b0cae126a44ec06700c642dc44e853921c63d9a44ec9310222227285bc06321c63dca81dc46309b1)) (q (ReplayFast.packedGroup 6 0x53348a694fa8f5b12c441980a51c3a1eb41a091e88f5b029428f855f096253d4419837d07060dec70e8cdd278606fc19f858b1d2e184c31782ff02ba1eb274bd4cd29f600742258e96a99b00a422594ccaa3b019c3b69493a9ee0bf29e1c4b123d310640c84e978c5a524c0338069019617542ae4cdd99ba11b423b8867141533769e1847119b91eb6052838306fa125498481310c5247a427087ad0fce191ca4d94e91d2d542ea8594faa787347423d8cc490671aec70e461b811a0094a3e425f899228bca869218814b387425885b50c361acc6cd94df04be029c052801d0192230409094eb03ca0b7c0a69237107e20cc23b940a99bb11bc66e51e9a20e3ebc8558139138520be8d793c31f5d190e745812f019a4b8212fce1d096216d4a6f951d0116029c309869f04be0bf230dc4b10b6a47a494f8d9b29be186c05386432a3a533400e88c102420b8410d852f0c3a51f40a6817b246e20cc417846d2815547625885b529be186c04580a7299a53eaa8dc779140147a62da8d9b096216d4a6f80a5087d097e8f480cb04be53ea30dc61b0c3e112c297815d0fed366e01680190a12366a44bc899112e53eaa8ccbb909722e6aa6dc63d29aa132c06294daaa2f53241f68b4ca8171de425b940aaa2b2d34a718b44aa2714142df8598aa2319bc3368b9aaa1f033418f92e0aa1b12ec25b8b9e9c030fb4700550b8196098aa84d4eb05fe06b40c54a2f945e2e9c2bc8b70aa0f188c3264a2f972a2e945d48a2f174d54162d98b80aa070bfc180808f29ed53fea74862929fe4ac2a80c08d011e0c02a7fc60129cd53f605e80c503ca3c32a7dd4f7005e53e60ae947ca9ef0b34167802ea9eb0234045818ea9e746547e4824123ed4ac631492b0a86350c4a6a54f1862e0d12a77c66f29db1fd43cc8778a9d7062c0c780e103c953a6337866d1a8d539e60f8c051876539625b926aa9c70fb4a6454e18cde19b460e45ef8fde17baa6fcc6f08415376071843ea9b706d49f854d98d5e3a72a6bc2ad0d4d1dde17e87770c413bf608c8efd0395535635983170d51534e3368c1717fa53463fa879924a9533e1f6859ca99b18b433a82cd0a161882a65c3ed1c4952662d09498a99312dca059244a98f19b4a4354c58976530e31c85c10d29122e2459454a98316842d68b18a9371684a4d54bfa97e16942d38b06a97f2cd42d98d0ca97b17cc1828599094e092ca2e54bb8afe1992a48c5a1292152e60eb8346a96f053417f54b5901e1a5a397c4bf0e5d52ce2e083ed24c252b42cb824b060a17f4180814d24a9513e294944f0a6152c610682d2a8f34abc2ac53f1819a06ec970529f8b6a4fc270ec62d0b6a51b22cec66d0fea1e643ef87c90972387494f814d0bfa17cc2ce8859049651e2700c445097e380425254af897e1a52a56c5c10b2e17c434b4335860a06fc19a54ab8e7a1ee442d54a98cd619bc6a450f7a1ee033aa53c107294b06fc0c554618cde5182a51c5691c9d52863d887570671527e2de85e0a8a311b4a2852f788da4bdaa4ec2bd0bc5526e2d68b34a93316b459b549789764ce2a4acd15291e34a252dc64114b5524e33a802f059a296a97dc4bb25f552462d585ad1609523e25c933886cf1abc1b3548d8b5a16a4595548b8cde52263fd87a12489521e31a942c9e5f497c3f285ff1e5d52162fa88f8a90711142525481a5be4b42a3fc073029551f618182ff0556098a6fec6231bf951ee0a69479860a0c02a3bc6291a4e510458a51e9a3d2098a890d2c922421eeaa3ad2b3259151ce0888450a3d3142c8f4547186e63baaa37d3530ab151b633a926ca8d7189c9334ba38f321f0c5d1546980ae0e2aa33c5a70ff551960a6824b0605518e2e286370d2951862218eeaa8bf044471d545d829a0c02899d1330b2d510610a9426a6531a4c93749b5821e26d25d1d44117324ca45d14dd984963762a2dcf1508ad516625d86949573168c2d38ab89c3f14c429583831c3d515e83082d8a8ab071c74b54538f5e514625d84d6a89f18743fb544d8ebe4fb2a25c2090a551d663138c270882169c70c46ff8eb21bfc0a54eeb8c4e3baaa23c627288e1feaa24c11112ed43de05290f6a88f1e3444554458f1e1c040a55443975217145d143678c7a1a9205ac04f01690d961b28366a7a74f4c33b4b038b462c0aa20c5050b8a165aa1fc5a70b4a2ac2682cd050b6216bc5824d05965616cc6824b038b4e1694581543d822638eaa1cc1f1116550de02780aea86b07141ae42d7a0c20b5a71dcf171c7550ce10482d29cd7084473554318c261f62a17c73f0e821e3433b85f908a950b63148deaa5ef12ec97b542b8976449aa14c6cf0d51509e33685030b4650969598516a61b19b428185a32619508e0898e1aa84307140e08a18a83f12dc893541d8c7212fc42c541b83863a5a78dcf1b14dd28be2e084bf145d506631186251759505e3578e82a82b07c448d491983e224624b4c4bb12d1503e0158c6ea7e703349f9475d8eba0ce2a05c79b1c4150160a68df8a7ab16a49ea54038056006409054018afa177a9fec431019d4fee31586b50d1537662d18dd8a7f303a40c652dd8d624b729fbc6b30d494b6e96d8c409de319c43148ef09c6b1e343dd486f90de17ac2f6859d261612aa437c7f51c6a1e644374207840e07e429553f384d200b46375395970e) (q (ReplayFast.packedGroup 6 0x54142e0895495d319b431487b10fa62c8c5748b150b820b042f04b238cda1ec43e98b231a5632642df8954964719b43fa87c30f621f4c77285c112aa324a32dc0a50b0a196c21b494b802e125601484948cb71d64052857f1c3a196c4a585b50b0a157c3148eef145e2ff40a687ad154e14bc1b48b230f0e1ec4a6085ad10a2120457d4b2395a2201c3e98b2319573074a478c34992b00a4016844a97fb18a45fe8c91a932530467f84b90f4220342d6933916612ff677787b10ff61f4c3d08bfd166f2c8c59b4bfd99fe350466985c328012c8e9248cba9297173c64a8b111a5e34a415e85c323c51d66052894b1646226c2358c270cda1d62593c3810a591d666058acb0eb204444e14831822220c2591c6af16433874580c585086d252e61580a512961adc70e8c270cd62c0431487b10ff61fd440387a10f862c84052894b0d6e38745fe494b9856252c58086290cd6309c3d887fb0fea201c3d087c316022ff4590d4b3182d255615c85e09297324431480a5129619b42d087b10fa62c846578955164e0e0c15e855f0afe17842df8d56964316d46488a2f16421b3ea27838306f6032406583290d9d2c8651780a5192218a44a5866d0b6a16843d887d3100e1eb42bf8aa70b8214bc1bd86cf060a3ae465494c71641252e591894b1ab632ac15e83830cd616b42af857f0f62354c3e985c30bc10e0e2da944f06fa0e0c34f8ee895db0aec1608aec992302940a6940919221adc70e8b011a6e34440a686290ff61e846818c170c521fec3d08d1e9a2318a43fd87a11a2134dea0486291a6d34ee08892b0992350240a6862919222c043fd87a12652512c6884d039a0650b469d544b982e18a422194d29a233444676844524a94ca63149409160234de3fd87a11a3634dc6ad8d1f8886522a648d4090c52029464893290b421ec433b87fb0fa61cd43d08d1f0b8218a4a0485a10f621f4c5ed94c71595347e51785b5029a02346578955164e34ec15e904b1ba2347c2df85951aae490c2bf944aa98f0af468f5329a81205343148d371646356c6558443057a16b43d887fb0fa61e8425393291a3f16b42f14c91a81218a45858d1b1922347c74b94bf857a170477f4e898fa61f443e2924f0d2a1a6c2f88e88a48b1704514470786524b821b5c66b0cda35ba070c36d259d029605280e1225650fc3838b9d06d62e1a383c0e10e0e2e440528b83174e44ac22194e5176d1c1e05280e122561c1ca888b4d129a2d04241951492a312d426b494da87e2de43f3c3ed29111c1e5c4943f06d75444a66425f974a2df4a1f951104171fec3fa87a1249e1f0ca594151822222fa070c0a50fce307ca7494bf0c521fec3c1924501c205446148c0507da101c22694fe82a311b46ac40e1a48a110c31494e9297e1fec3c6946108a2041c085811518760384314844329cd03861b484430c5252fca7486cb25be1fec3d0816b05ca34044a8894d164a097c1b5926b029a06840708151058a0b4c1058706a48b53a431494bf0ff61e8468e8d2d19e62bfe1f692448fcf02943f3949115fe302424194c71839542e3408530aa0b2bac7728c9e95ff5024688862929991f9e0528aff2a0a19bc31494910d961f9ca85551d841214b2a85c48327815426283852caa0b2c04314866f299b18d470154a9896a1aa2772cee50b8a1414744548b897e129a57fcaff18162fe460883ed0c52522a710c1c706711b0e221836d0d8621441f687872a323882a4ac4b509493ac622183ed19e31204361c36d089e101c3c0878a8417082c3614aff95fe16cc2d28b1095ff33c42d38afe8fef499c75840e18f5a1fdca3e852f002e1a24070543fa87e541455d539596f22e1c69ccb8f07da4e5212fcd0104be34e492a8d5881c3062c0c780e1016150b62219254870f005c0168386a81319bc3368d36a7e31eb43fb852a9ddf19b4a5445ef8bde1d0416985fb0bea37aa67fc4431ddd2c0667f85a50b4e2c0267fccff0b662c8a825c50b0a1253ea774c7ad0b6a14a4295837b03f653ea74bc5a11dd133763378a5b8cda3452517c4b10b6a0064053838329bd246e2e094009067502410d882b859a0bf23f6d4951a5d1eb630e850b28f91b3e17f830127860b34a85469d81960ca224ac1212a110cf615c833084bf34e42218d1c840f03149f840a59c3a16d43168675014a0dec1be838304be0cf4952869f0d3a53dca7d84950052081c52d858a8d3f02f421f469d99ba246482581f10cda218c48d86350b4e50b219ec33d1c3a097c35982dc8c8711047754495a9ee53ec17e869f29990cf612f80a51c3a1acc1be833d271a07c4415433d86f60e0c25894f51c3a0df466e849529f600a4a6686410d3a1a7c1cf8643220e4864231921084bf0294419825f07060cf400e8120867b38741bd83831d2e0cf404680c5018e1fb219ec38306f63114a7d425f896216d441987ad014a0df466e849507060dec70e94f50d9e47a412f833d2096524a3d6c4c9014a0df466e849507060dec70e85250f5a1aec517950d232a486419e93c32a3a547e8fb8235238d1eb605287ad0d9d4f0e046801b2a053a5e19f817902420074a8147ad87061eb474b947d02ba048274bc2cf02411eb61c18c448d9f20cc052838306fa0dec70e84b10b6a53d43d691e927860cfc3678e96a7874f0c05251e9840e542a74bc4b129ea) (ReplayFast.packedGroup 6 0x1fdc93788978b7a0c1444746c385822b9212fc13709b5082e24a825f174a082c24a895504be12545cd849517022e3c4d884852a2d097e12f84951689097e10584950d86097c51780a50b6a0df42c285290a16142444b425f8d8612545c48ba90c4e097a361c20b092a1b0c4aac37d145e16d40528585289e14a4046904b1237543426c46c38d8612545c984950c4e110c5c2950d24d51eb60e386cfa89a19da361c495272a189c22184b924d62d02105c20b01490e0e15d85e084171254105855f0afe0e0c35b8e1d29224e543618b7d174a2e545d483ed28862e8c3e885de8d871b0ca8c8b8116ea1b3c5cd46c3a9222d143d68b770d862e123d6c5c109721eb43618b7f111318dc96a47ada9962daa1c1c20b0afe157c7778495086e387432c8383174a2d845c48ab70b42510c313869f857a1f5a1c1c5cf1dde0e0c5c98b5d1d2e2acc5c785c1057a3b1c72743838b9e1a7c1c18b6f16be2e6c55a84810b820af48fc469f8b9e2ee455f8b7716d22ed424082bd0b7e47e21c1c5cf09720e0c55d8b7516ca2ec424082bd0b8647e21c1c5cf1dde17041c18481250a48f21c1c627155e2d642d38eed2491082e77784950f5a082c5d48ba516c22e2455b85a10c4e52fa105c7ad041628bc34f8af906f612541c18ab3171e2e4c5c3888d16ba3a5c2e082bd097253dc74485e287071eb4105869f15f20da477784950c4e0e0c5cd8b9f156a2d7ca6094be8fef0af477f438388861fdc240844f0f0a1e6444484b919fe13640a6838291135264a3047f78c4e12544448aaf16ee2dd41c185a7097205343fb459d8f32129a105c20b092a2d02105c49508063bbca1f859d17522e945c48b950c4e082a2cec403287e3bbc48d8d39080650fc361859d16e9246e5cf8b8716de189c240890ba8a61fea3d6c4950d6e3874a1f87ad17522dc45be8b89172a0db42378ba510a21e2c3c287c9249e1e64a5947ad968250fc3d6890b1a721b0e24086c292172ddca658b748f5b2e7c5c38b6f06da1d6624084bb25e24b3a2cec3ed0c4e110c2ce8cf116ed171600b8c44892b029424a94db0b891b3e1b6848125e221422e2c0a5092a1adc70e890b0eb21b3ca488c111dde18a43d887ab0fea493c35b87ad0b8a197c31f89688f5b51446a446cf9dde1b3c3ac86290b4a1fd4927879915fe531461046cf814a1254485875929b61adc70e8c030d6e387448d86cf029a2fe4a4886291dde1fd49278c070b821eb4a4b8cf48f5b1eb431487f5249e12e4518862f0d29246e77786290d6e3874a4886cb0f121fd43cc85070c7e197c5fd846b17f2110c228891b0222053451889fe9237110c2288cff022227fa367ceef29222fec31487fb0f421ec440386cf180d242e05284950d6e2c8224ac0a5092a1abc70e8b010cb51a76500869d1c4120ce18293d68d3b0af4584465b85b61daa2e2c46b096e135a24ac4950eb2029432d85c50a0e18fc419869d1842141c31f869d0c523bbca4887fb0f422bfc60347ed86da3baa34eceef0c5252443d887d30d3a17043f68aeb0576178a3f6d49d15911a7631494910ff61e843f6859d029a0fb45188bf88b8b196c77787590c521a74a4887b10fa6171448d9491187218a43fa87c31216301a2e2c6291dde52443fa87c30f62201c4aa8c1b0c6e171428286970b320c141258301029a2ba257ed2930a5125562ce84b907da518c600491b9a8a2c7465285bf29391b3e2ce84b919fe0fb4a318cee8d3b196c24a87590b6a28bc367808d02b6246c1be8d9b0a5247a430e904b0d3a0bf248dca2f0d9e05342d0808d1dde18a457c836912aa246c66b8d45163a329415e94a292373bbc51786cf029a16840468af906d225541bd8c09123622eca7b491b9dde18a43fa87c30ff61e843d887d312363b9460d49558c521ec43fd87d3100e1e8457e895528c212045fb49559a56326458a895519992bf625c8cff28c6303a57cca2f0b6a4534825852895d318a43fd87a10f62201c3f68c1b0976518a3f6c59d19fe0fb45fc465b9dde12543ac80a50fda20cca488c3d0c521fec3d0863f0a0e304432d814d183a28c631486cb0f1219dc3a08443097228c434086890cbe11ac22894a7224d28c69f8852b058a50ca419c0a50c7e4c6c28385b51c3a28bc94f83830a5614a434f815b06f653ec41981f7146215523f6ceef0c521fb4a4887b1100e25a66558c3c8fdb16d451786cf029a2ba404689690fd92ba66488e968d9f16d4367496986fa14a4825896909b11fb677787b10ff61f4c40387a10fda2ba467f8ce91ad615a459b4ae99a8232846698b1912ab15a4924465b982233fc60e4495814a1254a48865b0cda15fc2c2855f0c521ec43e9895517fa492457c49558cda18a4a4887b10fa617042ef490b87da241a43bc3031cbe0bfa24ac65b0b4202942c285b50d3e28bc3ac855f0afe196c24a814d12aa1874166821b0a5e0deca7b866d0c521ec43e98ae91216492443b4495945e02942c285b50d3e1eb4553852f06f612549a894f6892b12c424a947c95d31d6451780a50b0a16d434f865b0afe157c0a689550c3a0b3410d852f06f653dc25d84d892ab1684336862915d21ec43fd87d30f42255448d8af995fa2c8c599491b99fe246c57c49558cda18a43d887d312aa49245fecc81196e2c8e2df940092ab19b43fa87c30ff61e843d887d319fe)))) (q (q (ReplayFast.packedGroup 6 0x2e3a55fcabf067202947778b810c4a1b2c6108789182a05444e64abf8672029455f950d0c7219ac3128b810f62201c34a8b998b822d3255fc33916a1276e0a6818a929715cc955448189024c423f3c5c10ae61a549cc90128edb084455f4707814a1c1c3b689b1067230643f38bff129618a4a658baa9297533c61747e79a12359c5d78445096e18a4935476d814a1c1c4d883391dde1db44a587e713b62ee456849db8fce189415e8bb90f621fd4403879918062d3410a925d04961de4a3d86988fcf301c61e86250fcd252e05283390e0e26c47778c210c4a2e623b6c9b10c4a3bbc4ed84bb129618945dc86390f6253bc42c87ab100e053418284d726721a5417f830108ea32d42de86130c3a1db48db8c7e93b7323465289db19751c1e0528b810e0d2ee631287b10fea201c3cc87c30972140c2e0869b297a1a525d8c48502221b2c958878927bd2e9616085730bc12e7e31286770e6a490c2ca87f6945f04e487e4707945e029419c8eef0e0e05345cf8ba5014a12ec19c8eef0c721de43d0880d0ff61a5431485c117552e9605284bb06723bbc69e8b970b8218e43148a28973f34fc3bc87a10ff618a45d74a2f8e0e0534517862506723bbca7683390c4a3bbc5ccc7b1100e2e3e25d86390d2a170460e494b8da2252a517c707029a0ce43128eef0fea1e643bc8c209297530c65047078672252c25894fd171e0b3c3098a2f173e2e643838ba3818610fa5cfc4b102420064053837f29be1a0474e4a2f92960b3c5174b99818210fa5c7c18b171e53aa517d4fd096228bc5728b8f819a06b4970494b8962252a2ccc5030b312e162e0859897031684a464b7f8cda51d219cd4db06712df6337866d16312d9610a88f991f2404a0fac1f50bcd1d6e15e92490eb60cc25adc2bd1d4a1ec418287d3293e223a19bc75b066d2c56072819094b74a9c9d24893859a0bd458a440b855a223a19cc3390d5e18f424b8e9c8673224c20586af0c5651b457394e108d618a42cf8a5b029a0ce43fd878d0f421de434ec88b13810ce65eb86290ff619dc3d087af0ebe546c0e383390d3a0af45be4a5ba9fa12c452d4aff8ef21e84105489395fe056c44986af16b5224e57f889316ca102a449c4d9096e224a5b2c15b011a4ff25adc31d1647132c7414b218962186ca3e830305fe005c00f802905560c7c87b4aff881612c4a7e8ae714b7252c167950f145f12c49d48ae49297252ca3e4a13a616165a245c4551c6a4b22205d4db0816122c0528c0c91eb0b4c2af906a8817122c60886250916102c05289b10cda23d45098bf906de2e1c36587b7124208545844a13814a102c2458cc311eb19b431289b114262fe41b783ed11e9284e336862513621fd43cc8aff17cd101e1f684068917102c24548bf86e25182245c0a5136222fc5098bd919a234f4508866d0915284e4d8866f14262ffc5f78eb1145e288a509cc8718fa3ac465848bf936222fc5ec8a5b173611b46698a131632044410a845294b7189c3368bfb17d6122c4d48995042a2c82245c627091522fe4d8866f088622fc1b9846d1dd522fe221866f0c4e1fec3c689bd090a22fc775811106e22daa4fec0e500fd1eb61f6837310a24b8c3c5814d0f923764181440ba9b6102c4fe8a5b0f592b9e31e94d88f5b27f420580a513621eb24fec40b0d5e029431e89fd113611ac60e8627136219b457387fb17f61e34591944714212c8e1b98b2308ae0854088899495cf2e5c5bd864386e6190a4fec2db07ba198a205c0a5081630445fc866f13620fb44fe8629291127f65c5862513b71114a7249a58c4a5102205c66f1362189c205889b08d626944fe89db28c21fec1b9878d228e288a4edc9db175527f64d8889b134a110c31394e493b70dcca3049b1960634124d2c46b0c4e19bc4d28b7f1379269633789db288e2d6a205c6af0c7a157c7fd82db0cc611ac4d28ae708162d944fe8a23042226c25b2ccb104222d92573c63d0d5e0b6c331846b29c527f63378a2e934b189c33789fd15ce2e044fd89a5288226425c0c6270cde2dfe0e3941e95cf321c573944116b52df64c981c7096e136a5b4c67528fa0c0c0148b6896eb0d8403e4b69805a112c1024b5d8c4a509a205c66f081619bc313848516ba51546584b5d86e6214459bce350a392c8e336862716434acc7194b1d86e6448258ac88f055a098a3d6cd131612323c50086250f59102e511899b06e6102a582c2bb0bc92be60888f1495cb062c6c4818c9563044475a47778cea1dda4f6c47508f227aa4a6c46f08e627b224ac5851135082e3369466814b082c24a8e1d0d5e02923adc6cd0eb51256105849529220294a88894d174a2e545be8b890886189ca6d8ab09577121c5b84ab1956e1abc5b082bd15c92536a6d95112922253455d8b8f16ca0af431387b11c9e1fdc3d58aaf8abe16f444d836708d625424a6cdd52a222abc5c38b5d15662de415e83ed1d6e2532557c6af0c7a5444a488627155e2ad45af87f70b7a16fc4478b990813141c2044aaf8c4e5444a488aaf16b62ac43d689a4955f110c31383ed1d622c5457c8b05155d2c565ac8b058b0a226c23594c895f31fdc9358ae98b7a12d41b34ae58f6249ac3ab84b506620c147414a3181fe04c2517c627090a51524fecb0519121eb44fe4955857a25524ffc6410d4d25a6074843c92ab) (ReplayFast.packedGroup 6 0x12bc34a819084172e04105862516fa1cec31285ef16991cee3368bfc867319b4a8342d786e62232105c20b05ae0ce234ac4af083a1a2a19cc2c50671112e3128c1f088a499431c8c3e86732d3c60994e906720b4c16a82150222267219cc3390c4a1cea16bc2d70895180e009812129e9120e0398f7e85af029435a82cf0c060b5c34a80a5095e19d49fd859f0c2621746088eef09051a5605286b5095e19d49fd859f0c26178442e8c110d2a2cac6508b1919a6085415e83710ae20cc428e4695aa22120e220848285af029435a82cf05ae180e0ec8ab905ee0d1a16bc0a5095e19d49fd859f0c260b1430182d710ba1a543d682150cda0b145c7485d8d6a124c74e42d7968a10bc16b8ac88f5b51841b88ac48d2b22fc59f42d797d627041b8811105ad180e05284af0cea4fec2cf8613058a1a545638c0916861ad4301855f0cbe124c2b88be88c070854281866d0c4a305480987b30c7211143014695958e140c3d6869516851eb62498b4317ae2fa410a82bd0ae20cc48094695842a23d227fc7b52749120e775837117e5082e10584831362112c1b5869509fe11141b5862516361eb442e4b1b8f6e343a34ac36b0c4a34c43db8d168b33083c559448384161664241420782b6081a241c36b067218945b4836b187e120c1b583390c4a1eda241c483163511a631c84690d292da66b787b71a8d259631f8b228b3302945c08965085e16646088b2b917e2fca2ccc0a512ca10bc2cc4ab9814a07642578ae48b332e045958ab90c5e166255cc62b16d205342e08ab8965719bc5c08b9b08862cac4fa944716ed2e6e666857128ee2e4a595c3710ae24482591c6b509262c862c1865e8b33170425f8ab90d2a0534403859906052ae631c84bf088a3a7c34a4965983a3bbc56484831841225e18f815b05fd22361b88cc08aef0dc42bb92468c87124c573420b8c86082c22584450cde26c442e8c130f5a301242ecd2d28e23432321c20b1362112ca748d1709ff190c67c444b814a12bc33a85bb27f5082e1058b2b088a189431e94e906721fd43cc8b2b014a1ac430d8b21029a056c25384b510ba0cd618e82fd055a1aaa105c0a50d62178410583350cde112c19c84ff1626511c4ce44ff8cde0ce431287f50f32111405286b10c360854590814d094e12d435486a5063a16f427f485d885e505458544ff82b62c2c4b288971211112e0528b230c3619d43158b6908962e0431084ff111a21743bbc0a50c56186c5918b690896056c3588777063a2c2a446c66f0c4a08543ef87b9157e145a19ac20b183e029460e8ac90c4a51042af889b092615c45f5420b814a1ac455c866f066a082c2f0c1d910450cd631e8641176e2af42f08bb284172ae433780a50d62186c31284af111a0ce45c88bb7157a228c2228b6704161e343d087b108a21d5c08382bd066a05340ad84a7096a2c2c18e86a8866b0bfc19a818a911b0294358862b0c362c8c5b4844b0eee0c745c08b9b111a10bc71b94609737186c052815b16152ae605286b11646186c5ce8b9b15725444315863d16d2112c6038ab50c4a25545af4c07862e1dde3bb86a6965718f432094e91a8e2c6c6a185e18ac216fc2f0444b82b61ac4308844b00422c2c588c31d29ae0bf2585c433019d1ede25f87b692434c2c92a42d7842a0b5c49047c58cda5342287d4850a2d1436286850e8f6f11143fd941d0f420c14a5b84a68f2b085436592df0f6e3202234c79508d1166612587c50b31193615d8248890717042b985e0867316c42d18b34814b19340528483163e0ce468c8d4d0b4e19b431194cc89070ce432680a5181a120c595866d0c462c42241c339014a1934606848316152c465c094cc961730bc33685a7290e2d2219cc64d014a0ce461845ef842a17ba57fc7610db917862d886250f621fd4a1387d30f86178413685988c9b193419c8aff1616309c33685a30c4a5332585c625067235645928ba70ae6510257fcd1b1a3a2c2c5c48b11188919360528b81180e189457f84830c9a17bc10a8b7d96fa4f52326cc0715fe120c3128339014a5444739864c95ff301c2368afe9903248422682d895ff0ce431294e90ff61e3460f844308a2041ca748aff29ce12dc0a684b1294a449a588c5b10b462c42603c339180e304a622c2150a0615bc31a925e980f337423b8bfd8c4a4f525dcc6251bd52eaea329254973f18949334aff98762b4c57f8c1e8b3b167439b4a5986e60dc465e48f591ea226a383ca590f650ce63838339014a308a5c7c62524e11c1e19c8707184d1cbe182872e912f168c3368625173e4c32198c7bd0f6a1d7c3e98331112e1782383c3390e0e2b2a5b0d4ab05a51c1e19c870729b630ac60b820f0b4618e425f87e68e5f18e422284bf1d3e4baa383c3390e0e1cba591c02929f11cbe5ed8acb057a305c61585c10e5e168c77d880a8f371e6c2534b038d5e2c8a383c33915960ce43838abf8abe196a383c5a30cda1894a208b5b16c10e6e048839a86731c1c35b83390c56029455f8c33169218a45818d3d17fa2eaa581c0a50e0e2afc19c8c33169218e4777862b0d6e2c0c31484bb24892c0e2cf946d16052afe38380a5157e1adc3158b8f17722ff62cf946d1a092ee65c78625183a2eae33587b1100e12e434c83050d6e0d1c0df8c1108da449a5c7c6250cd6168c3d888071772)) (q (ReplayFast.packedGroup 6 0x2f3497e849b1dad0966083810d1cea2952094d2cd11250386070812904b2172c2bd8c3a81c316ac4e485bd01c2172c61d847f062a30d42b38ea325b10c5632085cd062903862de85ab17e63044070878b0d9a500218ac5ab11aa23442e592531876131c31a9051063e2f3433883151821191e31a847f0c8d172e2d583bd0d6218f459184930cbe12542af8c2f04b218942e982b329c2402c1a38be082532fcc12c81290af230ea12cc5ab0f36223c1b384e729c2172c094c9c906ce131c99584e708060ef45f9847d04b204a22e5c30511aa234421a84951a3630bc5f0862525e509662998bf308760e841ca80e722ba3efc09e9116825318f41b384e71392131c99584031baa307434688d3119e30d45918bf308760344073807325ca3f347d08fc702520a6c1f482590ea6172a3cdcc3b0b5618d44e4847f0c8e1f94311879a953319042e686a68f3753843d8444b822631c21dec6b111aa23441de844b0d4a4144253c1ad056636ca225c8d511a21e6c2258be103b63472225ca99187618d4225879b153230ec31a94e109d2129c0df86b10ce61fbc3af93ed15a2272423f8ed70d16167c2db8bb9185d1e6e54c879b05bd112e225864a8f372a6461d8c1d088a131c25a83bd0d62235446881db03b20cec06789c914aa2c449268bcd0fca053c3cd4a99983a13a426383bd037e1ac446a88d10cc62a645f081db03b20cec06789c914aa2d340868b11179a1c3e97c870f18e12c4635382ad16220c04080816295330cb427494d9077b18f461d8a9917c2190461a862f0c0a129c0df86b10ce6159c32487ef0ebe4fb4568868b0b3e16dc2dc8c2f18060ef41b98c10953318f461d89c908fe076452a8641186a18bc30284a70d62538431192d915324e443f24a9993924bf45e68b4d058e043486344a78d6212bc2728c1114aa272408784a720a23a0c3178641187611c478c8c350ace4e72253cd1f1822189c2568c0329c206fc5f084a7060a2a62253c4e529c230442568c030d624144741862f0c8230ec2388c350ace129a68fc1db11aa234468d4d1d8d620d0c68dc31b0632033a688c5a10b563432684d0ab1f5e04e48834d0580964c22082c6110c260412681c0c5018e0ca49e1400181ae000267fc143026e3d2a67cd3590da933d60ec8da299e30c244db4cef87f60032676c50b042e14aa674c0c324a133760d4832499a706440c68cd181ea4a2a666c1ad0311330e6ea800c998300bc0ae9502891b12346764277849a09da65ed2351ed64d0479c47258e4a181a652c2c7194932ee1258c40996b0234047830284c344641304c8181223202658c1bb05fd32ae65591cf206209cc8bc4cab995609b413a90289957406c137917095830c245604ca586120bba64cc6070e4a0032649c68b27de0632648c1b3064932360148dc8991347147e3823b23e5321e470818d032202345cf80f526ea01540068c8186b200ba622c3fb0a120d642974c27980e41dc79f813d20a9301e5fe8f530286435a5fec13702723dc25dbc2ab04d127ce4f98abc9767165412a4b9f805a00a499f8b9b98de00325c7c629225505660ac818b035604125bed20324321a4c90e488d911a2f8a5bbc309177d2dbe2d9827e96d3083491648bf917e3dec98f916896570b1c7714b1b841a1df2524cc970612315a07fc0ff0c410c9e06180c1064d27ce5ab824d176d01460288a48917f27cc45f4b199eae118c7e14ab9856208b2161c2a50585285e8d79183046e3eba178c30925d64f8c17849f3848208d47c4449f893e3eca4f6c6291bfd263e18482ec922312ec25f8a0e91f711b44f648f5896e285a45fd19d263e3e72449c055024122361848bce81f312bc9fd40f781ee03e431047d785b619823dbc11125ed1eb62bf863f0ab1122e245919d047e3e723cac4b11b21186e1638bc68c070b042f245e183e223ea2adc55b0fa5129e2d58dfc891708f41238f88862b188c701431385821f5a10ac3130629082e10a846f04150856506847d1999082e23989f4840f082c10a80a5095e11ac35c81d909fa081c26880a50d721782225c47108950cd647a8473117d085619a820b17020854238847f1325085623882150a06112e23f8a08842b18d423f89a7042a4a7219acb81066a122c61d850306d6189460f844b058a1edc61f448b8c06082c253848a8c070cd45c0820b0c361e5425386028f2b186c05286b508d6129c3ca82c50c26197c2af8b6508de2cfa3cac61b094e19b431287950f5a11bc3db8b768f5b11bc5b7461b894e2fa423e89be894f10bc052433584160cd44468335014a082c321848b931e2b1a19acb810416122c61d80a50cda10bc6098335058a2d3c69d88be866b0294336842f282a10cc358861b112e1eb45858c1f029a0cd422284b5094d1eb617f947d0f5a0c0a245c0a50416190c24587779822180e239846f13e1122e105846b014a226c2af8643095e19d49fd8b81122250e43bb82c5059e224c5b28b450886180c20e8191020e122c1b88b3e8c071ac425781d30c062c2c18e822b28512446105846b014a226c2af8643170224443bb82c516ca2d0a3bbc63d0eed267e2e0899e931f11cc237898e91eb282c23e8cca917f11bc4f9488d962611cc4ce4863a76a0b4a42ec1f110c51eb600f8e948e77030c06083288d2b140c2cb44a7973e129a2f7c6b903b2) (q (ReplayFast.packedGroup 6 0x380e33d828b193137fe150829d052a46926fec05d00c23d426f6c05b01b60a543824deb8d1206326ecc0ed032e3bf26e4c4af02c53506344828c95bb013c7264aad95ba084455647078886140c1b9863307da1c1a69ec4451189269e3138629134d202e4058d3d1a8136ce2da8530911315842e188889b5f023c1568db2901705cc6a046d182e605b47ff4697855a09a22f5c66d0b421a5c3e48597295a17ac368469790161f7c2f486969b37366c8c391e1046a46ca6cdcd9b048608e48ce4d9ba2e608f48b44d858d66346c3544d499a923f9a6a1cd431fb535ae9578d61803201ea6adcfeb20ce05bc83b4d49a0e605bc8324d43a0be05bc8344d41a02a05b48014d3d82e244a269bc57b1a6d34ee106820f175934e669c8b49041a2b3269cc211041e2aaa69bc5730ad63582694d1e5019d347e11d90229a3b4d0c0a4813d220d33fe67f8149027a43f267fcd1d1e950d0667f81490681347609f8fa099ff3dfc09f8f4699f300cc04d4ced89423ec23f5c197027a1faa657d0c908c642fa61ac5250445301e476845e97c300cc03a4bcd818210ea0b0c1b502c12ee60dc932a8d331a6467f8f369647021c042900095f3039c6c24a9f8092088410d8a9d8b6e14a2538ca9d1302071c5384a7781ce0f8421f4a5b8a0e15fc2954a5583fe0aa49a9498780e20124061929692db08c4066932a929f53ac0d5818a927b011c090493781ca079248dd32b0262030400a807a901f444c160880e8c93192465789e7038629da324c649153e070450f4649838e07144c345f1856208c2287c6490be2143a324cf2f0c9124261588ed48447015c11148d58d02238a469d44508ad1c06380878e91a30c141a148c786de177c940863291830c041a381a91b6522ae889939911f9084e109877c914f104c72c488180ca540c07d802e90871284898483f8a7614dc90a483384b60292408c1a9011a36ca3f7c1870d151b1e1a780430d8d054e01a80ef02da03640a98cf900e91f9603e802d045d1f8e1e093048fbb03bc0ca81528f2b03ec6f646f3806a1bca19fc33f0d151dc61a683a7089a0dd23a2c0e3082621c40574699828604f482646318e8a1d5a26cc5a914b511863c38770868304f487242a398e23c3c7334297860a52a2113c227096a1364460887b103e235c92687e50f0e451c45a422783de204440f822729aa21ec45582591169089e40f88c11102089c05f80c903ca207c0348063003a00441a08227017e03240f282a303de207c14b806500c6434c7a2823f05c6197486d434188c63dbc09c812120e50a8e034806700ca433c2319144852f0a8c14b887a8547204415194d511550a8e4608479019202fc0328063003a00440f28121184d0a5e46084790fde204406480bf00d2019403182970546079460383411212071c86b846322b90d0631a90c08547019403186b30d52235c19d8635180e430214bc2c703e2226c45984950b06231c46482110ac5089e40f81ef1022230406480bf00ca11e411393471eaa447409e916103ca0d0419d86a8844f136424c41ef83de089c3228498844f2304113891b1145089e3ee879483df472c06484cf118201a40338065108619ac41f86230c620a5c70a87e3249e12ec34c8f552462471c88e90570546118441980ed034604e409581ef044d0a5e14b883f9182210c41f84bb08da136449b483f9086472c06484cf118201a403284bb09b23d5488e9057027220fa421c8a71182210c23c87dd11a225b23eec8c10fba13623f7c06900ca484423191068c97192c3f7875f21b922ee88491551f611d163a282ee902322ec40888c1052e18bc969864a9177230425b88ba85df0b1c17748d1a7821f943c391471279233e2208466906714ec82948119022235a3f5c0d903924de403a479591821fac06484cf0f2a24dc00e8011107e048424c81112185204646084d90c7a1f723f5c4bb12d91f7625d88dc8fab04e409b8f728f5b3e2429d8faa8f37141c03480670f591e5614b893708da253a3adc03b10211d4e35994f08d2b02ac3ca46478b461a5231dc5b92291180e2d192c881bf06ec06f45e581ae38b22e6c0d51b5d159e35785668b9716dc67645798c52506220ac3d508291026312937a877b08dc9a643158c7e102216fd2e718e1096644582c715f103864e486b101c2300c2178bf308fa096416f8be1062a1f543ee87930ebe0ef42b384b5183a111431d8c350b9a20cc44745678c7a1a941598e82877b1ac40708c03085e2fcc12c88d111aa2c2c263857d05be2f847418305062a1f743af89c90ce60ccc3ad81c115a229542dc80f8862b0b7c5f082590c7a0384601842f17e61ac418a84e70d4a16f42be8602862b0c5416f8be104b218f44e480e1180610bc5f9847d086612b41de86b111aa234432f84fd0abe131c9248c1d019e3a54568831d252a2f349a58a550382053c896431585be2f8412c863d13920384601842f17e611f421983bd0d62235446886a7282e16f426384e7019e197c2e6855f186a0e842f2839522ba0cbc91242df84b218f44e480e1180610bc5f9847d08661ac446a88d11a361a9ca0b84c709ce033c2e68c35074201fc1ca80731f7d09664e480e1180610bc21984ad077a1ac446a88d104b2346c1a3425998762fcc2bc86470fd61b343f2873908fa2f845a6924915a20b7c2dc825918e2) (ReplayFast.packedGroup 6 0x33b47e9802b1b8236f4075819d1faa0404081807d0a9e3fc41e4896f1fdd03ae6768fd301d604ac5e48f1d078e3a825e4c953079e2f247eb4ced950e4caa64bc3c9255d317606c814900e92ece1508bb297bf039c03f4bc9827e3faa543cfdf17923fbc5438bcb847a3f6a5e4cbc91e3a0f84060807e97932a1c9f38fda840b08141344bad878e0e82560c0dd01b63f5c4a98f1c950f03349a9801701824a5c78e80cd26a607dc7ec82411fbd29069a98fda94270f1c37c49b587ba29724a9c9531fde1a444b049818796358493c496f8bb63f7a161c427058503fe07e80fe92cf066414c8774853f021c14f938292c71a8c27384ce8ea30d7c3a843db87b634124b0cfd904863f7a4a9c0e507c201fa4a3c5db1fdd24ee11e823504763fbc7ec86ed1e3924ae1208fd88e8f1d1c17743c5878a24aa496c0a303210cf619e8e792961226633688989017202c7f0490197ba0c245e448ff97be0c245e548ef95862b0456a4845908a2732475d1531ed60504869488d911a30fa472c141028e0524822427391ca09cc1368ff891cb3fd413790e091bf325c53a811316cd236e4248a0c9143228446d8a2b0222289a46dc10d021e2aca450c99312de044c4c448998cde19c462e48878c5a07323e7c7cf0aa200b403e488380ae0e323f9c0d30fe521fe315888310fe11b423b8b9090ff220c315887f1a31220e316862b1106346423882111a9d220e316862b08da11dc5d6487f88e22e9a43ac875230e46cc11b8fb290eb21d411f82391ef521d68b482451f11214e4c08a8702222902427c84f10a63ca411e8f2490a708fc123901c909f40cc68f8f2a893f122c24f484599e226e2372c6e5108a3dca424d35f136a291241ccaf9104d20a61848bc682eb4cdc0ba8f43047642520bac175047a3cd2413ce2d105221d44138e2d105221d47bc48299c5a090c12282391f0d209e11e8f748ebb071c3ae84da84470e2c0168222902f0154a0647c58612397a2c8c5a50f89129608992b0865323fc6ad42eb895e0ff200dc57b0036251c00d893b0036259c33688db12a6189c194846d096e250a062c3ed0b4a284c252401b8036009c062807c82eb08fc123908a818b009c00d92af0036009c2af80c50d6e258a062c96111b6031405e81e50116023400980230242062440e8091102e0bac0ba88a1058e16444758ced11dd0bae40b80c5017a079400980230242022c0468189103a20a443f8827058e226442481c51e0e0bac82e482791062394a2388269053022c04681890ce2377c6df8de302de213a40bc8871052240412c88de82eb022c0468013004604840c4881d11420b5439f87390e221d5c2c88175107223ac12c892c8b23205c4298259109d05d604881c51e0e05d483a83330b220ba447748a1811602340c48091113221244508ced838a3c1c2c8907490ff21fc06280bd03ca022c0468013004604840c4881d2561258e1e387fe92c318fc013808f011a2584181861d23ce46ea4b0c01b0abe0f1c763495d84e609bc83f48db8036009c46d92af12b3259403e49318c4a4c32466c5b924d90ca62d08966818f16b4752401b8652006c06280bd018e34a400980252132086c43ac23f048e09148b3485782e24042194c95d0651176680b8d48865325644668ed510ae0ca418b85d890af022c04785b70519176600980250abe086c774865b10e90ca667688cd12b2031c062808b011e02342af832912622b6c2ec86131d72258c4b0927306763c3411e88571e523d740b78f6899db23344ac80c7004a157c9a980c7018a023c046931919da19044984ee98116023c772cee91dca3c8c1368f289dcb09bc1398f78919b236c4ac80c7004a157c466863d1dca141ca374ee5911e031c2e948cd92b2257477e88cd0bb3031c2ec8025045a3bbc7724efd818e17549e74eef8a722582410d501104125664ae89589dab031c0628821064133b630990bc92bb02f4009929692b325744ac8ed492c3031c2eb80c7004a08b40488f8d011e33b47ca853512c1256677785390ae62562777c023018a031c012822d1dde04bc7a44eef818e009411680c508c63e4422e8ef71f1d33b67c285951f292afe0b781ca92bb2afc4ae855f0c7e031c8f3933c957f33b44ae808f011a2afc180882099db157c777876b12ce02440478f991f5a33b42ca8fb499db3bbc0488fad011a3d7c2af876b0d4633b44a34eef85b60c5c410495d8ae62572774cf271eee09d47cb4ed5818e00949a98f8b00263b52772cfc50a6e3e2a76ac23904423df2763c0c71136175275cc08f1f3602447de8fc50b2a259c9e789609c3f16d470f48c7805a00ac16845758b6a14a2287c5750a1d0ff633983fc859715c446341098596042416a4eb7934226fc0898970975b08446924ba1975a083c55e4ab79742083c55b4bbd80ae2ef41c54b1f8422083458f4eb18bfe0b4a751c62d0c56163268cc62d1a3208445c44e9f88263a76071843a9d2f076427e4e89a73e317a6e2c0e3083237125bfc5a316fd2446545811114851dc6020877091eb244447a8a1e9d0706bc0d494309ce716fc2ef4e5f8ce249ba287c2110a1d396633786ca9c6f16dc2954e3381ca077a18ac6af062a223a658c1b5196138b6716931d1f0138b6716823b046e45ea716d16f0482468a70ac19d032a068486c4dfd80b637f2164c2c905a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ac2f38aaf0bc53e6e28285bf0189129e3589051094e13f27ccc04f04413e5e335867118e909560f6829d04a92c6658c8fce9f2b18a408993d28f8f023c3e34ba9897e2ea26a8c4bf1aa11db6107876c907f488c41f91b288ff11fc2398471139511fe4df847f182525764ae80ea839b015c0e64d69810e0a549c14cc59ad233127c6c08701064092411c6b310453e1622c845b22193dee309861d0aa93dde05585b929bd0eee23792cf08c20eea796c5a91575218e108857310c52e262d587f4866705341994abb8ae63a424c2c65f08d626124d5c9ab08f22aec5c449ab934611d44d544d98ae213625c9c581272d18c63d58757038e18c497a4afda306477411a91ae8c630a5c26d43338c620cca560c8e5028a2a3609f8f2c91b7022c14448499092236c546810d172528062d48e909367172c57e459d829e167463849a99582280408989a8930b4cc44574911930a2444087810d172126165058985022626ca7bad0790faa436a7b5c2c7042223e27b3c2c711f11236244848c9ebf035c1384f598b5227ea480c90118650816309860b0c32187c1024abf832a2afa0a9c19502a5258e0dd8962970b18e4a2c45a78b422e1213bc5a704ed22262d488889bdb021c6f64d79835e35e2103c511040d00060cf80009d8308ec7604e9788463d625f0c6b91d2d258625689608e4b4d5c39247dd81a62f8223dc16d0fb9009e013847a9ebb0f7c28d4b2381062c8a7aac1b1264d3d46339860d0c2a173c2ac92c318b2003220ac1f908292c4618e8b1090df19bc43748f98b4623e258ec5a316391f9e2d187e68fef16b43fb4d038c4e50ba66bc63f23752d962d38b648587017c1614bfd82762ff223dc0131a050cd623d8334929b11b44a64ccf99ae12ec6674cf9843a08840fc8d40957f035455f492d84de33e2130c2f90182030c648826101ea24b2797c1b31d293cae1568df6855f0abc1184ddf8a02377c2b08e350c653ca625d933a9e4f3c740524f2385821d7278ec5b928d93c5616094a083e718fc9e7931903e64e5a787c58324ed3c1e2d585de9dff071c24284da83eb16ac0fa4efda80631ba1fec4ad07f9276e08389da9793189c5e44e97895e3a5a777c2c103e93ba62dc92fc9dab16b43654d6f8c5a4d926b6c11308ad35a62e085c31ad133166b685bf1add09fe04c925904fd280e3128627198d13fe2d485c109fe180a4a3c5c3128d11ee23d847f08e227aa47dc8fb129a331423e8a028d83021c3604c7380aa0e2a139cc7304e63fda763c8c706c13b1652a8eb984620abc17e4ea5a8ae23f2750c21128ae216a74dd14321d604f47c4492187da24842cb4de18c4e3862311c6231bc13a4610885169cf3179c366873c8a2f18a43ef86770f721d047588516976318a45d84e2d82222c326efc46d089d370633594469b7f0f7421b46a38d464f2a6dec197039535860a28ad682a7050c0a94a6b821a04445354863858e218a6adc5450be1040e21381029a9f0154a01838a98e7024c13990df04ea43d25c6c361255d048e00b8122935f0abc6394387805200b41c38e1f0715214e4298b8d021e044c4d74b8d940e04345c64d498d724bf269ac6410d51299653286a88de703bc3794d29884a3a6a68fc18d009a062a68cc053009e063a495c24d1255342602680ae92c3181430689608a33084428c82d899ef33dc6848f69046e4502684c241046a3d9a67bd13b1eca08ec89c4cf180924c22676c5af0b4633da319c3730c652c9e2838581164d0b7e0e0810d05bd14668308518999b16a42874bcb8b563c223f6c5ab0fd92f260878e1895832b04541810d170d2b0608781111479287625d8d3488ef11dc50e846d14152a1e0da84ca94833424520904f028e3d32520c14102763ce223bc47708e2280a4c0c5b90875251e2d485610a02177c940851491d73474475492b8b42544a438c5b70a5d05760ae830305020622227c44106e6113a1fac1bb099d0d462dc80a48553047c65e429f81ba33b2114c6830321068e0d98ccc8257104c4388e4c82070d3c1fa40eb9fbe0a7c78e8241047603ac7ec81f71fb503ae07580c3053e3c7411d8a4081d73f7c081812b05623fc47ef894701d6316c7f340eb853e3c740758fdf21c624aa075c12b05623fc41548fdd010e0abc7f182931fbe08a40d18fe910da3f941a680ea83473fc47ee808706a203ae299842b15820a7c78e805b01d62a1c1208fd91d223f941d5839926fe04bc9c181a31fa504ae7ef829f02563c7249dc43b127610fc4b0c5b925ad21b61ea886c8aaf14442c4429f9fbe039c14f8ff1136a3fbc00d8063150e155a4a9c04b252d155e06782b117950a7e4da8fef053e14cc29a8fe706c7039c4c0429f853e3f6c4da8fef047a3f7a14fc29f136a3fbc8718960853f0d8c7f3842b136a3fbc9808fe507520d341cc937f00c216f44a98fd701d62a1c2ab8bc9025e3f4c52a930f032e3f7c7ee8fe315820a7a676c29b27052f264da89611fdd0d8e4da8fef0036018c0758fdf047a090c7ed8fd9009207dc017835706c62a7a4dac3e117bd25be07489b4878b0d5c1e2493b887612b421f454f83363b12095c0711255040e49d8fda820313a495140eb81d63f9c6768fd3150e118c22e8fed1dee3faa075c02b255e33b407592b90db20f2c78e8fdf15820f1c1e483c11d423fbca1d8fe481d7) (ReplayFast.packedGroup 6 0x4470f491580224a4a470c0111d2922d60088db69167004463640cf8022033a458c01124a500be008802e80b318cc501806900b231f42d488b118f622d402c88b118fa04fc357862b0a1e01a47938c7706e6423c5ac48b180b231f409f850f1166276463e85a9140601a472488b0916718ac35784af119231dc63f811b18f122c69318a6890f7071486e479b9d5a222a02cc05914062fbc03485a90ff61e343cd92631576268a3cdc06912ee511c51b40ff8226043c4d14059827e18ac28786af00b23c9c43d85a9140601a407f80690ae61e6c55d846d16e11e6e3cd88b290f718ac28786af1e4e280c0348cd9197e16ac3fd87b10f5e1f4c4584059827e143c31584af0d5e21ec4648a030ce603e42cf8be700d21fec3c6837300b226ea46bc37313d121ee33980f90b3e21ea464cee9040d22d63fd878d14d247445ac4707995e4162287c50f0e0e2fa2459ca5916fe336a458c2c1155d21ee03489ef288e2dca42ec5b92575204600880ab1cea20440c7484b84964a5240fc5b902491e6e1b985a91c821eac3e984d715d23c1a155c2690d2e0aac3534021896a0082383cb3f04b226ea319ccc716da180e2d480691575089e113939a8a1f01a462685a915762d4a26fc0691401113e6638ccb0b52143c5b6413f827e2fd216bc5b901560a3a09fca03027e01a423893d4827f33841fc80690b42338c09f9506844f3f743de41f18b7a24c209fc47119c5046e2b9837307da1c1c574860281ff2aec5b540698cda2d343368cc90bf620c44f8406799960b5c67140658c6638d4227406399ba0642010c66f24d1007e17c934a803b03fc0974011903e212c0088021003a04840338227003e01940318c2703b2137c09f406783e2046c46488b2803f089c00f80110236086c110879b03e22384033806313fe472c26f8069122e16140ba40698236238400f80110442086c4ff84df239621740348067287223242c290bb212214e4862485d903e212e23988b4907711046f0483785c21b723d2d211235e14ec90e46dd8d724e4a2f0c5a52031127626b8f07057f12d42de93f684c746547e48237238d07be11d90f283bb08d46c7419d9cae08ec72e411b8236089a09fc06700c604fc0ce8f35046a3cda0cec2370482422a08dc11b109600840ec82e1103e472c91b411b85c2235c40f816b00ca018c00e8011023621ec520846b287a22d209fc06700c641ec799823b20fd032e84593e11e6d0166239916a804307bc7f693af00420162064ca2f213d016602c806301923dfc7fa8fa08193032411d8aa481934d9c02cc81f00420164552823b048220ea02cc02100ce019403180591e9602fe41b8f4880b304fc0648021019602fc0ee818302f205ac113881f1162019c031805904c63e1c7ad8f2510760afc15b8085033a02ec36e877509da3e42131c06900c6127411a8262893b0084458806305823de2065c81f00ca018c9a4849d019608d49ae449d828e050411b90468197019403189128043007c010801104423fb406581ee827f00847f6881f03de0194031801f027e17845608ff8827f207c033806500c633dc67f8149027e12741a045e19b76032e2c282e28043089c458806900ca018c01080cb05823d2c131c45d1f3d032e0318021268a22c2010c021103e07bc470801d003e032c13181390bc22a9484f87a51b7627fc171426380ce01949de40cb804222c4160881f028205240a381ef00ca007c552904d21a236ec80182e28043207c458806500c6217415c8cff00423da486881412295008648a88b110ba0ae405f80cb0192018c00f81dd00421f840c18aa504c63b92552c81f00ce2a940a09179046e4682552c06700ca438448cc23721d12456458885d0572207c0f8806500c6004400f821f122a083c7bc90e1028245e2010c0c9017e00840ee42739dca32ac0a0827280432a940f7885d017e032c40f88e100ca018c0108011003e0b8c3cd80f90b6a02c41fd82630ba624646c18ee49fdb007c0088fff00ce018c7f650098dca05cc4274fff80ce018c40f81ef116201941608fff05c6400c37291cb0d31400e47080c9017e07944ff81dc9fff019c0319315104d3e46034806700c63e442148f8a9ff3019403188e51e8a04ec7984ff580ce018c12082351f1d3ac63da87391d62216a7eacfd522213fc605585b905213fb610d882693ff16dc07c48a38d6227fa0f7c81f03de01a40328063003a004445a8121148232f49c684e91fda228c088904f214e3fbe23190ac9fdb01940318011003a0484520846b28be21ea0f7c1ef2871237631f866283df07bc51688c98926089a0f7c8dd03de160c06585d71192170c9b891e283df50e43aa876b03dd3fae7ea910e9fd314042b08514840b0aac1024fe7a2e619748bc4fe597724edca0b4fe386fa15d2681cd0305aa17ec30093b09ca71614a8585850cbe191e307852c8a17142c0fb852a8c07180c7298646956f2c7c55b4fe1811a43b25d4c16f00012e56a868ba917293f7e1fc8eda9fbb1cd413b43f98ae60fe27edc00700193f660418089201117ae2e085ea8def1bdc3b283769cbf16ac72f447790ce11da7ebc45d08b647ba7eacfd508c6116c9124fd5a44e11749144fd380c210ac9c04fcf888a323a7e3cfc709953f3622c91049f8f134435886a69f8b021c04491d29f5b476422e90f8955f)) (q (ReplayFast.packedGroup 6 0x2f2422746238c6a188a7f0c5ab0bcd3f762c095089fb3460c7d7824123b93f3e26380ce9f970f745f04f9188f24bea7c3c0a327f12ca62d48b289f030aec8bc4f5b9eb6146a7bdc6f105193de640d93ab1f150c0633983009ee30b047b84f7798c611b462b4d558ad6355267dc7ab0fa6127254cc5ab19f50c66359831915313dd6680846d19e53dc615d8af298d315cc6344f698882111454149218a0a053c490413da27e439c09e8f809eb710d494b4e959d2a0f927acc4b11eed115e2b884568d3f16b434f47438b421d0a79bc5a10b7e338279ac79929053cce2b385d29a0f0db44fd40679a0e019a78fc3ed10dd06b627481ac94cb17641d88f1e82ab055499786a6835b29940d686a88d57324419281b50d553cbe9db8bb90d513c969a581b3036a1aa234cc69920da3da409c90d08727257483e435b86b60e4a66dc49919b52f6e4ca88af132520a6615882917b53c6e23988969e2b0bf40d983029c7f105c2dd47d59c7e1f547a148d793d6235c4f74f078b5a16a44cc4f03937e271c4de89c51bbe270a697cd2f0b824daa74ac0e7087934be9158d2e945319ac5144a1d943a3a52692c5c11a61341e7818d071a492f0e60a8bd706122f0a683c36d06e2341a781c36f06e233ca775c5ab1eb13b96312942493c731dc4f14d3fa7ea34fa6a2ccc52579187e2df861e943b287425b8d449d2b28746ab432b81820caa72bc1d90b1e39043398a010c0e31640184e41832a065c22f9323098933668628cd91f952dbe04c8b6e9c7f3dd40a1813d20b138d680481749c3f3ccc11a8f349c3300ac1c54e09a2b63eec09e91149bd7447409c90c28fab1f547ab4dd9848e47da46ec6b711b936ee8d7814121d511869e284609b6f36dc29b8539242d36de8d58535236936be8b18fcb027a447a6cfd35b068d36168b6936d1efe08ec8bc4d838aa20e82064cd83047603226c1d091027243c26bcc3ab2385088e29282229aa303549a74cdfa3b2475c1d58f9c944b17045124ccf9b3e08ec8dc83ab237d2d4e06180cd03bd1f6e5a98ccf096e337a230c46124150efe03983be8a2b15fc93b44d98fb6179a240c4bb111111867d783ab2421115e31387df0f720dc428a85fd1dd50afe26c82bf09010eee1b683ba877f0db408783bf08c2115a6a1cf7327423dc269ac36d072a0eea68dc25b1161342e2fe845499ff023c045828e939320047c4464588823f3a23fc5a10f610ce619c864508fd0ce619c89c9169a0bcc6084ca780e6193219cc57b0b420ce258ac3dd0b1929be03f88010a362c52535d2ff14d6277251bc22f002e4c224a6c23b23a903fe07f894d146d0566098932b01fa05620afca6f28423c6c65340238046057a464c4b1119124b6069892c870f00941c349178aea245a00fc1b3003d33de2d48fe899c703a46bc4c878cfa321a2bac5090ae90bd60428fd8840b0bd410248eda70e0054476867d0cea0114023806299c319b478148c1aa022302588c6b50fad259e0668b1083e715fc0f949218b4a24820aec2cf02b90e1e00b83868de7051c37945af81ba259a165c5af05951b1e04486c6910354044404cdd8ce2416a537ca6f12fe071c54d40a9803202a402a94de99b711dc90d49f786e20dbc4fb4cd98272447a665c23d23b933263488348998f0c5c3e34bc983b212bc67a80f5031929a6340828a868b4cac9db81ab068925de35983171a69187e2e08d628007187c30980031ef523fe25d8bc882bf00ac00a8a6912ee096c0af80ce90af23fc61c46d19a861b4442b9124998304444e64a1d897e2872462c443118932fe31685b507f932be07a8dea8aeb0dec2ba4cab809e014c0c843578a0e4c641ab9478990312bc96b4c7f8b6e4b5a598c5a10b5a2cc263ec5a10b56342a4d9c5b7136531ee061843c98f3030c0574c7794e207040e28a1a98db12dc6ab4c4d8226378210fc02d0032087a5e4cd511a652dfe71f880696ef0da48b54b7387f60dfc05494de96e30a2c7cc828c96d706ec067427f8b6609fa5b2c4bb25e23c62401c66b10052046258881096b304dc6ec4b53897e333a501c0ab09620632500c6b927a126ae5e98b7717ed268e18b95010812131c31e86b3062e2d4a3e3c5d30d4d14360e08f1486031904286862085bf0b0416f4285862e0a14411817b060118ce35981d703a20cec54c80ce86830d04319913d02824332319c3411ec9182e1638b648a1f1404750406380c6063a253c2e10691113e192818c881318f42538366827f231c5c640598c66143c02c8317027e505c25a8a03089e182c5f787c7135610223e3c5a9129a01a43e3846b1136157c50047c780d21f1c3008e18929b03fca2447c780d24ac2204c06916e228dc4d181c30811182e227850f00b204fc305894d092e226c2af8bef08821f1a227c50f00b20c5c09f94170c7a540435984c7089e2d4e58880cf163b076c1a3444f8a1e016418b813f0ce64b0407c413f827e113a44bc4411791182e18b86b31e4e182c30282fd112e1a9ca5c80108f8f2f9c58e8bf2802300443e34b0b80223f82253c011094d26ce00889b295d30044797438780220e1a286c0110a192b060088e08955f00446c24aa5802236ba534c011292529660088d1a918300444604a4180223302517c01119010856008821493e3004458549e980224ff24ecc01129ed25de0089502922f) (q (ReplayFast.packedGroup 6 0x1d041774a7b83863632517c78d1a1516ce2d986290d9526ae314866d19c217fc958495d8c721704a574909881a0e12474c0d915bd1bee316852f0cf618822d1d0ef1956168c57282208b47168c10e46c18a4a0e122aec54512110ef61de8d848aab3e147f5454b9706083458344098926102222fc58d1fbd0e4e25d932d17090d2e1a784051a522bfc04e42e9874a0e82161c6252051031622280c4856325741c942a5810e35c20f6d0251579067e655821a825b04b469d8b2c825b08445d0405f80324c24050812d00324c243398675005600b40cf805f0b9e3d4462c869727fe150c200800d0ba24ba43478a2f08be19a430383a71d3e1b7c232896f1752163a02fc0192612067c2e386e9054a017c09686730cea00b430382b1001a1b141918bb70676109c2e88e030b1e4e8c0f685952606390413586c085631ba430a860d003200ac01683e7258628bc381855d0cd2176c1d383ff11d21b7a0cfc019261200ac01693d926b64d4c2e886070df6100400680cd05624e9c1f38a2f25d2375437487030cd2117c201806108563a7c0cf936108c904b600c93090ce619e433a834b005600b42aa812d27b208bc6ad935b26a6152c2e88de50a661ba43038fdb080203343478087274e26ac9748fd31b3e117c93d8a7a825b19cc33a802b005a04b462c869727fe10042e892e908be0ba45df412d8b8e028430a860d0ce619d4015802d0dd233942ae839106be1c0c0068323176e324419d812d0c0e174454a82c28aab1854306867307fe3de47a886e90aaa33927bcd3530c0e0ac42ed86e89edf18b433986b3074531362d68c4c9e9318fca5d4f4584b627c277cd2db18e13a1e331863f0b11391e31f90548f6f071c3db4d8d890a391a3f7c5070afe18fca3c807105624abc9e742ad862e16dc35394d50ce61f1c06182ad068e0a343f7927e8c63044424286311ad31ce43c382d50c0251ca13bc2b904ed32c63148ef899530aec13b4b1b818e3a1492d43538bfe216a13bc20d04ee0d4c58d4ca588b2118c88f4aef85820aec577448388fa120a072c0e51b1900be10c8217005d31de33588491be1097e5a38b4304be26825c5cb8b18ee3f0c11e8f8a98ef091c7434b8ba3e23e7c11f919e96ff3e9c8d3823f240d29c6030808908464e0a290c52121dd26be2b9815e927b06440c680f5127920365388c77038632a237bc57f1c6d1a6e6ad89ae8c6f2c341068b8a8bd73e3c1d483b71edd13fe65884d089b718a433885a10b8217ac77c87f5100e4eb434d84a1194911a6220846f0fd9119e1068cdc872f0dcc2b984fe8267110431b84bb08da2e145bf8469100e202440687870f261ebc733846709b6010409983970ded097e23684bb08822e142348807101a1e1c3d7825f1e3134fe35c8c268bbf16842ef4c958412337209fc13f255d309e316906697fb18a49e9428795ba0a1c2754a8d8a860e824c6c0d71ad10bde17b8e9283fb32540fe48ff91fe34fa497c1312656005406092969037206c8fb491985760b044c6481b9fae43fc22c90fa877b24641de881b046a3de422e8f4890373df422e8f46877b206c120823b125d05060a383bd02824122472cc2711ca2a345fe81451e892a364728a8d1e613d2ea8f91949233419422e90e112323d2a7c2cf851fa926be44789af06cd3e3e8ac83b11ed933660ba8cd91f1e04ec0a38f4b047a3d227c7c0c91f1e08f47d04cd999b204ec0a38f56a0d729541444e19802a3862834c6f10521419e2da9256a0cb3de48bb5061855e17c4447505f80b601847d5505d885a10ac9094937a14e3ce41d590a484531a0c114818f035224da82dd1ab085246c2455c8ab260d416642485c310a50a7602f829c965718a459550558afe198214ec1ed053a1b02799cf3306cd245e2e5802f0432245a829c5a11899391e72392ef115d031625b80c4a09b11bc626504b8cde12dc4a143838b5a15ac2e183829ddb16b41c1ceed0705411625d8e64a067189c3148b6c9ccb135c732933895cb2e7c5724d27896216d464943a389620e8a551caa31a4e2eba818c5c31acd349e0898d26a053189c3148b8aa04b2c4c0898a328b3308442cc42cb8a0617041654b5d84222d727c8ce6725de3e426edc4bb0c7219aca158ddb10b1408e108820f1569192627084d7097619224aec0eb12ba09d484b4989841e08444c4501d8d020d2280cc37116f1405e31c84bf1451115e2d48456921719ac4854b7f96fe2e1280ac6f9260a1082666c625199922ae42488ab10a520ae12e882a93f72d745a647bf8f7e201c4fd48db811e236a809d35b117d3b968ea917f04823e9a666c6cb29023b9261ed40f0649276e30692b68c4700b496542ef98e2276c17745a3962e334a12ac72904a915be2b78c3d0b4619b43114c3d999a2d32070c0e1187929863128a6088ab0dcc22a50118cd61b2a4fdd33908b214f24f7c9fb140a0db44f748d793ee235a3cdc1110f35402e339927b001a1c949df87e89e5319cc264842f1baa4f2c0064b6588f22d924a1c5ab128539ce2d58e7296e700645b94c77865a31da431c5a910c526a631c8f2884c305ac4d4401f84c2007a804c19101ea3242195c0c30655400e65884ce86570cac1a34fff82264ee27fcc2e106853fd61598346918f231c1b24fed802e08ba62ac6710cda3152622cc4500193fa60ec84af089f) (ReplayFast.packedGroup 6 0x5964eb9142814f02f48a180a713ae4232053d1af260246a405e914300aa04ec22690eb03564a6c0b28683096205f489880a7235a31ec1cd40a7a35e029c80f840519d612342508f7523624ab43314165820e02f48a191af027643ac94d80a71d16063a053c0bd22863a040b2818302f6061c84681df078a029c20e83891f124aa48d7813b21d6253c0928866878b077c0f3c0550879077e05e914302ca060c84684f7235e051c1e24165817a450c02a86f11f1205940ef84f7235e36ec0a381e72119059637881651f110f163788f8882cb02f48a181ab21d604e40b241e7809a079a0b2c16521190e2605e914302ca423409c82e721d5087e8d78dbb028e504c84641458dfa052a05ec055017a3e240a290eb026e274c8464145817a3e2410f908d028a0d2e8d783df04df015403f421f817a3e2402a87cc82df03cc44991a9006601ac1d2928d0df24abc74591ad10c244c40b5834a817b01ac0df8143211a3b6474d40bb82a644c204fd41321d5026e2928bbc80ab034473e8e8101c603a4073919d203e450c7c480830066016c04d91b5017a0154120807522d20e9431d83b91d8220bc04f91ab251a087c2928415273e466c4848295235a108ca03409f813646d48ce80e71f12038c80f80bd00aa3b0401980d100ea0e945464055813646d40738f8901d2450c071901f233a034406186d30daa1b5c9cf85c70c760e24846826f00aa1f8c8d483b72366150c2e94055874a3e2402d8033010646ac946905b076201542d7898d2366469c8cd809f22d2179405d840302d605bc9668ebd2261027e360852508063604135809e84df3e241dc91af0066139c1e291ab251a0ec402a91b31b7e100c2f2809f22d209ac13785251b02466a1e2c3b9235e0e946e391a9151a0edc8d943b9876a0ee41d791a923660f148d5463b840646bc1da83af2352185e3f191aa8b8f4674071901f01ce3e2404d91b5017a1b549cf83551cf639fc24f855f17950d563f985e504d609bc1aa916887131b549cf81730eb61734496916904d60d56795919a8407066c0cc91b112c6469a05ec0e71f1203a48a180c106a9026e04d91af017a46c40608ef6817b03a48a1819b01c6407c0738f89085a467414d809b235e0e248d4805b04061b5c12391b307ba030405e928d117e325c37c91ad1b4e09ac98140bd9f12450c1aa87dc81370e248d4919d0536039c7c4805b01c6407c019808301d2450c06883b518ba1b4c04d91b1085a066c3ba409b81a2039c071901f01d2450c1c491a91f1200cc1da8c5d117e1b549cf919d018602f4898816f125a026c8cd826b1bed02f636a939f0da6467414d80e71f12016c071901f010603a48a180d1017a16bc3ba91a7032e43ac3ca8f5502d624b417c919a817b030406180bd0856109c8d591ad258a27c495f4389a33a0a6c0738f8900b6038c80f8033010603a48a180d10fc646ac2158389235e0ebc62e86d30eea065c87580c126550e263f191ab0856467414d80e71f12016c071901f010603a48a180d107a6171ca03939f117e087e02b80331d8214941c4821f04d6027c20186c08b8f03a48a18195032e44c42c5ce8b21d50e261c48c730806317c84643559d36050c1aa908c8327142c0c943a38c561abc79342278c5a0e8a107c2bb041e15cc11344fb8d6e161452f44db831e092ca0244658cba47b21bec21d22e50dee31f849a86bb18fc32f40ff81fe27ac53c810d16d902466d985b7000e18b40484325901a278a180c46f27110a3e18484da84ab16fc0f2422591c200447e342178a0a3cda048c68b083e0a42003c6150c7616dc003852906fa1064048807b01861bbc1464091881a1c9400640078cfa19d4017840304d6001c74c8091042e14941408bb70d2e364438e83e725861bb4381937d0cd2301c30384650dd210ac01f8dc31ebd024630c86150c1a185c2db86fb08320a42003c6150c7600bc2db8007051e106474740078b6e0a342928673005e100c1358091266a1bb493d800d0cd2301c2e886c50dce4ccc003834f1a5208942e3877b0b2a0952048c02f04d6024214ec3391989075e720858e81234cd4376800d180e1744303858f0d8a4ccc0ca80dd0dd2001c2ca8427053a171a017c62d0156075c501802f1e3a23346938b9f019a09a494a402f83ae39d450180f5005e4a2c16b402f812219e40eb8e75140603d4046862d1fe200bc1bd869506ca0bec9f98e9281233fc494a81d71cea280c07a808d005e0dec34a809127e60c92048c1d71cea280c07a808d005e15d432792950c1e18ec3098611012218b412d815b1e8a27a435d83010b15079619c8c3a83af02ac25885b70c5a075c0f2802b003213ec33a835c83cb075c05585b70c5a13ec9ab8b9a83af075c63780910056006407481e5019a0484408435d8242018a0ebc0e906b9024605584b10122245c7f882190a4a1a5457281d703a2033c94a825b187a063c596802b02412cb67f889170a4a3d62572cff11cea33445014adf8cea4fcc9744917922e024604880bd11220d7248bc575122e2b7c73a80f514052b7e0eb80ab0aea245c5e48c6f06bb1a541be843e85df18a433885ab17120d7433b93ad037e0bba425c3050d521a9c25a85bd09ba0cbc2f143338666041c6388737275a212c6204333896202ac73a818f037e0cca233c5ad08cd2a563138d0285df)))) (q (q (ReplayFast.packedGroup 6 0x1748d78c5d0daa4e7c004901f02e60592004c6d510d21b4c35e86d701b200fc846803500b606ec02a88e123360c1402591ad014e022c0288dc511662dac135816b236a4a1c149919d17660a9412b8e8d0012065408b411da60a46aa02ec05d2361040606a80d91392407a02ec05515b20f4c1d2804b235a04048d5842300c2022401f908d014e01548d483df07ba3e248d980d900de50ec00d8db70da6080c3ba8293019e06d40dc913121d605b402e410180aa139c6f4404b8096284c0b8901f0202450c01f908d02e604d48d480410096029c1ac840315f23e24946811c82e3104c080914306b2012a080c04b00aa040480f84130789040609a804b15f204041d286f92519040601f804b026a4234080913102e22be47c491a90082029c08e840309190406025826721d604048d883891426012a09ac04b07a6162a07dc17d235d034e07d81348097012c99a901e809746bc01f908d00aa024c01d804b228603540b9817f2362034c89881b524ea0e6c8d4844d03ce43ac5ac84d3150d079e3ca83c11b4631ea069c04b228605fc8d8803f211a05cc8d781e70372034c37a821e81a71c64159404b80960f9c069816f845646c2025c751009609ba04ec7272361012e8d591af007e4234053804b07c246a48d9844d02de338c3b1809c82ff0f9c06991af08b205fa069cf8901a60c3c8d640bb807e42340d581b10176450a187d1af1f1201541af843d007e423401a80a700aa39f474084030826103c2068411203e46a41da8075023a1b4c36a816b02e605c43a6939f228644c422d8b0b1cde43ac149832d067e364c8ce91a705ca0d540d3830f0d2646d2248c3b5089a27aa1afcf8900aa0d7c436849e86bf134c8d7803f211a00d405391a9076a113403a86d90f2e116424891ab06be325c2bd91b28b5f45a413a919c839713dc0e591428b1710341ac8d7f2285123601f908d226205c47c480d300aa46a437991af078b13dc21e43c190264faa1acc05506b23e241ef843a86b300fc84680d906b21b6438d83c102d605cc3a2901e8783015421e81cb814e134c27381cb033646c21acc0d9007e423401a80a700aa01d41d2843a843f00fc846816d01de029c8d7821f15ae3e2402591a8856746740ca805507360a1c8da82b3258646aa159c195010a0184215829e850f029c159919d01e6469a025c35900960f5c481421f807e087c84641e7807e42340f38f89043f036437992752351079e875845d02ff1d448d540f381ba172204ec57b1415013601c8c5c807f047c04e91a9007e407c0c1914302fe44c40ca80bd02d6134c05380551cfa3a040268f89007203640e587190dae01d41d283b5235e10ec20e8e10809b00fc80f804d00aa35cc7ae91af007e407c05e8e7d1d0246ac079841d03cd03ce7ae91af007e407c07980bc83cf13ac0b7c459236103ce02a8e7d1d0211648d8828708760f846cd409d807e407c0c1914302fe44c40ca816b017a1f8c04e809fa6023e2204ec4d3014e03640e5871b264a014420c8e7d1d020a04143919d2336416c6f6403f813a44c404f914301e63e2401f91a9017a39f4740816f235e0f4c7088417070a148c293887482df034c0b584d3014e01543f191ab075e1f7436a86d9273e1c6c0e58199234e2ba48cd8165925a467204ec09f228603cc7c4803301a600fc8d480bd02d6134c0538abf0e321c5c36b939f0fba02741d284030251027e05e809f09da13dc8d8845b235d03ce01f80f1a60246a201fc03f01a603540b28f88807f02f407891af01e643ac7ae803f06d205ac26980a700aa3e2427b91431b7a1c6438b86d7273e1f74a1d809d251a46cc20193da81e703c48d780bd02d6134c053805501e604d48d887cd1f1213dc8a1819b03961c6436b816f0fb903c602a80f121d6079c10f9131017a134c05383b50fba1b6438d8abf2826450a10fc7cd1f11079e2c580f1807e05ac05e84d3014e117422d91ab2362079c0bc91431b7a1c5c9cf809d080603c20f3c03f02d602f426980a703ce100c04e86e30e3636f4276914283cf44c401f816b014e03c404e86e126e61e9a078c405258a46b205ec0a700aa077c1d283c1235203c405e816b03ce100c209901f007e04747c48f5d07961f3410f411d8fba034c6ba40bd81e2015405e84131a1102f605e81df203e04740ef83a5014e015421e84030fe609ac6bb411d874a407c05387dd0daa4e7c02a9169087a100c2f2919c81e3077c02a83c501e61f3424691af07ba16bc078811c8b5f0f048d48055078a1f347c48039235a077c1d280a702d616bc80f87dd01a610146ba45af878a12348d791ad03be0f1c8d5842307ba46cc02a87cd1f120f048d480a70306450c06c856b00dd123602a83c50f9a127c1e281df079246ac22c91b10372132a20ac293019d0f160ef90eb078a0f741e491af08ba46aa1e2c415078a46ba078c05310e9017601c91ab00360174053805501b2065c3f5943b00de1b4c6db806d0eea258c14991a7019e0c1c0da80f1226110567ae849e878b43ac22d91b108d61ff423b43c183be0f4c1e08817043f46ac8d7845d21d502f605e8f8883bf125c47d91ae817b01544e940a7817a450c0538f8903be087a1c4c4632355077e05e914309ee4f741ee80a71f123b048ce40a795f202f48a180a709da46c48d7826f030f0f2c0bec4592355) (ReplayFast.packedGroup 6 0x1b543b0876506ee0fcc28884bf00b227d2020c05511cd00ee3f1800880372be400483cb000a450c00d90eb0356318200dd1af00120f2c002914308b60272004c00522860b9c004401185f22eda004d0eb235600148a1846302dd0016002819b009646b401f908d014e00248d48041002200ec00d83a507be0f1c7c491ab01b201d436b8a70803700248d480050336012c8d6803f211a029c00d805b203e12dc03b405b8076002402e91ab00b63834946405d80f600ea02dc011007e423400491a9008200140cd804b235a029c0808a710dae017200dc01b0076004402591ad001246a41a7803f211a010400284250336029c04f901f00f646ac0808a7100b61b5c6ee83f306da017603a805d1f1101ee02a8e7d1d0201ea04fc34f080a317c57f83f280f74abc00c8ef300db10744c08e4c80b7004402591ad000a10940cd808900c20404a03401b807e423400491a90082001402591ad014e016c89880ef02da128400d811880b7037c053803f211a012c8d68005033600248d481df09a601dc80f803b00da43ac706805a80ef101440c405b89a6004402591ad000a10940cd8089014e3e2402d88e902d64faa036c03b03be13bc27a84d3007e423400491a90082012c8d68005014e015473e80ed16b2045c0b5901f08c646ac957802b0032059c0578ee9015900ee8d780092352012c8d6803f211a001403691310076012c8d68089001246a400284250336004402681871f1100ee0448425033600440268f891d1600ea036c0ef02da12846b0801b988e11ea008c00500aa00447c4801b00ba35ac8d5405d800a11641a5401b87960f7c07d40118526001402e801b2356118c87580112339006e1d28055078e0f248d791b308b6006c875806d019d01760358009235239f4740805d076e4a348d983a10a86151c8da8b8d054e0a848d3820523350176004806b00ba02dc01f908d2352010405380750db21c6c24b81cb02d603fa036c04b235a06c442180ba80bb3e248d4803f211a029c24891ae8023015414c82950536469c8cd91b5011e319a004c00500ba002402591ad000a10940cd8089014e4c047c4805b00da44c40d8801100ee12dc47440118fc646ac980806d226201ec02591ad00224c047c480d900b60e940048005084a066c04480a711d2501c2698ddd1d2e100c21b407b836201de0468055082901b67c480d9007e423402d8009009646b400284250336022405384a108f61c2403687050e2a072415b919c80230044898808d00ee06c404f804b235a001401f908d014e015402d803501b201d436984150a9d01de002805da1d6118c30b4011800a012c8d6803f211a12840a9809e801300fc846816b02e6371480f4005809646b40028423235600243f191a8801346c402e804b235a001421191ab084e46d400491af007e423403b8f89006a317436c871b0daa1d9436986bd01720154226834f06ea100c20283eb07d2407c0a9808b226206d400880cf23360a1c8ce816b1d1a50dc8b44077a362017402591ad000a108c8d583cb260a46a401d81b918c100ee01f908d235e113402591ad014e43ac0768801022e407a004d1af074a4c148d483b30075001600291b500ba46bc00483b91f1203c400291b500ba46bc00483a5074e0ecc8d5803b951a46ca004c009234e066402e91af009646b4044803f211a00ec7c4803501b201ec08e403b8012469c06f8077007601ee14c919c80ef017403091ab235e00fc84687e3079646a4226890e807700248d3819900ba46bc02591ad011200fc84680a700aa4e0c3ba87670e2a00ec80f804500ee05ac0578403233a0cbc0e784d300f61ccc1eb91ab0ee246a203bc199009646b404487750e2a029c03b403b833200fc84680a702e601da002c009234e066402e91af009646b4044803f211a0a9c00291a901a6407c01d80d50206027c08ec05b0269040e00291a900ba46bc1d281031f120ebc08e410381a6407c01f908d01aa00148d48009234e0a9c0cc805d235e012c8d680890fc646ac03083ad280e46cc9cf86ed0b5e1732069c005235246c402a8e7d1d02040c1d280510832034a081c009234e0a9c0cc805d235e012c8d68089007e42340818f8900b600d406c8135a6423172081c005235246c402a8e7d1d02014420c83d701a726042758438800b00248d382a7033201748d7804b235a022401f908d014e11340268f8901a6001403091ab022e407c08183cb121d045e202877281a7012c8d6808900ba46bc00491a703320a9c0268f89007e42340698103203e03542028e89280d040e1d2880081a701748d78009234e034c06fc0dd2339034e02591ad01120664153804d1f120d3c01f908d089a010405393831b961d9c38a83750806101480f8d9702d601de079919c809b016c1da80d926420132004c05d235e46c402591ad007e423402a81bb11c2466c00491a9008211341a780771f12016c1da80d9009a1b5436b876506ea101480f808b116646d41528195032e44c406990ea80ef00fc846805d235e00248d4844d2362012c8d680a700aa01dc8da80df1166407c04684050ee603bc8984077801246c40dd805511c2012c8d6919b0b2a46a402a919d022e0f8437691691d1a1cac03b88e70205045e8ce85db2365002604f805d235e00241d78616801300fc8468035236206ec02a88e12336)) (q (ReplayFast.packedGroup 6 0x4a4446e80d30b0a2fc2023c6b7145a4a4446e80fb089a02f40698585008e039423a8393060a16f49428b7c808f355c673847521560e8423080471781039623a89a881a7110c07d86b72522157c46e8a2d187230b4108866b0b52333205ec0bd088603ec35b92910abe23740698585159e0da49dd8c2c81a7113446e8c250d6e4a4446e85890a22110c51682a50d6e4a4429280bd06d2110c31488dd145a11d40698b33041a460a069c4750eb2242c2d68b0e817b113435b86630c1a23749488a2d0c560d0c07280d308aa500c98988cd0992287470790ef0179115622680fb11ba28b422a44718d6e3a1c94840d38d6e4a4407288dd0686113407d8a2d0a4a11c42648a1d01a511c62648a1d017b02f48c282371f6111562648a1d2159113646e844d0b5616b460088dd0d6e198c4b08ace889b1b7422186b725222374516844d0b0a303c61c866b0882294c8268bf0889b23745168c390cd6110c07d86b72522157c22682111999113646e8c2c88930aec5b7444786e62cdc22a444391ba2d2a072c0e506910d0e1578342887b043c4d0425f91ba1adc2ab929081f703ec12f843d022604444b8443d81f610f452644399816120421c8c0c81f7111c46e86dd0886302c4df847901f5110e36e844904be111c08884431385112612f88dd181e04444e3425f887a097a223ca2d16a2330460a4443897611b4732425f91ba28b451a8b5116961b742e1825e887b03bc4d080ef022626fa21cc585080e2fa2216cb4908da05069789146827719d406a40bf81960504216813b017d032e06593e51c3d10b60a08912884f0aec36144158b0a1daa032c50100c9104e86a8f6d027241c2208c3711561103e3be821a880f11d482243f38aea188a1f5c63f16410e1e24986b50b0a0b6c948425185823f8203dc5070afe0c6403d852d04a20e1c9a943e98cda11fa005c9bb0ae2262c35a862b095a3ba4108800b10ba01dc1f9400b842212b45ef862b0d6a3ba42d489bb0ae214441f5800b119a0fa44e789750ce20b1c25289dc87d316a42b882c107d239e479043e98ae20fa2005c211001609241f9c9cf1ece27921f5c5b9024a18541ff85930b12188c5cd8c59261e335a1f4c9d112e60dc4089821105b21464517873e87af18a466e867704121d2c65d828a87a7141c12843c58b4240ea1e0d307074a0dbc1b888d714fa04345bc43bf8b6233721dcc4af1add0ece2498494875b183c7f1438980f60c320e4c5eb03910d2e2be834a84071ad410140f3833203ca08cccb50231064e6ad819286ef438c83543758d722c721afc5070ded0bde0d982f686bb395c36e4359810635421aac0471eb506b627c81ac8697121c1df433f8b4a101a187c5ad1c0d088e02b8222852f044c221814f0b3a0a5c3a3430d8afe5422171c32300be33ba03dc57f0fde15d403d9302854b0a945f742b38c521b2c54a92df06d2547416c42a5854a0a9e19c8bf4854b26ec5fb8069054a0a9c1598a4b021a0b8c15b8ac485c7001c5f58c2717d229ec5f642b78c523b541069368856700bc70e8ac5177e32a45f942a780d21ad45f682a717622fa2153c5a117e50a965fb89bb17ce16ac6e08be8854314142f042958bd252d2128c63f0afe0d5c296424f86f2492a04bc5a9153102561f685a5029e1c3c3a38c7103321cf439b873f0f921e649d6871124aa12a46fc81770bfa111c224824f04a2025c04a8597085a1b22149c62d26ed0a1e8808fa30272428a10dcb550c36086a13bcea10bee3cb2137c56b23c1099e7ce865d1f45095e039824984220b041248eb10e3d087e0888c0a8437302c41889d4840b1e6c60542038d5e1adc41441e79ec20ea47b141df819a174a0e7c99d157a044458941cb991a22fa0e4d15f22b60eac7b941b18b820e4a0d5ca2d0676505a0d2c2c10f89065e1b985010ac233dc03287b50f7d06562bf835c830f12b4774417f85ce4edc1a3417d947e298c12c8a84804b00940099099043505ce0898a9482e303fc1ca885282df1e2c3c787c90e8244ca0b6c3b12165059e50a8d17090e33520b2c46f242105668f1918904823ed20a9c94d1f4d04d66db883e823b1db4597820d175d01764c4805c8233085417e41179b1621fc6d6410383b6075418c80ce82033b64518815881f7411460740f188da189c48540ef821e04345a140ed96a212fc5a240df831a347c036c0e300d90366400893c81ab18b463f40d3a10e424c11b8f40817712c405584db05ad02e625693fa816f3ed411d91e2814f1eb47da40778ae601da04fc66b1e590276678906880f716dc4718a5b03e6015c3a740778b520b0479683310bee216a02dc5a904222aec2fd856280ab01542b7805a80bb266410689ac80b7016c577805505ba08748b984710c6d016e577805b05c6478458a91dc80b715ec02acf71043a04b416e91728097145c4fd4041995a35645928c6304ee2e9a01fc3391ee100ee6da8e71006b0904761401b803600d47e88241233100d612382431f05006e8fe8fa5048a45f2004d0cb2472448c917924122ca410c91f813b034a135403b4005800a006c00483c9093d00160029143007600d404e403b807646a400d8f89000a450c02a83b514ba46ba01ac01b1f1200148a180a71cfa3a0401a87dd061a407a01ac04b235a1094020803b23520d3c01f908d00363e2401a80a70da6) (q (ReplayFast.packedGroup 6 0x13e00080bd02e2013c04786b7095a041408f82539a72077e0779082817b20f40b8804f0002023c35b84ad020a18ac1d092af0c7e218402f83610cbe0b142af8c5b017e26ec02e82d30e7e1e340ef9307017a28120efc2d30e7a1ee44dd898b11f215dc5044171800218ac2178171255e017ca0185ee82e31adc00084ad020a023c027842f03b229bc31581710c7e197c2af8039190234e41a089bb138a0a8c464898b0eee182c4db41718d6e0e0c1d083bc809f1adc00084ad009e04161738bb909f9013e00086b7085e2f7c0ca83a1009d023e35b821d191a06542178131074233c4027cd3f00731b7c262845d0d1d000635b804f011e00041d6821c80031adc04783eb009e00e400081051a7205c40c180ef089a270a082c5b501a71614725408f809e00e400086b711f6023c069810502e303bc8424105841a228484f8241046a3cfc51b909081a7065469c908522f2032615d88a0811f4c0c35b821d032a0e7c8718cf1191a04c40b882230191013e01c80010d6e16e40828253011e034c027865f07e618fc1cf90e302e32e2c0b88174809f034c00085b9020a094c04780390d6e013c0ca852521c61adc0bf83a1019323ec0648ccf1e7e05c47df404f800200e412985b9020a023c06980470c4651a433e862b0caa07f4110804f255e43bc09888fb01fe0a3452a8ccf019103fe0778f3e819326ec07f80c91e7d034e129804701a619542c285831e0a10c420f8aaf14b2132c0ef888e883f034c2c18253020a161487783c9026200042dc808f041200e4264841f037e0dfc47a88ff143a23f43dd878d0f5e222c605847909c1107e26486b711ca0d1c47a83051156415a1bfd057260e2124444885281a700042dc810504a6023c35b865f07e6183c31f8fe31ca2107c1bf8cf8811f1adc378869119e2034c24a8585011e197a129c5b920d2094a1edd1c110a6415a174c9b51135094e2dc8cff020a19f401c80010c56094c26492bf24fe1adc52c834684a7011c35b8253032a392c32a858511f60f6c174845594aa0a2a174c26311ea28743ed839500e60ba47df43db8d6e3cbc1d083bfa0c20ef2129c3bf01de18fc12943bf8d6e197c1df83671ab6032e07780ca877f03bc1df821111fe3d0412090a0877f421c84288f5030711cc23c8c0a820b16e401c80010d6e18ac42e881f13b61324003865f020a26d4251859304224c1a082c62321de04c408286f107b6537a082c6e70dbe116c262403980021adc31584b11e4e060c01c80ab00c643bc7f84039830612c4080862b0d6e3c9c000810508aa11c44c589b7077e00e2238c1830d6e0004258862b1e4e04040828455043a044460584791f022b1a22ac20d042238b402e42a39efe464420b83ab2319041610e862b0546379c8429083208e23ec22d9087020a4ab4763410580fa160c3ff4001823e060c31586b702f23fc40838f2705462e04000889908aa11e408244558c364ac2082ccdd136d000608f84b108c211541d281830c561adc7938107020a000440f82a288c3047c37889d71279000631586b702f2047c2588105024a207c71f8000854708341088b1f155a0a8c5864455823e060c31586b702f212c4a0188fb1a9e146c36f881f1a723dfc8c6800107564abc8c8418381da13ec47d4179823e4a2c64690ef000e233201ccca9144500068c680471db243940b5832d1efe00e43f5913d0676060c0bc918b1b0a45e480d912f14aa00048b8444d88f2271475289c6888712bc08081d919ea1bc447241058dbe23b4073929681db1adc11384fb01d9023e2db860f125e3dec04783471366373c08243ad8b0a0eb432f425381961bac117823106ee094c00b8c7884031bac1008eb888730c6c458441b81c650dc20d812481df3adc0778a4d022228d205fc0bf1b09101e10682d90e7a1c843264383855e0d1a180c66b07050596a018e512626224c657852a8267323494540fb8c46220c72840ed8cfa29bc36f40d38522012467c404781a6011c35b9291145a2d4407d8b490b0a2cfc076933910121e4c1808b4281db034c51680ec81f7034c5168b51008e03b444440e5a1de4a2a069c0d30d6e4a441ea80e501a60da4023894701f6011c06988dd073a04cc51682a50dba047c9c2413388e2144435b88dd01a60e740728047252228b4152839502ca10e2072c6b7252228b420385110b0a0a9409980470d6e28b494885850a220a941ca88dd01c9101e5168c33008e03ec28740d3808e28b406984071866140442d87bb0f1a305444589cc880f1adc51680d3008e237494885110b0a0a941ca80e5026711bc60a40e587424842069c629008e1adc9488a2d026614442c282a501a6101c072425f8ab62c12099c6b72522198c30786130c2218ac94486b7008e110c1d285c30c5203ec948855f0cc6097c16c873d0d9a2c140998acc84bf1adc02383a50c52198c69c81338266097a221c6290b52097e02385c30d6e198c31784428267170c2d485ab17fe258460681331845039602385c30d6e198c31784430b3e16b4a4889db095a2b2a069c6b70cc603ec023840701a603941ca85c30c524a442af862f0c1e21c4104825f017a110c2d08c1088872344401425f8f161e3c3e0874125a214f2072c66b18463034237883b08d216b45ff89611599034e1d2825e817b11bc976404791ba113461280470d6e) (ReplayFast.packedGroup 6 0x287201cc013000210da012d0e3191a04c49458cd880372adc02e81c31139004e00480010026006c74e8cf48037002400984af0d6e07640828a6f17c218aca0192af0072320406f834701ea1a8c9e588230d55004e004800100262f34995401381de000400480130d6e065431f865f0abe009408f801b17de137c59f401b8012006a012c385023e26ec07789bf08de42d44fb8d068027047c004801310a6271c5f8801b97be01cc23e8f3e8027004c08f800917be23940ed80010875004e004800113760e542b689bd077626fa004c02505d2006c2718025136a1adc00d868900be034c012892f0de212bc08f89650002004c06680c103aa08c44a9929700320f2c2eb83fb06fe077c047930710a641642b28008811f1c1c11c909108b24f1a009c6b70cbe184c00d868900be034c012892f0de212bc08f8965000210d427983cb252e005c0098015045e37240ef808f052202bc02e408f842a0bfa02fc025086a29ca012c01b004a125402f84e31e0a505c2b3843880bf1adc012863d12ca006c33e862b00be01f476394d5062e13941a3405f804a1adc31e8f2f12ca0efa012c05f004a25940008435011e4edc15783bd27b6209a047c6b7068d017e279801a804b006c27986b7068e25948718209003612bc08f867d0d12134c1968305276e009447289a109c610d420d821515b626dc3be87f1058e1cdc70a93ad05da092c6ff8d41043a4c0c2c2807d0dca2e2c42783db1bfa10a41ac401b8d6e017c27e84350036023c782834703762964268408f8d6e017c4b28383015a023c35b8105077902b600d808f0d6e017c27e8435020a259400086f106aa29cc94b89b519ea005c00980150cbe226c117861304a6077c05c84ff015a02be057817d042228ec5228b4d072e28e205cc43502c206d468d8118815f173c19486d10bb211cc11c845d1a5e448a00dc43500364c045398e5280371adc02f84fd1e5203542c280af086a04144b280011ca23b9c00d8c8d2516438c4728cf51c6a25c200dc0010d6e017c21a84fd1e5203542c280af12ca394477383690cbe183c1d981051c96167c2e7801b0172059408f40b991ca33d44d09059152a34ba057c08f086a006494b80af0b0a0de41f240af8d6e10d400c929712ca00b4117808f020a188c1de40ad934208444e2408f886a259400089590fca4f6c1e5808f0c46209a047c6b700be1f8c4ac84fd1e5203549818e5280bf259435b805f0b0a197c3068d6f015a023c4ac87e52606209a047c6b7008e017c056800103b2161432f860d1ade42dc4ed83b3067604144b284ed0aaa02f41f28379011d02b698086911ca5023e2e7811f0b0a394429383bd0036295482c869305622b5202fc1db03b21adc0828965000202e402f8039015a4fec1178017015e0ddc2dd405f92ca1adc08280b9011e017c4d081d90d2226d427681df04224c1c510856b0e0d02b635b810501720ef4056821c8173023c0ec89650fca256400c86232532032a047c1d90d6e04144b2835510c2048c3fc822f077a325c413405f8d6e04144b2805f0fca01f400c8623253202fa02fc1db03b21adc08289650002017c3789437015e3fb41de405f92ca017c1bb86b703b206fc0828001015a0a241de808f2532005c05c863d13460aaa05ccb4916822d2c5a1819716a102b635b8047067620840ea810512ca1a4401c812509da22c414184090b9e0ad2047c37700020ef47fd806b03be084498380eb17fe30346168c2f08e6222c46985bf080a05ba02fc1d90d6e041410e82528003017c000804f885e2f7a000c6b700be12b40828001032a10bc61383a10071000605c800113421adc02f84ad020a23940ed804f011e02fc52a844301da25941178aab002e02b413940ed9a72120c59f40b980be0d5408f86b700be12b4082804f011e00044d081d91c2e0d0469f8d3880bf02e402f8171023d017e05c86f100be00044d08b4708f203fc0d480ed036a06aa076c05f01da02e20d5c329146906a60d78e3281ff02e4378805f0962063c0c881a901db26d444d84ce8173011c02f8bb9000226845a38479009e18ac36f80b911ca0cec07681250b6a087405f80ff00f20cec410863320c103fe5a980790462226c2a2888e81db1a2425892bf24fd02e600089a1168e11e405c80ed023d02e60008b4700be2ee402780011556013c10e8001134211e405c804f0002268476f8d8514aa09ca02fc6b70c56017c2588f2701fe1bc40b8881300c6005494c41718962118207fc04f000226845a3847900be03b410e84b1020202e44d08b4708f206ac5ca94f280bf047c02f40b99a720d0202fc00113422d1c23c86b700be1bc449780b901fe2e5425b863d29aa28f4792832881ff430c88e813722c102e64d08b4708f22d4c0d5869125322e545ea8f4a80bf00044d08b4708f2013c02f93b702624caca0b8029191a03345ca935304c5017e08f89a1168e11e447281ab172a37ac07f404f80be12c408f804f0002268435b80b9177208ac95688e5136a197a05cc11f13421adc05c889b0c7a3cbc0d589b511c902e608f89a1168e11e45ca80ef2185017e00089a1009e2d1c23c862b10ba207c5ca84c91e21013e2dc86b7095a258405c810500bd000635b8001095a04140278961103e017e32f89b5085e00e402f92ae809f0004217804e817b047c82b80c91035))))) (q (q (q (ReplayFast.packedGroup 6 0x1424c84771996336a082c6f10209045619c89ca82171bc46788105a03a0a4207fc11116c903ee07d8af9000103ee35b92770686127a07cc40f168d034e19c8c368197487c29c9212817f19c479640bb99ba32c478487d30486178a044cbcd1fd1021e0558cf4810b041c05d40838c4e19da040cefb1cb5004619c8085011200443868799010622f2008c01101022132041c4450955020607d88b68023236406980f9002202940408011010622b400880cb010e217c042863905e202fa065c081002203fc25d80ca81ff21e447b8085010e2da445440838106021c486887911ee042c45440cb810a020c043890512ae2f1c43580ff1c7102fe5b48884810302fc0088081019604ac59140cb8d5e18f40aa40bf950e505c2b381b30641020600886af0c7a021404480870102055489a40818022020435786730c56060408a40818d5e18f40448083010e055481340118112020c04380bf00220204082902705ea032ca0b856702323242065c0bf020a0bd40418089010e409c00880cb206e0c9c57440cb8112041404180bf0246410404080cb2079048e05f80830112041400882f51eaa3ff4040903d08c640e409180830112021c13290268247020c04485510a86408481f823d205d04660148268820b020400880bf020a4a54043808316463d547fb902b258a118c7c64105810200441f88367020a384c08c808106ce02fc0428083201a403c0659004820b00449f940cb8d26255c25b89488103004405f80850106021c26581b503760bd480083f1111e1322008c0bf01960e8c00884cd010100461d180110962056c77e818e810302fc06583a3002212c4042808301024034501818f2586401ca0984631fe50206065808105f24a52040c82b017e032c1d18011005e12c41a88081018620cc16b822116e610fa040c0bf01960e8c33a80110c563c9c041840d0736039c94a82fb1eb20d9431f864f0dd6213a008c02f0102022404180870d2a409c17a836904ba096c0ad80110baa27a481b9041250a40f4349896b123a257c2d08e450a0615c472a40cb9baa02fc0418089010e409c17a82f902b62c0c05f808301120bd4043902705f240dc0ad80830112021c81381bd099a410481e8693020902fe05f80ab010a02240438dd5226a38bc718828102460d7c46582171246032c6fa4123817e02ac0428089010e3fec091893f10de256a091c0ab0c4a021404480871ff6375471887f51aca1e644998dd1128104164ab8929010a022404189491c1637ec3bc40bf820a1abc05580850112021c4618123017e25244b585ab10dd02fe04480831c1602fc3bf87990e61048e04489291246389448f4105830218ac082811584f21a2a07cc115020a03e208cd3f3187904160448083010e09f408c8dcd020a375a08cc27d173e02ac9b18011198504560448083010e03e413e93c91c79042e43280ff8e920c4418740d381a62364000849301fe076425780d90112021c07c827d0ba21b14082d40f15bd03fe46c800108d622dc07f89a1108e043c70d889481ff000423580ff102a508c41a40ff810a020c0888e1b1e3221543c787131c0903e613c80f881f702140418e05087a05da076d46b1ba1034e46180d31082230c0698945114a24e408884851c35034e45e80d3116d03ae24b800081a721f404480851ba21e8c3a5879f0f021e743c4800108d6386c35b862b010605440898865104a20547938e0b1059032e3c18ef4817f022404180871c1638a471540bd8a8a2ae205cd09b21f204e47ce40af8c52506a056c9a118e226da04bd4110521023e8ec9201065e4542032c67725621d0416382d9041a2b8202fc7431a2200bca4d404783a20d1a01ccdef1be61a2a012c00105c1004e0fb8f9880031adc00083eb00710006012804700262f7c4a98001079626d474a404781ce00960008013004a2c040238b431692011c0008013004a157c02f8b411bbe2d2a023c001002600942af808f012e011c2d48064808f011c0098001004a157c02f808f012e3c0c280865510b61ecc3da924f292e2fe4009818319f6305204bc00100263c0c606801311161e1c3d5878b0d9a011c00080250abe017c21684bb04b2060c32a809718d6127462740978026011c00080250abe017c21684bb096a1954a6a8c32811f011c0008013004a157c02f8655011e3484510842d04b212d425d8c6529aa358a047c00100263c0c00080250abe303c2d48211088204442238c0080cb39ac3dd878d11163c0a02fcb471816017c0c18f0280bf025c02f888b0f161ee40328d4b19fa08441b98f0080cb39ac611405f943227e40328a1a804b004c000802500be10dc07d8826804b004c000802500bf31ec11840258002004c01c805f011e0e9444d8827004a04cc9818f0b191a26840ba8e51026224540f481f924fa31ec7678add1bfa2e2c2eb80ad0172213c05e83fb022a042c6448fc50d7e1f72047c05f00262d1c60589c304b2009410d8201014a023c08f80be80bf1adc32f860f0c1a226c00980010b6e38dc092852921c6023c02f927d18f63b3c2eb80af138602e62368a07141a12ec8e040af815e02f405c8ca5247502f65238f52817308fc9e68dd8815f48cc8df823f1f7d02b65038a0d1a5e15ac25d9240811f1adc0bf405f8026060c44d8cd9023e06142648daf00be37647e4405f8ad6) (ReplayFast.packedGroup 6 0x13b408b40378076025c01e803707aa00d201bc053007600f403783e5006e09047574037806e0e94299834d048208dc73b85451d9210ac1cc876f0db63174721887f09da116475f406f9b5a090475d403d807600e4316862b00b201bc01e858d1e2500f602c862d01b636546ce8da5053201841d38da1070a103420c84031b5235ec211803d01ae09d41388199034e361c3938db081b701641d7809784823aca037cd8b1cd20ebc736403b807200ec316862b0792163202bcd251a59014e01c803b0c5a18ac2c3403984b600e476880570c5a1a1410e86231b560e3420c8096807318b43158ea91b320a1c76d858d0b0e0f241ee85331da63b5c01c823b000900e675480db0d0e19fc342855d00a63b8401c842b028e01ba143c2471d5104b619c812c80a7014c44342638672223212dc62b05c108fe31582e11cc108562ac8d3683e716fc81841ad8c3e357a031d28b00c5043e0878f90835712bc131406989763c8a02cc05900d208fc7968b3e80b30a9c02c863d04b606ac47181f3062a15fc3e7835683572fc459f81ab17e6085411f41ab835a0a9c034903303562f4c56285ad018e1ec418287d3111e16f40b242858b5a2d6a0d5c9bb035a0a9c02c8ae70d5e18f4339856b167e2f4c5f4863117da27fc0d58a4a835b0a9c339825b0c560a1464089bb167e2fa412c81ad177d0a1607582a684c719d49fd425b967e096c5e982850d1a098a142c2a70c52167c034826312aa1a0433d86890c062fbc6b7825b054e109c57d85b515ee098c314859f00d21fec93787a1060a505c25a8d3d0011098e301823e84b72fcc12d868904c601641498b3f19522b12134c5731ed5098e12d823f0ae63dac59f425b854e096c13185b517ee09a44118bbe84c7096c02c8bf684b71a3411f859f00d22cfc9b787b9071d06ee1068bfc835b096c0628262835704447f2846b065a1abc31580c502d6070408f81250dfa052c03581ab0b6e06ec27892fd035906ee83c865d197906ae23581c10222049437e814b00e6016203bc49300b230343b5807704220b042358fe70c464b1c957946919bd01de2498059181a01dc337862b0d6226841608073037612bc0d5859906f906ae02c8673119a29bc1c281ab1f5106ee0dd8a3a85072d1c620821a850312bc88d40e186722d3a062c3390502031431e8641067230c419c8c370ac20ce4a74868d01c216fc53087d30bbd0a06062863d29d2190461b8b8f0d1a038460f8281197e3012140c5bf05421f0c5c4427d8672304a062c339018909ce139882284f309cc3a940c58c7a2d3c31e8c29050609f4140863d0c8230dc13c8b8f018a0a142df8c0501762f3a142c63d1a1a18f43208c370ad61a348258d350011031613e863d0c8230dc13c86131a2203146a3856b096e502c26c814d05821f6465c40c58b7e141460f80c518090a0e31e94e884fb18f4a74863d0c8230dc5c7827d29361ec456982550fa6059213ec28104fa09e431e802f1876295c2209052850318f4609427d84fa18f4618427d8c7a190402d8c3684f318f423b427384d20c5c3598ff883df05d409c81ef050d09a6000826909d225a2134c001282e0cec4b7876a84cf16ac26e412b8ce604aa132d0090319011e359831b008d098e3598967198d05f635983171182208c0be8aa484b70c6418b89772a020dd47e742538ce6231c63741b7836e220211fc2a5167d08e61088410842f15fc31f8b10842b15945ae41d1a56218046f040f383320a64079871b03a107a61d883a91f71077e8de8d791f25076e2e08d14800f12b400380d4833f33c4682852e812b0764640818b173e067a008c01101290136008804c83ab004414f41d180221c120dfc0112705003e008800e837b0aec1608af4837716a4312850c817716ac31480ba836b438c22a41af8b6e001c62241ab86de40620d4c66b08d1065e1068448831f391c3408a5a80ef1a3403b4185836606d4a0b415180ee306403d8150830311948f84151984218f45738b110afe270400483a5074205445a2407b968a270403d8077183101ee610800100120e9403d83a102a30e946048c1b022215f4039839502a21974853851b1f5505467e1851b217d01de6048151030201dc610418182a20b046108151001215c42d48b4d0662388a0a8c18f02a2302481185a9001215c41b8851d0f7a1c8c0c08ab5194e26820c0c009000211ac8118411138105460c785111842087481185a9001215c4357862b074a323c5af815106e245d40c08385119206120c7cb4500123024108818f00120dc42d48571042214743dd878d000211ac6b68c210c7a0afc3398ab110c6114c507897d136e041c25793fb050a33d20c7c9df090e10420c2c863188506067ff8a6c82ff0004573417d9d06208a0bbc259178905c626e81bf10450026610800902df0ce460f41658ad62c120b0c339173900265a28beb0d5e18f4004832d00ee05940b08d1282cb01dc0b2832d0d5e18f4318816f0c8634ca0b7c6af0c7a0cb40b04165865a1abc31e8077142205862c287d680132fac4e0816112ca124c00483b3193e323c64e81110a1d058660b8c09111609643c387ab17b22f1423c863d12a253520a8c2bb05822baa085c9fd021504ce1338fa08257231c1fd4125822235a2091c5f70bf608445b041198b5a0714367410581f6041466489870d72)) (q (ReplayFast.packedGroup 6 0x13dc27786730d6a0364669811f0926139c31e8035033a016400480cf0016197400f834900ee3f9465e89a10236044c49b401f803a13bc33986b501b218f4249819d003e033e2778673070a38640cc816105a1002e31e84e720a200749878493006a016413580cf260e15c408f863d09ce41449db84f7092601640ef87d500160f047dd823b23d5033e31e84e720a2033c00e401f82c2007a067d30f023e05d201ac36707421f8c9578a8d0a9a2a74311401f8c7a00d46c8401d91b605a40fe863d0512007400f836720a210240678aaf063e26041f8843b08424c0411a401f898e089200ec17f086613dc10a80c102d207f4144863d09ce414400f8f87003a1974110401d823e0d9c004863d0ce61dac4058f3306be14fc08d801d055108861448a55104d08562498bde80ef01dc5eb411b930625fc4bd811b12f105a60b4817e819f033c470840a82d313bc0b4400b9342124c005930682d305fc24988010c7a1ad410a816102d22c4432e8220846b18f416d8b1104431a6c45f421582fe07fe2498e9c83fb1a2414841f5850a27820eec00b133102163be8c710412021204bc66d012d00d601a8252812b00d404a412b806a04aa0edc035118d05e601a817883ab00d476341a9806a0ab20d3c0350b45067601a81fc827f00d409f4199806a312a0cac03506b5061e01a82ea800700d40014181806a320200ec035003905de01a88c882df00d41fe4169806a21720b3c0351e4d058601a8ee882a300d46a4414b806a24ea0a3c035119904ee01a8c9281ef00d407b412d806a2dd208bc03525f9043e01a8e10821b00d496b40d9806a2c5a054c0350c41021e108863680f7537480a4039806a12bc0ec86b90b72021c46680ab140602a45cf82210521002603d8009007203ac0b740399382302406c800900b20db45a2816f00720444000846b26aa1e3c3a08c71021a2b242578239183204ec5e2410d8222083475a40d9821a2fec01a816f0072002435b80d91192387460c40d9895e076406c86b70692280401a81d9095e09941ae841d15c504360b78001092e00261d2800902de043403d8001092605bc000846b021e0e4c60b410f9ba605bc000846b09761ea425d810f0b86306a087c5bd0c7205bc9e78391119e076a086c16f021a124c000807b80f62f62086cb4502de0434000846b074a002460b89c1181212ec0a0410d983201ec5af807b074a002464d84bb0c7201ec1d2800904221f9c650407b968a302403d820d1382044416c873f0f1a1a7206dc65d07fd035e2b9824880f7035c60b807b13821edc60440d79592035c06d8c19085e33b40b7832d007212bc080849313820b6c3aa855f07c2347477740db806a05bc35a8039095e01ec346832d1832036c46688c907ee0c8c537840081b7306402c807b17f60b2c60e40d7806a01ec346832d02de00e406b84af0d6a2b241dc802f0b6e0e1c97e82e281af2b2401c802f138201ec3358629182e2fec0e384bb04cd01ee0b78151184205bc357863d181227043188c16809f0c241eb403d841a0ae43148b1a807300e44e0403b86e2016201cc039007a0bcc6044039807200f431a8a3d170e0704244864a807300e401d8009007a19ac1e28ca0807b307c5a2803900f600ec02c803d070e306201ec03b013e002201dc04f02c200f4130804f074a00e401d8ca302ce345c0e080da812f16840e8403b891e00ea01ec04f147a2a5c247803d1c762a0a027c0d7012e2a4c01c8a6d009e0e9423e83a1072a48442b482c10301025e01c80d714da013c04b807b0d6a0654548857104ad035e08f8097021a013c03d86b5074a00e403980d7090e2f5c0e082df21ba0b042be8c530eae07d439c8ceb05b201841068b0881af2f7c79f404f812e01ec35a803908d600f406b804f03822f5c322947304b21e3c621874105b208341a58aeb00c2320a027c07b08d63da4541804f02a229fc33587ec809f01cc04b807b007a047c0278f390afa19747a140db824a1bf4a3f40d780e600e408f8097007a035c0b48f3081af0e945ef409780722d7c51e81c100e62e1c04b870124c5025e5c38261090e052a03dca4f00722d145ec8c170c5221ec3ab83e9183901be23581d080c300d40c3405384223ac201ec10d02222a0a01cc03902dd00ee527943d181100e6000803900b211ac03d866b0076302422b8c188077302401a803b00f600e402c81a908820004235803d0cd61adc5fd8007095a16d497e817712fa31344ca403d8cd628f44d08b8708ae3c6c0d48b970b5a2dec0038ab4807703ac01cc001074a124c00480ef181200ec01c8a8e8077000423584411c4e114201cca0f021e305a01bcf7105ba40b201ac25b006a18b430486050c5600dc1f083cb1db6085401a803707c23b6c75489870486398201bc62d0c56117a01ac037007200d412382451cb900d601b8039006a067412082371ced00d601c8035007607fc9ad403b8d0a0a2c11f862d0c5604b201bc0391b1636540ee80391b1618b4315868514aa0a2c0964035806e00d46da83dd1d4500d601b803b007a0f7401a403d80763a8c01a403b806e00e4316862b162a39c201bc039047e00f41d2803b00a614cc03780371b2a36d46ce8da507aa01846d0834d046a363c2a28db908560e649bf809708b236c204bcd95012e07546c384ed10fd025e01c81991b0e) (q (ReplayFast.packedGroup 6 0x6cc012867b27924cd49748015016210bc40080951c050096083802500721ae40ec8cf501c62f840c08349083a1bc40588add002e04e432e8d9f104d04e625781d9004a041c67a80390302107456e80e301621bc4028818b02863f2c74581150faa04e413c8b270ad6034a0a1c0e3213a060209cc139028604dc7b685131ec9050e7a385131e9d04e608381430272104c28990cc804b139c01242d783ce08340ee4025804a1b72168c27904220382165c49b06f619820ccc4bf096e066203ac3a500e901661d58058857f0ebc02c42b9876a0162039c07300b10ad61d4805885670edc02c42b1874e0162156c39500b10aae2d48ba4854f002c1d142a5823e31da0d9c1b325690a8e3139016853f144446b40038c32000a133c36928c107160e282668533169c7428e62852315c402c428da2a219748ae41c9839201620edc1db07f50a1e163817c82df16e40b7428598162f5ca1a811a81470ce405140578672015a13cc339186100de19c803680cb0ce403241cf8672073a020c339008107b619c81ec84eb0ce42a54271867227ca135c3391aa9099619c8c6884c30ce47bb425b8672349212cc3391f2d095e19c891084a70ce446f424986722922122c33906d5090e19c8926847f0ce443942398672312211bc339195908d619c8cf2844b0ce4602422386722c1a110c3391705085619c8c8a840f0ce468041ff867224920fec339150107d619c8a3283e70ce45b341e986722d5a0f3c3391721077e19c8be283bb0ce458941d786722c920d7c33915e506b619c8b38834f0ce461441a38672343a0cec33918e9066619c8d5c832b0ce461f4189867234c20c2c33918a105fe19c8ae082fb0ce45e741758672315a0b6c33911e505a619c88f082c30ce45dd415186722b4a0a5c33914e904fe19c8a6682770ce4554412f86722af2095c3391485048619c8a5682370ce45454117867224d2086c3391a2103d619c82071c3a30c2079c2e104f1037e42593d680bf0ce402f40dd867230ec2e08c3e81b30ce459a85c11671035619c8dc1187d033e0f981ac81930b045f240bd81ba03ca056c2bb05822bc2055c2c11585023668c8aa6811315f402c406386da0162018c0310cf60a4437880310cf60a2c9ec84c10c0d00c6018867d0cf219d434883470de20992018c0a1006200346ea867d0cea02aca07806280630cec0eb8607266600c201cc4af007203542db802f011a0544044880106b9023601c84af052603542db8067011a2e4c19c8d45035d023601c84af052603540ec8cd30de20232051cc571de22e4201cc03900ce20da046c6dd1402076435c858f1c82181c0188ff50ba9019e2498000807312bc0ec86b9106e069c53786dd0002197401c860707fe090c2c940398072028c0a540398d72076467a8bc90242005c6cf8039095e1ae40ec8bcd02764074257806700021ae40ec81a70cba20e2033c039095e076419c8385179a2f2453789cb07f21634033812f1c1101de344868310960f5a01ac5b9095a043200ec5410a9202a2005c035003a05fca0192a5023e139c2b3863d20a213bc27b8493001619cc18f81ab1e1a037c4f882f701523ccc28385ba806b00740bf84930c7a047c27384ef09ee19cc01a80f501be043a01ac11f20a23624132401d806a00740bf84e706ce159c31e905109ee124c02c800b001219cc0568433011a022c02888011d3e10744f88c670356061406c813f00ee07744d04077997a19743ea81c901920edc0a1816c806b02b40bf80bd134e18f42738367003a00d42de90510ace13dc249805900160024337808d00a2107416d80d900ee033c1b887f713c103664718f32819f1dac2af817f134e268423580090cde01dc428878b0f724e3c0fa40c98192033c25081e6819f07a47e040c99f6e0ea47de40bd8c7a05fc2738367003a00d42b3905109ee124c0568433011a022c4008c6705b632f2046c189034602344f840ad82fe007427784f703fe064201ac891155e038c67a401d8c7a05fc273905109ee124c02c8035276e02f400e80ad0afa1f52056c17f0c7a139c82883670b7a0c142498059001219bc4d089a7015a20743fb8a6b29aa2abc4db84330afa0aec10687f1025647d425091fa815b05fc31e84e706ce159c06780c90159033e0bf84e706ce16f424980590e7a1b342be8b04803b05fc005846b1142007410480cf13423ab45ed40cf8c7a002c01a817f09ce414445080bd003a08240048445276e13dc235866f0faa1a642ee8bfd1bc22aca00ec00b02fe228405e863d09ce414401a93b706ce13dc249805908d619cc0678acd1e66141c1e9830d14b6360c1b4859f082e4b340ca82c5022e014400e80d8822f2684a2d899281b3002433787d514ca289c1598a2a819f05fc00588a1017a18f42739051006a4edc27b849300b2002435a80cf01b215c43ea40d9934226dc4c28992819f05fc31e84e7006a0d9c2b380c982fa2c4205ecaf902fd00d60bf84e706ce124c005865d151a00d402c8af919be032449b403582fe139c32e849300164c0405e8223006a0e2c0c78f32806b05fc32e84e706ce005c01a40bda6020d9c0168c35006b02f445f401f8c520c4a00ec1851b9206440b1400b82fe00742498cf1003a19cc31e86b509ee13bc06c8cd3001616dc06a81171e4a047c7f282db197a202c4b8400b803a) (ReplayFast.packedGroup 6 0x2d1c05f8002803f2d1c086800319ba19c411b803703ca3cb4104872d0d9a19c413c85b70582017c00f8b9303e100de00182e5006e0104001810d0126011c0e78ef0808f024c00486b103ca000c12686290ce204343968cb113da2cac33b83110f921d5c1828741008e49842cd81ff042a0fbc183830f27da084c402409383e600240f2822107da000c1728271025e1ac43388b8f113e031c1828046806f07940018037168e32a40eb40478b7a16fc06d86a6806f000c0f2810d001200dc12680990442011c095814f1e3d011e0f28003049a0b9408684af03b2011c15d80b30f961cd413d8093089d02ce00481e5013208841f68003049a1acc172892b01a619040aa8dd523990266001824d004a00241728c711df21cf418287c91256034c45185bd24c2056a01bc0250012000c086812f044608fc06f8c7107da1cf439b80110f921e640fa8597095e07642fe84ab029a0592001c00302fa00dc11240558cda079201bc0f301da043401b803d03ca0024070866d0c5216cc10687fb25be0b4c92d87a10c020b145d5403781da0b74755810d1d4e1f7c366805500be02cc04c803681674e2c059928f016a030c7ee8231117d03b6139803e800704340f2866d000606140f4862901da08e40b68ef50fbe1e343668f2d0582094413c805f0ad616dc0698175249609845bb416d83d218a4336800907da2e243ef87c30d9a241c06986b103d219cc79682c104f2017c2db8b930772082409f8f9502e903b6001816d0d6603b40038103094d03b60f28003030a086c004826129c5008613081d0800709cc00481e500420b8c06e80e10c52043433687df0f9212cc33981db04f235bc11280030b7a1a842cb92610bfa092ca2e8590800719b406e81a701c218a40e284b50fbe1f2406286ad060a0c7414280ed029a063412792610542092c06983030b02000a127c66d01c218a43fd8783031a093c12ac369067d093e2db924b03e316fc06941c58cda1fec3d08d7d034e2f5c0e2811a83b714440ed402181c218a40f2810d049e16dc13c822507da07c435880c50d4a1114010424f83ca043411283ed01c218a433687fb0f42081c2de828a840f1ac406286a5088a52520fbcb7103ee29a203dc07b086d07f625f8c6c8287050c85241d384fa074c0fdc5a103c9074e12280dd0c4e1fd43e187b1100e0384090811303334ac40cc81e4827304e415b41a3846a044c0fe4139827206220ccc5ff058a17d414c8194830f47fc02c920081330264090416380520b340fd81f91e2a058a0c0c20d02a103e63af8e2081bf00242de80df004a095406992dd096a07941f682c705aa3cd439b40df8012100c2de86b10c520b940f283ed0b7e034c32088a302aa3754182803f1cbe473412681ae81b719040694077827e044c0ba404f8962043402780090cde2e3c3fa879901f201dc06d804f171e03e43448027001205d45eb81890612060203bc4af001219bc5c786770ebe1f7c3668683018a01dc5eb80df181501de004866f009e2e3c3fa879901f2036a027c4af001219bc5c786770ebe1f7c36687f5275a1a2401384b10442061410a8207009e068c0628077096208843448027030a09d466e404f99ba0b1c344898f27d2013c1368222830321642f9818081f3061c2578009096203e425b820681f316ac07c418d80c60a4a07cc683096a03143548305171e12bc004866f0d12009c07c84b704360f5c5a340f98cde19dc3a087f5275a12dc11b828301f2075c136926e830f12bc0cc8008830349ac0f2415b844608846548184811b009c0f280f5171e02340a68009044a11142c8408d804e1a2406e808d030e060401f80a5050203d40ad81e50cda167c16e887722e6187416782cd05ae09d448a8e5b0a5a3f74366855f1ce6034a0c3c0dd106e029202fc0890bcd009e0c381950012009c0f2805f0cde189c3fa924f12b906060c082a282b703040e9815b2541059668f81648303060407a80dd0b75060633a81810539059625781d91c9a063207ac68101ba03d201ec0dd02a1009e0c3818901ba0774004802701a6170c0b287d1249e12fc99c4027804e022406e81dd030e00243378b8f00ae3bb2013c675054606045eb80dd03ba16b40c380090cde009c02a824f24960e044ec803d03cd009e33a802703020292151c0dd0149061e06e818701490a7602a80dd83ca038406e81db83b609e2149c46d28c1076e3368f2c81bb076c02f8009005e079406e80e10b6e0a8c145c3ed0c5219b472c87f525be1f0c2cb92610bfe092c16982090515076e14980c503b65352149c00903ca00bc6ea82dd044a077c1f682c123b5076e01785b7030e3b2c26541a983a217e49d940078072009400385cf023e0a7417090b0800f0b7c0628293001200e400380d30d7206a40ed84b509ca11141738f9b03c90a8e0d182a30469076e01286b90ce6002406286a906364d2c170811f20c642b425081db21510b9e06280e1001200e435c81fd046a208c14b818485c70fb411242df81a609e4012850f01c106b60d6819d1952079204cc1510132089214fc28705a906ce7a69107057e44120c5c29f13dd050e79c8059214d04e60b081130275036e46281e4804b0094077407f93fa0cac03f40b184ae4c1c00080a10522036a04ac2570002028404480da804b041c35c84af19ea076401c818b01c6)))) (q (q (ReplayFast.packedGroup 6 0x1de001807703b203aa03bc0030d6e0d22034c0030c8e49ca008c0691682000c03b8b4d00ce2d1c000846b002101de00180011342125c0128077023e021432e807f1a0a00f6039803c80ff000c0008077023e125c01289a100e601fc57c8f3a80ff000c4d080730002021432e8077023e125c0128af91e860ad479e8bad071201fa042c00300ee047c0008497004a2684041c07315f23ce2040c0731e7101de0018001092e01dc36e407f85222d2203bc0890006000424b84af0202197453781d90072268435b87d50b8a1f846cf883880d3000c00086b700d212c401880771342125c0ec8a6f0dba19740068101044e08740448d39027901de03480311556000c03484fb1692000c03386b700d2059c5a6820f167500c600186b70062051a034cb4d168628d4001866d1342000423585a1112d01962568003023e207c5ef806480bf0284073843e80a3087c5a3403d81123d0a006c003000219cc004805109261324006811f007a1b9c25184bf109100f6001800107be0142006c67d001a1bc4476929912790036001867d00a218349398101001219cc000849309921b9c262803d00be163c09b84a3280631bc00693750fd1017e00186730002124c26486e7067600341f384630e05014600486730cea01a41ff80770062017c34782b50cd2014493a900b190d01de08f8095094501a600186b700fd019605884a280bf19f41c8803114de1c0c1f38c9880af0d4c4a54055822204940a240478006157c2b580470ed6015423c8057176a01a45b140578ad6015c5eb80ff196d015e23c82c1038e43743ae87570976049469540558006157c04485730ed61da4026846b169215cc02a8bd701fe32ca02ac1c721ba1d5c0928c0c808f000c2af8b470ad615cc0448c0b0222011c3b4846b009a013e04b8d4c809b000c31f86610d021da428388e3078615640c98552808f302c0888183012e354a021c0030c7e15fc723835711a900fe00287a52442116c7e6403d897e12dc50f4037a42201348a8402f9e9a11747d540279f3a0ae48eb40218aca240200fc2090b422ff2007cfaf241601649084007819a133a001c0e103f618a400192df1cb20022001c0270006003c03b829e8007001c0d381fb00aa18a4001801f018a535425a8170803f074c02a801f000e18a40fd81d71c92008200fc27d03ca19b400781fb0376044c0904007803e001c1228003004a18a40fd87b10fbe19dc40387c90e82066414f401f803e07ec017818901aa0452017c66b000600940fd818117f9001e0b78006804f003c0fd82571de1008600781dd03da399a007c003001e001c7b7827903ca09a4001800f000e3dbc01386730d66051c0bf81e504f209944d2400f805e008400780dd007a05d2017c021001e037412c81fb19ba0b440178037007b044408a403780ae02ec11a40218006003c01c80dd03f63bc405182590041003e00181fb001e0a8c046803d048a0094044820d05b2097c3a0808300ad003e00781ad000600940be81fb08ce077407881d6801f09645c781fb00c9000e00181fb03ca19b400781e7009e04aa007c01f03ca00dc00780030cda052c0f982530c4e07ec33b8741056e112c0d781d30471003e0fd8003006e00fc070862703ca19b433b8741008e010c2e0800e8087112c0ce400f8c4e19b433b874102260b643ef87c90e26017c184830b02d212940b98109059226ac2ff80430b2e0d3c363800f0e121ca40f585f51c0a055c514405f8c4e200c2fa84a4808f079409d813f051e002201fc1e50cda000c0e9803f0b82036409c8160807f00dc31381e503a60fa43e981fb007e178a01bc03703ca19b4001818917ae046c11a825b008e074c0ee8b8f0d3e0464044842f181500de0f2803717ae19b40c4825b008e074c0ee82bd0006046c5c782d704fd011e5eb81fb02ea09241608295034900de0f28037008e07ec001813f0cda013e78d8114808f011c0f281950b82074c0fd81510cda013a023c03703ca07ec001866d0472052c0e981af01061cd40cb81f2806f07ec00181950c4e404496f80370296112c0f9403783f60692013c0f5004d000e01b82e5004e03d400181fb04fa06540f2866d007a1704023804f857a0202023c1e5004e03d410a80419c02002201bc0e1050e05f401b82630082011c19e8150808f18a40d78ee303c901060ef803704c605f4070804106660892020c04f05dd00de070800702fa19c431481fb0fea19dc9d68741006e010404281ae808305f423380e0806f038431481fb02fa19c43ef831103ca00dc0a8824d041a490a01bc007005e010200fc27d003e0454088809703c9007e0038477085e0cd2003c00703c90046a718008800f001c5c78003021a19c43fa8799001212dc69e8224800f079401b801f01c2069c00380110486040c1734011818a00e401280090006011c08d81170021011e00480030d660a5c01c8120808303840f2826904f1007e01b801f03ca010413c85790006011c00483ed0ce22e2449887990b7a081a023c00304d20882020c6b10006043433983b9008208840d18ef0808319cc35883b90012000c0f2810d0082034c5c780e10a0e16dc33887df192a1e0412a852e808300241f680030ce204342df89070f921cb43ef812b0bda248200fc003006e04345a38cdd0412007c2af804104f216dc9cb826a8083) (ReplayFast.packedGroup 6 0xa08bc18f000504560008ce88227080c001410f80022462086c2a70005042e0008aee821300045e841059e92000a081c001045103fe723800281f7000432440f78002057a07acfe5000503ce7f3800281e3000448040ed8002215a075c0011089039600088ee81c300045e140df945a000a06ec0010e75036e1b3800281b34f3c00140d591c6000a069d4170005031e3b58002817f199c00140bb8ed2000a05ac493000502ce948800281631abc00140af8d6a000a052c6530005028e3288002813f18fc001409d80022f5a04cc0011909025e0008322812b00040f1409380020782048c00113cd02362c18002811300044dc408780022cf2042c00117b9020e2c2800280f31984001406f8cca000a034c6630005019e0008be480cb000465b40638cb2000a029c62300f9012e00089ae8083000416d40118022293201ec011147500e64498d4f0006194c28f80f6806b000403980471f6500c601689d904ba0bf2012c00308d607242af865d051a350c02c914e803f00040de9172802300445a1800117ae302c314887b0eae0fa4608401b8002000c5a1865b0b0a160c606805b181d0046008800300163052008cb43000600043148bd70016027c6068217181e203c5e1801106022b1a008c0030d6a0184608804117f1003603986ff21b900060018031004a302c000801b0cba003400880350d6e089c5fc846b0012538c6084011806a00c4008803917f203bc004866f056e2b1c034801f182100e60018031004a302c2d58403023e01bc008800108d603bc52681c3015e25a46f14035806a004401c82110ae600f400880ef04ed00f600185a90062009435b816718aa012a01cc031181900d60188bf9006230340018031004a302c2d58011000211ac1088cdd006a26dc01e803909ad00f60018031004a302c000801b0cae12d425d94d5141900e600880530f5500d600185730022084400d80250002125c018865d006a049c45c803915f20f1c63d813d232622d42319196807300c445c812701ca000c00d80250002125c32e8af9078e31ec3ea8071116a07bc58c4035800615cc0088211004a006c000865d006a0394877813115f231ec7ab807103dd00d600180250036000432e90e71d964caa012c0030036018c01c811f00ce00d403c8385004a000432e808921722be401e818a80c7000c033803500f20e1401280310036000432e821d00ca0224031818b231d01e60018067004a002c018801100f2283404480831326083412f85c11411020e00180010036197400685b7021d01e60018067004a000400d865d00f200e42db809d023e00f203cc00300ce00940188011011201cc2038ac6806b000c000801b0cba003435b8c27006901be01889be806b000c000801b0cba003401a8067004a00c410e808900ca018c4df4065810e004202bc78b0f72015a018d4e100ca03bc0188065002204444de800300de01e4004801100ca0444083800108d616ac13380030b6e000400d865d0b96004429885290412086430e850919ba26dc65a8ac114820cec0ae40798062004403281111dd626f44e28373000600441088573000211ac049406f806200440328111004a01bc07740779e5a2712037c01100de119c03b406f932e26440378077814a26da037c0030036000432b80110c5211ac05d89430b7a266c25a93f7133d00c6001801b0022019408880010cba003435b806f006201dc11380ee80ef000c01280110d6e017466e89b702ce01da018c03100c901de7969306806300c4077406f802204442d685a100de00c4544406f8006000400d865d001a1adc45082271e0d019603285ad0b422b442d485ab0b42000c008800108d6300c00488af0f1e1d0416c8209185e01a6001801b0002197435b809080cb000c000806f0021018e00180670002006c32e9089023e3b6428d81d90279006e03b80ef011a000c03b811f00ca429c00080630106019c042812708c642b4941807920de0aa41f183d914e60414034801b210102360018077023e1adc1a2904e80cb000c0008077023e018c04183cf079a3ce485782472135018e00180650882018c0428011000211ac35b808d08a21e1492787910686001478b89c7139a270c5c284bb0a76233a046c00300ee047c031800100ce2eb485382ad138d01964df800300ee047c04280010106019c6058065215a12ec60a40658006000403b811f0106019c605808500f241bc0e180771499018e0018515010a01dc0088629000211ac35b808d0422018c0128aa300ca044c54d8aa11bb50196001800108d6302c0d88d2280c7000c008808d042214547878077012a018c31b811f140a042c04040638006004410885151e1e01dc69c8c2300ca0e145ff811f00c6429204ac0030a2a02543d587390f0e000c008800108d60b549ef8c0c812b000c28a80850022000423584d7012a303404b8d66812b12e4004408d8022023413b8003011a49dc28a8f0f010a01dc08f9081177a33c40a18f390a8601cc8588a251445023600192770abe14547878077002200042358025011a302c0898a9b0b5200ec049cb3722d502360018515010a01dc00880931546048c04640938006000423586b711a226a2046c0030a2a021403b80111e5a2a8a042c0030ed600041ee800300161adc9ee834880ef000c000807707ba03ea03fc13503f9)) (q (ReplayFast.packedGroup 6 0x1c049811f01de41bc6f8812101ee159485783e305520042009c003000e004c031811f01de024c857804b20dd004e04f8079011a0036001800b892e001a001c0af0006002c00980ff054a0034008c07713410036003800b023e004c00b80b5015e03fc23580110032429401d8a51010a07040064019800e02d43858080802f002c0774013800e2eb4003800b01de047c82790a709ce3fba007caf9000d002e0038af9000e02d405780a1001e004c00580170596080424f40178246001c05a80af08d6026c291838500c205dc08580f301720172009c00f0246001c257816b016a000c27384f7002e004c00c801f01ba26042e287e12025007e00384f7024612bc05a819101c6427200cc1871f4d005e9578019280601b40c84013860a001c05a8003004a37f40098073002e4764909808f017a130c048401780b2475c90684290179004e7a68fb108c63eaa007c007016a000c27384f7001e004c0758073197a22ec7a6940308c64abc7d540138006025c0508007016a3e9c8ff80590566480490392af014a0752007c00709ee139c001809701421f8c0058cbd01d6440c90284632401002e00385c5016a02bc0948d4f007205e407f822f1b35001e0098007017e020c161800f085e26c42af801f0cd6005c78440078026003c003855f01060f8410e800b1ab6056400bc027001e007c33585c3015a3a9c72785ad1651002e0078013000e020c10e83e1117d001e0228013004e037c037861300160e4422c8007000a005c1fa84cf025e400c0dc802c802f009c00780cb015a477a003c0450016116422e802701be08c44b680072211002e037861301661a04013800f003e037c01780ad002e08c411782af0fca17c476280070a1604ac913800b2429005e0178005002e08f490a4017804e005a017c02723b21f9400bc363093d004e03d8027074202fc00989b5177206cc067845d002613b405f89b5177223ac00780270742043c8ec4013801e009c0098017055a02b200bc05323b9004e01383a1242604cc00f400f805e003c74580170026009c06f8131265600ac07e80cd00fa0bfc2eb8031800a054c01b80ec805f4edc007c017001e009c0098005105e00c403e802f04763eb2018c49f117e020c311402d803e037c01680ed026a00fc04184b5111203c2016d103240211749014017801e0f8400b80131b35005e013801301be005c03780bf0c1e0d8c9808a9f03f200b494a81630992173c04b80e1001201fc902402d817e00cc022806f0c26009c009801f01be173c09a8c7d08b200b418182fd029a1cbc004402d803e18e406f80e1012e3b3442c401787c2003e013800f00f602bc05f80690b12183c2db819e801f009c1d0800f002e16242928013117d005e05f807a802700b452a8017013e0414034801314d1005e0168a550116007c06f822f055e438c3f285f112da005c534803101660194024921d019e460c9018b991002084404180f080cb007c06f921723b246049008b99048208447d580f101062002024c01f01be01945cc806b22fe3b941088049100101ae2e180ec80cb1174885402d94aa0ddc04f810500d21a040fb400f8226003a00fc01f004f027c05d808d00d202bc03d401f81be007c032802d0582477402991d906c6009a029c2b1057e475c9808f9c805b00b42af80df003e2ed403280831ac60b042d48eab1d2100b606f801f017e355c022846d1a55007e06f802d016601bc340860f003e14a4295927d21c6173c09a401f81be00b40598681003e06d4029849e805b01d404180df005a014e03580a6805b014c06f802d0b9e00da029c075010600b41e88053117d01d601680950186162404c813b117e14941d08112805b01d48ee822f005a01f44b68fac812b08c406f8095019209ba04ac0df012a01ac04c8083014f2d4461980d700cd026606f86ed04162bf204ac137105e127c01b80750792009e1ce802680eb037c0644037800a02dc053853b262d007e06f821d023a007a019c07b0132011406f91d91d9e31ec76592130bae485c82e829b006e483c453839b206a034407380e920be3eac8a880330336052403a86d7037d00de04c80df18f6175c90b813901be3b3c9098099012a31ec2eb9217053641741f083d51f56482425e80368133023405d4095813231ec06f85d7242e0a6c04a81398bb6485204ac4251d960f841ea8fab2412101481a80e3006e066c0d09151226e05ec04a403792d200da04cc2c1013101ee47d8045808a027c08280bb00d20234340868314ee01ec007882f039a3f62067c139105d012604180ce808b01240228139a1c63f62022c13900921bac8ee80ad130e0a245348045178202ca024d1dd000a20bc57e823d00922f0490d413b905e08cc57e413981be173c90e813b24221e942e18139243604f406f921d21c6033c8c1821116a104f604182ac827704e490d87e5074201f404183d10c46285a09cc137243a14d429b92110fca001209bc0df0b9d04ce25f8008825f001c2eb412ba42e1a4c900411382263eac15c920882270ac415f8fa881c302cc06f811301da0384236921d242214d490d403d8c4e18a401e40478d061182000c001008d032600080c880430004576400b80020082001c00b000502ae00080aa815b00040564127800206da091c1ab0005048600083248237105400141198266) (q (ReplayFast.packedGroup 5 0x334014802b01fa2e6c0018005003a08b2002c00102624edc0018007000228c407e802b17360294054800f0a4222fa001c00d000204c407e802b276e2e6c0038a310016028c05485070d06040407a80090cde02bc002846b007a000c3d887ab01f50036000813100560054014932b019a001c07a800b024e028c9db8b9b01fa003c11685d7025a04d40768b7e80170004995813100f2027c0668029045a003c24f4005800224bc000813100524cac066800521de4d4c45f4005800a000400580832656172c066892f26a6127a005c001125e167c00580d5000e010c0c980168017002c00290e300024edc99580f50262033406085d70742008c018400b822e003400040058002001c00280af016a246c098932b005203345c080ff045a072a002c001000e0014005808d07c6020c10e800d92da22fa002c00b17025244000932b019a04c40158029018e4a7c116807d0bae04d459840039816000c02889c280072d1c003846b009e06a454a81d10a263b72000c0030022001404f8001001a023402680790036004c24f868114aa07da00bcdc701b1004e10e8ab7004245ca000c0070006125c0018011000a027c04680790036013400b8681093e29540fb8013038e00048ab81150031006e37880470205005e00280110006001c2358087002e0234044809d009a007a00bc089086e001c039801700be2be47ce8147057602aa00ccfb3093e47841208071230d005e003868300c629bc01a40058006001400c8025002e0274003846b0112050404340178006001400c8025002e001c2358f23137d005e001800f000a0064012801713423bfc3d587871e32041c65e822b2391005e003846b002e271c013801b1399009e003846b002e271c346802701d6203a013c9c70402009c24089c4804f020c24f4025800e11ac5a38c0b184a270c0128125100e4ce200cc003000a006409989c3004b001c0288b47181611ac10282111856046c0274019896a12ec003800508d6006404e808700ce022408d801f9116044402b80848033001400c89a1139a271c00dc11b00b6271200cc007003611ac0e380170031006e00d8c1480332d4408d80d301b62d2418285bd05820cdc1554017838e451c3cd80550f1e090407c4005800610dc00b800f0022000c003800502ce080400c40058022000c0078005174608c2002c0a1000e00140a3801980c6127a002c005012e001c23581530916127c45f80e50b124c0c292839f057604648ec805923ad005e0088003021a02c4062843f018604243e34013843a017408791728023000c008800b0106024c08f804d01de42bc837856b0241004600680130006) (ReplayFast.packedGroup 0 0x41000228c49db932b0262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35146 : (runProg 6 (evenMask 217) (s35146,get4 s35146 0) p35146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h43 h46 h56 h64 h76 h84 h88 h90 h91 h94 h103 h104 h106 h107 h109 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35146 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,Z6920,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4860 u76 76) u106 106) u109 109),(R Z7734 u28 28),(R u65 Z851 65)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5459 u27 27) u91 91),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6180,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z194,(R Z4258 u90 90),(R Z7085 u28 28),Z194⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨Z2253,Z5597,Z2253,Z2253⟩,⟨(R u126 Z3201 126),(R Z6412 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4432 u106 106),(R Z7246 u88 88),(R u65 Z430 65)⟩,⟨(R Z1497 u94 94),Z5261,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2509 57),Z5736,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3439,Z6638,Z3439,Z3439⟩⟩,⟨⟨Z687,(R Z4746 u76 76),(R Z7524 u28 28),Z687⟩,⟨Z1754,(R (R Z5369 u90 90) u117 117),Z1754,Z1754⟩,⟨Z2695,Z5962,Z2695,Z2695⟩,⟨Z3675,Z6804,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3992 u27 27) u76 76) u91 91),Z6965,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4889 u76 76),(R Z7767 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1975,(R (R (R Z5487 u27 27) u91 91) u109 109),Z1975,Z1975⟩,⟨(R u121 Z2964 121),Z6240,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z271,(R (R Z4300 u90 90) u117 117),(R Z7125 u88 88),Z271⟩,⟨(R u7 Z1145 7),(R Z5043 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,(R (R Z5628 u109 109) u117 117),Z2310,Z2310⟩,⟨Z3246,Z6484,Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4531,Z7289,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1600 u91 91),Z5293,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2590,(R Z5774 u106 106),Z2590,Z2590⟩,⟨Z3512,Z6716,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4784 u27 27) u76 76) u90 90) u91 91),(R Z7584 u88 88),(R u7 Z720 7)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5397 u90 90),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z5998,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3739,(R Z6835 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4043 u76 76),Z7026,(R u1 Z44 1)⟩,⟨(R u20 Z982 20),(R Z4947 u90 90),Z7852,(R u20 Z982 20)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5509,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z3055 121),Z6304,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4342 u27 27) u91 91),Z7159,(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5208 u27 27) u91 91),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2415,Z5661,Z2415,Z2415⟩,⟨Z3320,(R Z6524 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z555,(R (R Z4635 u109 109) u117 117),(R Z7412 u88 88),Z555⟩,⟨Z1651,(R (R (R Z5316 u27 27) u90 90) u91 91),Z1651,Z1651⟩,⟨Z2643,(R (R Z5828 u109 109) u117 117),Z2643,Z2643⟩,⟨Z3570,Z6745,Z3570,Z3570⟩⟩,⟨⟨Z770,(R (R (R (R Z4805 u27 27) u76 76) u91 91) u109 109),Z7615,Z770⟩,⟨(R u104 Z1845 104),(R (R Z5420 u27 27) u91 91),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u56 Z2827 56),Z6032,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3789,Z6866,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4197,Z7056,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z4971 u109 109),Z1070,Z1070⟩,⟨(R u43 Z2204 43),(R Z5568 u117 117),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3119,(R Z6362 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z362 71),Z4379,(R Z7204 u88 88),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5233,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5694 u117 117),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3375,(R Z6566 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z646,(R Z4696 u117 117),Z7483,Z646⟩,⟨(R u65 Z1700 65),(R Z5345 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2667 56),Z5855,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3620,Z6771,Z3620,Z3620⟩⟩,⟨⟨(R Z807 u76 76),(R Z4832 u76 76),(R (R Z7695 u28 28) u88 88),(R Z807 u76 76)⟩,⟨(R u104 Z1863 104),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6108,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3854,(R Z6891 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,Z6926,(R u1 Z15 1)⟩,⟨Z864,(R (R (R Z4864 u76 76) u106 106) u117 117),(R Z7741 u28 28),Z864⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R (R Z5465 u27 27) u91 91) u106 106) u109 109),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2951 121),(R Z6196 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4266 u90 90),Z7093,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5017 u106 106) u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2258,(R Z5604 u117 117),Z2258,Z2258⟩,⟨(R u126 Z3207 126),Z6424,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z446,Z4462,(R Z7254 u28 28),Z446⟩,⟨Z1557,(R (R Z5269 u106 106) u109 109),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z5742,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3446,Z6652,Z3446,Z3446⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4768 u76 76) u90 90),(R Z7530 u28 28),(R Z699 u94 94)⟩,⟨Z1761,(R (R Z5375 u90 90) u106 106),Z1761,Z1761⟩,⟨(R (R Z2715 u84 84) u120 120),Z5972,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3710,(R Z6808 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4000 u76 76),Z6978,(R u65 Z31 65)⟩,⟨Z956,Z4926,Z7791,Z956⟩,⟨(R u7 Z1995 7),(R (R Z5492 u27 27) u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6256 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z292,(R Z4311 u90 90),(R Z7131 u28 28),Z292⟩,⟨(R u71 Z1167 71),Z5056,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2319 u46 46),Z5633,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3260,(R (R Z6494 u28 28) u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u43 Z500 43),Z4551,(R Z7297 u28 28),(R u43 Z500 43)⟩,⟨(R Z1604 u91 91),Z5298,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2607,(R (R Z5779 u106 106) u117 117),Z2607,Z2607⟩,⟨Z3524,(R Z6720 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4791 u76 76) u90 90) u109 109),(R Z7589 u28 28),(R u71 Z733 71)⟩,⟨Z1821,(R Z5402 u90 90),Z1821,Z1821⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6006,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3758,(R Z6840 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4060 u90 90),Z7040,(R u65 Z64 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4953 u27 27) u91 91),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2102 57),Z5519,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6316,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4350 u27 27) u91 91),Z7170,(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u109 109),(R (R Z5668 u106 106) u117 117),(R (R (R Z2448 u103 103) u107 107) u109 109),(R (R (R Z2448 u103 103) u107 107) u109 109)⟩,⟨Z3324,(R Z6530 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z564,(R Z4647 u109 109),(R Z7437 u88 88),Z564⟩,⟨(R (R Z1658 u88 88) u94 94),(R (R (R Z5321 u27 27) u90 90) u91 91),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2648,(R (R Z5834 u109 109) u117 117),Z2648,Z2648⟩,⟨Z3594,Z6751,Z3594,Z3594⟩⟩,⟨⟨Z779,(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),Z7630,Z779⟩,⟨(R u104 Z1850 104),(R (R Z5425 u27 27) u91 91),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2839,Z6048,Z2839,Z2839⟩,⟨Z3806,Z6878,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4224 u109 109),Z7069,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),Z4979,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u43 Z2212 43),Z5575,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3124,Z6374,Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4392 u109 109),(R Z7216 u88 88),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1461,(R Z5237 u106 106),Z1461,Z1461⟩,⟨Z2487,(R Z5704 u117 117),Z2487,Z2487⟩,⟨Z3384,Z6580,Z3384,Z3384⟩⟩,⟨⟨(R Z651 u109 109),(R Z4718 u117 117),(R Z7491 u28 28),(R Z651 u109 109)⟩,⟨Z1712,(R Z5351 u90 90),Z1712,Z1712⟩,⟨(R u56 Z2672 56),(R Z5864 u117 117),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3642,(R Z6782 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z4838 u76 76),(R Z7709 u88 88),Z811⟩,⟨Z1873,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1873,Z1873⟩,⟨(R u57 Z2933 57),Z6120,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3861,Z6895,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3895 u76 76),Z6933,(R u65 Z19 65)⟩,⟨(R u20 Z879 20),(R (R Z4877 u76 76) u109 109),(R Z7750 u28 28),(R u20 Z879 20)⟩,⟨(R u104 Z1953 104),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2956 121),Z6206,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4276 u90 90) u106 106),Z7103,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5030 u109 109),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2268,(R Z5610 u106 106),Z2268,Z2268⟩,⟨Z3229,Z6444,Z3229,Z3229⟩⟩,⟨⟨Z456,(R Z4474 u106 106),Z7262,Z456⟩,⟨(R Z1579 u27 27),(R (R Z5273 u106 106) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2560,(R (R Z5761 u106 106) u109 109),Z2560,Z2560⟩,⟨Z3456,Z6692,Z3456,Z3456⟩⟩,⟨⟨(R Z704 u94 94),(R Z4773 u76 76),Z7548,(R Z704 u94 94)⟩,⟨Z1765,(R (R Z5380 u90 90) u106 106),Z1765,Z1765⟩,⟨Z2729,Z5980,Z2729,Z2729⟩,⟨Z3716,Z6815,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4012 u76 76) u106 106),(R Z6988 u88 88),Z35⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4933 u117 117),Z7827,(R (R Z968 u84 84) u91 91)⟩,⟨(R u104 Z2069 104),(R (R Z5497 u27 27) u91 91),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3019 57),Z6271,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z296,(R (R Z4318 u27 27) u91 91),(R Z7136 u28 28),Z296⟩,⟨(R u71 Z1174 71),(R Z5197 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2394 126),(R Z5639 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3293 126),(R Z6504 u88 88),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4570 u106 106),(R Z7322 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5303 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2612,(R Z5788 u106 106),Z2612,Z2612⟩,⟨Z3530,Z6733,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7594 u28 28),(R u71 Z742 71)⟩,⟨Z1828,(R (R Z5408 u90 90) u117 117),Z1828,Z1828⟩,⟨(R u62 Z2790 62),Z6018,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3763,(R Z6845 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4082 u106 106),Z7046,(R u65 Z68 65)⟩,⟨Z1041,(R (R Z4960 u27 27) u91 91),Z1041,Z1041⟩,⟨(R Z2159 u46 46),Z5540,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3103,Z6336,Z3103,Z3103⟩⟩,⟨⟨Z334,(R (R (R Z4354 u27 27) u91 91) u117 117),(R Z7191 u88 88),Z334⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5218 u27 27) u91 91) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u109 109),(R Z5681 u109 109),(R (R (R Z2453 u103 103) u107 107) u109 109),(R (R (R Z2453 u103 103) u107 107) u109 109)⟩,⟨Z3341,(R Z6538 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z620,Z4667,(R Z7446 u28 28),Z620⟩,⟨(R u1 Z1672 1),(R (R (R Z5326 u27 27) u90 90) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z5842,Z2658,Z2658⟩,⟨Z3610,Z6757,Z3610,Z3610⟩⟩,⟨⟨Z787,(R (R Z4816 u76 76) u106 106),Z7669,Z787⟩,⟨Z1854,(R (R Z5430 u27 27) u91 91),Z1854,Z1854⟩,⟨(R (R Z2873 u117 117) u120 120),Z6068,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3826,Z6883,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4239 u117 117),Z7074,(R u20 Z160 20)⟩,⟨Z1080,Z4986,Z1080,Z1080⟩,⟨(R u43 Z2245 43),(R Z5582 u117 117),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6394,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4413,Z7223,(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),Z5242,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2493,(R (R Z5713 u106 106) u117 117),Z2493,Z2493⟩,⟨Z3390,Z6600,Z3390,Z3390⟩⟩,⟨⟨Z657,(R (R (R Z4736 u27 27) u76 76) u91 91),Z7508,Z657⟩,⟨Z1726,(R Z5356 u90 90),Z1726,Z1726⟩,⟨(R u56 Z2678 56),Z5886,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3653,Z6789,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4845 u76 76) u117 117),(R Z7716 u88 88),(R u1 Z827 1)⟩,⟨Z1888,(R (R Z5449 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z6131 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3866,Z6900,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u76 76),Z6942,(R u65 Z23 65)⟩,⟨Z909,(R Z4883 u76 76),(R Z7763 u28 28),Z909⟩,⟨(R u104 Z1963 104),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2960 121),Z6224,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z267,(R Z4288 u90 90),Z7114,Z267⟩,⟨(R u7 Z1137 7),(R Z5035 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5616 u106 106),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R Z3234 u64 64),Z6464,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z462,(R Z4498 u117 117),Z7275,Z462⟩,⟨Z1588,(R (R Z5288 u109 109) u117 117),Z1588,Z1588⟩,⟨Z2584,(R Z5768 u106 106),Z2584,Z2584⟩,⟨Z3471,Z6708,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R Z4778 u76 76),Z7566,(R u7 Z713 7)⟩,⟨Z1788,(R (R Z5392 u90 90) u109 109),Z1788,Z1788⟩,⟨Z2741,(R Z5990 u28 28),Z2741,Z2741⟩,⟨Z3733,(R Z6819 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4024 u76 76),Z7016,(R u1 Z39 1)⟩,⟨(R u20 Z974 20),(R Z4941 u90 90),Z7842,(R u20 Z974 20)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R (R Z5502 u27 27) u91 91),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6288,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4332 u27 27) u91 91) u106 106),Z7150,(R u7 Z315 7)⟩,⟨(R u20 Z1193 20),(R Z5202 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2404,(R Z5648 u117 117),Z2404,Z2404⟩,⟨(R u126 Z3306 126),(R Z6512 u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z548,(R Z4583 u106 106),Z7398,Z548⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R Z5821 u109 109),Z2623,Z2623⟩,⟨Z3564,(R Z6738 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4800 u27 27) u76 76) u91 91),Z7608,(R u71 Z749 71)⟩,⟨Z1838,(R (R Z5414 u90 90) u117 117),Z1838,Z1838⟩,⟨(R u126 Z2818 126),Z6026,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3780,Z6860,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R Z4105 u117 117),Z7051,Z88⟩,⟨Z1049,(R (R Z4965 u27 27) u91 91),Z1049,Z1049⟩,⟨(R u43 Z2194 43),(R Z5559 u109 109),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3114,Z6352,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4363 u27 27) u91 91),Z7199,(R u7 Z339 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5223,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2476 u40 40) u46 46),Z5687,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3355,(R Z6560 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z626,Z4676,Z7461,Z626⟩,⟨(R u65 Z1692 65),(R Z5340 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R Z5848 u117 117),Z2663,Z2663⟩,⟨Z3616,Z6764,Z3616,Z3616⟩⟩,⟨⟨Z800,(R Z4826 u76 76),(R (R Z7690 u28 28) u88 88),Z800⟩,⟨Z1859,(R (R (R Z5435 u27 27) u91 91) u109 109),Z1859,Z1859⟩,⟨(R (R Z2877 u103 103) u117 117),Z6092,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3830,Z6887,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4251,Z7080,(R Z189 u76 76)⟩,⟨Z1099,(R Z4992 u106 106),Z1099,Z1099⟩,⟨(R u43 Z2249 43),(R Z5590 u109 109),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3195 126),(R Z6408 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4420,(R (R Z7238 u28 28) u88 88),(R u65 Z422 65)⟩,⟨Z1487,(R Z5250 u109 109),Z1487,Z1487⟩,⟨Z2499,(R Z5730 u109 109),Z2499,Z2499⟩,⟨Z3425,Z6616,Z3425,Z3425⟩⟩,⟨⟨Z679,(R Z4740 u76 76),(R Z7518 u88 88),Z679⟩,⟨Z1741,(R (R Z5363 u90 90) u106 106),Z1741,Z1741⟩,⟨(R u56 Z2683 56),Z5942,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3666,(R Z6795 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z843 65),(R Z4852 u76 76),(R Z7729 u88 88),(R u65 Z843 65)⟩,⟨Z1897,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1897,Z1897⟩,⟨(R u57 Z2943 57),Z6160,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3875,(R Z6906 u88 88),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R Z6922 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4861 u76 76) u106 106),(R Z7737 u28 28),(R u65 Z853 65)⟩,⟨Z1924,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2948 57),Z6184,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4260 u90 90),Z7088,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z5013 u106 106) u109 109),Z1109,Z1109⟩,⟨Z2254,(R Z5600 u109 109),Z2254,Z2254⟩,⟨(R u126 Z3202 126),Z6416,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4442,(R Z7248 u28 28),(R u65 Z431 65)⟩,⟨(R Z1498 u94 94),Z5262,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2512 57),Z5737,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,Z6640,Z3441,Z3441⟩⟩,⟨⟨Z689,(R (R Z4747 u76 76) u117 117),(R Z7527 u28 28),Z689⟩,⟨Z1757,(R Z5371 u90 90),Z1757,Z1757⟩,⟨Z2700,Z5964,Z2700,Z2700⟩,⟨Z3677,Z6805,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3994 u76 76),Z6969,(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R Z4890 u76 76) u117 117),(R Z7768 u28 28),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5488 u27 27) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6244,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z287,(R Z4306 u90 90),(R Z7126 u88 88),Z287⟩,⟨(R u7 Z1146 7),Z5046,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,(R Z5630 u109 109),Z2313,Z2313⟩,⟨Z3257,Z6488,Z3257,Z3257⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4539 u117 117),Z7292,(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1601 u91 91),(R Z5294 u117 117),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2598,(R (R Z5775 u106 106) u117 117),Z2598,Z2598⟩,⟨Z3515,Z6717,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4787 u76 76) u90 90),(R Z7586 u88 88),(R u7 Z722 7)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5398 u90 90),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u62 Z2777 62),Z6000,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3741,(R Z6837 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u76 76),Z7036,(R u1 Z45 1)⟩,⟨(R u20 Z983 20),(R Z4950 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u57 Z2089 57),(R Z5513 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6306 u88 88),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4343 u27 27) u91 91),Z7167,(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5209 u27 27) u91 91),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u43 Z2418 43),(R (R Z5664 u106 106) u109 109),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3321,(R Z6526 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z557,(R (R Z4636 u109 109) u117 117),(R Z7413 u28 28),Z557⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2645,(R Z5830 u109 109),Z2645,Z2645⟩,⟨Z3589,Z6746,Z3589,Z3589⟩⟩,⟨⟨Z771,(R (R (R Z4806 u27 27) u76 76) u91 91),Z7616,Z771⟩,⟨Z1846,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1846,Z1846⟩,⟨(R u56 Z2830 56),Z6036,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3801,Z6867,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4206,(R Z7058 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),Z4973,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2207 43),Z5570,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3120,(R Z6364 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4382 u106 106),Z7207,(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5234,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2482 104),Z5696,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3376,(R Z6568 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z647 u109 109),Z4704,Z7484,(R Z647 u109 109)⟩,⟨(R u65 Z1701 65),(R Z5347 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z5856,Z2668,Z2668⟩,⟨Z3632,Z6772,Z3632,Z3632⟩⟩,⟨⟨Z808,(R Z4833 u76 76),(R (R Z7696 u28 28) u88 88),Z808⟩,⟨Z1864,(R (R Z5441 u27 27) u91 91),Z1864,Z1864⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6111,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3858,Z6892,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,Z6928,(R u1 Z16 1)⟩,⟨Z869,(R (R Z4866 u76 76) u106 106),(R Z7744 u28 28),Z869⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R (R Z5466 u27 27) u91 91) u106 106),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2953 121),Z6200,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4271 u90 90),(R Z7096 u88 88),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5019 u106 106),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2260,Z5606,Z2260,Z2260⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6428,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z450,Z4466,(R Z7256 u28 28),Z450⟩,⟨Z1562,(R Z5270 u106 106),Z1562,Z1562⟩,⟨(R u121 Z2542 121),(R Z5743 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3447,Z6660,Z3447,Z3447⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4769 u27 27) u76 76) u91 91),Z7535,(R Z701 u94 94)⟩,⟨(R Z1762 u106 106),(R (R Z5376 u90 90) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z5974,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3712,Z6811,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u76 76),Z6979,(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4927 u106 106),Z7799,(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1996 7),(R (R Z5493 u27 27) u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6260,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z293,(R (R Z4314 u27 27) u91 91),(R Z7133 u28 28),Z293⟩,⟨(R u71 Z1169 71),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2320 u46 46),(R Z5634 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3261,(R (R Z6495 u28 28) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R Z514 u27 27),(R Z4562 u106 106),Z7300,(R Z514 u27 27)⟩,⟨(R Z1605 u91 91),(R Z5299 u117 117),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2608,(R Z5782 u106 106),Z2608,Z2608⟩,⟨Z3525,Z6729,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4792 u76 76) u90 90),(R Z7590 u28 28),(R u71 Z736 71)⟩,⟨Z1822,(R (R Z5404 u90 90) u117 117),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6008,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3759,(R Z6841 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4062 u27 27) u91 91),Z7041,(R u65 Z65 65)⟩,⟨Z1023,(R (R Z4954 u27 27) u91 91),Z1023,Z1023⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z5520,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6320,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4351 u27 27) u91 91),Z7172,(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R (R Z5215 u27 27) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u109 109),(R Z5670 u106 106),(R (R (R Z2449 u103 103) u107 107) u109 109),(R (R (R Z2449 u103 103) u107 107) u109 109)⟩,⟨Z3325,(R Z6532 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z572 u28 28),(R Z4658 u117 117),(R Z7440 u88 88),(R Z572 u28 28)⟩,⟨Z1659,(R (R (R Z5322 u27 27) u90 90) u91 91),Z1659,Z1659⟩,⟨Z2649,Z5838,Z2649,Z2649⟩,⟨Z3596,(R Z6753 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z780,(R (R (R Z4811 u27 27) u76 76) u91 91),Z7631,Z780⟩,⟨(R u104 Z1851 104),(R (R Z5426 u27 27) u91 91),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2851,Z6052,Z2851,Z2851⟩,⟨Z3809,Z6879,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z141,Z4227,Z7070,Z141⟩,⟨Z1076,(R Z4981 u106 106),Z1076,Z1076⟩,⟨Z2242,Z5576,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6380,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z387,Z4396,(R Z7217 u28 28),Z387⟩,⟨Z1464,(R Z5239 u109 109),Z1464,Z1464⟩,⟨(R u104 Z2488 104),(R (R Z5709 u106 106) u109 109),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3385,Z6588,Z3385,Z3385⟩⟩,⟨⟨Z652,(R Z4719 u117 117),Z7494,Z652⟩,⟨Z1717,(R Z5352 u90 90),Z1717,Z1717⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z5865 u117 117),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3644,(R Z6783 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4839 u76 76) u106 106),(R Z7710 u88 88),(R u1 Z817 1)⟩,⟨Z1874,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1874,Z1874⟩,⟨(R u57 Z2935 57),Z6124,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3862,Z6897,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3974 u76 76),Z6934,(R u65 Z20 65)⟩,⟨Z881,(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z7751 u28 28),Z881⟩,⟨(R u104 Z1954 104),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2957 121),Z6208,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R (R Z4282 u90 90) u109 109),Z7104,Z247⟩,⟨Z1129,(R Z5031 u109 109),Z1129,Z1129⟩,⟨Z2285,(R Z5612 u106 106),Z2285,Z2285⟩,⟨Z3231,Z6448,Z3231,Z3231⟩⟩,⟨⟨Z459,Z4486,Z7269,Z459⟩,⟨Z1581,(R Z5275 u106 106),Z1581,Z1581⟩,⟨Z2576,(R (R Z5762 u106 106) u109 109),Z2576,Z2576⟩,⟨Z3458,Z6694,Z3458,Z3458⟩⟩,⟨⟨Z705,(R (R Z4774 u76 76) u106 106),Z7550,Z705⟩,⟨(R u43 Z1770 43),(R (R Z5381 u90 90) u106 106),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2731,Z5984,Z2731,Z2731⟩,⟨Z3719,Z6816,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4018 u76 76) u109 109),(R Z6990 u88 88),(R u1 Z36 1)⟩,⟨(R Z969 u91 91),Z4935,Z7828,(R Z969 u91 91)⟩,⟨(R u104 Z2071 104),(R (R Z5498 u27 27) u91 91),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3020 57),Z6272,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,(R (R Z4322 u27 27) u91 91),Z7145,Z297⟩,⟨(R u71 Z1175 71),(R (R Z5198 u90 90) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2396 u106 106) u109 109),Z5642,(R (R Z2396 u106 106) u109 109),(R (R Z2396 u106 106) u109 109)⟩,⟨(R u126 Z3294 126),(R Z6506 u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4575 u106 106) u117 117),(R Z7332 u88 88),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5306,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z5817 u109 109),Z2613,Z2613⟩,⟨Z3531,Z6734,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4797 u76 76) u90 90),(R Z7595 u28 28),(R u71 Z745 71)⟩,⟨Z1832,(R Z5410 u90 90),Z1832,Z1832⟩,⟨(R u62 Z2792 62),Z6020,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3775,(R Z6846 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4084 u106 106),Z7047,(R u65 Z69 65)⟩,⟨Z1044,(R (R Z4961 u27 27) u91 91),Z1044,Z1044⟩,⟨Z2160,(R (R Z5543 u106 106) u109 109),Z2160,Z2160⟩,⟨Z3105,Z6340,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4355 u27 27) u91 91) u117 117),(R Z7192 u28 28),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5220 u27 27) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2454,(R (R Z5683 u109 109) u117 117),Z2454,Z2454⟩,⟨Z3351,(R Z6542 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z621,Z4668,(R Z7449 u28 28),Z621⟩,⟨(R u1 Z1677 1),(R Z5328 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2660,(R Z5843 u117 117),Z2660,Z2660⟩,⟨Z3613,Z6760,Z3613,Z3613⟩⟩,⟨⟨Z788,(R (R Z4818 u76 76) u109 109),Z7674,Z788⟩,⟨(R u104 Z1855 104),(R (R Z5431 u27 27) u91 91),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6072,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨Z3827,Z6884,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4245,Z7075,(R u20 Z161 20)⟩,⟨Z1082,(R Z4987 u117 117),Z1082,Z1082⟩,⟨(R u43 Z2246 43),(R Z5583 u117 117),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6400,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4416,Z7225,(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),Z5245,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u104 Z2495 104),(R Z5715 u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3413,Z6602,Z3413,Z3413⟩⟩,⟨⟨Z663,(R Z4737 u76 76),(R (R Z7512 u28 28) u88 88),Z663⟩,⟨Z1729,(R Z5357 u90 90),Z1729,Z1729⟩,⟨(R u56 (R u20 Z2679 20) 56),Z5906,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3656,Z6791,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z828 1),(R Z4847 u76 76),(R Z7719 u88 88),(R u1 Z828 1)⟩,⟨Z1893,(R (R (R Z5450 u27 27) u91 91) u117 117),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z6132 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3868,Z6901,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3986 u76 76) u90 90),Z6955,(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4884 u76 76),(R Z7764 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1965 104),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2961 121),Z6228,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R Z4291 u90 90),(R (R Z7118 u28 28) u88 88),Z268⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5625 u109 109),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R Z3235 u64 64),Z6468,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4506,Z7279,(R (R Z487 u76 76) u90 90)⟩,⟨Z1589,(R Z5290 u109 109),Z1589,Z1589⟩,⟨Z2585,(R (R Z5770 u106 106) u117 117),Z2585,Z2585⟩,⟨Z3472,Z6712,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4780 u76 76) u117 117),(R Z7568 u28 28),(R u7 Z714 7)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2743,(R Z5992 u28 28),Z2743,Z2743⟩,⟨Z3735,Z6822,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4026 u76 76),Z7018,(R u1 Z40 1)⟩,⟨(R u20 Z976 20),(R (R Z4942 u90 90) u106 106),Z7849,(R u20 Z976 20)⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R (R Z5504 u27 27) u91 91) u117 117),(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6292,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4338 u27 27) u91 91) u109 109),Z7154,(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5204 u90 90) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u43 Z2407 43),(R Z5649 u117 117),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨(R Z3315 u120 120),(R Z6518 u88 88),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z550,(R Z4584 u106 106),(R Z7400 u88 88),Z550⟩,⟨Z1638,(R (R (R Z5313 u27 27) u90 90) u91 91),Z1638,Z1638⟩,⟨Z2632,(R Z5822 u109 109),Z2632,Z2632⟩,⟨Z3566,Z6740,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4801 u27 27) u76 76) u91 91),Z7609,(R u71 Z751 71)⟩,⟨(R Z1839 u40 40),(R Z5417 u90 90),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6028,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3782,Z6861,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4191 u90 90),Z7052,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,Z4966,Z1051,Z1051⟩,⟨(R u43 Z2196 43),(R Z5561 u109 109),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3115,Z6356,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4364 u27 27) u91 91),Z7200,(R u7 Z340 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5227 u109 109),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5689 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3359,(R Z6562 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z628,(R Z4679 u117 117),Z7466,Z628⟩,⟨(R u65 Z1694 65),(R Z5341 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2664,(R Z5849 u117 117),Z2664,Z2664⟩,⟨Z3617,Z6766,Z3617,Z3617⟩⟩,⟨⟨Z804,(R Z4827 u76 76),(R (R Z7691 u28 28) u88 88),Z804⟩,⟨Z1860,(R (R Z5436 u27 27) u91 91),Z1860,Z1860⟩,⟨(R u56 Z2885 56),Z6100,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3831,Z6888,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4254 u27 27) u90 90) u91 91),Z7082,(R Z190 u84 84)⟩,⟨(R Z1100 u30 30),(R Z4994 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u43 Z2250 43),Z5591,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3197 126),(R Z6409 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4422,(R Z7241 u88 88),(R u65 Z424 65)⟩,⟨Z1490,(R Z5254 u117 117),Z1490,Z1490⟩,⟨(R u104 Z2500 104),Z5732,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3427,Z6620,Z3427,Z3427⟩⟩,⟨⟨Z680,(R (R Z4741 u76 76) u106 106),(R Z7520 u88 88),Z680⟩,⟨Z1744,(R (R Z5365 u90 90) u109 109),Z1744,Z1744⟩,⟨(R u56 (R u20 Z2684 20) 56),Z5954,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3668,(R Z6796 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z845 65),(R Z4853 u76 76),(R Z7730 u88 88),(R u65 Z845 65)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R (R Z5456 u27 27) u91 91) u109 109),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z2944 57),Z6168,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3876,Z6909,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,Z6923,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R Z4862 u76 76) u106 106),(R Z7738 u28 28),(R u65 Z854 65)⟩,⟨Z1931,(R (R Z5462 u27 27) u91 91),Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6188,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4263 u90 90),Z7091,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z5015 u106 106),Z1112,Z1112⟩,⟨Z2255,Z5601,Z2255,Z2255⟩,⟨(R u126 Z3204 126),Z6420,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,Z4443,(R Z7250 u28 28),Z436⟩,⟨Z1553,(R Z5264 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z5739 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3443,Z6644,Z3443,Z3443⟩⟩,⟨⟨Z691,(R Z4749 u76 76),(R Z7528 u28 28),Z691⟩,⟨(R Z1759 u106 106),(R Z5372 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2706,Z5968,Z2706,Z2706⟩,⟨Z3707,Z6806,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3995 u76 76),Z6975,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4893 u76 76),Z7778,(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5489 u27 27) u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6248,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z288,(R Z4307 u90 90),(R Z7129 u28 28),Z288⟩,⟨(R u7 Z1148 7),Z5050,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2316 u46 46),(R Z5631 u109 109),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3258,Z6492,Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4545,Z7294,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1602 u91 91),Z5296,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2602,(R Z5777 u106 106),Z2602,Z2602⟩,⟨Z3517,Z6718,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4788 u76 76) u90 90),(R Z7587 u88 88),(R u7 Z723 7)⟩,⟨Z1818,(R (R Z5399 u90 90) u117 117),Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z6002,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3754,(R Z6838 u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4058 u90 90),Z7038,(R u65 Z62 65)⟩,⟨(R u20 Z986 20),(R Z4951 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5516,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3071,(R Z6308 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4344 u27 27) u91 91),Z7168,(R u71 Z324 71)⟩,⟨Z1235,(R (R Z5210 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2425,(R Z5665 u106 106),Z2425,Z2425⟩,⟨Z3322,(R Z6528 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z559,(R Z4643 u109 109),Z7416,Z559⟩,⟨(R Z1655 u94 94),(R (R (R (R Z5319 u27 27) u90 90) u91 91) u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2646,(R Z5831 u109 109),Z2646,Z2646⟩,⟨Z3591,Z6749,Z3591,Z3591⟩⟩,⟨⟨Z774,(R (R (R Z4807 u27 27) u76 76) u91 91),Z7619,Z774⟩,⟨Z1847,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1847,Z1847⟩,⟨Z2836,Z6040,Z2836,Z2836⟩,⟨Z3803,Z6868,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4211,Z7061,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),(R Z4975 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u43 Z2208 43),Z5572,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3121,Z6368,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z365 71),(R Z4384 u106 106),Z7211,(R u71 Z365 71)⟩,⟨Z1447,Z5235,Z1447,Z1447⟩,⟨Z2484,(R Z5698 u117 117),Z2484,Z2484⟩,⟨Z3378,Z6572,Z3378,Z3378⟩⟩,⟨⟨(R Z649 u109 109),(R Z4714 u117 117),Z7488,(R Z649 u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2670 20),(R Z5858 u117 117),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3633,Z6779,Z3633,Z3633⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4834 u76 76) u117 117),(R Z7705 u88 88),(R Z809 u76 76)⟩,⟨Z1868,(R (R Z5442 u27 27) u91 91),Z1868,Z1868⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6112,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3859,Z6893,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,Z6929,(R u1 Z17 1)⟩,⟨(R u20 Z875 20),(R (R Z4867 u76 76) u106 106),(R Z7745 u28 28),(R u20 Z875 20)⟩,⟨(R u104 Z1951 104),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2954 121),Z6202,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4274 u90 90) u106 106),(R Z7097 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5020 u106 106),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2261,Z5607,Z2261,Z2261⟩,⟨Z3211,Z6436,Z3211,Z3211⟩⟩,⟨⟨Z452,Z4467,Z7258,Z452⟩,⟨(R Z1574 u27 27),(R Z5271 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),(R Z5748 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3451,Z6664,Z3451,Z3451⟩⟩,⟨⟨(R Z702 u94 94),(R Z4771 u76 76),Z7542,(R Z702 u94 94)⟩,⟨(R Z1763 u106 106),(R (R Z5377 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2718 u84 84) u120 120),Z5976,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3713,Z6812,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4007 u76 76),(R (R Z6982 u28 28) u88 88),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z4929 u109 109),Z7801,(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),(R (R Z5494 u27 27) u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6268,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,(R (R Z4315 u27 27) u91 91),(R Z7134 u28 28),Z294⟩,⟨(R u71 Z1171 71),(R Z5194 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2388 126),Z5636,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3263,(R Z6500 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4564 u106 106),Z7303,(R (R Z540 u76 76) u91 91)⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨Z2610,(R (R Z5784 u106 106) u117 117),Z2610,Z2610⟩,⟨Z3527,Z6731,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4793 u76 76) u90 90),(R Z7591 u28 28),(R u71 Z739 71)⟩,⟨Z1826,(R Z5406 u90 90),Z1826,Z1826⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6014,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3760,(R Z6842 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4063 u27 27) u91 91),(R Z7042 u88 88),(R u65 Z66 65)⟩,⟨Z1032,(R (R (R Z4956 u27 27) u91 91) u106 106),Z1032,Z1032⟩,⟨Z2151,Z5526,Z2151,Z2151⟩,⟨(R (R Z3097 u28 28) u64 64),Z6324,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4352 u27 27) u91 91),Z7188,(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R (R Z5216 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2451 u103 103) u109 109),(R Z5671 u106 106),(R (R Z2451 u103 103) u109 109),(R (R Z2451 u103 103) u109 109)⟩,⟨Z3335,(R Z6533 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z599,Z4665,(R Z7442 u88 88),Z599⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5323 u27 27) u90 90) u91 91) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,(R Z5839 u117 117),Z2651,Z2651⟩,⟨Z3606,(R Z6754 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z782,(R (R (R Z4812 u27 27) u76 76) u91 91),(R Z7637 u88 88),Z782⟩,⟨Z1852,(R (R (R Z5427 u27 27) u91 91) u117 117),Z1852,Z1852⟩,⟨Z2869,Z6056,Z2869,Z2869⟩,⟨Z3823,Z6880,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4230,(R Z7071 u88 88),(R u20 Z157 20)⟩,⟨Z1077,(R Z4983 u109 109),Z1077,Z1077⟩,⟨(R u43 Z2243 43),(R Z5577 u117 117),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6386,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4399,Z7219,(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),Z5240,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u104 Z2489 104),(R Z5710 u106 106),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3386,Z6592,Z3386,Z3386⟩⟩,⟨⟨Z653,Z4730,Z7497,Z653⟩,⟨Z1723,(R (R Z5353 u90 90) u106 106),Z1723,Z1723⟩,⟨(R u20 Z2676 20),Z5868,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3645,Z6785,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R Z4842 u76 76),(R Z7714 u88 88),(R u1 Z823 1)⟩,⟨Z1879,(R (R Z5447 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u57 Z2936 57),(R Z6128 u88 88),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3863,Z6898,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3975 u76 76),(R Z6936 u28 28),(R u65 Z21 65)⟩,⟨Z882,(R (R Z4881 u76 76) u109 109),(R Z7752 u28 28),Z882⟩,⟨(R u104 Z1961 104),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2958 121),Z6212,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z262,(R (R Z4283 u90 90) u109 109),Z7105,Z262⟩,⟨(R u7 Z1132 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5613 u106 106) u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R Z3232 u64 64),(R Z6452 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z460,Z4490,Z7270,Z460⟩,⟨Z1582,(R Z5276 u106 106),Z1582,Z1582⟩,⟨Z2581,(R (R (R Z5764 u106 106) u109 109) u117 117),Z2581,Z2581⟩,⟨Z3469,Z6700,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4776 u76 76) u109 109),Z7561,(R u7 Z707 7)⟩,⟨(R u43 Z1773 43),(R (R Z5390 u90 90) u109 109),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2735,(R Z5986 u88 88),Z2735,Z2735⟩,⟨Z3722,Z6817,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4019 u76 76) u109 109),(R Z6994 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z971 20),(R (R (R Z4937 u27 27) u90 90) u91 91),Z7830,(R u20 Z971 20)⟩,⟨(R u104 Z2074 104),(R (R (R Z5499 u27 27) u91 91) u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6280,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z298,(R (R (R Z4330 u27 27) u91 91) u106 106),Z7148,Z298⟩,⟨(R Z1177 u88 88),(R (R Z5200 u90 90) u109 109),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2401,(R Z5643 u117 117),Z2401,Z2401⟩,⟨(R u126 Z3302 126),(R Z6508 u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4581 u106 106),Z7337,(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5308 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2619,(R Z5818 u109 109),Z2619,Z2619⟩,⟨Z3534,Z6735,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4798 u76 76) u90 90),(R Z7596 u28 28),(R u71 Z746 71)⟩,⟨Z1833,(R Z5411 u90 90),Z1833,Z1833⟩,⟨(R u126 Z2815 126),Z6022,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3776,(R Z6847 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4091 u109 109),Z7049,(R u65 Z70 65)⟩,⟨Z1046,(R (R (R Z4962 u27 27) u91 91) u117 117),Z1046,Z1046⟩,⟨(R Z2161 u46 46),(R (R Z5547 u106 106) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3106,Z6348,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4356 u27 27) u91 91) u117 117),Z7194,(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5221 u27 27) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2461,(R Z5685 u109 109),Z2461,Z2461⟩,⟨Z3352,(R Z6548 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z623,Z4670,(R Z7450 u28 28),Z623⟩,⟨(R u1 Z1678 1),(R Z5333 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2661,Z5845,Z2661,Z2661⟩,⟨Z3614,Z6761,Z3614,Z3614⟩⟩,⟨⟨Z794,(R Z4819 u76 76),(R (R Z7688 u28 28) u88 88),Z794⟩,⟨(R u104 Z1856 104),(R (R Z5432 u27 27) u91 91),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u120 120),Z6076,(R (R (R Z2875 u103 103) u117 117) u120 120),(R (R (R Z2875 u103 103) u117 117) u120 120)⟩,⟨Z3828,Z6885,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z163,Z4248,Z7076,Z163⟩,⟨Z1088,Z4989,Z1088,Z1088⟩,⟨(R u43 Z2247 43),Z5586,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6404,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4418,(R Z7227 u88 88),(R u65 Z418 65)⟩,⟨Z1484,Z5246,Z1484,Z1484⟩,⟨(R u104 Z2497 104),(R Z5727 u109 109),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3415,Z6604,Z3415,Z3415⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4738 u76 76),(R Z7514 u88 88),(R (R Z675 u30 30) u46 46)⟩,⟨Z1734,(R (R Z5359 u90 90) u117 117),Z1734,Z1734⟩,⟨(R u20 Z2681 20),(R Z5910 u88 88),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3661,Z6793,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z830 1),(R Z4848 u76 76),(R Z7721 u88 88),(R u1 Z830 1)⟩,⟨Z1894,(R (R Z5452 u27 27) u91 91),Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6136,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3873,Z6903,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3988 u76 76) u90 90),(R Z6960 u88 88),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4887 u76 76),(R Z7765 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1966 104),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2962 121),Z6232,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z269,(R Z4294 u90 90),(R Z7121 u88 88),Z269⟩,⟨(R u7 Z1141 7),Z5037,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5626 u109 109),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3243,Z6472,Z3243,Z3243⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4511,Z7287,(R (R Z488 u76 76) u106 106)⟩,⟨Z1594,(R Z5291 u109 109),Z1594,Z1594⟩,⟨Z2586,(R Z5772 u106 106),Z2586,Z2586⟩,⟨Z3503,Z6713,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z4782 u76 76),(R (R Z7578 u28 28) u88 88),(R u7 Z716 7)⟩,⟨(R Z1814 u103 103),(R (R Z5395 u90 90) u109 109),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2744,Z5994,Z2744,Z2744⟩,⟨Z3737,(R (R Z6829 u28 28) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4030 u76 76),Z7024,(R u1 Z41 1)⟩,⟨(R u20 Z977 20),(R (R Z4944 u90 90) u109 109),Z7850,(R u20 Z977 20)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R (R Z5505 u27 27) u91 91) u117 117),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u121 Z3045 121),Z6296,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4339 u27 27) u91 91) u109 109),Z7155,(R u71 Z318 71)⟩,⟨(R u56 Z1197 56),(R Z5206 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u43 Z2408 43),Z5656,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3318,(R Z6520 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z551,(R Z4586 u106 106),Z7407,Z551⟩,⟨Z1639,(R (R (R Z5314 u27 27) u90 90) u91 91),Z1639,Z1639⟩,⟨Z2634,(R (R Z5824 u109 109) u117 117),Z2634,Z2634⟩,⟨Z3568,Z6741,Z3568,Z3568⟩⟩,⟨⟨Z754,(R (R (R Z4802 u27 27) u76 76) u91 91),Z7610,Z754⟩,⟨(R Z1843 u40 40),(R (R Z5418 u27 27) u91 91),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2825,Z6030,Z2825,Z2825⟩,⟨Z3783,Z6863,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4194 u27 27) u91 91),Z7053,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z4967,Z1054,Z1054⟩,⟨(R u43 Z2198 43),(R (R Z5562 u109 109) u117 117),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3117,(R Z6358 u88 88),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4366 u27 27) u91 91),Z7202,(R u7 Z342 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5229,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5691,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3372,(R Z6563 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z631,Z4688,Z7470,Z631⟩,⟨(R u65 Z1695 65),(R (R Z5342 u90 90) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z5852,Z2665,Z2665⟩,⟨Z3618,(R Z6768 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4828 u76 76) u106 106),(R (R Z7693 u28 28) u88 88),(R Z805 u76 76)⟩,⟨(R u104 Z1861 104),(R (R Z5437 u27 27) u91 91),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u56 Z2891 56),Z6104,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3832,Z6889,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4255 u27 27) u90 90) u91 91),Z7083,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1101 u30 30),(R Z5002 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u43 Z2251 43),Z5592,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3198 126),(R Z6410 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4427,(R Z7244 u88 88),(R u65 Z427 65)⟩,⟨(R Z1495 u94 94),Z5257,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2503,Z5733,Z2503,Z2503⟩,⟨Z3433,Z6628,Z3433,Z3433⟩⟩,⟨⟨Z682,(R (R Z4743 u76 76) u109 109),(R Z7521 u88 88),Z682⟩,⟨Z1750,(R Z5366 u90 90),Z1750,Z1750⟩,⟨(R u56 (R u20 Z2685 20) 56),Z5956,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3670,Z6799,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4855 u76 76) u117 117),(R Z7732 u88 88),(R u65 Z847 65)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R Z5457 u27 27) u91 91),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6172,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,Z6911,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3882,Z6925,(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R (R Z4863 u76 76) u106 106),(R Z7739 u28 28),(R u65 Z856 65)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5463 u27 27) u91 91),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2950 121),(R Z6192 u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4264 u90 90),Z7092,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5016 u106 106),Z1121,Z1121⟩,⟨Z2257,Z5602,Z2257,Z2257⟩,⟨(R u126 Z3205 126),Z6422,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,Z4447,(R Z7253 u28 28),Z440⟩,⟨Z1555,Z5266,Z1555,Z1555⟩,⟨(R u121 Z2535 121),Z5741,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3445,Z6648,Z3445,Z3445⟩⟩,⟨⟨Z693,(R Z4750 u76 76),(R Z7529 u28 28),Z693⟩,⟨(R Z1760 u106 106),(R (R (R Z5374 u90 90) u106 106) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z5970,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3708,(R Z6807 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u76 76),Z6976,(R u65 Z30 65)⟩,⟨(R Z943 u27 27),(R Z4921 u90 90),Z7779,(R Z943 u27 27)⟩,⟨(R u7 Z1993 7),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6252 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z291,(R Z4310 u90 90),(R Z7130 u28 28),Z291⟩,⟨(R u7 Z1149 7),(R Z5053 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2318 u46 46),Z5632,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3259,(R (R Z6493 u28 28) u88 88),Z3259,Z3259⟩⟩,⟨⟨Z493,Z4548,Z7295,Z493⟩,⟨Z1603,Z5297,Z1603,Z1603⟩,⟨Z2605,(R Z5778 u106 106),Z2605,Z2605⟩,⟨Z3519,Z6719,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z7588 u28 28),(R u7 Z725 7)⟩,⟨Z1820,(R Z5401 u90 90),Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z6004,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,(R Z6839 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4059 u90 90),Z7039,(R u65 Z63 65)⟩,⟨(R u20 Z989 20),(R (R Z4952 u27 27) u91 91),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u57 Z2100 57),(R Z5517 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3092 u64 64),(R Z6312 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4346 u27 27) u91 91),Z7169,(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2437,(R Z5666 u106 106),Z2437,Z2437⟩,⟨Z3323,(R Z6529 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z561,(R Z4644 u109 109),Z7421,Z561⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R (R Z5320 u27 27) u90 90) u91 91),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2647,(R (R Z5833 u109 109) u117 117),Z2647,Z2647⟩,⟨Z3593,Z6750,Z3593,Z3593⟩⟩,⟨⟨Z777,(R (R (R Z4808 u27 27) u76 76) u91 91),Z7627,Z777⟩,⟨(R u104 Z1849 104),(R (R Z5424 u27 27) u91 91),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2837,Z6044,Z2837,Z2837⟩,⟨Z3805,Z6870,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4214 u106 106),Z7064,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),Z4977,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u43 Z2210 43),(R Z5573 u117 117),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3123,Z6372,Z3123,Z3123⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4390 u109 109),Z7213,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1459,Z5236,Z1459,Z1459⟩,⟨(R u104 Z2485 104),Z5701,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3382,Z6576,Z3382,Z3382⟩⟩,⟨⟨(R Z650 u109 109),(R Z4716 u117 117),(R Z7490 u88 88),(R Z650 u109 109)⟩,⟨(R u65 Z1704 65),(R Z5350 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2671 56),(R Z5859 u117 117),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3635,Z6780,Z3635,Z3635⟩⟩,⟨⟨(R Z810 u76 76),(R Z4837 u76 76),(R Z7708 u88 88),(R Z810 u76 76)⟩,⟨Z1871,(R (R Z5443 u27 27) u91 91),Z1871,Z1871⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6116,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3860,Z6894,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,Z6931,(R u1 Z18 1)⟩,⟨(R u20 Z877 20),(R (R Z4876 u76 76) u109 109),(R Z7748 u28 28),(R u20 Z877 20)⟩,⟨(R u104 Z1952 104),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2955 121),Z6204,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4275 u90 90) u106 106),Z7100,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5029 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2262,(R (R Z5609 u106 106) u109 109),Z2262,Z2262⟩,⟨Z3228,Z6440,Z3228,Z3228⟩⟩,⟨⟨Z453,(R Z4473 u106 106),Z7261,Z453⟩,⟨Z1577,(R Z5272 u106 106),Z1577,Z1577⟩,⟨(R u121 Z2548 121),Z5752,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3454,Z6672,Z3454,Z3454⟩⟩,⟨⟨(R Z703 u94 94),(R Z4772 u76 76),Z7544,(R Z703 u94 94)⟩,⟨(R Z1764 u106 106),(R (R (R Z5378 u90 90) u106 106) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2722,Z5978,Z2722,Z2722⟩,⟨Z3715,Z6814,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4010 u76 76) u106 106),(R Z6986 u88 88),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4931,Z7817,(R (R Z967 u84 84) u91 91)⟩,⟨(R u104 Z2067 104),(R (R (R Z5495 u27 27) u91 91) u117 117),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3018,Z6269,Z3018,Z3018⟩⟩,⟨⟨Z295,(R (R Z4316 u27 27) u91 91),(R Z7135 u28 28),Z295⟩,⟨(R u71 Z1172 71),(R Z5196 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2390 126),Z5637,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3291 126),(R Z6502 u88 88),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4566 u106 106),Z7316,(R (R Z541 u76 76) u107 107)⟩,⟨Z1614,Z5302,Z1614,Z1614⟩,⟨Z2611,(R (R Z5785 u106 106) u117 117),Z2611,Z2611⟩,⟨Z3528,Z6732,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4794 u76 76) u90 90),(R Z7593 u28 28),(R u71 Z740 71)⟩,⟨Z1827,(R Z5407 u90 90),Z1827,Z1827⟩,⟨(R u62 Z2789 62),Z6016,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3762,(R Z6844 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R Z7043 u28 28),(R u65 Z67 65)⟩,⟨Z1038,(R (R (R Z4958 u27 27) u91 91) u109 109),Z1038,Z1038⟩,⟨(R Z2157 u46 46),Z5536,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3102,Z6328,Z3102,Z3102⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z4353 u27 27) u91 91) u117 117),Z7189,(R (R u71 Z333 71) u103 103)⟩,⟨(R u121 Z1280 121),(R (R Z5217 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2452 u103 103) u107 107),(R Z5680 u109 109),(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3337,(R Z6536 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z609,Z4666,(R Z7445 u28 28),Z609⟩,⟨(R u1 Z1666 1),(R (R (R Z5325 u27 27) u90 90) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z5841,Z2656,Z2656⟩,⟨Z3609,Z6756,Z3609,Z3609⟩⟩,⟨⟨Z783,(R Z4813 u76 76),(R Z7639 u88 88),Z783⟩,⟨Z1853,(R (R Z5429 u27 27) u91 91),Z1853,Z1853⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),(R Z6060 u88 88),(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,⟨Z3825,Z6881,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4231,(R Z7072 u28 28),(R u20 Z158 20)⟩,⟨Z1079,Z4985,Z1079,Z1079⟩,⟨(R u43 Z2244 43),Z5580,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6392,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4408 u117 117),Z7220,(R u1 Z392 1)⟩,⟨(R Z1470 u30 30),Z5241,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2491 104),(R Z5712 u106 106),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3388,Z6596,Z3388,Z3388⟩⟩,⟨⟨Z654,(R Z4734 u76 76),Z7499,Z654⟩,⟨Z1724,(R (R Z5355 u90 90) u109 109),Z1724,Z1724⟩,⟨(R u56 Z2677 56),(R Z5871 u117 117),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3651,Z6786,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z825 1),(R Z4843 u76 76),(R Z7715 u88 88),(R u1 Z825 1)⟩,⟨Z1885,(R (R Z5448 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u57 Z2938 57),(R Z6130 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3864,Z6899,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u76 76),Z6939,(R u65 Z22 65)⟩,⟨Z897,(R (R Z4882 u76 76) u109 109),(R Z7753 u28 28),Z897⟩,⟨(R u104 Z1962 104),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2959 121),Z6220,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z265,(R Z4286 u90 90),(R Z7107 u88 88),Z265⟩,⟨(R u7 Z1135 7),(R Z5034 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5615 u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R Z3233 u64 64),Z6460,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z461,Z4494,Z7274,Z461⟩,⟨Z1583,(R Z5287 u109 109),Z1583,Z1583⟩,⟨Z2582,(R (R Z5766 u106 106) u109 109),Z2582,Z2582⟩,⟨Z3470,Z6704,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R Z4777 u76 76),Z7564,(R u7 Z710 7)⟩,⟨(R u43 Z1779 43),(R (R Z5391 u90 90) u109 109),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2740,(R Z5988 u88 88),Z2740,Z2740⟩,⟨Z3729,(R Z6818 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4022 u76 76),Z7003,(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z4940 u90 90),Z7831,(R u20 Z973 20)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R Z5501 u27 27) u91 91),(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R u57 Z3029 57),Z6284,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4331 u27 27) u91 91) u106 106),Z7149,(R u7 Z305 7)⟩,⟨(R u20 Z1187 20),(R Z5201 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u43 Z2402 43),Z5646,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨(R u126 Z3303 126),(R Z6509 u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z547,(R Z4582 u106 106),(R Z7355 u28 28),Z547⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5309 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2620,(R (R Z5819 u109 109) u117 117),Z2620,Z2620⟩,⟨Z3563,(R Z6737 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4799 u27 27) u76 76) u91 91),Z7605,(R u71 Z748 71)⟩,⟨Z1834,(R (R Z5413 u90 90) u117 117),Z1834,Z1834⟩,⟨(R u126 Z2816 126),Z6024,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3778,Z6857,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,Z7050,(R u65 Z71 65)⟩,⟨Z1047,(R (R Z4964 u27 27) u91 91),Z1047,Z1047⟩,⟨(R Z2162 u46 46),(R Z5549 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3107,Z6350,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4362 u27 27) u91 91),Z7198,(R u7 Z337 7)⟩,⟨(R Z1312 u28 28),Z5222,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5686 u109 109),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3353,(R Z6554 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z625,Z4671,(R Z7451 u28 28),Z625⟩,⟨(R u65 Z1689 65),(R Z5338 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z5846,Z2662,Z2662⟩,⟨Z3615,Z6762,Z3615,Z3615⟩⟩,⟨⟨Z798,(R (R Z4822 u76 76) u117 117),(R (R Z7689 u28 28) u88 88),Z798⟩,⟨(R u104 Z1857 104),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2876 u103 103) u120 120),Z6080,(R (R Z2876 u103 103) u120 120),(R (R Z2876 u103 103) u120 120)⟩,⟨Z3829,Z6886,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4250,Z7078,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),Z4990,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u43 Z2248 43),Z5587,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6406 u88 88),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4419,Z7234,(R u65 Z421 65)⟩,⟨Z1485,Z5247,Z1485,Z1485⟩,⟨(R u104 Z2498 104),(R (R Z5728 u109 109) u117 117),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3424,Z6614,Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4739 u76 76),(R Z7515 u88 88),(R (R Z677 u30 30) u46 46)⟩,⟨Z1735,(R Z5362 u90 90),Z1735,Z1735⟩,⟨(R u20 Z2682 20),Z5918,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3663,Z6794,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4849 u76 76) u106 106),(R Z7727 u88 88),(R u65 Z840 65)⟩,⟨Z1895,(R (R Z5453 u27 27) u91 91),Z1895,Z1895⟩,⟨(R u57 Z2942 57),Z6148,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3874,Z6905,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3990 u27 27) u76 76) u91 91),(R Z6961 u28 28),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z4888 u76 76),(R Z7766 u28 28),(R Z913 u84 84)⟩,⟨Z1968,(R (R (R Z5486 u27 27) u91 91) u109 109),Z1968,Z1968⟩,⟨(R u121 Z2963 121),Z6236,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,(R (R Z4299 u90 90) u117 117),(R Z7124 u88 88),Z270⟩,⟨(R u7 Z1143 7),Z5041,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5627 u109 109),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3244,Z6480,Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4523 u109 109),Z7288,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1595,Z5292,Z1595,Z1595⟩,⟨Z2589,(R Z5773 u106 106),Z2589,Z2589⟩,⟨Z3509,Z6715,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z719 7),(R Z4783 u76 76),(R Z7581 u88 88),(R u7 Z719 7)⟩,⟨(R Z1815 u107 107),(R (R Z5396 u90 90) u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2772,Z5996,Z2772,Z2772⟩,⟨Z3738,(R Z6832 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4042 u76 76),Z7025,(R u1 Z42 1)⟩,⟨(R u20 Z980 20),(R Z4946 u90 90),Z7851,(R u20 Z980 20)⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R Z5508 u27 27) u91 91),(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨(R u121 Z3046 121),Z6300,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4340 u27 27) u91 91) u109 109),Z7156,(R u71 Z319 71)⟩,⟨(R u20 Z1199 20),(R Z5207 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u43 Z2413 43),Z5657,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3319,(R Z6522 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z553,(R Z4627 u109 109),Z7409,Z553⟩,⟨Z1642,(R (R (R Z5315 u27 27) u90 90) u91 91),Z1642,Z1642⟩,⟨Z2640,(R Z5827 u109 109),Z2640,Z2640⟩,⟨Z3569,Z6744,Z3569,Z3569⟩⟩,⟨⟨Z758,(R (R (R (R Z4803 u27 27) u76 76) u91 91) u106 106),Z7614,Z758⟩,⟨(R Z1844 u40 40),(R (R Z5419 u27 27) u91 91),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u56 Z2826 56),Z6031,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3786,Z6865,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4195 u27 27) u91 91),Z7055,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,Z4968,Z1060,Z1060⟩,⟨(R u43 Z2202 43),(R Z5565 u109 109),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3118,(R Z6360 u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z361 71),Z4372,Z7203,(R u71 Z361 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5231 u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5692,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3373,(R Z6564 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z637,Z4691,Z7472,Z637⟩,⟨(R u65 Z1698 65),(R (R Z5344 u90 90) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z5853 u117 117),Z2666,Z2666⟩,⟨Z3619,(R Z6769 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4830 u76 76) u109 109),(R (R Z7694 u28 28) u88 88),(R Z806 u76 76)⟩,⟨(R u104 Z1862 104),(R (R Z5438 u27 27) u91 91),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6107,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3833,(R Z6890 u88 88),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4256 u27 27) u90 90) u91 91),(R Z7084 u88 88),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1102 u30 30),(R Z5004 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u43 Z2252 43),(R Z5594 u117 117),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3200 126),(R Z6411 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4430 u106 106),(R Z7245 u88 88),(R u65 Z428 65)⟩,⟨(R Z1496 u94 94),(R Z5258 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2507,(R Z5734 u117 117),Z2507,Z2507⟩,⟨Z3434,Z6632,Z3434,Z3434⟩⟩,⟨⟨Z683,(R Z4745 u76 76),(R Z7522 u28 28),Z683⟩,⟨Z1751,(R Z5368 u90 90),Z1751,Z1751⟩,⟨Z2694,Z5960,Z2694,Z2694⟩,⟨Z3671,Z6802,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z849 65),(R Z4858 u76 76),(R Z7733 u28 28),(R u65 Z849 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5458 u27 27) u91 91),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z6176,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3878,Z6919,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35146 ok35146)
