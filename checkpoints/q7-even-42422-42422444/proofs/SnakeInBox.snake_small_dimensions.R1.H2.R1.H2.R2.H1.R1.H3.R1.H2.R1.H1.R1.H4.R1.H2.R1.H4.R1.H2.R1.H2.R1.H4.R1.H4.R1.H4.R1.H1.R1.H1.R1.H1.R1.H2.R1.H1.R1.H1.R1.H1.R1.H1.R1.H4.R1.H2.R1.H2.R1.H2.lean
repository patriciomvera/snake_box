import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34394 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 8265096193911231774748) (lf 125355869642914) (lf 125355869642914)) (node (lf 113813212455107) (lf 15301640282) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 127550328864776) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 954857684640038923) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 8486511174787770613804) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 1130493675819008012) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1040503) (lf 6493992585651732906004) (lf 1040503) (lf 1040503))) (node (node (lf 117108257235091) (lf 15301640203) (lf 117108257235091) (lf 117108257235091)) (node (lf 1414197357364863018) (lf 7822338327135587500096) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 52232909905995) (lf 1130534359494672422) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 909811793030365210) (lf 3178761) (lf 3178761))) (node (node (lf 103364630364308) (lf 954846692342661144) (lf 103364630364308) (lf 103364630364308)) (node (lf 1613893) (lf 109959619362888) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 882786895388639240) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 7674728336952530599984) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 2617548809) (lf 1026906485403975708) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939107644646129676) (lf 126458870415456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 8559955859918876213260) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 954868679756480519) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 7379562422871689527354) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 1130534358286712852) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 8560081965106489327636) (lf 2056315) (lf 2056315))) (node (node (lf 10671562903) (lf 136348771008632) (lf 10671562903) (lf 10671562903)) (node (lf 12953559213) (lf 1116998268757950528) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 1130531061630828592) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 855785095276511268) (lf 3195157) (lf 3195157))) (node (node (lf 12819095707) (lf 1116976278525526040) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 112158642487372) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003056068993060733092) (lf 84668301131784) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342667) (lf 111063023157322) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 9150449846254446313516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 15435907174) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 8781343810401557757964) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 401425) (lf 13690830855) (lf 401425) (lf 401425)) (node (lf 4362477585) (lf 918836584605384762) (lf 4362477585) (lf 4362477585)) (node (lf 134154714497220) (lf 138001058578458) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007277) (lf 792716003695263766) (lf 2007277) (lf 2007277))) (node (node (lf 101165338640532) (lf 8486276976612030644248) (lf 101165338640532) (lf 101165338640532)) (node (lf 864796144299262110) (lf 1116998269160849472) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 1130531062973005892) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 855785095410728998) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207314882584) (lf 837755298638151708) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 1892553) (lf 1117004866230616140) (lf 1892553) (lf 1892553)) (node (lf 16040911075) (lf 1071947978161569800) (lf 16040911075) (lf 16040911075)) (node (lf 3473749) (lf 1044939574134636606) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1155211) (lf 864776894657298443) (lf 1155211) (lf 1155211)) (node (lf 59926672416805) (lf 918828890439909420) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 134701985955848) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 1044912086343942156) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 737287) (lf 12013707411) (lf 12013707411)) (node (lf 20669825044) (lf 1008908579568877626) (lf 20669825044) (lf 20669825044)) (node (lf 66526426865689) (lf 1130525563267301412) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 828755800259641370) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 900803494398197784) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027620231151792) (lf 13422510152) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7181475939) (lf 1130534363923857512) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 8781695105466144456742) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 9150449837458353291292) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 9150611997831264501844) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 127555697704968) (lf 128108608659657) (lf 128108608659657)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3539307) (lf 548871) (lf 548871)) (node (lf 125355869642884) (lf 9150539909450900865052) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263322349706) (lf 868442) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288176133265261412394) (lf 5682263784414951669772) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046280383705464964) (lf 11543085063) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 1008900882987483180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 1130507969470382092) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 8781388850795878055956) (lf 2023655) (lf 2023655))) (node (node (lf 117108257235077) (lf 15436177510) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 8486421113790339317824) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961290) (lf 1130514568553513002) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 6494001601647080685604) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 83569997987864) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 954875277229064268) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422340206628) (lf 1071938082556772360) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3408193) (lf 936845485422542896) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 7046750217) (lf 136349911810076) (lf 7046750217) (lf 7046750217)) (node (lf 114912724082829) (lf 123153758896224) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 675616915825278988) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 12885426187) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 8412580091001303466042) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 1130496975025029142) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007675) (lf 7453367392674450538516) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 8264843990133075312664) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 138002266783818) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 1044936279626416164) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 7084324429206577840156) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 123158993305676) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 101166075904008) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 1044949475108126800) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649251) (lf 900814489514475564) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 1032298) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 747674509863337996) (lf 1007715) (lf 1007715))) (node (node (lf 14026940557) (lf 112159515197516) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 8265096210403906191418) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1827027) (lf 137999044771866) (lf 1827027) (lf 1827027)) (node (lf 69826975227999) (lf 101165136805910) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1269787) (lf 7379535382582227583000) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 8412634141893413404744) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338129) (lf 1130525565817438282) (lf 6510338129) (lf 6510338129)) (node (lf 3408169) (lf 101166210547750) (lf 3408169) (lf 3408169))) (node (node (lf 1335331) (lf 102265050841116) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 14227816532) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 855780690384781320) (lf 1908841) (lf 1908841)) (node (lf 3211609) (lf 936856480538820676) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155085) (lf 85771235835932) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 954857686116761644) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 138001863180296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 6272568606372032331796) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 136347495645195) (lf 14161207443) (lf 14161207443)) (node (lf 170432221659174) (lf 1035930175990972474) (lf 170432221659174) (lf 170432221659174)) (node (lf 66526426767385) (lf 1130496976098770982) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 855785094605422618) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 109961363914776) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 123158724870216) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 747674506507681800) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 101166478983210) (lf 3473717) (lf 3473717))) (node (node (lf 303139) (lf 900805693421453340) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 14227947604) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 1044939574134423560) (lf 136355080093924) (lf 136355080093924)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 843815) (lf 85769021243420) (lf 843815) (lf 843815)) (node (lf 59928820162635) (lf 1032282) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742821) (lf 6493920523659648335884) (lf 7315742821) (lf 7315742821))) (node (node (lf 385041) (lf 94566456066059) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1026915281496997932) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 1130485979774369812) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161176) (lf 7010510426915794632724) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 954848893111279762) (lf 1138794) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9224227824150620029098) (lf 8412670166292385923136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825607806998102042) (lf 1130531061228175402) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 747687704002871332) (lf 3260685) (lf 3260685))) (node (node (lf 778271) (lf 1008889886529028120) (lf 778271) (lf 778271)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425541) (lf 82469277843464) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 7046832137) (lf 837764095804915756) (lf 7046832137) (lf 7046832137)) (node (lf 130306155323533) (lf 126459138850916) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 6493947545257412608012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837191354318986) (lf 954873077803057163) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040452267) (lf 9150449853951027707962) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1130514567211335702) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 909808494495481876) (lf 893021) (lf 893021))) (node (node (lf 5972893719) (lf 9150287705672744402968) (lf 5972893719) (lf 5972893719)) (node (lf 8523358271) (lf 125357211287616) (lf 8523358271) (lf 8523358271)) (node (lf 69825364451359) (lf 1130511271360757822) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162395) (lf 8560226089090658467876) (lf 3162395) (lf 3162395))) (node (node (lf 4362313753) (lf 8264916049926136627228) (lf 4362313753) (lf 4362313753)) (node (lf 8412670172896167502018) (lf 125358016593996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012188368934) (lf 1071946878649925640) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3244369) (lf 1044957171689521246) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 837753102903230488) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 9150485875051465343020) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966989007) (lf 137998641561608) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 8560081960708442816524) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 14227767307) (lf 1543675923) (lf 1543675923)) (node (lf 105564995960976) (lf 954865384040333370) (lf 105564995960976) (lf 105564995960976)) (node (lf 16577716375) (lf 1130496975964553252) (lf 16577716375) (lf 16577716375)) (node (lf 14093884496544902529118) (lf 1044917583902081046) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738707987) (lf 837753100688637976) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028272) (lf 954873078205808712) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 1103509466014089296) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 8560145025396877279270) (lf 3195179) (lf 3195179))) (node (node (lf 6644129827) (lf 7527136358968959959068) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745221) (lf 8486511196778003169364) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 1044931877552914440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 1044942872669519940) (lf 3359067) (lf 3359067)))) (node (node (node (lf 81000833945388945089052676) (lf 85771235967004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 1008900880974168108) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632368042000) (lf 138003608223752) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2040053) (lf 6125012668180596998164) (lf 2040053) (lf 2040053))) (node (node (lf 1946329107) (lf 123154631311456) (lf 1946329107) (lf 1946329107)) (node (lf 12886417560) (lf 1116994970223198266) (lf 12886417560) (lf 12886417560)) (node (lf 12691900403601361141784) (lf 138001058676774) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3318163) (lf 101165405241370) (lf 3318163) (lf 3318163))) (node (node (lf 1946329101) (lf 8412634115505134338072) (lf 1946329101) (lf 1946329101)) (node (lf 13624713411) (lf 125357748158536) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1044912086343319560) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 936849889374634032) (lf 3408183) (lf 3408183))) (node (node (lf 6778363941) (lf 918820091930968092) (lf 6778363941) (lf 6778363941)) (node (lf 58829040083011) (lf 14228111444) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030211084387) (lf 999906875724562440) (lf 61030211084387) (lf 61030211084387)) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 15436406946) (lf 123155772080156) (lf 15436406946) (lf 15436406946)) (node (lf 59928551710733) (lf 125359358771296) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 7453151215494289850380) (lf 7315693613) (lf 7315693613))) (node (node (lf 647215) (lf 102263910383674) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 94566456573996) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 1130507970007253012) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1153058410315284712) (lf 8560036929110215540756) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237015) (lf 16643981323) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 954868682575216704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869853) (lf 1130514568956166192) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 7674638258362913259556) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 125354526933016) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 1026932871938129996) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 101165404733448) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 936856486981271620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 864785692495446060) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 125352782151780) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040902862) (lf 7453178237092054122508) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473613) (lf 112159514902604) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8265042167208377647162) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1130493676758532122) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056381) (lf 828747003898052630) (lf 2056381) (lf 2056381))) (node (node (lf 48929945329673) (lf 7822194189957278826520) (lf 48929945329673) (lf 48929945329673)) (node (lf 8523341855) (lf 12885770304) (lf 8523341855) (lf 8523341855)) (node (lf 12913288357382577569822) (lf 1130525565012131902) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391773) (lf 828759099599880230) (lf 3391773) (lf 3391773))) (node (node (lf 6510092313) (lf 7084387479601361141788) (lf 6510092313) (lf 6510092313)) (node (lf 8412670172895966150788) (lf 1117004865827848268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 882796790993436680) (lf 16040927463) (lf 16040927463)) (node (lf 3342675) (lf 909831584239665214) (lf 3342675) (lf 3342675)))) (node (node (node (lf 106507) (lf 83572212711448) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8412634126500250615852) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 137999715434504) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1044936278015803404) (lf 2007219) (lf 2007219))) (node (node (lf 5570224147) (lf 125351037190155) (lf 5570224147) (lf 5570224147)) (node (lf 102266595197074) (lf 102263037837370) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769429) (lf 138001058660388) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 738675007189975066) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 864774697379168280) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744817) (lf 116561655005256) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668560) (lf 138004682096728) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326251) (lf 8560226090190170095654) (lf 3326251) (lf 3326251))) (node (node (lf 15235063971) (lf 8412580074508629049372) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1008922873220038740) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032805) (lf 111063023042568) (lf 8121032805) (lf 8121032805)) (node (lf 3490139) (lf 8781650089261079969866) (lf 3490139) (lf 3490139)))) (node (node (node (lf 112710479126669) (lf 85770362912779) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 11543461932) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556937) (lf 1103463281961631756) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523817079) (lf 7453178241490100633620) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704491029) (lf 1117015860944044043) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261784) (lf 1116994970625966138) (lf 136352328261784) (lf 136352328261784)) (node (lf 52233044189211) (lf 1130517866820010022) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 8412670144302153367576) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 9150620998433449492552) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 747678904554258440) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 1071957878195994672) (lf 3359035) (lf 3359035))) (node (node (lf 6778363941) (lf 112160655638556) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 15033172058) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930565173291) (lf 1044946171204288520) (lf 59930565173291) (lf 59930565173291)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 8412670146501176623132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 1117018059967332442) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 58830516477995) (lf 1044957166320730120) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552966797) (lf 1008900883859898412) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 1008900881645305900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8265082710607389065360) (lf 1130494775330652172) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974951) (lf 7010501419716539875348) (lf 974951) (lf 974951))) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414197357364863002) (lf 918839883140268096) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 52232909905947) (lf 1130500274902138922) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 8560226083593100328986) (lf 3211529) (lf 3211529))) (node (node (lf 103364630364300) (lf 1008889885857890328) (lf 103364630364300) (lf 103364630364300)) (node (lf 46734412128323) (lf 136352864600136) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731139018789) (lf 936830091722391560) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 882802289893998640) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 7046750245) (lf 126454307012636) (lf 7046750245) (lf 7046750245)) (node (lf 100344827939109294114897932) (lf 9150621011627589025888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 954868679756480523) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 7527136375461634375738) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 1130488178931875862) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 936849887495585812) (lf 1040507) (lf 1040507))) (node (node (lf 10671546515) (lf 6862891440528599253016) (lf 10671546515) (lf 10671546515)) (node (lf 12953559197) (lf 105561572720704) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 1130534360165761072) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 936849888569327652) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 83571340296216) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 8412724216084984234060) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 1044919782924828680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375437) (lf 1071967774337515594) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 864785694911365164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 136354877866086) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 738667310608580620) (lf 1007735) (lf 1007735))) (node (node (lf 663569) (lf 13690830859) (lf 663569) (lf 663569)) (node (lf 11215908654132681342992) (lf 918836585679126586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134154714497172) (lf 1130507970409906202) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007229) (lf 855785094336987158) (lf 2007229) (lf 2007229))) (node (node (lf 101165338640532) (lf 774702705905336344) (lf 101165338640532) (lf 101165338640532)) (node (lf 105565935583406) (lf 7822338331533634011208) (lf 105565935583406) (lf 105565935583406)) (node (lf 6510338141) (lf 1130534361507938372) (lf 6510338141) (lf 6510338141)) (node (lf 3244321) (lf 882806693175001126) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207314882576) (lf 8264979100320919928860) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1892547) (lf 1008922871206723668) (lf 1892547) (lf 1892547)) (node (lf 16577847527) (lf 101166478606344) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 8781695118660283990078) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1269899) (lf 864776899690758172) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 954857685043019820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750395977) (lf 138000520839176) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 1071933684510818316) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 737291) (lf 14161191059) (lf 14161191059)) (node (lf 4228177943) (lf 125356808634426) (lf 4228177943) (lf 4228177943)) (node (lf 66526963769417) (lf 1103509463061299236) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 7010528444612839030810) (lf 3195139) (lf 3195139))) (node (node (lf 837756402579759242) (lf 8265042148516679974936) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1153027620096901296) (lf 1117002666804461640) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778806339) (lf 666609712007053320) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 828759099868315690) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 864776898818342940) (lf 15235113123) (lf 15235113123)) (node (lf 15638077641) (lf 1026937271729553492) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 130854232637448) (lf 136904835915977) (lf 136904835915977)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 954848891365916700) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 136347495776346) (lf 1679437) (lf 1679437)) (node (lf 109412288167125515646877738) (lf 6051198665889813790732) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046286980976582794) (lf 11543085067) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 1026915280154820652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 1130514566540247052) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2039929) (lf 6272640663966070390804) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 1117019160754192486) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 112163071557696) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 1130517867088445482) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 828753601907441700) (lf 3178765) (lf 3178765))) (node (node (lf 253979) (lf 10201284632) (lf 253979) (lf 253979)) (node (lf 55531042086981) (lf 8265096220299510841420) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134550210374361710628) (lf 693636807732150280) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440961) (lf 1044931877553242160) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 3288637449) (lf 10470015004) (lf 3288637449) (lf 3288637449)) (node (lf 112713566560397) (lf 136354475212896) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 6051225687487578062860) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433759) (lf 12886040640) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8486367067296275890234) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1130500273559961622) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 7674728321559367811092) (lf 2056379) (lf 2056379))) (node (node (lf 13745439023113) (lf 8412417942723020161048) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592315) (lf 1008911878103760960) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701903) (lf 138002669437008) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 855774095059959844) (lf 3227927) (lf 3227927))) (node (node (lf 999903581552459926) (lf 7527046286976412385308) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 9150593979034708475980) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012188368994) (lf 936838887815544840) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3539277) (lf 1071971072872398928) (lf 3539277) (lf 3539277)))) (node (node (node (lf 882795696851353733) (lf 3539327) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 6862972516324592599178) (lf 8265042159511796252716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 136347898544234) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 8560036924712169029644) (lf 1007699) (lf 1007699))) (node (node (lf 14027202705) (lf 1008922874092453972) (lf 14027202705) (lf 14027202705)) (node (lf 105564995961004) (lf 8412670162993851039802) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728663) (lf 1130525562596212762) (lf 1728663) (lf 1728663)) (node (lf 69826975227967) (lf 855766398478565398) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50029725442067) (lf 7527109335172172431384) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015844126878) (lf 918844282260521032) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510321753) (lf 1130531063375659082) (lf 6510321753) (lf 6510321753)) (node (lf 3457321) (lf 999900283486847014) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 9150422815860589019164) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 1117009263874228308) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 882802288551657480) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227993) (lf 8191291225207982391364) (lf 3227993) (lf 3227993)))) (node (node (node (lf 42334217707533) (lf 1008892087766876188) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511147) (lf 116559775957036) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 138002265882632) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 7010438369321756573716) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 136348770959450) (lf 12013756563) (lf 12013756563)) (node (lf 170432221659158) (lf 126456320278586) (lf 170432221659158) (lf 170432221659158)) (node (lf 12691900407449987481672) (lf 1103478676869480486) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260675) (lf 882806692369694746) (lf 3260675) (lf 3260675))) (node (node (lf 1946378261) (lf 900803496814116888) (lf 1946378261) (lf 1946378261)) (node (lf 5570650179) (lf 9150593976835685220424) (lf 5570650179) (lf 5570650179)) (node (lf 6913024035) (lf 792710503452475400) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 855777393594843178) (lf 3506485) (lf 3506485))) (node (node (lf 3020202019) (lf 8265042150715703230492) (lf 3020202019) (lf 3020202019)) (node (lf 50033081294923) (lf 1117009263874359380) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108541542600) (lf 909834881834975240) (lf 128108541542600) (lf 128108541542600)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 10469720092) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921869) (lf 136347898544218) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 828743704692031500) (lf 7315742797) (lf 7315742797))) (node (node (lf 253963) (lf 864793387331960843) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 1130488178797658132) (lf 5704933395) (lf 5704933395)) (node (lf 206716307046488) (lf 7231871355800711905300) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 954846693886673028) (lf 136348770959466) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 8486457142587358347328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321755) (lf 1130534359763107882) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 8560036937906308562980) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 123155503644696) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 9150539935839179931724) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497681061) (lf 738675003700232200) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195205) (lf 104465953390654) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 1333122667527847972) (lf 102266124582956) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 130305886822541) (lf 1035953267077333092) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 828747003226963980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187857) (lf 1008916274136809483) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 864793391492759610) (lf 12819226791) (lf 12819226791)) (node (lf 51132995510293) (lf 137998776336406) (lf 51132995510293) (lf 51132995510293)) (node (lf 208915397443676) (lf 936830092259754004) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 48929945346057) (lf 702645113209454616) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341791) (lf 1026926276613275712) (lf 4228341791) (lf 4228341791)) (node (lf 12913153249393756454942) (lf 1130514569895690302) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 1044925280483475492) (lf 3195163) (lf 3195163))) (node (node (lf 6509797401) (lf 8412490002516081475612) (lf 6509797401) (lf 6509797401)) (node (lf 7822338331541218279556) (lf 9150611993433217990732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219110) (lf 792724797103849480) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260753) (lf 1071984267011932264) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4899151881) (lf 954846693215076376) (lf 4899151881) (lf 4899151881)) (node (lf 837765199679471754) (lf 900814491930394668) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040730831) (lf 137998775795720) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 855785093665898508) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 116556688949259) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944592) (lf 1008908577555562554) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023575) (lf 1103478676735262756) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902529086) (lf 6125057707475405668378) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85231410240267290920763402) (lf 102264782405656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421873) (lf 8265096218100487585864) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589668560) (lf 1130534362313244752) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244331) (lf 7674728331454972461094) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 7822284264148849655836) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 1008922871877861460) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032807) (lf 1071953475719790600) (lf 8121032807) (lf 8121032807)) (node (lf 3391835) (lf 8560289157077627813956) (lf 3391835) (lf 3391835)))) (node (node (node (lf 81000834017446539126980612) (lf 10469212171) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 1026915279752085548) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858317001) (lf 134705744510984) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007269) (lf 6272586620770541846548) (lf 2007269) (lf 2007269))) (node (node (lf 5704425491) (lf 15033171979) (lf 5704425491) (lf 5704425491)) (node (lf 16644571321) (lf 102263037968442) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449987383320) (lf 1130507971215212582) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326211) (lf 1044936278955327514) (lf 3326211) (lf 3326211))) (node (node (lf 6241361941) (lf 8486421091800106762264) (lf 6241361941) (lf 6241361941)) (node (lf 14161584323) (lf 9150611991234194735176) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 675621309442588680) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 101166881636400) (lf 3424567) (lf 3424567))) (node (node (lf 303109) (lf 8265060165114212745244) (lf 303109) (lf 303109)) (node (lf 58829979623499) (lf 1117009264277127252) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 1044942872669356040) (lf 61030211084363) (lf 61030211084363)) (lf 3457381)))) (node (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 15436464295) (lf 8486529180390187106332) (lf 15436464295) (lf 15436464295)) (node (lf 44535388872717) (lf 9150612004428334268512) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 7674512144379207122956) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 12482723851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 136350985551916) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 1130514567077117972) (lf 1745107) (lf 1745107)) (node (lf 1153058410315284664) (lf 8781397857995132813332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2080579607) (lf 16644137080) (lf 2080579607) (lf 2080579607)) (node (lf 12953559227) (lf 1008911876090445888) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 1130517867491098672) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 792723700276658212) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 1026904286380720152) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 112157300310092) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 882790193923571720) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 107764488273988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 8412580083304722071596) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 136354743648356) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040902830) (lf 7674539165976971395084) (lf 16040902830) (lf 16040902830))) (node (node (lf 5435957261) (lf 1026932871938015239) (lf 5435957261) (lf 5435957261)) (node (lf 4362477615) (lf 109963645616186) (lf 4362477615) (lf 4362477615)) (node (lf 12544200348022960848916) (lf 1130494776270176282) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2105589) (lf 693636811892932630) (lf 2105589) (lf 2105589))) (node (node (lf 5972893705) (lf 774702704831594520) (lf 5972893705) (lf 5972893705)) (node (lf 96114251527134608856825886) (lf 105561572851776) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321423) (lf 1130531062570352702) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 7010555472807673069606) (lf 3490077) (lf 3490077))) (node (node (lf 6510092305) (lf 7379535384781250838556) (lf 6510092305) (lf 6510092305)) (node (lf 8412670172896167501956) (lf 112158642618444) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777063) (lf 936839987327189000) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 936853182003937342) (lf 3375445) (lf 3375445)))) (node (node (node (lf 221195) (lf 10200743947) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 918828889097732140) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827023) (lf 134701314785288) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 855760900920426508) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 125353654517850) (lf 5570256915) (lf 5570256915)) (node (lf 2523172) (lf 8412724206189379584058) (lf 2523172) (lf 2523172)) (node (lf 53332287332377) (lf 1130507971080994852) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018049) (lf 828753601236353050) (lf 17249018049) (lf 17249018049))) (node (node (lf 102815008792731) (lf 105563317338136) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557171377) (lf 9150539933640156676168) (lf 106115557171377) (lf 106115557171377)) (node (lf 17181712592) (lf 1130531064717836382) (lf 17181712592) (lf 17181712592)) (node (lf 3457325) (lf 8781587019075087368230) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 8486367050803601473564) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 8486529211176512684116) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258185) (lf 114361557975048) (lf 7047258185) (lf 7047258185)) (node (lf 3539291) (lf 1044949469739286608) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112711552868493) (lf 85771236130844) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 1116987273641672748) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724066449) (lf 1130484879725854732) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 7674539170375017906196) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704425477) (lf 123153758814219) (lf 5704425477) (lf 5704425477)) (node (lf 136352328261784) (lf 900825484630753344) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398278219) (lf 137999850078246) (lf 51133398278219) (lf 51133398278219)) (node (lf 3514795) (lf 8781505947684724785178) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186389) (lf 8486457120597125791768) (lf 103914386186389) (lf 103914386186389)) (node (lf 1859779) (lf 1035937873914544200) (lf 1859779) (lf 1859779)) (node (lf 1035953273856082082) (lf 792714901499052040) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391803) (lf 7453340386469849055280) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 9150503880653881835548) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 1117015860944044122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564976683) (lf 114355115524104) (lf 59930564976683) (lf 59930564976683)) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 954848890023739420) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 15435874394) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609034) (lf 1071984262045827080) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 6346382602072256233604) (lf 94565113888775) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 123156845821996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 1130496974353940492) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130791) (lf 7674584206371291693076) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657349) (lf 1117018061242564708) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957843482) (lf 8265060184905422045248) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 138001058709546) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 1044919782925336602) (lf 3227913) (lf 3227913))) (node (node (lf 846763051944411276) (lf 1026904284635807768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 13422805064) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162274341) (lf 81369766199304) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 8560172052492199690288) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 3288653833) (lf 10469851164) (lf 3288653833) (lf 3288653833)) (node (lf 114912724082885) (lf 15033253984) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307430383788) (lf 5682272791614206427148) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1302667) (lf 105559156588555) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 7822284280641524072506) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 101165002588180) (lf 1007723) (lf 1007723))) (node (node (lf 86871620378770) (lf 7379400274593406222360) (lf 86871620378770) (lf 86871620378770)) (node (lf 12684992669) (lf 8412724209487914467392) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 134702926594110) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 101166076330020) (lf 3277077) (lf 3277077))) (node (node (lf 12819095703) (lf 136349643374616) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 8486511192379956658252) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 747687700647411720) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 114361558040656) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 7527172396562072010796) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 15436071014) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 6494001588452941152268) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 13691347020) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 112162668904506) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098995421161226388) (lf 1130514567479771162) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1941693) (lf 909828289865531414) (lf 1941693) (lf 1941693))) (node (node (lf 12349284502) (lf 94568200896536) (lf 12349284502) (lf 12349284502)) (node (lf 105565935583390) (lf 918844281186779208) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690018385) (lf 1130517869235929162) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 909828290939273254) (lf 3277089) (lf 3277089))) (node (node (lf 10625756967207314849808) (lf 8412553052910864777244) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1892559) (lf 1026937269984641108) (lf 1892559) (lf 1892559)) (node (lf 16040911015) (lf 93464394285064) (lf 16040911015) (lf 16040911015)) (node (lf 3539285) (lf 7674755369545411149892) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1400971) (lf 954848888546885643) (lf 1400971) (lf 1400971)) (node (lf 11068532857727317475340) (lf 8265096202707324796972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388905489) (lf 16845832200) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056403) (lf 5682272796012252938260) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1138778) (lf 10403111059) (lf 10403111059)) (node (lf 7986470951) (lf 9150611983537613340730) (lf 7986470951) (lf 7986470951)) (node (lf 53332287234073) (lf 1044925281758674980) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 7010555466210603302938) (lf 3219847) (lf 3219847))) (node (node (lf 837755303000948874) (lf 8412616101106624823320) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1597507) (lf 8412724213885960978504) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 693631310173929480) (lf 6778806307) (lf 6778806307)) (node (lf 3391797) (lf 792726998811541546) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 7527172387765978988572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035269) (lf 126458065109076) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 936853181466918920) (lf 136904835899593) (lf 136904835899593)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 319523) (lf 1008892084881145884) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 8456585306) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176132714901618730) (lf 6124985642184786214924) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 7527046286980775231620) (lf 11543863340) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 125355869110316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1130525561656688652) (lf 1728595) (lf 1728595)) (node (lf 1693419988264484952) (lf 6494001592850987663380) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 702645114753925252) (lf 868359) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015911211163) (lf 954868680159297600) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357895706) (lf 138000118513706) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 7453232293481722200100) (lf 3195149) (lf 3195149))) (node (node (lf 253975) (lf 83571340165144) (lf 253975) (lf 253975)) (node (lf 55531042021381) (lf 8412670172889455689804) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134568224772871192612) (lf 738672804676943880) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506497) (lf 8781695110963702595632) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 7046832165) (lf 1116978477951549468) (lf 7046832165) (lf 7046832165)) (node (lf 130306155323589) (lf 15033417824) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 6125012663782550487052) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695903) (lf 1116998270033264704) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 864793390150582330) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 138001058545686) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007725) (lf 882786896731209748) (lf 1007725) (lf 1007725))) (node (node (lf 48929945346069) (lf 8486204919017992585240) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956091) (lf 8486529200181396406336) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 138003608961118) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 8560172045895129923620) (lf 3277079) (lf 3277079))) (node (node (lf 4362330141) (lf 7822194192156302082076) (lf 4362330141) (lf 4362330141)) (node (lf 125907840311429) (lf 1008918475173527628) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 90165859352584) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 127555697705048) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 9329000455) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 900814490588217388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 16644030584) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 765688908372852748) (lf 811091) (lf 811091))) (node (node (lf 114361021636748) (lf 1026937269984591883) (lf 114361021636748) (lf 114361021636748)) (node (lf 97318457409680) (lf 954865382698156090) (lf 97318457409680) (lf 97318457409680)) (node (lf 2023647) (lf 1130534358689366042) (lf 2023647) (lf 2023647)) (node (lf 69826975096895) (lf 8560172038198548529174) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 50031738724379) (lf 7822257240352062128152) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 112163608428616) (lf 1581121) (lf 1581121)) (node (lf 6510288977) (lf 1130534361910591562) (lf 6510288977) (lf 6510288977)) (node (lf 3522857) (lf 1044936279760633894) (lf 3522857) (lf 3522857))) (node (node (lf 6644080675) (lf 837755301054070812) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874309) (lf 116556688998484) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 936845484885409800) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277145) (lf 8560226106682844512324) (lf 3277145) (lf 3277145)))) (node (node (node (lf 42334217805837) (lf 1026906486276390940) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 9150539918246993887276) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 138002668584968) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 675621313871790100) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 8456454155) (lf 14161240211) (lf 14161240211)) (node (lf 170432221462550) (lf 1035930177333149754) (lf 170432221462550) (lf 170432221462550)) (node (lf 12691792317210304249880) (lf 1130500274633703462) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3285391) (lf 909828290133966874) (lf 3285391) (lf 3285391))) (node (node (lf 1946378253) (lf 7822338305145354944536) (lf 1946378253) (lf 1946378253)) (node (lf 6644392003) (lf 1008916276150272072) (lf 6644392003) (lf 6644392003)) (node (lf 7181459523) (lf 909804095508938760) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 1044928579018358826) (lf 3522869) (lf 3522869))) (node (node (lf 6778298403) (lf 109961632350236) (lf 6778298403) (lf 6778298403)) (node (lf 58829174317131) (lf 116556689129556) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080093896) (lf 936856480001851400) (lf 136355080093896) (lf 136355080093896)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 11678310562) (lf 1116978477548650524) (lf 11678310562) (lf 11678310562)) (node (lf 59928551710789) (lf 8486529217773582450784) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742765) (lf 7010429357724455305228) (lf 7315742765) (lf 7315742765))) (node (node (lf 647175) (lf 102260621656075) (lf 647175) (lf 647175)) (node (lf 4228259887) (lf 11543593004) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 1130494775867523092) (lf 6107586627) (lf 6107586627)) (node (lf 141303956300009) (lf 7674593213570546450452) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 954848892909928580) (lf 9329164394) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 954868681233039424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 138001058758704) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 8781397866791225835556) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 8486529178191163850776) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 954875279644983372) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132933) (lf 747682203089190920) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227973) (lf 1071961177267748926) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 1333122666856742920) (lf 837764097147093036) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1062963875027697860) (lf 15301689444) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503584176538449985582) (lf 7010456379322219577356) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1140957193) (lf 13422911560) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 7822320309438543102010) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429731908) (lf 1130525562327777302) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2105595) (lf 999880487445659668) (lf 2105595) (lf 2105595))) (node (node (lf 1677893641) (lf 7084324427007554584600) (lf 1677893641) (lf 1677893641)) (node (lf 8523341883) (lf 126456722931776) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664121374) (lf 1130517868430622782) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 8781695104366632828964) (lf 3244315) (lf 3244315))) (node (node (lf 6510092317) (lf 774704904928591900) (lf 6510092317) (lf 6510092317)) (node (lf 8412634141899923931268) (lf 126457528238156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257891) (lf 101166210138120) (lf 15638257891) (lf 15638257891)) (node (lf 3342673) (lf 7674728344649111994430) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 83572212580376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 137999044263944) (lf 1695947) (lf 1695947)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 116557561708628) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 102261695660090) (lf 12550824099) (lf 12550824099)) (node (lf 135254830104726) (lf 1130500274499485732) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544902398014) (lf 6272631660065350516762) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590831888008332066826) (lf 837753102030815256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 8412670170690432434248) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101313232) (lf 138003608223832) (lf 15101313232) (lf 15101313232)) (node (lf 3260715) (lf 882796792335859750) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 864776896402423836) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274569) (lf 104465953177608) (lf 7047274569) (lf 7047274569)) (node (lf 3440987) (lf 8560226109981379395658) (lf 3440987) (lf 3440987)))) (node (node (node (lf 86321394720901) (lf 10470121500) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511141) (lf 1035922479141044268) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573325) (lf 138004279394312) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007253) (lf 7010456383720266088468) (lf 2007253) (lf 2007253))) (node (node (lf 1946361877) (lf 15033524320) (lf 1946361877) (lf 1946361877)) (node (lf 136352328261784) (lf 136351925076026) (lf 136352328261784) (lf 136352328261784)) (node (lf 52233044189267) (lf 1130511269750145062) (lf 52233044189267) (lf 52233044189267)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 6241361933) (lf 112160387203096) (lf 6241361933) (lf 6241361933)) (node (lf 15235326147) (lf 1026930674659786824) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 693635708220506120) (lf 15369789603) (lf 15369789603)) (node (lf 3473719) (lf 999900284157935664) (lf 3473719) (lf 3473719))) (node (node (lf 827429) (lf 8412634117704157593628) (lf 827429) (lf 827429)) (node (lf 58829979639883) (lf 1026943867054456922) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 936859778536783880) (lf 61030211084331) (lf 61030211084331)) (lf 3506533)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 1026906484061798428) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939109294114947140) (lf 1026943868799320160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 666609716570521612) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187979) (lf 12483387450) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 11543756844) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 137998642118676) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521933496) (lf 765693306419363860) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256524826167014998022) (lf 1032203) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 1026926274868363328) (lf 12685107373) (lf 12685107373)) (node (lf 6510321741) (lf 1130525564072607792) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 8560081973902582349860) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 13690945612) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041039229124) (lf 909811792090447880) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260747) (lf 999906881764573252) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 864785693569187884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 15301853284) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040706222) (lf 693631314334793740) (lf 16040706222) (lf 16040706222))) (node (node (lf 139273) (lf 1026932871938015243) (lf 139273) (lf 139273)) (node (lf 4362477613) (lf 9150485882748046737466) (lf 4362477613) (lf 4362477613)) (node (lf 12544200349672429617172) (lf 1130496975293464602) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2105581) (lf 738672808166719510) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462613) (lf 8264916047727113371672) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691405487) (lf 136352327729216) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321375) (lf 1130534361105285182) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 792724799788285990) (lf 3522845) (lf 3522845))) (node (node (lf 10625612833327407104016) (lf 7527109337371195686940) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1646787) (lf 136353133035596) (lf 1646787) (lf 1646787)) (node (lf 16577798375) (lf 91265370996744) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 8191291221909447508030) (lf 3391829) (lf 3391829)))) (node (node (node (lf 352267) (lf 774704907143184412) (lf 352267) (lf 352267)) (node (lf 59926403964941) (lf 112161729380396) (lf 59926403964941) (lf 59926403964941)) (node (lf 1958095) (lf 137999849668616) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 8560172032700990390284) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 7114276875) (lf 10134659219) (lf 10134659219)) (node (lf 2523156) (lf 123157785346106) (lf 2523156) (lf 2523156)) (node (lf 66526426865737) (lf 1130514568150859812) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 747682206444732442) (lf 17248821441) (lf 17248821441))) (node (node (lf 102814874558611) (lf 864774699795087384) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197695665) (lf 954873080621727816) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 1130534363252768862) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 1044926379995103270) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 864776897476165660) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 1026937270387376212) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032777) (lf 12348751880) (lf 8121032777) (lf 8121032777)) (node (lf 3162463) (lf 8560289163674697580624) (lf 3162463) (lf 3162463)))) (node (node (node (lf 95118293049477) (lf 837764092583575563) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 94566456442924) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 1130485979237498892) (lf 123709085556881) (lf 123709085556881)) (node (lf 991351) (lf 693635712381304852) (lf 991351) (lf 991351))) (node (node (lf 83418980732527781374738436) (lf 125351439925255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 1130525563401519142) (lf 51133398278171) (lf 51133398278171)) (node (lf 3547567) (lf 7674728324857902694426) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 116558433779736) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 13422641224) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 101165002031112) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 8191210149419573297200) (lf 3440955) (lf 3440955))) (node (node (lf 125905692565637) (lf 918820094346887196) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 123153758814298) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801099) (lf 999913472794427400) (lf 61030076801099) (lf 61030076801099)) (lf 3457383))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 116558702215196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263389532298) (lf 1117019159478976602) (lf 113263389532298) (lf 113263389532298)) (node (lf 109412288176133265261609002) (lf 5534689831825006821388) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7526974222789667537028) (lf 94565113888779) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 9150593961442522431532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 1130500272888872972) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040055) (lf 738671708655091732) (lf 2040055) (lf 2040055))) (node (node (lf 117108525703317) (lf 15435874315) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414197357163397146) (lf 8412634137495366893632) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 50033349713947) (lf 1130507971483648042) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 1071941381092212762) (lf 3260681) (lf 3260681))) (node (node (lf 103364630315148) (lf 1035911484024766488) (lf 103364630315148) (lf 103364630315148)) (node (lf 55530505183301) (lf 1117002667207360584) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134568226422340206660) (lf 1044916484389896200) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375425) (lf 909823887658270768) (lf 3375425) (lf 3375425)))) (node (node (node (lf 873787397950750852) (lf 3473785) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7046832167) (lf 85770363551772) (lf 7046832167) (lf 7046832167)) (node (lf 130306155323595) (lf 1117015860944126048) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 1026926277485690944) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 864793389076840506) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369429) (lf 1130494776001740822) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007707) (lf 855765298966937620) (lf 1007707) (lf 1007707))) (node (node (lf 1253401) (lf 7822122132363240767512) (lf 1253401) (lf 1253401)) (node (lf 864795044787617948) (lf 1008911876761583680) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1826911) (lf 138001461477438) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 999900283352629284) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 10201579544) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1008918473831350348) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 792723697592205320) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 999913478834339920) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 7822320301741961707564) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 16643981418) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1117004867103031372) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 954865381624414266) (lf 106114751766673) (lf 106114751766673)) (node (lf 134154714382484) (lf 1130517866014703642) (lf 134154714382484) (lf 134154714382484)) (node (lf 1153058959936815292) (lf 936849887629803542) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12349284500) (lf 774702707247513624) (lf 12349284500) (lf 12349284500)) (node (lf 864796144299262110) (lf 8265060189303468556360) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338137) (lf 138002265997386) (lf 6510338137) (lf 6510338137)) (node (lf 3326241) (lf 936849888703545382) (lf 3326241) (lf 3326241))) (node (node (lf 10625756967207180632080) (lf 837755299711893532) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 126457663258818) (lf 116555346821204) (lf 126457663258818) (lf 126457663258818)) (node (lf 9076870068535266394278) (lf 101166881308680) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178841) (lf 8560199085085080240196) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1663115) (lf 954848892238331932) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786243596) (lf 8412670155297269645356) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750363153) (lf 138001460477960) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056371) (lf 6051207677487115059220) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 136347495645191) (lf 12013723795) (lf 12013723795)) (node (lf 170428463366166) (lf 1026922978078392378) (lf 170428463366166) (lf 170428463366166)) (node (lf 66526963769369) (lf 1130534359360454692) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 792718202718519322) (lf 3227907) (lf 3227907))) (node (node (lf 837756402512576650) (lf 900803495471939608) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 1008916274808094792) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 738667307118723080) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 855785095679164458) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 7822320292945868685340) (lf 1351717) (lf 1351717)) (node (lf 127557309112516) (lf 1035944470984310868) (lf 127557309112516) (lf 127557309112516)) (node (lf 1117020816129425608) (lf 104459510726664) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 385063) (lf 1026906483659063324) (lf 385063) (lf 385063)) (node (lf 51132727140427) (lf 16643981402) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941613) (lf 6272559594774731063308) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 1116987274916986924) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 9150611975841031946284) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1130534357749841932) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 828753600833699860) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7822122132367603810436) (lf 868363) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102816351084699) (lf 8265096213702441074752) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584816600607743361050) (lf 1130525563669954602) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 7674593222366639472676) (lf 3244301) (lf 3244301))) (node (node (lf 516127) (lf 8412724187497681911832) (lf 516127) (lf 516127)) (node (lf 97926090784102505085681668) (lf 954875278302806092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134568226422339960868) (lf 101165136265224) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522881) (lf 909831590682116158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 7046733833) (lf 7527109346167288709164) (lf 7046733833) (lf 7046733833)) (node (lf 114912724033677) (lf 1117015861346893920) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 6272586616372495335436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695919) (lf 105562445430848) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076821) (lf 1130507970141470742) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007709) (lf 7674755343157132083220) (lf 1007709) (lf 1007709))) (node (node (lf 1677910025) (lf 85772107743256) (lf 1677910025) (lf 1677910025)) (node (lf 4362592303) (lf 1026926275271098432) (lf 4362592303) (lf 4362592303)) (node (lf 69825364451407) (lf 134705745166440) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 936838888352776228) (lf 3326231) (lf 3326231))) (node (node (lf 6510092319) (lf 774704903854850076) (lf 6510092319) (lf 6510092319)) (node (lf 125908377182341) (lf 1026932872340865100) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400238713586335782) (lf 1044925280483049480) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3211601) (lf 130854232637528) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 702645114081869848) (lf 188423) (lf 188423)) (node (lf 837765199746654346) (lf 109962706092076) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1712335) (lf 137998104625160) (lf 1712335) (lf 1712335)) (node (lf 1666398940256026706) (lf 792710506137124876) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 1204243) (lf 14227767303) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 116560715481146) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826967) (lf 1130494776941264932) (lf 1826967) (lf 1826967)) (node (lf 69826438225983) (lf 936831191771381782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 837753099614896152) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592305) (lf 9150503904843137646664) (lf 4362592305) (lf 4362592305)) (node (lf 12986944728738600517712) (lf 1130525566220091472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 1071957877524906022) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 7379562406379015110684) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 8412724220483030745172) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274597) (lf 96762929217544) (lf 7047274597) (lf 7047274597)) (node (lf 3342681) (lf 999906875724726340) (lf 3342681) (lf 3342681)))) (node (node (node (lf 80999653353768227677749252) (lf 85769020735495) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 954857687458938924) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 16845045768) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 6051225691885624573972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 9329164378) (lf 1220629) (lf 1220629)) (node (lf 136902151184537) (lf 12483117114) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900407449987481624) (lf 134702523793446) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3293443) (lf 936849887898239002) (lf 3293443) (lf 3293443))) (node (node (lf 6241361947) (lf 918817892907712536) (lf 6241361947) (lf 6241361947)) (node (lf 1614019) (lf 8486529204579442917448) (lf 1614019) (lf 1614019)) (node (lf 7181459491) (lf 76971719622664) (lf 7181459491) (lf 7181459491)) (node (lf 3359031) (lf 909828291610361904) (lf 3359031) (lf 3359031))) (node (node (lf 368677) (lf 7822338307344378200092) (lf 368677) (lf 368677)) (node (lf 50032947060803) (lf 136353669906516) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080077512) (lf 107758045659144) (lf 136355080077512) (lf 136355080077512)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 126455515504802) (lf 85770363420700) (lf 126455515504802) (lf 126455515504802)) (node (lf 42336231399437) (lf 1026943867457142880) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 7231790286609372577804) (lf 7315693645) (lf 7315693645))) (node (node (lf 647199) (lf 102263910252602) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1116987273641803820) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 1130496974890811412) (lf 6107586579) (lf 6107586579)) (node (lf 141303956185273) (lf 747678907909849108) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 954848893111279748) (lf 16643981319) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 9224218816401005428890) (lf 116561118134336) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 1130507971886301232) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 828759099465662500) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 1026904285038542872) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1008918473160212556) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132901) (lf 792718200033984520) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342661) (lf 909834889216999492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 1333122667527831560) (lf 7822284272944942678060) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 936861435992506508) (lf 1117018059967381604) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110621361574202983892762670) (lf 7231817308207136849932) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 139277) (lf 112156226453515) (lf 139277) (lf 139277)) (node (lf 16040583343) (lf 900822186095870010) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429731860) (lf 1130534358420930582) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056429) (lf 1071938082557329428) (lf 2056429) (lf 2056429))) (node (node (lf 5972893717) (lf 7379472332187444281368) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 1035933475868033088) (lf 8523341871) (lf 8523341871)) (node (lf 12913288357932668928030) (lf 138001460691006) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083))) (node (node (lf 4362280977) (lf 94568469331996) (lf 4362280977) (lf 4362280977)) (node (lf 8412670170696942895236) (lf 13691076684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608643239) (lf 855775192826560520) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277139) (lf 882809986475393086) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1138699) (lf 1026904287253135384) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 8265060173910305767468) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 134701180551176) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 101164465717260) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 123151745499143) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 12482986042) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 134702523777060) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544365527102) (lf 6493992588950267789338) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85232590957989897477251082) (lf 7822284261949826400280) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744825) (lf 954873079279550536) (lf 141300197744825) (lf 141300197744825)) (node (lf 17181712606) (lf 134705744511064) (lf 17181712606) (lf 17181712606)) (node (lf 3309867) (lf 936839987864404006) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 8265006121918684200988) (lf 12013838499) (lf 12013838499)) (node (lf 57730333810761) (lf 9150593983432754987092) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738633) (lf 107764488110088) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 1044946171204403274) (lf 3473755) (lf 3473755)))) (node (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 94565114265644) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 138004682096648) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 7231817312605183361044) (lf 2023543) (lf 2023543))) (node (node (lf 5704458261) (lf 1117015860944044039) (lf 5704458261) (lf 5704458261)) (node (lf 16644513944) (lf 12483280954) (lf 16644513944) (lf 16644513944)) (node (lf 52233044189259) (lf 1130514568285077542) (lf 52233044189259) (lf 52233044189259)) (node (lf 3416479) (lf 855768597501820954) (lf 3416479) (lf 3416479))) (node (node (lf 10478164980977407000588) (lf 954846689926742040) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 126457259802696) (lf 1663171) (lf 1663171)) (node (lf 15504007363) (lf 738671705165299720) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 1044936280431722544) (lf 3522871) (lf 3522871))) (node (node (lf 3020201989) (lf 918820093004709916) (lf 3020201989) (lf 3020201989)) (node (lf 58829979607107) (lf 123152416637018) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930565173323) (lf 111056580591624) (lf 59930565173323) (lf 59930565173323)) (lf 3539301)))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 3288653861) (lf 125354795368476) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114947084) (lf 1035951066711900256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 8191020978444014092300) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 102263037575179) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1116987274044571692) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1130525562193559572) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410180968632) (lf 792714904183635988) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10268893331) (lf 1138814) (lf 10268893331) (lf 10268893331)) (node (lf 12685107357) (lf 12885639232) (lf 12685107357) (lf 12685107357)) (node (lf 6510321693) (lf 1103509463866605616) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 8781442902787499622436) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 10201415704) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 1117004865827717196) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 936833390257324040) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293515) (lf 936859785516154954) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 105564659515436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1117018060370149476) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 8559982881516640485388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957257) (lf 112159515033676) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 900822188511789114) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112149942421) (lf 1130500273828397082) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105533) (lf 828753600967917590) (lf 2105533) (lf 2105533))) (node (node (lf 10268885140) (lf 8412490000317058220056) (lf 10268885140) (lf 10268885140)) (node (lf 106115691405471) (lf 12885934144) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269275294) (lf 1103509465208782916) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178785) (lf 8560081975002093977638) (lf 3178785) (lf 3178785))) (node (node (lf 10625756948515482959888) (lf 7822257242551085383708) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1695945) (lf 13691240524) (lf 1695945) (lf 1695945)) (node (lf 15638257831) (lf 1044926379994693640) (lf 15638257831) (lf 15638257831)) (node (lf 3424597) (lf 999903577189843006) (lf 3424597) (lf 3424597)))) (node (node (node (lf 614411) (lf 837755301926486044) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 138000118136840) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 909804096448970764) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 9329000538) (lf 10403094675) (lf 10403094675)) (node (lf 20669825044) (lf 9150593969139103825978) (lf 20669825044) (lf 20669825044)) (node (lf 48933972287513) (lf 1130517866685792292) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303889002688) (lf 6494019610548032061466) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6862900449933387776138) (lf 7527172385566955733016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231151800) (lf 109958277054536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913040483) (lf 1103512766159634536) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 1071947978161979430) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 105563585773596) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 125358553464916) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 122058139484168) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 1071984262045827160) (lf 3277151) (lf 3277151)))) (node (node (node (lf 112710479093893) (lf 864785690750451723) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 8412724198492798189612) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 1130488178260787212) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800679) (lf 6125057704176870785044) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321931657363) (lf 125351439925259) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638576050203) (lf 900825487046672448) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 1103509463195516966) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 8560172040397571784730) (lf 3383707) (lf 3383707))) (node (node (lf 86321998758028) (lf 9150539907251877609496) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 1117002666804592712) (lf 15235375299) (lf 15235375299)) (node (lf 59930162520101) (lf 855765297221763080) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506491) (lf 8560145030894435418160) (lf 3506491) (lf 3506491))) (node (node (lf 94569074278532) (lf 954848888949997596) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 125351439925338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 1044949469739221000) (lf 61030076801067) (lf 61030076801067)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p34394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68488646e98012329c02790b3224e0a5c04d87190dd21cac88f813119f5447e88f9129809e0472893c449224b417467b511f819e035c88f512385b641f4181512190821de288fd0d519754476056834aa2370b6c88cd08b0d1d4006417870c8dff193c359900110291b5637f86d4a22f01040425115905e1d42889c715105a1c2a865c44d21951bd604d86f50e3d444638c809aa1970184865510da1360abc883c02104a542fe224905d1a31321e03190be8dcb26744d38629133d002685980090dc9320682e8cc48dcb43bc86682b30d721aac1a58215014a02b40c481a9034200940e481d30306102488386e5197e321c66a8d031a3a34640b6850504b626ba372c04f22224434372825704b23202886c04f221a3372888c6b9030632146688cbd1a12343c12f816d0a0a26ba883c1a5014a43348838ca880130acc8528008a21f1ae435a86ab06c60d0a3b0c81d0e551bc604d871d05861bc43b0510b8c0232c2884c05b00ba32f2882c82d0e4d437e02790dea17b026c85e870080130024876c2b30429002635c86b70566018488182852166005c010802521aa442c04f80ad031206a404480850812102c0b48009034a4412004c02121aa072402e829d2212013c004910d197e347468c80d70896141430083fd21da055239bc80d0e6d4436115825718d61b9614e805d0892180411f87510dca1c5c060809a8013335465c8ce119ba035c0608008a2170acc86b51098d721adc1599103050a1aac1a591078042435401280ad035206942048cab194a328c6588cb504ae18042828a76a20b32a46818cbd1a1e3424060829700b6035c004c44b0a0a0022881c6ab03b6094a880c3df076943fe0e5805d085e10a46a18d4d007a0d9c00850fd869a06f287dc6ab06aa0d0a87cc2af069543de1a68342a1eb0acc1a550f38dc21c9c08e50f1905e1cca877c6b90d6e1aac144828d00ca0abc3cec1d504a51bb641787168013055439987370dca1bb438b879d013600241fc50ed8e6e20343ce50eb8e7e06fa874c0d7009e436a873c1bd0136439685e873ea1c71aac0b1c06302c542ee85d816d00c2323a870c6b90d6a1aac1a1834b05520d8a86fc0d721bb026c86dc71921b31ba4395811ca1af1aac1a550d58342426a869c0dd02494346393882d0e01433e3a0882f0e414336355820980ca0822865c429080d40ee033903aa193141485a50c79086200641a8800a18b04f409250c38d560d0a85fc6ab217d0826157824e8403080400b8208a183018c85fc0e502cd42f64168714a17705a40b5816d1942323c85cc03f010942de22390b5a0ba3532859d0b105660aa46808d23044a31da858c6ab069606a40d290aca15f429467350ad8cca408a855c6ab2153027c050834aa14f0acc852c1d30429428e00c802503fd428633f909f8da61bfe41f86ff106320c4359509d8cca194c1d184c0a1371aac84cc06302cd3fbe33c8feea12f199432d8345878e116c26a4343868a02ac1a147778cea0e7426046fd8dfa1dda37bc3030ef21dec37f86f70ec6207c3b882db0d1e088c174507da0fa1de284ac6750d35077e0ee81df0cdd41ae191906aa12719c42f18698a12312dc37dc7c30d221bec414508f80f210f2846c679210141de83b8778a11720843b2c8350ec91be641186f90f160d42844d03f004d421e37f8786a10b1a0436a476f90821dba841c6750936041c26150818d461b5283fc83f20fb21043b1504185ba1d9e35990410ecd41ee10882e89033206432747bf904a1efa3bfc7d90fd61dfa83cc7bb0fa321043e850779082207a83ac6f90ee60baa839c64f0faa209440c50718d560c4c18a82d5049941be4128766a0db0084011857aa0d701e40c147e78cc61954803448b8a9e208c41287e689031204051848aa0d319cc26050678d020cc4174506583ae075482a50638626415403281d5055e0932830c0e10219417e1bb8402a0bb019c22a83770811416e5d88bbd0b962ed234fc6d90d3d416608680210409415e36c85ee862f1aac18e8316a0ab1aac18b5053813e028c29f469d8d0e1a72828c3210d8d413e34483c6a09b2034396504b878e41262da85bd0cdd411e0548026a08b163c821c6b30fe241064128836a07f075c0ec866ea07b019c638903b88ae102281cc6870d3140de81b86230b1a158454a50378c462a3281aca9b063a2bd2819c45f016140c632e866909a940be36d869ea05b1a1434e47dd905a1f72520ca41063a2ac2815c6ab15e540a62f785eb0d0a1a6c35a866ea04f20b43d65025855618fa201c06708aa100a811c65b09a9408635a855a8aa31544363501f88a24076244809f0a7d406e635850518e1406626a8689202d404e03383712025405e22783df202b0dbc1e35013884a113420150118d660d4441988350f11403e41b900d8df21d9c16d500b8cfa139c3485009864a1b1a32bc6650cae401e19186c6a00b145c35383f30c26400e28486b30fa2400642088309fff076c12546098d4e184c1f986089ffb1a3c2c48ffb90421fbe41a87ee9ff3199432b8ff78c461b1a288c6a70a5e144422486d09feb1a9c28b83f30a1d3fce289850a9fe311dc23f80b09fdf1a3c3698fed903e3fae420883e9fd303b40b04fe7856a08527f2c5dd09c61a4a7f1c67d0d21127e24e849f004d3f86354832b060108760ed82ad0439) (ReplayFast.packedGroup 6 0x112c85b43f18292046c0d080ad01560fc417182250442345c66d91831a0e18f469e91a18c02455a872c09b21ca071268ac09f01560b421f8c1a1190e0fc441fc22521f90fc664381a3196a46840d08caf053e02f40a4811b031202b405580a5009a1aac8d1809b0e2a20b43858d1518fa00ac1f881351922037c0b2816900e201bc2058255080e454c6588ca90c0220fa1f8cc871a2a31f401581a3196a46840d08caf053e02f40c4804d0156468c04d8717105e1b8c38a882d0e7e1c2c0a4811b013e0294355820d07e205940b481bd00de0d3412a82c887e3321c05680a50046033c06f84090022324465883f102e201c268acc87034632d48d081a1195e0a7c05e8189009a02ac8d1809b0e2a20b439f9151192204d41108ca51a2a445a8d1c05d00b232a48c98c7ca343111c8cfd05d196143f668b82e3195534560b48c870312329487e8d1499ab1d8439a47578fc21d5a3cec6ab19aa340c032879ca33b4674666518383aa460a8cec2ff1a25466e2048d188f2b20743ca519983aa0a228cbc2a519d1465606e912ca3270184355826d049d4646155863ca31f444c04d518d808209bc8c5c1d503fd462638b809aa04f026c23790270e29461e68182ff1a2d46160328af0a3071aac032826904a144c60229130a303013405a806f00aa45fe382870ea2fb0bfc11e517b80ba08f28bcc2a9050945de84d80df030d45d6196835095e31aac57851738b8a19028b5c8430ef720d43bd51678ec21d0a848c0c72121457e06382770591445e03080c704ee445a37ac6f50f692bc60ed82ad04a5046e08d8af122bd440e22d853ea12309dc166502b854e0852811c68f19931acc4108835106532ce0de8c93a1b21d0a578c33518912ba63b4874b90261d2a4e3c9c7159b04c409d8c52938f32cc0978c6e9133151c664486f8d721ad409e835e907f18f465b46f7891e138428a909085870a9c852411b8d561bdc08d9167198604641618c99107e45cc4a8483f823204fc161c66501be426c0d19022823745ac35586f706862264161886f03420d2c15482b70566321c331865b1676084457485c70b9220fc08d8950907f1aac815866505de20fc578486f8d561ae43298665192606044e380f909862b32161c6b90d6e44bc66090fb197e21bc65c81ef043e0b0c65d82850566440a437d12f21f632fc853886f1975345635c80ab013e3454164483fa2de207c420883f211a149c8115173825a34da8b7c6790d1d45ae87081a11981459686c8752a10f156c29f4d1584ee061a59dc1c319d91f4e4218779906a1f4a37bc6f716761a843bc877096771a0435082eb023245ac84288430ef320d43bd914e8def1a843bc8c4b0cfa1bda08dcc870d560d540d0834b056e2cec08d812f0dc2318a59dd165026a314a3bcd08716761a8435583030ef221043b191731a4e33040d0834b05660aa4678916f1a2945ce329866505de268c16e80ef01ee130c5f6508798921a84181877d104a1dcc3bc88410ec6421c8b8d06722df087c16d516d8cfa1a3c174822706a145ae32d866522d3149c26a4823904a208a38ec71d0135459e6618c87195d45968b281a5190e049406e8c92a2cb328c8978c908f7b20d43de516382520b728b0c2531a0d457e3558aeea2bb1aac5188a99065a28f2843d14f06a2421c3bc515b8b8e456622e863ca2af417469951559a66112469e515380c61aac128824f004202ac84d500fa01e1aca643c19f190d454603186ab01be05e40b2514f866a0c0a8a6c2b72297114c31e5149908220fc84647218e4220bc3815147860645163bc8841103e1a3a8a1ccbd0c0233128a0c48f0dfd406e80d8c54a27f117c31e513d85860ae4887513b88a602c289cc291052633a288fd11f069544962239124a26f06841a551358456333a899c2b70c7944be06f90d485870b0c15c912f038544c60e981fea173027c05290b885870b0c897c2b7216144b60d28124a23f02b431e42c38586024c0c4829300a24334355911f14ee28c454c8225044e32740a7853118be31d462a81cf213608fc01080150046033c06f8753040640f4628881d0b3231ac3738c6906ce00ec008511f8586062488f912b2136008400a81ff193944ae0c6818b1945447e85990cd0586447c3008189190e062c640511f8312062c0c68cbd190e32a2161ca9d21661aac1a1834d219a089410680c10586317a3afc23f0ddb026c37687508587017414980510de20b0c315875f047e1d3e416874e8dc342cc0e186e1044a314c88f8c5f20ba31ac300899f026231ba88fc6ab00ca0abc12790ef04de3272886d05d1a11439e0158070993b087c1128c588dc31aac0d2834306960d3405782af0182321c88486e094231d0c382c81d0e091b863708c8710df089462a46e19422049406e886f0dc21cfc64e822518a1327664e8135026e31ba64ec16b03792846093813d10de1b8439f81bd038a05ac2a08c9d0a7e151c64f486f80a20a5c38a809b08920894374d05d18d5070e859829700121aac89380c1221a1ba40d28c8719760d0c1a5834d014e02bc157818b19d2070c0928127027a317464a804d02d6439a0e1cc871976062c89386b9004603742048c95030233dc0b5860110de284404d85050e2a33f4370853f0e7e15040e146e9801244340608ca7031a1ba2886c6ab00ae016c02e8cbb19d2)) (q (ReplayFast.packedGroup 6 0x70c05680ab0c7a00241b091850d561bc415e8b3f155e2ce411d83351a0d1bc60e19185015a02ac31e800919c21ad435c836107e206240268d2122121aac3788b3f155e2ce4315919d1a7934861a781c30456348285bcd39034e32ba856c715013534868d68cda99c3469414a8d06838702b4055863d0385333e2dc8d208f3b0bfc56941c3999e06940e182e585ca0a841518cf285cb340414f8d3c838702f466781a5038602ac05286ab05ca340469e8d5d0f3a344c12981d50442339a3cec3f1199a016c0c4804d216e026c38b882f0ea21ccc04f82ff039e08f412a90bb2192055a172c0bd199e06940e183f105ca33f469c8ccb0f3a343c17f8ce11a5311246ad4ce18f3a343c0e783f11996016c0c4804d01361c5c41787510486328e3008d5a8f3b02ac05286ab04a617d60ea822119c10b9666781a50d721ad4651836105ca34a42fa879d19e633dc67686cf21591e76055822504421e72856c34f0a0a2c8a694c3f119e90b9665183f105ca33d665d8225197d328e1f88ca3023632ec67a83f11a37460c1108cb89947112c05e8189009a016c04d82e50bea1c6c40687df0e2a20b43858ccf034a02ac05286ab1a361b3c65185051a12093c8c982552366322a68dc05b015602943558d07049e464c12a91b31911328e0c485388beb02b405580a50d560fa4204802504a64432172c44b017a0624026805b01361c5c417879b0ea21ccc66781a520ba016c22581890d420b94679915f1a66141427cc601047e30341fe83ff0d92328a172c6a10d561b3c17f8ad915e6141428184f90bfe17d467b82e50dfd33663008ad4999f070c8564ca38c3600341b5836d0dfe05bc0aa41c38386069c6538225195646dc1f88ca3035232bc1108ca5230632a417f8ccf00b60a7c05e8189009a336465b82430ea220bc82e87171962112404d4cd9834e070c6538225195646dc1108ca5230632a465b8601233d333e05580a50d5607240e78253195133063008d06902f20d440b864e9927095411e48998d560cac1988ad8841b1aac5918335154d070e6498ccf041a070c87d8cf08387333c649820d015a02ac676910f0c7a070a106c1a9017a0fc40c480ad014a013466088990e861d1440e880d0dce1cac38d8cd9044a083c1068cbf1a3a016c06b809b0022111c1b2919a99b304bc0c4804d0006047244cccc1025e02f40c481c511321cb4406871b035202f41f88189009a08941078cbf1a3a016c2a4809b1a3642fc8a68d229133062405e812f038a06a41f8804d19b222646654cd98312035c08e4cc1835243ec6968cc104423362660c3f11982016c09780bd031201348c18d0521d20a6404d844720ba34a267ad05d2285333e1f88c93025e02f40c480ab009a33d465d8cf300b6035c8798c83236a05a40b58c95217209548b08ce905360bfc8dc9117199e072c8b2823ca3730fc465d8cf319d20a6c12a805b0312013467691b71a02449c37851b7815a02ac31e5161a32609bc8b051b5a1e6320c1f88cbb025e062405580a5009a1aac86c82ff19d2094c8c981d522c344d467650f387e232ec02d8c93025e02f40c480ab014a0134355816d037a43643a282ff101a33a4388824f04aa00ac03750d981ae016c86c4cf587e204bc05e8189009a0b8c66180d719ea32ce0b48cb299eb0b8c08c90f299270464355834d068633d41718c9321e7439c879802b005e322466d9117107d43ce1f88cc301ae04bc05e8189009a01548798700a2bf02ac05286ab0392073c8b050e78792457c69a90e71a620f4c69b515f87b234da873c3f11986035c02d812f017a0624056809f009a0474393882d0e161cfc8af81bf0a82120c205842f21ce32228afc09f014a05ac0b68c99191200fc217808699270fc4355834305c6330c06b812f017a0624026816922be324c0df515f8d720fc40c186ab06860b8c66180d7025e0624026811d0e4e20b4380915f1a6e0f242a080ad013e153469a83d3090610bc698515f8d720fc40c186ab068604640d58527025e02f40268055005e08948af90fc99eb0d343558343025e0fc40c4804d197633cc02d80d706560cc467a816921b3054c86c873499eb0fc465d809f014a1ad435589cd02d605b40da8c9519062b8401f808719f6156c217847919ea0f4c55f51b3805605b403751b19a26460c673515f8156457c67081a905c6336a8d5c05d00be44328d2c29b0522345a892c29b053a45cc69e470d8e1a356e82e8d488e1b02b4055844922e635721f8c70d03460fc467e91ad19c246146878149023602b405580a5045e08546ad8025234a10246ae8d118c023522386d1ab07e206840c480ad0156029402686ab1a2202f4679812f224a46bc8d88ce922a6094c12a8021004a07540b28409199e05a467b805f236620bc386806f1906464c1158ceca3671c5c3a0809b065e06f28d8c3f10292046c05680ab20ba33dc300863d1a0146be015802d1906454464a4d4b8546344a688c0ab1a22352c8528d61a0ba33726a5cd11015a02ac052821504360094204822f0b7e352a688d1850292046c0558d610c0246b4668ccd1045e086c2df8d10a35b02ac85250af815642ba6b0c0ab042a086c0e985c519ce16fc1178d60a3570fc40a4811b190e329c8c28ca920ba32c43008cb7235302b40559172a34f152423751a5815a02ac2dd8640a347) (ReplayFast.packedGroup 6 0x52c0084cbd967633c264cc067193132b61b88c9f818e10f264cc44d019602c2649d0b31a790fae82e83ea95e700ac039470d81460b421f5c71f0a0a0fac5798d09192634cc15982a90e192bce0538af1054a1c321f5c5050e3e026435583eb1a122bcc1a58d3287d71aac03283ea99271414579cd4d05fe1b3c3558af687d72bc41298cf703aa0faa38fc71f22b20aac15a8d1d044a33f2560c3551a590fc63558af107e11c7e8ac850520ba0ad4155870d9a321bc61128cf688d71eb423546cb84ae44f22fac2b706950fc612985f519f90fb603282b104a6009422c840887d7088466e41c3856218f204cc0bd038602b4055809920ba45cc8b2409981320fc40e191852212062405680ab009a1b2c0d481a70f0646dc1f6905d07d61bc4399882f0e2e324c04d46f182aa055c06b82ff195d0fae05580ad038606a43c183f1230a44240c4804d18fa0fac04d43eda36e1b2c0d381a901320fc40e191852212062402686ab02d21bc4386905d1946455406b82ff15b22b540ac862b0e6a42d440e816d08820fb43738c8f1aa62b0487f90ae8e1b05a437891b7015602b40e186cb03521e0c0d3809907e246148848189013e013404d87150e2e20b441787010e661d443cd871f20ba1c3406b815905fe34cc873812f07fe001c02a470d995e32c41fb83fe8de346dc05580ad03861b2c0d48783230a31f464f46cb8386461436591b7015602b43c190b3053a1bc487d8d048d9746dc0e186f10e1a02641f8918522120624026809b0d9643ec0d290b307e2070c8c291090312013404d8717105e1e6c04c8af320ba326400680d707fe32c264cc3f1038646148848189009a026c38c881d0e5632b2579c1c3230a3412365c71b101a1f7c38b882f0f361d443999109031206ac365815702aa003457982ff1a7a41741ff8d3295e71c6c40687df1a0e343c68986cf0a6a151c68646cb8312027c05281690d961c7c579905d02d605b46998c991912180401f83fd0816021a579c6ab05fe2b6456a905d10df1b3c688471f9a7a42ec17f825502b2002c11e46cb9a0e46cc6878d130d9e14d40da81b3164621bc4c6433b8e3e026a0e8c51905fe1a8435586010a0e0fdc0a8caf30482090c1fd86cb03a102660e18189015a02ac19d81a9034e02643c18151158641748b98c93a2aa0bfc6498ca3996e11246584c93809a43a2561d18522e631f23c1d125230a341c8b98d4a82a3026419d81a707e2070c8c29109031202b4055804d01361c5c41787330ea241748b983eb02a2054c00580d70486442c65b4151867602641f58719103a1cac0d485270312054417f90b687d71c54416873f0352070c8c28cbd1a0d026619d81a70f0646dc0e1918518fa02640a5814d02d21bc41f891090312027c026816b02da0fac224905d1962326c64591172172337412a81cb047a1d4c40e872b23590fae0b680990296053435590b52176323c22083f507d6095413b8d531586090467390ff0ea620743734c7da21a11246894783867606a40e191850f0631f4648cd4b236931f619d83f1038646148848189009a026c38b8719105e20743a8872b029605340b481a70de20fc40e19185221206240b5816d235a324463e91171925327e1f881c3230a44240c4804d01361c54416873f0de202ac683910d1a26458488b8cd086770fc40e191852212062402686ab23721c3419d81ab0f0642cc14e809b0e2a20b439f8c9f194643dc65a4ca3838646148dc83f1067606ac3c190b3053a1c3488481890a0a4174658812f21bd327e1f881c3230a44243868189009a46e419d81ab0f0642cc14e809b0e2e20bc3a88169029a327c0a6816907e2070c8c291090de21c340c4804d23720cec0d5878321660a7404d8717105e1d44282905d02d605b464d8c8b222e358485c4783a352070a19dc1c30e1a46148dc83f12212062402681a523760bfc14d809b237a1c5c41787330ea246dc0a9800b047a090c12a833b1946357219dc3f1038646148848189009a026c38d880d0f061bc404f80ab0a0a42d4367919b06751c3605680ab0c7a468c38651bd82d2070c8c291b9034a46ec14d82ff07e244240c4804d01361c5c38d882f101a1d443c191b7237a357464fd05d02d605b46a48c9f191a180485c8255048146f68dd829b05fe141485a86cf06761ad435581b50aae2b828ddcd3920ba141469951b9a21a141468751b59a0e0a7469e50b7a35a42da87bc12f21ee06f2656d1ad195914e636785389ac309541f881c3230a442411e82410396339c3008d60a36705ac64b4ca582560472649cca918fa329485c81cb192546b6026812f0239467e04f80ab0599466e1a682c8a2cb070c8c283f121b3046c8a18ccc87ff18041ff4cbd87e2070c8c28cbd0312013486c5161838646141f88cbd0312013435c8c85030605b48af8d0f21b3069c654812f21b20cac0de515f8d9e141450b4d4b8536352a879c0ab042943a609790d8a04f152481350c9a1f634b2690c7050f611bc60e180ad01561bc46908d1722e60022690c6f1015a02ac69090bf0c7a348a690c1c3230a1bc4681829b07e232fc17f9109031202b4055804d0d421aac04d8717105e1ccc3a8879b20ba34641fb91731a4618045798ad5048609041fd86cb09fe141c0e8c1d10c361bfa1fbc29b05fe0034007815907ee090a378c6b50d72))) (q (q (ReplayFast.packedGroup 6 0x55e007800b01321aac59d919102ae33f467c8d010d9e032c56c88ef01620bfc8cb4157832a016c026800f16764644172809b0e3620343ef800b0d5641740ab83f905fe2b544378ad887f302641fc8d4f1a1e032c3ce43f9832a0fde0058538847b05b48af4157832a016c026809b0e2e20bc3cd87510e66002c3558d5319a242d406582ff039e0fdc1fc889702ae08f4205806d02d209540458c8e9677003c00586ab08ba113c6a78cf91aa61b3c56c82ff1a16460c1108cde86cb20bc3cd400f801e118404c86b506ca421a3cec065054a02c21ffc067080d0d9622d800f88c2002c02d804d001e1e741ff8d3919e6065c82e8d3323220b94649809b0e2e20bc399879b06ca336a3cec4430882356a1ffc00f23220b941ff45358d9e152429a43ffa0ba016c0ca804d01361c5c417879b00161aac3ce83d91676322417f8ad907fe3562644c71b101a1f7c38b882f0f360654005805b1a86334259dc05b032a013404d871b101a1f7c38b882f0e66002c006815905fe2cec668479da0ba1c5c417879b0016016c355879d19120bfc56c875507ff0ffc6aa4c89a0ba1c5c417879b0016016c66883f119191e7638b882f0e661c5441687ad0e0206543ce43f18d9e3042007c00b00b6013435080a9015e10fc1f88d39032e417422e8d3305ca324c04d87150e2e20b4417870b0ea21e6c66d8007001e0dac1b68c891a0e1804606823f07fa1b2430d840f0dfd3226355814b049e322412a841300e5336e1ff83f91a0e104c0a58c8886cb4174699800b00b61adc1b2800d06ce05546988229044205a469d8cdb07c21664024911708720ed26aac6cf1a91350e23086b7191a1b3c29a846307f22e84886814b087132366a48d0f07f2052c2098c8c87e30134005845d087e016c0ca82e501362adc38d880d0fbe0fc41ec8195087e2cee29c8d54956f1c5c41787510e66065402d90b519a20fdc55b43f196760fc255bc717105e1e6c3998195087e028c054800b00b642d466883f905fe102c206841302ae350c64781690086021a1f8d05d0e3620343ef8717105e1e6c00586ab07e2334417f83bf156d0fc60ca843f015e02a4005805b0a720fc46a483ff1a1d2cee38b882f0e661c5441687ad0e02065421f879d8016016c0268007001a01540aa81b308dd1d5623086b50ab2002c3558d5d19a215243ce400b817a002a0a8c4510161002e005875516760544159913f0011054659d8755230a42ec0a88d1720ba2b04670915521d12cee3aa80990d560a9c1a590bb0eaa0a9c31e809903a205448aa90fe8eab002c04c90bb0a7e15040a486ab0eaa189c87b9161216e4174267912b221e271c59d91731946035c8d68727068620b41a691938e7e07128b9c05b009a026c38c881d0e560894655916581ae46b28b0d0f722730264892c6ab22170aa41a550f78eaa189c0a890f7221341748aa4755a176054464991330016054485d80990a7e46442a0805b19e6345c69b905d099e070c89c8acd031634cc6578d0721d20fd406b81cf235a1c9c396882d101a1cfc3aa81bf029a090a87fc78321d143de17290e98016054402d804d099e32bc69b80d7032604cc86e50e7818e3582864c067081142ee22d800aa16f0a5c1508cec82a302f40a84d61854e02c20a8d05d02a1351e56090b4993f0f3c23441d180ce10241b884070d6e0a9c64c8c9f016105460e882ff032a002c02d8099009a054421f853f0a8235842678cb11a8e035c099811d0e4e1cac416881d0e7e1cd40a990af038a05b41a78c8b1a3201841538d04a15f32c41718cf69ac307440a882ff0d560fd45774d4d869e2ab266eca11038905460e8829b032a002c02d804d01361c5c38c882f103a1ccc3a8879b0e5633740a884cf1962035c08e81331a8d33760e8829b00b60654026809b0e322074395800b08b634445608cdc9a23013468880d7023a04cc6ac4d3d854e18f266ec00b08b6074414d805b032a013404d8719103a1cac67d82e31a223374696c639199f08941148cce99bb0aac66e4d11899e32da66ec45b0c7a3372673c0a3015e0b320a8c2ff0536065402d86a10d56141c27f83f70c02054263ec45f1581074682e800b07de339c0e88c7d099e01945788ca31a1b0b8c89341d199ce0a8c0ca800b00b6013404d8719103a1cac0e89185107f133c65480d7023a04cc68641d199ce002c0e88d1100160654151805b009a026c38c881d0e5620fc67dc04d099e329c06b811d026633ea41fc329099e20fa688c065001602641528d058d6a116c29f80b10196156a0e8cce9099e0742673c00b07de344c0328af11a02337626782e3196d3346689806515e2340411091b087df117c1f78ac1856a18f238fc295053e33b21f7c45f099e070c1f5cce903a30b8c654400ba0ba02f4005414b854a464a005c71f07d635240058d39029633f4864800882970fac1f780990d560aa4560834680171c7c1f58d5d0892016c02681950546026c38b882f0e661d443cd814b230a343c30082ff03a2090c005815282971c7c1f58d5d0892016c0ca804d0546026c38b882f0ea233f40a58d0f0c020bfc0e7824282970fac67e871f1aba112402d8195009a0a8c04d814b07df089468e41c98bfa1bfa0a5c0650e2e20bc3718715105a1c2c1f5805b009a1aac1529193049e094c6468255039200ac579806f07de) (ReplayFast.packedGroup 6 0x46141f786ab00c602640b380df019e003c05e8c870016046c1b68d4b009a1ae435a83eb216a32c464d8d09025601741f8809b0c560d841a7813f12b90fc602690da87d70474172918507de1aac031809902ce037c067800f017a321c005811b06da352c02686b90d6a017c20483eb013611241fa8ca102560d8409f834f12b10fae005811b230a10240268719103a1cac1f5860108210fae38c881d0e56013427c42e5831e003c2fa8c87215e0474172800f0bea0fac11c86c907e211241fb46c9a2a6095402f809921c605a405e8c87009a026c38a882d0e161b2411291af00de320c13791348d9332ac1718cec87d7321c1f586c88beb002c67a4501869e06f227ccca5194110466528c968813104465b436d9a32340c3008d22823b1174560818f001e11742048063190e026405e86ab02ce037c31e82b1019e1c7c02684f919d2329c64a8cf700ba04ac08e872d101a1c6c1b6809a89f3117431c800f199d0db6007800b02361ae435a83f506d910260058d2d1975101e28084f70dfd067627c8d0282af46946708d02801f002c08d83f9001e324c8d0800f02ae0a94683400f87f2026435b800f0bea4614153819d0e660fbc2308067080e10246568d608beb41741fc800f0016046c04c85f5190e067415286c90e2e34241f5cc870016046c30083ea8beb002c65d8d1b07dd067635c86ab03390fbe00590d8801f003c2fa80af07f2461439986ab015202641f747338016046c04c8cc7199a32648a145f58016003c05780a907f202643558733089e331a007c0a907f2002c04c86ab08b6003c3a891851a960fbc2fa47518016116c00783f905ca02bc05480990d5617d4399cc8702ce0084129905d0016046c1f586c90e2f180485746c9996e0b8c68045f5817e10fc05780a90016046c02686ab199a41748a18cc52306052c127805f197231fc12a809b005e104c88980728a6b066465b8cb10823180465443f9855645620cec06321c6059c06f819d01610fbe0b3802120550676063818682af002c04c86ab1986341c031910702cd003e0cc819d196a321c665400b817a003c0ab800b0bea42cc00483f1044a449a005c157001e002c35c86b50d560fbc29a83f107f20bfc1b0840f869e2a9a1fcc1570a6a4422106c89904190fbe0ab800f00161ae435a83ef07e20fdc224836120ba34cc1a7820c87ef344c0328af107f10fc685f8d2287df055c1f88d07221a111c1f78d0e87e310fc0e1436d91320d84106436b85b6074633c911882af003c2fa8157001207441128cbc83a3003c2fa81572166026435581d121f2340a0e8d05d1a32002c1b641578bea002c02d804d0d56055c8c28c9107ee065404d8719103a1cac0e883f115ae103c17f841083a317d40ab918500160fdc0a4836a82af055c0e886c9044a33ca364c5f505ca016c026809b0e32207439581d100161b241f8822519f633f2364c5f503a20fe61128d0087ef324c683905d07f10dae8ce836a83a3003c2fa800b1a2e348c0e8806515e233b436483f71a391b2626790fc87ef065402d804d0546026c38d880d0fbe0fda2fac0990d5617d429ac5350a7311745604157832a064c0ab84cf195d14d622e800f0a6a34b467945358a6a14e422e863d056213e229cc00f08ba2b046968cec8a6b0bfc1b544f9844a33a21fccd3306db1804604436b80161aac56b41d18d56461c56b400f801602640079185054e0dac21f836d158618f41fc8c930892074406580b111de18ac46f43f9a346002c04c86ab09f2103a0e8c1d11a890db621f84450882351a1b5c18b001e0a9c04c86ab06960dac00782a7230a002c02d8099009a0fe431e878301361c6440e872b0a7214d41b686c88a7334d464980cb193214e4058436d8d560db2364cd131a0e342c36780cb11de02c21fcc45b08ba1b2438b83f9081e1c9e35582ff0d9e2b6238bc45d089e354a364c44f1a150db617f8ad9112e1b3c05880cb1aa50dae0c5836b001e026415390d686d70db400782a70016016c04c804d0f06026c38c881d0e560dac5608535192634e482e8d050a7321bc6994535854e461400580990d56103c20884f985fe225c6824411809a20fa207c6ab1a1e357482e82ff19b235221b5c05b009a0db400782a70f06026c38b882f0f36461400586a1081e10446838c9320ba0dac69944118e3620343ef8527001614d43aa440f86da34f4007436d801e0a9c04c86ab06960db422d815686db003c8c2845d1922002c02d804d0d42026c38b882f0f3613e46838c9320ba116c6998d3906d7180466d8c0d07fa0dac1b686c9081e104437f44f9801e461422e8c9100b6013404d871b101a1f7c00586ab156e14e427c82ff15ad13e622d8d0e82af06540cb8d38801f0264355910b02ae003c21f91912211003e00781571a6a016c02684f91a7211440c5919105ca026c38c84cf103a32bc395916489f3003c0ab8d35019633cc005805b0132013435081970e4e46441728c9301361c5c41787330ea21e6c82e8d3310de02c41528d07039e13e2437c0651982237a393c00f02ae0fe62278d3482af002c04c819502ae10fc1fc853f2322150482e84cf194622646868d111ab21c9c566882d23250fe61fc91a31a5235721fcc43f2321055e0ab845b032a016c026809900164644172809b0e2a20b439f853f0a82133c4e388990389)) (q (ReplayFast.packedGroup 6 0x1bc002823e956f0324217808894870dbc1db43758ec244a21b9c37506e619ba51cc041050210cc044495d856e0d2246fc76f0ec522660cb90de87d701641f546d58d461b52437c67d228d21063079036907b01748be483b817e327a41cc443234d20de02c91808dc30ae437048358d463fba34ec6710d3920ce0229058905f1aac831482d831a46b2412c05915e52076354912290331aa48a74815808a07fa409c6a32109015602680548c1b1a94306460b8d4a182a303c6a50c0d181635286048a1b1a9c28645098d4e14220a9c05b02a501ce02c8072847f017411f415580b605520acc05b02b101be02c806e87f7017c1fd43fd80be0ff2038c05900e1090e02e82428da31a8c36843018d520c02287c6a70a1d142e353850a90231a9c7f943078d520c1a182c6a906090c0e35483028da71a8c36946d78d461b5a120c05d0481203e3389038900b209440c4773904a1dca3f8c8250fe11fae41a88148f4b20d43d24739906a1ce2373c81d0dcd1f2e40e87ca8e4720743914799905a42b23c8c82d0f311e3e3c8878e8f031e443c0476d8f221db23aec7910eb91d363c8874c8e7b1e4439e47e98fd61fa23ecc7eb0fb11f0e3f587c28f531fac3d4473b8fd61cea3ffc81310091ff640987fc8f4f204c3d347f390261fca3dbc8410f6d1fe642087fe8f0b21043fc44998f0a1262406c78510211f8e3c287e28f9f1e143e747b58f0a1ed23cbc7850f2d1f863f0880e8de7203437947cd901a1f323a2c80d0e891876417861c8dc720bc3714793905e1e4a359c83d0d65206e41d86b2902b20cc359480b90721aca3dcc8370d65193e40d864e8f6f2054327461d9016187224cc7b909311bce3db849880231bcc00846ef8dde0042375c6eb00211b9e37380108dc71b8c00846cd83161b3241fc68521251f7e34390948d3f19c434f47a18ce240b23cdc04520c11e0e338902e811b0184046408980c202222cfc6730b3d1016033840484a70194129424b80ca092a126c0650499093e032824e8eb701947ff425180ca0942189c6ab06251a663388698898719d4261408780c2021a042c0610109022e030808a8b3b19cc2ce45a58ce616922d0c6730b41168e33985a2898f19d426344c18cea1302262c67509891a6e338869a86331aac18c43158d560c52188c6ab06211d560318fe882c3018c0b0415f80c6057a0b2c06302c91d461f481668dd3002c3744733827a4652398c00b18ed1cb60058c6e8e57002c6364727801631a2392c00b18b91c7e0058c588e37002c62947198016314238bc00b189d1c560058c748de3187c36346ed827606fa366c05b01a605ac0a946c98ed21a86409875a8c83188c14245398dba0c847fb4535814218fa0cecf4505c63b120b3c11d055242c20abc7850f41052e4168730823b002c633800b18d6059c0a5918502ae1ad435c8361023a017c643800b18c60304629804f03320d3c0ce8c5101a204a429a81a318e2111c86e45358016321c629804f1966438a0cec00b18be318c35c86a10d6e454406f8c4f0512426c12c915d1472068c52185fb0c060674638450181821402299c28b09f3031c168416782960474643865b0cca40ac010816721350fe60058c64829714d40a5811c85cb07d47fe4167834613520a5cc8705c9047608e9185029614e486c414b8016319c35a86b902960d8408e91850d56059c68c8d09069e0fe20b3c6b50d72052c1b0816702390fc60e98204841b074c1014167a30a002c63183f118fa13e20a5c535047a04740a5800b18ee002c8c281668297052c08e82a7227d052e005814b18cd026e04d871b101a1f7c299414b847a08340a544ff8dda090a106c539023b083408e8cc3197e1ae435a8361069e13fc661420d841a14d22fac6810dfd14d60058c668a0f0ac432044ff8d56103e5578335167d102628384ff0dfd059e3558c5f05fe059a106c00b041a31aa1fcc2ff155d083608e820d07f2002c2078c5c87f31ad435c811d06c20fe40058c77203631c41a786cf1645083635a86b906c233b410684091a3913e600586ab18ee317c30082ff1a990fe608e83f900ca0ac4355825303aa10440058c9d18b910460058c6287f3002c62e83f9081f002c17184cf18a5102617184cf1955101e38d809a87f31ad435c811d06c20fc2106c50504190fc600586ab18be318c80d82ff081d047608e83ef8016315208ec00b18ce047411ec00b18d5047617283f1023a069c0a5c00b0d7231dc80d8c710e4e317c0a58183047a313a08ec00b18aa002c633805b07e21aac08e8065054a093c12a814b230606541fb800b07de31aa1fbc0cb089e02c21f7c00b18ee112462e805107dd0fd6065815087e3047422e82a50c790fbe0058c5d18da3164627829f006a104c05d83eba31e01ca1b6c33113710b960058c5d05c6314a0cec6cd080d047608e800b18ba314c1718c66823b046c1fc811d21b1059e3008aee823b002c3558c6718d631dc17f860115aa133c80d411b8016317a04cc2ab05a1003e40687248017417400780990d5643d4005811b023a003c0b382af056e0db4859819d0c021bc20b3c6ab01320d2c007411da272003e08e91570016047466186ab00c602640b380210236003c67991851a0e18047f38c92801f003c08e82251a2d047682e800b02360474172918507de321c29a811d05ca) (q (ReplayFast.packedGroup 6 0x18487e886c90c71dec3b84333814a3bb469688ab113a029c199834110c621c619588ae90c70464431814d10db01840318e3490c719f4354886710c6123c28a832b05d61dc43bd88170fd63f842fc8870866702947768d2d1156227408c80a706661b742ab8527069621b433e887b066a4234465d075108921b60308063029a21b446a83351c6921b60a68519091e142c3ed87811032247a435d14705d50cce77688ab113a0d34052801b1a5a0494093811900c2018c435814d1ed221b446584dd01f238246ba9135005602d402a833319b921b60a6867d1a5a04648a1833510da23527b4c06100c63da473e486d89b21bec89c486b8cfa1aa443588670a26123c26c8fe310421d943de88170fd60b6c25a855d0c1e15fc0f383810b4621b28a4c2eb0d22451e37e882aa28719f40a6830320ea1df289cc51300c2018c24784d9096e3da60b88e3c9ddb0294053834b01de227408c91391156227408c91470a32053477648af866a22ba776c0a50036049409e889d1156450c07786a9024e004c00e82d9022a126c77690409de7122421c4eed80ce0474054801f00c63da47768d9907920f748258ef2a28f03bc89a833510f5450e00d80130cea045289fc5290a1544e689a910f866a23ba776c06700c201940318eed1c663b846cc8419016e0974456c02b00aa45fc41248ab913a006c052812502320184031910f115a44e445586bf030544e605280a700c2018c1a091378646060a89ac67d05ba237c17548ab91560d7e191835ea257018403191278d8a060a455c8ab0cfa0184031832b05d61dc40bf91238eca444e07782dc9ed301940318ef11ed20bfc7c948ad80360294092910f113a029c88686bf064a0c8c1a088aca21f0184031813d02fd22b60329109115a223c1958f670476244a886c06100c6060a884c6870d3538ee0b8816b1c75441e4028844a1ff0954053809d059935166a284b49ceb1a1c36d869a9c6b39d40b88e34a1fb05ac0b68e149ca705b472950f9854e43a2850c6a30c2a18a485050f78d761ad487ac1e103c619ba875c66f03c64152874c1d3042d328e1b78ca2a1c7017c2238798a1bf151429b4fcf8a9a15247e750dd818e09b404450db8cfe1b4a86ccf9b079e3e9286bc2a5059942fe2278484a177175c5bb45d18ba2172c5b850b7a292207a822c5150712411285acffb0d1d0dee25084cd06f619ba858c5610b1942be209840d1c2d42b66648fe2a12b38740998e06a10f1f3c38450858db21a1c178869aa0d700ac2098070a0d3011408950638c020fea830c48f2009313e01d8c4ea0b3019415780b0a07312c4276472187a612c4390805486170c2c1a1503781a2035c70447218e4203f2819c0eb213140be1b780430866022431083b8a05b013c86e502b83260dd439a8152a03701240134fff8b46187c310808c9fef0a440e58257047d353622a8d4c9a1b06841868d0c9fe7181c194823906210b4e063808885970b4c05082ca8a5f14bc31586d09fdb0cd47f18fed21013fbe04181869fcf3f9c1b14fe988be40927f3cc750ab53b162af85889abb1e143f64d5b8db61b1a08bc0df02bd044608b8015022135662f2880e9aab0e0425a4d53898219a42ce4d4f855e0d226a6c377078d352e2ad855706c631d41af43bb8fe2200a1d8c3b100320eea6a4c0c90111351e3b682da9a8b1f0c40d4d438c2233d269ec7bd0fde161c32684b49a770cb41824d398746131a69ac6dd0aa534ce19882ea9a63202c3ff860a9a5b126c2614d298752168a691c77d1a3b41bc16e4d1b86520c4a68cc3810981345e1d190689a2715d40134d118a521432687c6790d21343615783469a1720843484d0782161312682c5750ae6009a681c31d0d8d338628a8ce09a03041c2614cfd81f205da67dc7ff1015190e35986430d2133e6664868c8faf1e9c3eb4cf783aa093267ac05f00ba33a2679ccc90d2133b63ea88230d2133a62b0860a99c3123c2874cdf855e0c3489b4cdb802a07fa66cd06b064602c4030818298df06f4637806e99ab010c0434cd187fe43241b8843c999f01141024ccd82e201ba665c6730409331e0cf80e502bd3316311843a9987028c050863c998301bc63781be800b400488a8004997f0b3465ec0af090932ee06582cc8b8717042e1866e997315ec3374cb785520d2265ac0ab024932ce1bd83790cdd13fe02e829b05fe13fa0cec19d1f1d32c622783c6995f126c2604cad900a1f542844cab864a0a2a654c48f0a11329e0d28348994b032c1684ca387c20f1a650c4430f311d9e3b382de993f16642f74c9b86b61b1a64bc055192b45fc0384c938e121ed42374c91808a323e06e813d021932360d3812485930aac1644c8981961212641c29d22210d661ac86c698ff0bfc0ca815298fb0d5415482d098ef0cfc0584c75855206a41fa4c6d835231b2638c49b0eed31be800874098db0adc8194c6b883601c2634c701220a0a1a633c0250409319616d87650f120d42631c54d037d317e81f820498bb41343754483889e120a140c28104fe1b1a62cc025076931562a381bf22ce44a2629c79921d511ae3cc846a98a30adc31f4c4f896203f259dd06503fd2bce8948cd502a9003e00786ea95e31b6417c4ad588ba4052566c7b70ec50a1e0c980d722510a0e14386c505052b0e1b783e1076d2b06821858c800b) (ReplayFast.packedGroup 6 0x183c310890119f633d2906c5df0d31482e2e781f10c323b12904c2a70435481e01080150409481606e8015004634b41db520383a60862868d0d100a9022e064808a8a0f11642835201835214fa8ffc045022947f61c590b0a3f747e461a8617176d47e6309861117612496493892509ba24c28fbc99912ea0e2c4be4b6f819615522e8cb730ba22dba8fac3d90a9a11ba101c1d5040547ce0d1811687d702ec22283eaa3e319bc1b991ef8af2009a8c7c5b9231d47b60769098a18b039489649b383de07d44d9463b81ba431231cc639015e18ea8f5c6170b0d47a628a848f0969479e0778d2ca3c306348f04c6f816e31ba8f2c17102d638f28f1c6d90ab54786060902ca3bf06340689128a3bb066c89451db863e06028ecc171016e01c28ebc6690989097e12f8072a3ab15c42ce4c9b86ba326a37ac6f508d9474e11d8fe0a3a31b742ab51cf8c3207e417091cd9dbe163a8e5d0b722dd4726098818d0389446688c82dc8d971b2c08d48538a2a214a8e3c2211e4547162b086110b1137462b8859e9b7f37446df51c38bde17b42b885a2a383157c2c351bf8eca0b828dec12f1cd946ee33c86d0a373188c041843ca36f0cb484651b583ea0b6a8d9c8710d2535966b28d6302da35d26b2c17102d635928d8c1f90c32163a8d7c03100aa0e443c98702a35b144c36a51a981ee12f2566cacd05b5469e10f82211b9d469676f82da9b1f37740988d8ea3470cc440991a186a21e3c4254dd1843e37427f7c3251fdd4676068902ca3370c6c1b04ea19d4235ec1148e8ca32f08941108f1699971b0c66551938cd219b40f25191863a0c4a823d047078d463e22e83c6a1d316fc874518786e210128c2c1df0429460e18f86c6a303013c0cd871ca2ff12841bf866ea2fb005c08651738326035c0b5812915e5459e1d780450b454596337845906fe10128b0c80b0ffe18128afd15f125603dc501515f81ea03e44bc515d842e007405851598d560c6c36351578c361072828c6dd20a112e61c487c5097219342c68edf05b91f163e291558eda0b7a8a8c389229f15842c348f18c8e23c28a4d0b3056e18ea8a1c6790d1944e636291358306060401f80889c6715c4719510f8c3601b487fc80b0f4e108a7cac5130a521422770c3250c46020c1444395872a0e9c0134eb99e6e3d143008f4e913b08447a6434b8db6203a0cec89d06820ccc05380a50696029c00e82150152019c032891f033a0cd47b389110c7a18047ca425d84ba2272719c5e10b39223634185670dfd21d600e821484bb0ccc1a0888d10ce21d447280a700c2019400e80630a3205343548ee11c663ae412e86b30f020c0c17182151db53bee23c855a92071f0c25a48719042213e3b282dc868321a4199884f123621c444e83411119225e16e876d10561a421a0cefb014e007410a835d06420d04436c6210ce61b1a1a0c35506820c840308065003a240c66790ff05150d06030806302fe21d444b886d05fe0d0287fc67d0c1e24447fec1f50ac217647fe4efb86423be6030806505120a0c3108eec9dc7162476fc7f30ed13b5607a82dc90e321c444e4e7382da382a41ac33510690d060308063068221b2438c8671dc621c2735c6911cd32084718c76505b521c612a8013003a39a487f8e3103fe21c2734c0a704aa0274030806500c638bc42e8ed504be0b3476f4e3180c2018c12d82571c6139962b08588912f39cc0b68e7300c201940b58e0e90d3029c052806706960472427c84f10cf0c8c886485f87e6181242ac3f30a11136e26d8853891e12da428c0ef0309213e177884f0036004c0868d2c909f0bbc428884f01ea03e4429484f909e03dc433485190aa2144291851510d1215600d82ef00260434199886705de214c03080631cca04c40978d8490a3006c1778013021a029c00e821506660294032806310a2217c42782dd0ec61dac3b787c310aa35e46b982e3069635fa42ac12f027639a41758647096d214600d82ef00260434199885510a20b743b587c300c2018c7328897091e04c425b485580360bbc009810d10a93996732816d1c0d215619980a7003a085417788550666029c052806500c60d2c77c8e691cd53be60318efb05c63be48874efb9afe04cc7534ef9829a39c2734ce6905fe399242ac06310aa0b740a687631cca39c489082e3060538d628e87b89c4b0fcc30548f1896e22ae16e887b8eda1f12438c06100ca018c7158ed504b23b5a42ec013003a07fa1a0d13905c639940b88e248667029c05288ab066621c41a0834b00360294092885d1cea21dc03080631c692176177913510ed0d0643883331156227400d80a5024a0464053809d00c201941a088f1226a21ec17587710eca0b6c0f381ef10ba3bd6168828290f71a0443d48f191e221dc03188eb029a3ba2478c0a9014e029488486d90a7e18f44788ee390ea053447248f180ce01940318ee31dea3bdc77c8efb0a8e18044785135827a21b2438c89d226a21c289cc06100c639c40b88e2ca26b0ccc44e91390db644d2665cccb051544e6052801b024a43f4199891aa26b0cd449050fd85de442283ac80b0fe6161a739c06100ca018c71781711ce53da614480a7013a0b42776c0131ca700741024e359ca63ba2457d0fd1c690cce05288ab113a029c776833310d20d2c45748d58cfa4522457d10f10db))))) (q (q (q (ReplayFast.packedGroup 6 0x46ec27b92b6a6931a8c9a4851717514d26359923709821db42e48669098e168491cc0ef24714d1e34785c91aa54d1628b880b244648dc3d3934387ae10729a0c0ab035241c2719c61f1c654c56339861f2305468693f833123413e5628986a510621f4440587ff0a5234447ca81490c9a191c30586d504724c52287c1490a1d4cfe352861510623fac35986fd0eda23cc5fc8c2d16521a0419882eb24fe14bc80882dd01a2458c31691e090a31a8c3538c0c8d431ee4405906f0d420b7c132806910a14cf60f782daa5c31a9c970533b8a36144c5e351f18d56009c16a91f0a6732edc30d8a94a66f0ea4260533586e2100a999cc350bae2df2998cc350c322a52997c3a9195d4cb601f8084a6570ea430f8d290b3a079c2e4836aa65314742898b9a9cd72a0c60b81f91cd6130c3bb810716ce13a44c85327820e131a992ca990c3230e268ccd190b194c8e28e851317314c8629492e2a63f14a490c4bada0aa0c4c157824c97432eb4289851d17412eb65d6851717f94c76231854ea6373d1c1128ddaa6332e8c28b8bf4a62f275428989d6a2471a44262912310414c561948314a62741bc3f882df0a961632988c4c1070242d2987cffb0d194c3633e82e4a617011c1da5309870203bc983d15521614c1634491f08a970e0407784c48a87152c1988fe3103e150c7f58812a6074c0c582852513ad4c0e28e851f13a14c0607784c2a5ff14a43ea88451a22346e84681491a354bf65e68517172928063098611171927fe4ff85130a3228024ffcbc30a3e27fa37cc6f90d1d4bee1988c64a16b184485a914ea18f4adc86392e2a5f30af4632490392061fd2975c52325d54bde821914ea5eb145491152eda5da303454c92f38d4e4bc630c92ef83f2403a976c5150a362fda975c5150a3628328c1c6ab23054ba628a852117414b9e30a881aa5cb2124971c6290cfe1b42970c48f1a89342e40b8d0aa5bf1454290851b172d4b7628a851b17f94b6e0a48314a5b307e494e52d782c20d2418a52d5847233a2969c8ab09794b4634187b69a2716942cf83ad1a254b3e335882ea59b1584352868105b61da43b187f30f6e12a485852cb8c5a18ac964c0d123c14b1e0fc92c59cd23f8a961c1f91cd54b0634888210fde1d9485884b305c145462eb9150a57f07e416d52bd896242c295dc80b0ffe4ada95cc1f905c129663088a58a56f159c3148604a56b4ad430c861714b54ad6545861b175d296630a861314b14ace036881b0f521082958c4d901f24aa24f7d2b1256627bc28e8a00a567147c2928b8aa563148428d852313e54abe0208086a2ab45543fb52ad85720a12955c4d9255323c444b52a78c2618445d9508ba1161a32952c1e705b54a8e3b5876d0f861acc32584baa543123c33d529f862206840b0529d8d4a158430890430b11458635285610c22458294dc57125331a2433752979d6a2402681c6ab1a05496e92d8690a52b4324226843c96cb25945b284e9131d259627184e712c94a4e05683489a0f0eac68352918642356a947d1c30b494a361528252a51700840118253015e432293dc0ab015a49ea944c0230032044a943c32905d111ee23d80b0a50b03dc16e52838ce21b6436352818942009a37bc0f70ded33a63088ce8a4ff1a0419886d2a4d703bc0a481848cf71a942b3867b102e49aa83ed07d060149f6354904083a3074416e437fa1920dfc1b8859c83c7078c0ea859ea4f7094c01290c899db19e426c8ced24b148f691e8844a4f3136426e8b66a4ef136493ac4dd16d138ce1cf8e32a4e7067c938c0e502c149be0f383810b4549b67348692a46f1a8c91b526b90421a3a934c8210d2541e683c84baa3ab177c8ea5267944a03e45f452658ec60b6a931c62916ed49863148c20a4bf18a45f2525d81f203dc499525ba37e208292cc48f1f29495e01382d724ab128c3375253891e338483c84b4a4a314a48e5446b818a11aa172c5d905c9493e60f889d184d436686c8ddca49b1844592524b80320812328c6510d8d4926163828c9ab719c46ad5247860e41f416d460d8ace18a430643a1874210f2922c0f9248721c47f148478ffe211c3695241875a48fe0fe85a2a47b208c8b7523b945203e45f7523983ce0b8291bc7eb104245ba698c6a51a6148d6196881ca467135c26c8b7ea4632084346522f8d1217b23e2c7c5097948b60ed82ad04a548ae06f8114a453075410252278c22287a912c61117bd3ad6352861124493ace75985491d6948962b08d30a4471a8c33c8cf29993332434952218d4a33ca887c525221d3fb63408fec998302dc6604c558322315227fc19509fd21be354886e9083187c42051f5817e47d2665c6c1199522762e9889c8ddb02f437650df8886437a8fec61123f9097e01a825e89b7145426d51518c22454285dc5cb217531ae05d8c6aa43f032c85f502b81ae40aa666c033199934462898d10907b0a6c41e4839818620e241bc02b106d48760ee8218a437068c0b051d980664762858c611216148661988812a07b06a44ae4825816a2092005c00b2079320602d805f1901485e35581650046058c05690c90342047290ac1a323d9484e36c9108a4230bbc73a475b855a1d6a434c6ab10d1483e02d805d060d33d667a890e8563117c15880b099eb33d4352860f1116202c02c805d0d4207bc1324cf58d4a) (ReplayFast.packedGroup 6 0x1082204c52d18dd01ae428831f11ee4d2440d86b310621ea43e187e90eda1fe42048b631816239c4748a7b173e304c26b838508c6351425e90ff0a9e10743268491092603ec03584470a5a0b6c0f5825b0dce181c3169110881320c47f5881b0fb2312c2048b5316d7135c9b84b53970e4dd45bf440997722f047ca86810a5210242fe86d091ef214426c88f70c1e232499f867911f3123c34888210eca1ef440b82db23d2157493748f789b24d0a210c31f09ee2d440b48bfd08411bee37d91e888434b7c42882fd10361ea43e187d916a62eac5b58c2f11f223dc9b58bfb184e493c1c28681200a1bfc1f9842126d2065c2b7856d006603cc5aec1530e6e1baa5a9c85124ea4b7c8564b5190a22e245a98b7916ba2f345a88bcb0cf2138c6794b5d96f22d72245c48b0d212d765f5934309c641945ae4beb97d62e4c4778bf2a68721448564b7996f2186c3098a6896f32e3c30a8a5496a72e244288b8b17ae2f645a98bc317a62de41f9867d19e6206c91b87a907a24d0a9bac3f324b14dc61c292e0a6c7123c408524f97564dac5fd8ff5184d312e6038ce117820fcc6255233891e3fd28adc017004a0eca89fc6a70d4a2fda5c4d13f0a3a144c5c4513f9716145c5e15065a446138c5a18b5111de2d5a6a3c3f319d92146352885099b3351c3214c07891e44fa5fecbfd0c26185452b4bfd974e186c5414b799716184c5e9489d863e4dcc30f859d0b3e0e6483293588c972fa430a8a6a896b0c7c25a93730c3e192c1cf85a3167601fc02281848c97187c18f84b526e64dbc59d85a326ea0e642cf85ed26de4d9c19f833d078a336225ac61f26ea4dbc9bd93630b3a167c18f9387214e0cf48ad8329073e0e0427b84b52696455c5f793711846301c247938309ae48cc5bc8a5121422e1a25ac61f26ea4dbc9bd93630b3a167c18f9387214e0cf48ad931506ae0ca41cf8381113a19f45fe84d90a361a4441087bd23d212d49a6864b19e52ff69278bfd0bba2da25fec6391f664e14930848f17f922762cf81e709ee22748adc68922b5227633e889d26ee4e267188842913b22745f3537797d2497c369536f8c3e006403f83ad219d308e8ab8c2326d622346135363a6ee4dec9c4839f0b9217b403183990d1205749b1848d073e0e0427b936f2696455c5f7937127064e3c26b8b82a71f2a1c9c6c1ef201d4e0e9b88d44a6df018c1cc868902ba4d8c1cf84f7270649dc9b7938b97b2138c5ae536fa6de0daa9c1c48d07024e0c34988210eca4dfe16d81ef14d54dbe9b784e326fd4e2630f831f0b464e1e8c581ff05aa0c42603cc13181629ec8508c06a70b49dc9c1c69310421ef425a851b270314545fc5377a6ee0c341cc8063073e17b4344815d26c616649ac85bf23254dfe0f78a46a6fb19f41745377a6ee4dee03193798aea15cc9ac5377a6ea0cf40ad80630c3e168c0ff8025219e01e405883c5077e17b29bac6df26294dce335857517594dc628d851517f54dbe0f78a64a6cf0c7c189936705aa4d629b6c11323b54dae5fd848f17ad4da65fd8bd70a2a12ea9a0c0a526813bce0308067013a02a4779536780c64d72929c51524a54d969a78310a6c719cc8f8536180c60294053834926b94d7e031801d175948be917866e9fb314a431483f31fb14d76189831500ca4d3a9adc06300ca0c529acc31f269e009c9abc15d17593ef62a3854d1f793efe7dd85491f7d4d3e16a82d7004d4d16031806103094ce62ba81e4a52b144c60751578d4e1a9460546439056190a867d29508752eee21d80c909112986152824c81fb03f486781be92bf20c43e88ff4922b0ea48c348ef87e63e5245cc6730d560b542ba866e89ef22e43d384f691932324309861514c1232654c861b17751e9e6248615153913de45c84f712be32bc1d48ba10f4e23bc9a28c128f4f1a9c1d183a90702202c3d3891522ae4ce41d488c92689455e5e08a9f170e0fcc2319156922b24549a28c4a92bf257c65783a917423044352880b0f4e0e8c1d48381177e4ce61f9841d08c62e124b5d08312d52586638848892bf214460685130f72208c65783a312ce3f8a45cccaf075222e445fd3390c26185452e48b9995e13dc4af88bf12c222e41d1934f26ab118c5b0534f8d4622e428e8381063e43fc034818300c64d1460748b987522e7c45c934492c30c7c7ca83f3075223149a28bbc917f257c65783a909ee4ca41d183810d460c7c359876d117e258487f80692226061a4b0c46316f922fe1d488bf268a2ee24afccaf07460ea427b934f12be2e744b0851d24454d4e841898a92c3139c271908312c14d462b386291fe6436a4afc513063e3e541f9922309ce138c841895ea69f19e435193290f72208c348896789ce138c8418966a69b302430a8a78a697311c30a8a9aa6934d24309861514bd4d2654b861b17714b6e11c92daa67f4ce43098b9c89ef30b45fc8caf184a13dc18f933ea68b0ebc1d1839b0ce61aac24d8d2d02064d14343802705aa19ba9a2c5750ae2411a99fc3a9268e1a8c3558ba9267e30ac1f985171ab61b6c40585950ffe4adc61086850d314b3e2ce92cf0b4913de9a384f707020ea41d193470d462ea45b483f326894cfe5428ba90a2e4cfa9a3c61515094cae24684c089ef4d2433c861f268e1a8c410881f10021fac7f584f70ae24caa27bd2611842)) (q (ReplayFast.packedGroup 6 0x440c8fe91db2466493c92985610a2601ac881831f0fca3e5430387d90c02301c0a486a0a49f493c929c1b91289493e289880b0fe6493c657838103f242c2927c1b912f948ce289895b167228fc0fc880b0f721fcc3df90b1070232bc0fb8b16a3b729e460481f923b64d4c5fe900ea3b748345fe91db1791483665793091a5947f64288c11153a1b5e28992ee8c0f14a428987eb1062210c3e887f90dae301c303832925b5476e07b8766a2074cc430a861115191a860fc86a0a1ff4e2490c4847908e43f62b08606a1d718a454950a183ea329a5d6c6ab21d62eb2832c6a525ed40ae0fc91b104ca1d743fb4bfd8a362ff2802c51b0a262f127f9c6a70d4a29da6a7c1f9194f46947324c4b842216b223dc13d030111ce239847a98470e046574bb7a10629a25bdd2bf12852dae1f9841c96a74bbc52647c187e60e2c8f492530f8205243ff92d520a9296652c92b496271a9482191fc9613440c26a4a618302060c47cc03f0225239e2ce804903fd1f9635292e68f07115c1ff44b5889a0ffa1d6c7d10a1501ae03583ad096a0d2a27bc2ef0f0512d603583ad096a13dc36d93150df617942ef831f117e21443f5884311ce23e453087e516c223bc5c247e589ae1f92530cbf111de2f223f2c4630d661db43f587e50a9e29841c292e10fa529865f88529179123e65f48b7d16d63022473cbb7177e2e749908bb4913b118c5ac488d8086061226dc0f71156136a3e9d33d14f10eb644e806b09ee0eb447386fb0ae2214445f86b30eda2d4c62543ad8fa6214425a84f7075a1bec47c8bf1182222fc247888d188923e642888bf09ee1bec3f58843063e23e45304a81872a1672530cc050c5249fc58f48f99f2a14a41f992e324322c221d6c7d3113a12d430f936f075a018c47c839f14c123e627b8851075a0524611806315020e04589839902ba23e4428861f1a26079c8074b138a261fac40d88430fb22c4c5f8848f25c2135c4468b7a9627144c2948c0725c6497c93f8b1295034dbc30f8a61a6f2167247cc4f70a362f223e9c89d0fa612d2473c06b0d0a15c418f861f26de38cc1d6859f0b3a3bcc0ad839926b24e1c0e9895d0b8d1f4e27b933b10a21f4c45f8a608fa713dc1d6814911ce4cec32587a7269a14a460387d31501239e99d885110361f645f48c09180e312244ec06b113a22fc47386a50bbe12d427b816905fa1bec359876d194e016c47c933d153923e635288bf0fd6210c6a786a50d661db4820933d14ba29e44448681091e23e2653c6a5117e206c3ec8ff3194e2fc27f9c6a510361f64359876d0fd6210c2ef8d4f267a3fca6a7d25f24fe2c5a653cbbf2466304259dd0551a9e0c4a44ec06b262a1a5c2f2861f1de6239c2ef84b509ee0c7c9b78b3b0292227433582d503fe168c1cc934e96774dbc03593150d2e179430f8ef309ee0c7c9b98b3b0b460e649b3934f063e41545d682af0042329c0a2936c913b2274611c6b10c961e9c9a68615180e14a454987d925c922763528c230a36206c3ec889d153a3fce28d8c0714f122761658ff3167e22745c24ff38d4a146c41887f910361f645a88c071809308e5fe8a6b17e21a9441887f916a22f925fec5131791239e47388bf096a13dc42886fb14c31fac624884314c22a0690c8b3891cf12d427b806b262a1a5c5f485e511cd29862948c0891cf0b2c54a8b3916fa227615e84d71ee512d6616889d17fa239c03586a3184a308c25a86b310621db43fc831f17fa29843428a8126e6312e952859e98471a8c5fe806b0bbe12d441887f914c32fe45d48c2107e64ada25ac4f7096a2f5244ecc2d11ce0eb49b7806b11ce298461286a5063e187c9a387eb10864dcc2ef8b3b24c2168c1cc93670652436c61043ad8c3e0c7c967839f075a3bcc44e4b89857a468a473c06b09ee44fc47386db262a2ff437d8b8917aa05245fc881b0fb21b6c2478ff5111a2e945f5c68724192e2636d913f17a643f44c88b6381ee41025a9c6bd101d2a0635e869891cf29844738c25227e4d1c40d87d90fd6210c0a48bf9185a2ca42478ce10d02072493f4a61a702239a474c7eb10861b4237fc3c116b112d62908ba88923115c20241f781ee136a035c4b500d607dc6079157269213dc37d881b0f52124424786ff11d2298454083f3200a151420e84b120812a069a487b920de4cf452f4a6189ee1bec9a483c1184523a69a487b920de4cf454b46ff892213dc37d91572692206c3e1848f096e03bc3ec8c2b0dfe312a248c4f717dd07de25a81f709ee1bec99f849111d21364296933f14ee190c3b6933c91ef1af42d241d583aa2982474c4f71791124689f938d14e107de25a806b11ee07dc26c86a709ee1bec24890ac8dff05248ed46f78ae21682248c6a7092107de6128bfd091e1a9c27b86fb10622ea433e8b5303ee0f0454041f78d4e206c3ec848f1fea016c3dc906f10621dbc0b482fd0dee40ac37f82db20820bb42b781f700a223a25a9c5670f6d2d4685086290ace3fca47cc6a70f7241bc16d803910361f6437f856f11d123de47b88e709ee2de435386fb16a20fcc47c938d14dd2d46353938d14d123e618f8f9491ef13dc5c848e98d4e40144028ff5032e15b40698b5c91cf13dc5ea46fba5be2e22035c4b500d514b635290ac8923183c33e88f8884319f437d406b89ee0c7c5a892df00d6) (q (ReplayFast.packedGroup 6 0x2c2035c2e504ca01ac60c438d82320bb2132c2e504ca01ac1c68c370a5a13642738bdd2106265a296c06b04ca0b941c68c37151607bc962438d85ca01ac1c685630cda14b428e856509ce401484184c112ca0e744b845658a5a144c2b1866d071a0b9403586432646236c683867d0ac9190e321852c8acb15949a7452d8ac619b41c682e500d614b4841888309ce259469684c110ae042c1c9934e8a5b01ac881838d05ca14b426c8bde8ac70b94035856300d6216488186a5110b126c52b488380d60b941c688850cf2440c910485985ca01ac802838d0d4a0b94035831f110e216426c84e314ce2d5430a87eb1016210c3ff935107822f6a42cc6a5110614b430a885914cd220e352888314e5221e5f184d9110b1a9454888838c2a42b242cc48f19da17dc685464385ca01ac8024565872e448a2b1c51318010e36035926f05cb0e34612838d05ca0b5c16a866d0ac6159432184c3098203bc083810b07022a0c441893d004e13a41c98a4a8c8715941c692c715091596132838d1855158e8ed8a89071b0b9416b82d50cda09944c2838d0ac6130c2608107021615944b384e7072621649a745659226268401384e507262dfa2b1c9852572158c28992c714ed158e95c806b2206190c3b682db03f23fcc856438d930a476c1c684d91ff62fb453486a326764bba1c6d1db130a19f40b482fd16ba21446138a771532221c4428a69091e14a468586910ac61594410881f0f7a1de47f591e9096e301c846838d01e629d2613c85125e12d7628d92c314d129d60ca8b5c930b29d44c24a8383f24c1a53ac5610c224c32538c3c3004d295e89584c2930b476c172866d04ca2a6c2b086110d4a07e498992950f71152e28b8ba685cb0b9453a826500d6152c89f8bf7184e2a0c30c849b25de145c5d3867d1cd5257e352851712bd152e17290830936261430886a514ea3464538893d0cfa152c5258c7114ae34b428b912b81de41022a5c5d709d242d42a588969a331a841724c29a34a16225ecc6890cde2b362bb91ee930b29d41328c2a85cb29d41728a8303f2476c5668c2885cb158430891db05ca476c53a898495134b044c2c6110d4a2f6454489850f7241bc3f89268976f0e049954bad872e131253ad2b914ea144c5d684e709b234649798bb71285346695c86110ac23464172c67905c9346695c8bad09ce29d428986a72256346468dd083128d346630881f90f7241bc3f882e1216203bc95e4c0da106250a5d6ca750a261a9c95c806b220642b2584c48f1042207c3bc8feb1a36142a53ad2b914ea29dc60681f9159b17641b54a75863e346433a849b10a201ac881908325721f949668679159a24ec8058821103e20047f5935114ea1a245d6815b024a2c22966c85114fa19f45664d19a57244ac33c92cd09b23fec68c52cda57244ac966933b14ee186491152cda57244ac960c6790c223ff2566c561159934667fe8bc6959b07e430c8acd091a07e416d87690fe6346295cd2b90a261a9c1328a97249d4af61c084c6a573099460752758c223e52895d1db10a244ac93a92ed0c221acc405876d0fe649849348a7ca4eb44ac5378bed0bb24b628edd1db24e94ade966900ea3b70994615826523b62a6a95ac6811009476e8ed8265152e146c8ab92ee962707e45894a978c32184454b527580d649be1328c3aa4d318640fc92b9257a3362930c4d90a3633643f592e10b0649a2929c48f1a1548ce3e89362a3fb139c4be51db84ca2fba8a0c5152281342e33e8d0aa01b4b0425684af260d3fee30c861114d13e563468ffb1cc92e8643d84ba96f70e2c1c48b4c96c72fa45358b5903f20b6c3b487f30bb63992132c26500d630641328c2504ca2a1413281f916c648345ea4b6383f22fe430886a50a2a403a4c2d2dd17b11f9618f802126ad1b5e03f81868beb4984616426580d6099490885f50dae265c3f28bff09b62f7236bc5f500d6099490886db0ce248cc3f290050dad1f9636d867100d645643f286248daf1a943dc87bf0dae2f7c0fb89988daf26145b18bc48beb099436d867100d6214436b85f524662dec99d87e526512dee90887b920de1efc8fe8b7b174234b40778d1c96f707dc5bd4ba1a57e29a22fac5f517fa181e0fa920c8beb158430892110db63e543dc8ba10c0e123c2fa46078c22181a5d0d06f174240340fc928512752e868ed8a628daf2144035826517424c9460686d715312e8636d861124a63e543f28ba0a4a71844895924f8f7207d480652338c1e460a8fed2bf14ed476e0fc900ca257146c2898bcc91df05240c047e58ce2460c3438c71093632bc68386991a5a0e5c2f58103225647c2132c06b10a2099452c87e5264623bc600924f187923be18f8b2f16662c1c4778b1c8fcb01ac1328a5910a2476c91987e523f9493e3f58843263d47f6132806b14b247f2919c06b04ca476c52c831f167e2c2c4778b38a3b709940358a5923b53e563438caf0d320e047ca51db90a2476a7cac5c920c91a860fc920c84cb2144035910304ca30f459887e518010996035831f22061a1c42891fd23b61a8484182650fcb14a428987eb10864862303d2ef14d509962898b39147e2c5c0fc92d90ac2181c359880b1f2a1724300875d0fe60fa434c826521621af4034838108751a86035910310a2476c91986a10372267a350c85100d6) (ReplayFast.packedGroup 6 0x33660108cda99a3060c0c38063181a037c8978047023a31de1b88026950f2a1c55c84dd15912a1e26c8a86984f100c2b983710b451b2e36591bd1b091b2e09481351b210abe157825284130824365423f8c0208fa606c0250042426486a80ad1817432408e437d86fa10125edcddd1ee608947a445038ef6205c2818302970f0acc10b4b8182f2051a5bfc45b078d2d8e3408d3295f30cac57c4b5f823e04fa5aec0d723c12d5616d88df1a652d3e02f844925912ac61988ab084cf186c1334ab781a206348164a7d94fa36a48cb8f0a956b07bc1194a8789c62ad2523ca4b09b2291a536c043156d29465288a8709ae29b253ecb4f14f92d4e7bf8de9044a3d42558c33515612d467a48f2504423772182c32d210245ac1824b4f8456087c6da4b139bc23ddc1128f4c952f127c013810309852a2654b8a89271506ae09081aa953f020c21c4a97970e2fcc26b8c2e9513137426c8b6c94fb3ce48cb8dc6949b0b641b949a3808e044a4cbc335154926165c28463177d24e63b9884490af0384071866e8c87190c79c82291b8d1f969c4927e8f83084483346a186562bda27ac46309e9190e11382311b6913d61c284d71f9111d691e91ba875b14f42aa433d867a31da1bdd2e925f9081e035820709ea1b742ad910308f226141bd8851075a4ccc23a84dd17da259c5344475949a2d5c3e08b5e875b0eb42eb90a0875b01ac36e855b08f217646a78a4e86f7081c27a910308ea311c03586dd0aae190c293855b08f22614433831f0d564a0c908868708621a640c181870b9205240778265067a0d8415c83ad0d420dec53446a183f20b743b487f30e9646c41e98236875b21445ab83ad16bd11d6035820709ea1b742ab855b2206190c293847908ea11f44c2831f0d421f9432c8bef2306303c218848f0a2a060c0c38b83029203bc1c490790a151f9618f899717de0524607848f0a2a2e0c28583890faa1fc40fa90b08d4301ac36e855b08f2261490886870d3217245b18d4f149e137c4a2440188723344200903a89eb081c03584f510ae1ddc35089390fca29342748c0c8fcb19e43f289369273294c2748d1a8d43081c27a885700d61ddc350933312ce2e042749083134524de24d931090af13d48818857152a1a942b08a6b126e19e48a08a78926f29f433e914090af13d4881885717d2214488187c11811215e2ec8d4e8ac7158c26e84e1126d158e52384e9127113d688185631536311c2b09157181e313427a8b3c8f83145497745638ac61f0403545638ac601ac36c910310ae29a451e8a990d020cc453b851514f71b5453ac5270aad215e03586d90d0e215a2b1c06b0ac61f0684190848ac701ac36c9103040e1a1c42886990ac617243e08a7516fa07e48228c0894eb01ac36c86870d3217240fc8e650fee1db417084af096241923e0c7c117d10eb624785150759265e189905920a9250e34485c686f7137c4a1420780d60c7c355837b0cea081c36e86c7132e1892539d1cd05b5265e1bd8207130b1aac0358675063e1b744c286c6927b0dbc1da4207840e0dec035885114e6265c49e87770ac219f4348882114ea130c2468d0a94eb24f434580ef020e0bd44cb87ef0eca29d41c083932162100c0fc8fa114f20fcc52e4a759f36160c1704a7386f6081c3498a5f90421d944d0d1e705b9265e96387e48eef0e7423c8777093a156c35e8435207615524b3c1f906d51f962eb8a4e8c1708e43054207932e0dec33a831f188e1f94696849b210603bc085810309820bd44d082d520ba081c7d08f2512ce0fcc60749a18702311c355935f181e4c1c4b381f9260a0fcc28b8a9f21d645823f2cc470cea0c7c35589a126be1f94696849b210603bc08584c105ea0e0498293070c7207e47d790eb153d268618f866d0982341c1cb9361269d265e035831f0d564a0c31286d906f62616657842d0ab5182e1f4860a92e3028404f834892cf07c452f49658ac218122e6c5cd188524f69638a94910f14542908b9a8dff149c90c437b86f6440c42886ff110e24f462492f51811221e54e8679110d24f60fc8cd90a2a403446dc67918211bfe5f88be914d619e40fc8f950b96175c37f8be4910f29e428a8cf291071a8c3528bec8f7f2f2428b8b908a5b0cc41a842e587160b921bdc37b0f7e2a5c441852d17de303c970838b1779220e0359157152e196418f86ab17de303c28a848f25c2206c1c083890f861f6425b80ef0302061c0a4850b19c2149c1f488830d7a10d423c8b8291071b1c21885588f7f01ac18f86ab25061894035831f0d564a0c307888310a2158c3df8be8910701ac18f86ab2506183c36c866110af1a643e0c5c921411efe6048515091e215a1bdc37b110614b444391570f822ee4605838b23d21efc52c87b88f830dec441852d110e296418f88db0f822ef246dca7b16262e7a443c37b17de220e035831f0d56193e312928286f70dec32747ff8dba156a327cc4715362fbc8ab8a97063e303c28a848f1a8a202c62683890ffe2d445c183c1188513d60fc8681201e4afc87f876d09ea193a42cc5151811215e6a2838916a50dee03586d90d0e1a6435586710ac6155c2ad84c90cde0dec2da8cb08c870c7c0ad9340875b0eb441845658d0a1b6484945638db23bea296c52d0a2a145c5c9452d979614845cf42e587122d3a132c47d08ea)))) (q (q (ReplayFast.packedGroup 6 0xf7c2ce4909863e4432462d385078223142e98908a70b22d42ee88c4a64b079c3b352f78a4233ca86ac0f926493bce30f8ef2a0ef3f8c83b8fe0a08f479497b4f098746354a779c3a921a93b0e1d18cae918b246c76180a9014e029400f801b0026019400e85c91de6411c40786bf0db614fc7ec92d7118a4e147848333027d231663888c4a70b17249c1c80f0db60bc434e4ef39de617244078fd98d7e4432779cfd901521a1476180a7014a006c032801d0b921a6477986bf0a7e4b5c10a83332062171a9c0c06100ca1af435f828aa01308a41188e8c9fb317241a54f0980c2006c009806303060452779c0a9014e18f2761c5c9259e246a739c623201139be0368422923f04bc76149119ce639ba47ac229046208bc78448e58c3e3bcc1cf90d4918b18e448488c500ce247c47a89111fb223929bdc16d037d4de6032806326ef0c6c18a4d138c3e344a9bacd4d196210e29b9c02500460b6298bc61f0b39475e1d491d704bd4c3e35286130a4a1faa850c611214145469878d289e7f175c8a84ad38bb23cfa563cac70a3214544df4ac79382148c56349c393862b4c28f89c09387146428989c296374c5c28f851916354ca60838fee8a974ca42a58bf6a47f18841d7923ea6e30a2c06380869a7f15d40fd825e81e303c416e445988b23142665c3cf1a7d172e2e5899c84bb1964361801d00ca004c0308de9199609726b0cd610b8d446e33e911a98cf012463383b6a6db07d40f78a7ea6d7015450881c6a6d307d440e536787c617ba9a9c4cf027d30a68b5836089331864614401186d212640084d3f9a7e01249a947cf8f9e1d1a9b0c42f19a941d62af9074a6bf02fc8bb53598d764d5e29e8556a0cb18448325271a4e22cea9a9c6730cea290a504c0f714114d0626c84e113254cfe50c84d9140d4cee1e092f2a66708ec183533192864cae1e085ee989707d41b54ae98d06312a55acae9156916b63418211267a16b43c28762a55b0cac7f0835104724ab2992c523208148c633a9008985307e46144d3d9a7a48c2201c3f308063f12990c247062d316600b8c58a28f00fc0464f3f83ea30a278ec6210b3d3c4e1e78f829b7f0cd433e85d320f6451c8b74daf9e2636fc6d74f139e2608941108f1c9e273c4c1158f3e84131ae435b8285041146ee012801d002e0c7c9b249518a5246ea07ec0d1031a03f227fc0411a9106de17f84490c0213fc55681b712a14c7e605837102394c4e24d8d2d0982011c647442189b210828a8d15109ba4c3a988cd2d261b011c2605309866a0c02983c0470219117e22f9132a60b187c2d24b3782e205ac7164aab966e0cd455552fd831e030c19d51df8d0608448ef52f98a461faa71bc16b02e238da97ad2f51c194bde70e816d1cf939de0b68e76a5eb05b473852f3a5ea4bca457c335115d4bd62e985d918614bce61d85cf18854bc62ed8c3a90eb21d40584e4b844a392a977c02f00a9363e6c7813b025e3b22910ccd9021936366c6813b244136366d681311b194bb6010810ca5d700ac03752e98a2e284a973c8570219333e81f8ccea5cb43d4125518788ae461a6c5cd8b1b4204bc75d50e5852a4392970c1df21d54b7e90b83eea5bb00ac02a4d8b827604c46c552db813e02b42424fbf840235da526c01500460ed23cbc02500462932389c7970e25318e0618c629f7b3ef47df4cb58ae2177c2cf42ad83b60ab410a40e9a4de086c0748cb4a04b0aac38690248a9f112c222854ea5b3013c02882eca59b0bb4966804f18b94b5615a821a9853446c3228c28a59f1b6440752cd85d20bb40cc9128a20f441c84052c78cda198426a52c3893e1302960c5190fd54af68908302a5731b6434c477f8efe142a953d35d01ca009a5aac68116a9232e34088cb10252ee69538c370c2e2ee294ac623059549e61b3803d0dd549be0ef8218a4d316fc6514151835205420aac0d30316055264bc3d3082e325a92ac54703221bb2924c0e524351c860168720a48312c41c7523d81921134214808700321012910c12f1d79348e6918302a11b423483f82dca43f0cac18140d981b2034425b5043a08647aa8f7d27f1272419a8efc32b05d1476e31091d70b45473609491dea37b020c66249658c22259287ec61121f927fe97589fea29f188c9204d298c22453a12fc61f1a5102e605c825ea3631b642ab51a587c6487a666c0b719994016310900495b31a8c56c4c0d8d5630328cbd05d02390dd609683749a971b746a5489980b622628bbc3cf006201528b5c2c7058a02c28b0c5170f71450e07c82dca27f011c1d94b57a4f22d5c2718bd2a27b311c3098bbca16f42dc8a1512f8a52204a891c077249143ae77b8edd05c63aea86ac06100ce10ea866c31f26c1424e2b9839b0b393dde7bb8b030a422c32842c51525c141e61918186a08b123c25d503b82420512806c403023940162ba81fb0b3d3fee0c3818301be41a257ccaf916813fce7a082211ba93e56331859c800b00148c44f7f9e6638041108f5c9eef145428b8b009a0f104468387169ea307cc16d4e6b83de4be256cc6a70d522b62732c68924a937a6031806520a9353e35f81869a6742640c14c7780ce31da68dc32d06050826208811d04121c7a68cc6c722ee060a683d0cd227a096408d4c6b806e31aa473c66b03ae239a676c19f01ca049266dc1a12131) (ReplayFast.packedGroup 6 0x1341098427078222cc1074427920e083e10787988427019c04c80cb1c3638742678e1f048602cc6b1804d0b4e324c70c821321c50d0603380a118f631e42659184848738740338d630132090c70687010196386c1ec85352755090e3e3870100ce02640658e1b0166358c11482211c42382c70e83d902761534704917709da00a470b84a5047f166456140999c22477403380a118f631e426584d32309019e6b1806701320894706409980ce358c9d280670b7e480c9cb8d6280cf38447508e2100ce38342df920880cf109c70d8e1105a214e404c84450882388c70c82ab00ce02c204cc5391c263844168823f1c460aac04c80b106820d549bc423f9c22114c7078299084e386c0618d63009a16ec02e833b0fc614e4168823f1c32019c05882a91c2a0b8c70384cf1c3a1b3c70f423f9c224e642298e0f0532109c70d80c31ac601342dd805d0e3a1d5c19d880d039e08fc30082a90c6e090c19a8e148b77384c7088c7d227514e62298e0f039e0a646b184271c36030c708804d015e10fc22d845508ba387c70c8e23047e4e540cd8e06847f017438e8757047d114e6b182210b75109e70882d11d42388422784531c1a109c1f18489234a4a541658d6318f6088470582751c264a0c1794453854e16fc8ae44279d42388422783e318f231ec29c84531c460b443ce8e0f053a46942059399039e0b3415493af1c2a109c2168e191c2e1124300836707f61e7c3ab87e104860cd431b4539890a14e42444875854e21d29dac2ad05860a2a9d7cc7b18f2326c7095399a732084470653998b4e4822750cd63045208bc9d58e0c8b77384470582a5275d08fe1668255047d16e663d8c791d42086229ac02f1c11114e22985b91c41114e2dd84530a6916ee71093991c22114c16885bb23bb477470645bb856a16ec8ae539386de4e4a9ccce2108a631ec63c80cb05560f8c2428e130196329464d86230599438e0c890e2a1a3032c86851dd844a358a87cc0232191093612991910499324e6a68d6307b2151422180c323ba38446498e2107c2385c8bb87090f6a4e8441d4c938186324c9778e0b045243e47064c938886030c64951dd88aa358c8ee8e1719464e928eecd63006215142218da8a04f06448134c99888a112470d8c991c31463e0619037a06e015289dce1503324e5470350f38f6220e2868c2ab2275382605e813b00a908fe14e823e85a3358c1688e091c3640de1ec8e1c85a343cc7068e091c360b4422193bb1c3d0b467048e1b03120b4470a81a5034206a470390371c3e4edc894872f212b1ed441c42d19c12386c061909521e638340288189053e101c3a293c71c0e069c70f854905a24ed40e242d1813e02ac1a6834f05a2384284ad0f327323832704cd63277238540d281a11c0e40dc704904d105938269df8e21277238540d48e1f212a069470381a1206e02f4868918f1c12016c8798e0d00a206241108e0b23ba101a8c7c44b088e388c8c78e18a3bb43cc70680ab05320a4c9e150d187920f9470b803121a247729dcd3bf1c4243cc706818901560a7c9e38e07033e069c7048e1f00b602f49d993b91c224f2c9e6873f27914f368798e0d00a2062487187991c32112c71183e3231f0ddc8c753cb869a32929dcd3b3278e381c05e81a71c3e06241a793b9279307142a38e1ca7734f1c70380bd033e382402d81a71c3e43cc706829f00a2062439f93b90f314f1e87993c585c638329e1ce0f1c2209a465d5095834a42529ccc05b1c12067c0d09398a78343d412953bfa1e608a470653bd884a12129ddc1a703524e669cc8e14a77302b42238e1906ee43229dbc1311c3943ce055821b276243cc6b153b5a766358a10ac2151c194ece09d8e1ca76316fc71053af84d20b32879d0f3045e074c70551c9853a388c1488e110b8a47229d6c2ad1c1d4eae1618e0aa75311049d3c36707f547266b180cb1c3602841108e0d23924e9c10b51c99ac6088470680a1042e02cc6b180cb1c360094097818d009a028c1e383c91c3a4bbc2a687070e0a1d149ce91c91c2a0d344b853a798f631e42218ea11c3d40f61aa903ca04f110c81353a5846238829d1c2e31c294e86205905ea73f063c14a8798a73b017414d9110a1bf0dcc80d46cf8d9e437a062c0c508dd4e6e7078d0d1c114e661718e06a72f08ac70553958322133c70f539387c2463a9c8c32500ee061a08bc107022d42be493892909b224c2576cb2509b22c42555caab06562bb2573cb3306562b9a804c331066a2aa2757c33115553a8626484cd03bd2be65588af89ad70c746b54e9989b203e44eb4981a4ba2602728d0af1d5521364268eaf082e386a426c41b081a386202bd04d24f1001602b829d0c02112442680049c971d848e648ad816a22b2722c03f022936ce02381149b5302fc1ec846f1a4201526b8c21d21f20a2a111c2231e523d341108de0844735c411482231b5135c6785822f1b6935ae18b81a1062135a66b88db31ad6089c6b44db3845208c47224d719ca2392c6b84b138c862c4a473c8e70401369611182291b61361e7508da51b0e089474c4daf81d6057a6d2d009044e35e247acdaf1b6623d46d28daf1b6623d46d3538f95a20cac58c538b82da33026d9cdaf045a08bc1118db29b4b089c6d25389802e00941db538781f241024afc61312bd4a6624d9298a70b)) (q (ReplayFast.packedGroup 6 0x1ca48008d0f00e525560db832512aa25324c0c5b5253106560ca81931d952556696931d021a038406e80cf003632bc24d86c30d721afc2ab855b0a7a404c97584cd202e215c2e1857122020994147805b02da062c7148e5f1cc635bc70c8449017a40b20dbce0d099e0c7419083431c1a14f429d894d0d7e156c18e832502c60444190904700c248f4139827f04f60324058828f12aa0ad44c08e7d1d4e39b475b8e871d623a7402781cb036d26060b58ebb1e023b9c7838129169d25564aa816b21d525567438e9f043e3a5a412c6bf0aae2534192831d06421afc12a853d02c6156c4aa8a09131a05344128caf0222260473e4825931a146456c901325d63c046d091e5208e38f4023810d019e037475d882d0e5240044128d0f88324102504c1b101ea2c8c0a68e7d02224c7408680dd1b15255618e894d06422acc0d88954929b0c741908343063a0c94706853b0a4e1afc35c86c306422824497894d0936130498e8d2d01de043416e87630eda3fac4158d0f2432278434392cf275a215a4a6c111129a044470a832d1d4e04d46f34e1593aa274c70a897e929b26e44a683311d4d282650b85570a762824505849b09824c7469680ef021a0b74070876d1056497433793ad101e3f8c51653ad8b6a328a92ec6770d0e1a44516524d893640642604a09a4ba25fe4558852926324c407a8a08926325fc07c8930930303d44c04073816e01ca593d24d164d25364a689bf01ee248a4a6c0f901ea25329d5cacf01f2272231bc63705b94ea62d183e10b3d2b2e565914313894e96624861118794e8e90c8843108a1d943b982db23464e7610f9066a7372cc49ccc61116710a7e4cc8611133d0a6e14f829b1e6d4e5e1988b28a72b264c4ad81b5125d48d619082f2a013079c91a4ae7a0122b9a9bdc0eb02c94d8619a8812a6ab04040848026a0e34d6c838528183164a02705c0311c154a6633a92989897176462542098d560822891c323224533463558cd0840f15f410352b58d464ad267ec52319f943be20693a88593032c1644d07a1de341a873c06121cd4b7605a92dc82ab05ac0aa50cd803e433298ec49b262143060cf90c0a267117482e913302394bae06493608a071aa428152b78d464ada1bac0d106e9211e3088846994f184465352618d4e4982668c6b919a140ae30c902aa19b004c8664c078a2a301a958c52325614af610081e489070f7c24152b3a1060582844c04521114a0605b937aa3bb156c35e8434a393096497551a592860f1a1b8c04306e210ac1da518f889a4ef21acc1a120b10d4e1a9835898ab04c462a517d8c3e11e48bbc39f08690ace159821aa2030dbc8804d3d8a3a0e2c26c8d3ca2bb1dcc17451598c46460a89dd2bd106141ee341907aa1d301dc06650e382123f9e1d284c486bf1b741918fe706bd437e1c984c091df03bc47750d78ae2097a85dc6231a0542de2af8ae8a167178c3d050a7890a154a5c3cb87043a0c4283fcc11029a28aa609cc13029a28b2831cc430c52311a48fc91f1ba940f60c8818f216d40de58c80f913c53c5607382d88ebf01743af4ed1a6e632ca750cebf025e36d249ec49b1a5a1304023893c9c6319f48114e238d52205a389c037071e1c4c0384e2183f238c270fcc711545387640782f296f72dec5ac83871721386e28e931c9c3304bc0988d6e9c2f06340df4e1581ea03dc4e9457b98f215ec836917c95e31b745784e13873e4c1210ac44904293846010802522b6344c1db4e0f8dba4562706c6bf0aad2bfe195833515fd382e1e9925514223822390c0d30e41381e0c1803f0301192602280410309161e3dc86490b0d038e07192809b8314ec22785549b4b037c0b04d63807e021a2e6d3551739084e10985dd0b9a30ea68bc1f518fa0b82650c4d919f1326664c8f611e6a08847024c999b4a37041178f1499270c940c04c7d9dbe162a63dc6bf26ad31e6011801902192dbe07b80f5140d2b0e23c843c953f068c84c435f8dba0d7a459c62309091f8e22f90b28d93186c959426384c61b2416d479f873a131a38ec6210b451b3e32f8d168c6f41fc40945d19eba0b8c76845c584764c222ddc62300d516e621d85398192021229ac6750d8d114e3118a9e884f10ac99a434186460d82168c0c3194108561b390628427174485d8b828133031c13690d680cf0b4470680991c0e085403382130586382c8e493ac8427084c70842d19c26026410a829f1c2a0a4c7088355048704fc178421585a238446b182251c1a0b4470882151ac6090c9cb42d1842a0264703806701420b440658c991c36388c22183411c3e3834709903d27450d0622184451c3e388c2e285b88487074c03380a11ac6085c1218e11046243a4710424380ce02841688c990b8a388a10ac2150486383403380a11ac6086c8538e0b045e4ec2121c2150132381c03380b31ac601341128e111c26032c1aa8e1b025e06341a087990e02090c001902c8683017402d939a8487019c05990371ac5085604c8e071c2a4f141098e111c2a358c1618e0b005e019c04c8e07025e032c70d8199016601341568e0f273a1c148c742139ac608ac11282131c16074c706421380ce02846b182250429083e0e990de8133358c9d98099041e383490486890681083e0338099099e387c0c880cb1c36110c70e854d1ac60f645b782430166) (q (ReplayFast.packedGroup 6 0x1e3c1748351043e4b120a0c0ef000a0c941908d2d0cfa0cac0a7877b06061d94345813702d642bc0a082eb0dfa1dcc415878b0d1e0d4411682da828303bc08c82f30281053e1958602800b0c94002814f05f60d1c2fe827b032a0cac2e1876505b61afc2ab8527234608b48e541958d7e03bc696827b065609d450b8a0b095e123c83f8a75032909d619582750c071dc43c4882122d909ee0778d2d0d7e09ec5f980f9145909ee4988127065615042ab85272432468c4658843018206348e6877b0ec20c0c3a1827b037d17f60a783470656001417d83250bfa0b743b187651fd61dbc89087891fc20c0c9078c1324fe48645b1917508960a740988b5c8bfb053c28483468b871afc4218a75236d142619582dd0ec61db43b2876f10561e248b644d18a76155a1b6c7630aae3fac37f42fb85f6053c192834714560cac96782750ee2477c608814d243e20743be81f520de0b748a180ef1a5a2f8c2ef8be684eb1d943bd82dd060603bc0a68d2d04e90d1e17d831d15ed0bee35f8a752746053a153c1311ae509fe030828284f7053407c8bca84eb03e45e6426b95de184c562423f8046006408a414f86420c740a786bf064a08fc69680ef04aa09ec13582dd0ec61db4890882b04ea09fc15389e084ff0b743b6882b0ec61f448b789e3164605342ab85270a16191c88c4275956645bc520426b86420c74192814f047e095413a8a411a5a03bc13d8ad9208209ac55485d70c2e387c550427586420c74192814f1a5a03bc11f827b05ba1d8c890827f04ea0a9e5908b41029a2ac41814275864209ac2ec8b3084d723142e4826b0d720c84192814f047e32bc69686c5200a167c1cd935504ea1e6c17d929904322c4a13fc31d15b20c9419089e1208209fc4ec8ec30bba273a13fc5d70c2e273c63889d084d70c84192814f047e34b4077826b04f709fc13d82a713aa145c4e88c71265e273c2eb89d8854f14642928b0318e24cbc57d85d7163909ee13f81d104f614644f1427f93c21464590427b964209ce46d911884d709ac0a786bf195e405c2ad426b829e0c8418e8d2d0ae22b64077939b208108fe65783811a5a03bc24d8687259e484c98983e106de13545bf85df05ba172459c87690fe634a4598414f829e38320dbd0051501058e1f19384829f0014192831d0642149c29e8163029e2c7c08881b7154a274c4ab814d01ea04ec6ba41b793be08fc557414f824e0c7456c8527000a0c94190826b029e48d40db89b9154e2b1c55291430d02123c3b18feb0fa21edc28486d10bfa2ab20dbc54104e606da11fc0f9047d09ce345833504e62c3445188a109de14640a687c9032a207424b849503e607a43714273866a03e431b41b781ae27544e9848f0a2a06da0e5c1f514e506de3409081220e210c3bd8779261206dc284414f8a4e1afc135853d0686058c2a09109155e053c0e58b21161a0cd407c908c839714640a68ee9132e123c28580f90395053e06b89d51dd2053c0e088cb09a21d0a135c9e315662c8c58c9037047f123c28a814d0a16072e68e87d4836f180c4ee41958efe0c0a0bac325063a4eaa002c6bf000a156a069c049047d015e5918b19206e25fa014c0d706d9001618e832518f6058c0028ef1063a0c940ba8c7b02c60014014827b1c7a09d476c80350196049c2a083210d7e09541a18ef70aae14ec0c78cc1208e04f443a90ea80530c741928c7b02c600147738ef106421afc70e8da10456089476c8edd0b7e480a002c6bf0aae00a402b8e5702ea001402b8325028a051c08f8e4480af15040ba853d0052034c0ca8127063a0c8412a818b017a06dc02b8e29050e1ca43b091150e8607141398e4f04d609d47268e430396088441e8e491cb60a9c1a34273863a0c841a783431cb5015e0ba80d3005215040ca81b7027e01340028127064a0c74190923d04e609fc13d8e4525d6033c02b85c30686013402d8ecb1f723dac7958fb7050e0d9c0e5802f18b9015e02d8f651e363e1c7c18ec10396015c14345c3817a062c1a781c504561d0c75e84d18ec20a1a0dbc13d00ce09fc13d8e8704563a7a0cac0ef26a5035e195833513c5034e0ca81750052035c069831d06421d04878816b068635bc6f3827318fe37120cac54102ea00a406b8127031605ac0df80c1036d035e0938195050e413406b8d6f04e609fc6e281cb1b59035e0ca80d7009e016c1928d6f247a09fc9758df71b5a49e46f741b79ade09ec6e74029800a05d4093854104aa00a40b6818b250233043a1803300561d8414381959b0a04f46c84029824e0654093832504aa047c0b6818b198200a401981151d4900160ba8325063a0c8436186b90d7e095424d8d2d0aae32bc080800526261344199879726aa42240ef8b50800b32bc80986bf0aae34b498e8541000906564aa8ec8800b4bac36186b9036e040424d84cd202e0dbc0ca85c317b2260403288c51eda3f5c7308fdf02da062c05b8004832b04040938343129a4d540ef81951c52396c1718e48832b06544aa8d9100564e2a4aac287104b1d843a19280836f47cc080849b099a405c1b781b7068620944a6c01d05b1209636186b925c24d520dbc49b0d861ae44c08f05118a2f620bac3250d7e09544a688250d4606dc98e8d2d195e043407780cf01ba037c4aa8ebb0ab6404c9758f011b4238f4015882d02ea) (ReplayFast.packedGroup 6 0x4b449324585950e2af22c0c5850b0249b2287c325010646f40c283e90a1d295e90889689497188c041828a87770fcc1dd4a419fa63f1c2828efe945b185c5b84a178d462e12504c5ed0b3d0b965ad82e516e527fe2c8866e93cf1a9c80149e3872e13024f0c0ef22310d8e36e832306c5277607b889690bf184c42f49db9bbe15246ed49d58c3e45da0e3c0f5223107067468d7b04423a02047c1c7011e0702423c629108d27460b88d68939f188491849cd8d4e45824e1c3250106188c14649c1864a188494149bf8c2e34f24dec6170abe410a4ddc191037d26e61158dbc911b011c446498d8cde0c3c9724981835a3f0a4aacabb08c62b124a6c1e71c25244695182dc91ef17941d186990d7a354a3e2c6b10f89237e2f288f70bca1a6432e85a091b719cc35588b924ad232e33a8857097e4222451c8df05d922862ba81d30b3d0eee69483bb12c9218e431891090f705b40b5806690eb18047b7486382e205ac715445588aa21862ec85dd16e111569788b8286fb11541be483d985649dc5ea47e39a5a1f8a408c00505191f8e1db83b30c3e37423efc05900be38e23eeca9d057a2cfa3e4c31d06211dfe15e8a9a8efb127c262475982d2486a3a9d22d05111bfe3118ac28dc7289430989f88da32cc42ec8b3c8d23329405784568c6f1f8c08e4635a3fe36cc2d14603808208122fed14317bd17ee29180f90ecd17862f2869c8b8717d461245b1a062250a158c0650561035e04f80ad091100a601480d7139901ce2af81f500e5162e734868c8aff0c6c188456b96fe40c22b4c4dd09b2292a29bc6a3201d1426292852113cd136e5b780f9125d11ae222846a87e30d0c9a78b3a809301241f844578196122213dc6bd0ab506b68318c4c829f48548f984c28283068c22b90f921350256330866b0b8d01ce2e7858a80af4cdc334825e800b05041928073145200140a0807300ae0c740a78adf012a170c0778508812b2fec0a680f90bc101ce02b8073036a06b402b8073064a1afc35c86c3063a09ec2bf880f0b92281c51189c90656123c353868323be08443b887750dfa1dcc3b2877b102e1ff4425878b05b60b747a8920f1fc215ac2b48567225e0d440798ff705761d4c3ac86e7101a025431a85b0835b0c945098073029f06d402b4073800a0c9435f86b90d860c7413d857f13fe015c12a8bf90d7e1ae4361857f15ba28640a6807308322f42039c14d091e03e48a181ad0ec61dac3e891210e761f0c670850b1a3633f425d8447082e00dc03985370fba1c2a02bc00506422ca402b8321163d015e0a0805706422cf202bc6bf0d721b0c190831d064a09ec02b857f162d015e1908325063a015c55789df029a450c2a392330ec5015e190831d064a09ec02b814f029a277a02bc5fb0ee2123c353897f09b603e407d80f300ae276c43093630d061f5440282110ad615a49664057894a14a402b414f9372053c8a1887b10a517ee2528779180e015a2bfc80f0d0e32bc2bf879707c22dfa2bfc6870afd106690f886323bd09ee1908141083209ec59e45c38bf62fea13dc5c3000a050420c827b04aa40d416e8763224217f40a68c0e8bfb346c0da8c2e8b87050420c827b01f2479c5f745099a5a2f5a20cc27b000a0c9419086bf0d8a106428485c30bfa17ec07780f91a5a2f541908325000a09ec20c85090d7e170c36281b50bfb1a2434c85df029a146441f860305ba1d8c3b587d10e7605dc0348b292212151c9b188110a1a12341f48b17262624f426a901f0871170e284827b08320c9418e83210d721afc2e185fd0c0703bc07c8d2d162d17f60a6897f05ba1d8c890830306522c5c884880f262626042df937b21d5170e20c827b0a12170c2fdc14d0bc30b743b19121243d170e20c827b0a12053400286bf01de03e469685c3101e177c1959369179d170e0da827a8aff126c3ef931309a9142635f86890d32177c13d84190a321a9c18e8ae3249e1844577441986422c7c002827b036a2fe213dc32514260c940028a19064a050451486bf06420c944ef880f0bbe0c9418e89c906560c9450f832503ea0b6c40e87631fd644bc83f414184f605042e184e30bba46ca183c67d223109ee2bf81410a12170c0a08005064a0c8458d827b25562bf458b81410afe00141908325163631c416e876b0e761d8c3e886a920820c94190867d112e0c1c4ec8b1d160e05340bb854708321432183c617161509ee0028321064a2c6c2e1857f028209ec17dcec315f909ee9558b0d05ba1dac3e1876322421f44354904105f6274c0a6867d060e225c13d85470a19170e0028321165205042bf82dd0ec6448400283251432487c0a68bf88aff0c740028add063a15fc0a08325000a270c2e185e109b22b3a2f0c325063a4aa40da89be8b8715fc18e8325000a270c0a0832125562a922bfc321063a2abc24d831d064a00144e18141036a2704353924309c626ec6388ec3137a271430b8a56868f0cc455f42fb89b2214a13dc5fb162909d62f08dd082eb2fa43098b90828303bc696814102e906562b38ae8829f03bc4dc80f91a5a2a920a0c00506420c940a080ef029e34b474c8b16829f0014190832502822c6c354867d029e03e44ea848f258a42b4685869103ce15fc2ae882113b21ef46aa871c829f0c840a091e7162d050633e832b02823f8c40f882b0ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94461c42c3823e301a128c2510bba142434588c50b920b0c4f48621200a2d6c8498a9685870944430868b05860bcc2e485711e3a142446286210b3a424c1fc8689119634b2161c5090b9209444309005118a15c491f849f0c42424c3a985dd068e27ac462850904a2218431085c9200a15c4849923f093e0d1c16186ab16350d1e33a868b0c06414417b83f885870944190825110c217242b88f1d03ce14243a985dd142e0b6c3b686b31826172412888610ae23c740f382db0eda20ac3b18feb0bba19f4284923f200a23143109093093e1d4c33a868b068e161417b833507f21b4c31382c2868f231437b42f58d1627a2128c9490bba1a2c55489e90a1219d446286890936236c8418343068e0bd469382511a3a3d9a4a4caa90b9214242ee868b13d21d4c462896b11b625224b5c5dd0b9214245248aa90d1627a43a98b2300d6420c4fa896b1a5a03bc16e87630eda448441585850b8a291244bc67d2602225a554c5dd0b92142434589e90ea62794524c5090bba285c7268884948b291428b8a488a6b188c29a4aa195424ba44fc4aa18a4a14645ce4a0f986a2a345718e491661236e2b8868909364c74657839b11b527d68f3924292931b74696931d0ab6040c57d47538ae235d2161c68912860b0c8c2875301424aba37bd3551a59191e507851713e916c628c8b988a1317745ac88610ae214242e485dd1e3a079c2d88afd05b61d8c3b687650ede20ac3c4916d06622e122d8c8610a1217242ee83210ae218842ce83811e3a079c339867d1a1e25a42d889ed258a49dc36e855b1a060f0c5ab913f154116c629180f922861dac3e184bb091e2d82284c5090bba2d622c2cab920162522284c5850a1214545b045098a1216147268a170b922bf42d88b848b0b137432345098c8e137472688610ae217242848585254a1bda2c2c4dd142e1d8c3b691210d66161436e855b15522d5e339861f262e2a262178cd11add16163458b571512291c03585c50b0939365be8615149d1bde37b8dd10c1e1af430f8aa90646137450b86b30eda1e0416e80ef0302052472d8e4d148d396e2ad8a6d20f139363458b5700d64ccc2c245098c8e21842e484dd0a12079c50b8b7d149e39344f6450989ba285c6e8860f0c3e14249c389ec8c8f191c0f392c48c8f21842e48dd10c3e183c37b8381210a214469e86469caf148c29089f89c9f1d8c3b790669c9b18542fd4e49847641da721c67d0d4a491444b8a1f01de3fbc5d891f925ed38f633e88989c730e145d8412985ba04a45b14e2b8c56026a714c4e909ba25e270fcacd0b8d16c619885b09c3b0e6c54b4e198d521a945184e15864a21b2706c399262d37de2e98be49b8b010402281869b43174c59a4d918ba6362e6208613176935d61d493169adf1b748034d558c4241426a9d34123fa2f526a2c49f0c0534f62908b9c9a3b17745be8abb0476293a68dd05d22f9343e07b84e124b533062e98c448b43168433484c0997b174c61084d917c906de31081b698ff174c6108a2325622f9263dc5d317ca146c6104c5d988218545494c398bba174c5bb4c139892184c5df483d89c620f25adc015075e304c2e490930ce623142ce86690cc619745ad4b6d96da0472617c3a3264d0f9e2e483e6982b02840434c13918a17242d2859f075e3412603c5730ad52fee30983f325752f5e1c98a9697a343d41424bcd8ba62cb25e5c01501112dd62e98c1496e7010c0c34b6d82ce341a5b3d311004d2d76002828a8af30eac26184c1072e4d521d5c49d093e4d541d584c68aef15e433485770c074d542614289850a180c1444aa989ba2aa2245c6790a2614a42454b5ba11213125a7cff10ab52d2e2918515141d2d260779103168b3fbc8fd4b438a3a146c5c64b038d46427a553c6a30d4a30e24f4c4551689043e06f810e93cb2c0c4f289e88a132a9c2848b42968b2bfc4108765168346d45b84b2396ce14745a54b2185ee3eb258ec33d26c92c6e9a7929881fb04a407e4a538a2a123c5d082dc92d725ac5b64a2d85ee0d7a4b5c4e712d5277619289678106060a44cc4e113b906160c28b8290df14a48d6418588aa061455d8b85066a2bfc410877b16360c0a0c2c45511320c8c55d8a53170a0cd457f882310de07444b3814901de293c0c2808316c228b44e68b4c94a70c8c5ba833510de23bc0e84899868e2dc457f8821103e1d943bd876f157619f4181830105d60ba40a4829914a620d48e5844b15fa1be48b180c11131294e33e9119093203bc6498a52963727b40a68b60962b1b741a046d581f244621afc86706be47422d8c6810fd61b543b888430a4e0ba417586d30416046431385b095ff19f43474ab195622dc2550c181218204fa1a3c34715fe2a821a3c32b068d2936144903f0c05094687a82508efb29343be4b0d8cea401a583c7ed0ff243f2581c5190a4a2d124f2c51713c927ae4f585250a3e2d1a4f5c9eb0a3a279255ec0a1197928b65168abd16912bee96d8d4915ef426489b4adf85ba2b1e0778fee95871e5c1da4a4b864a292a299c53305092afe0d0818080e73b7c0394abd8c2e2d32559c61116f92ac630c8a4e955b42ec1034aa98a2a14845a24aa78a4614844f24a87a5b615624dfc35104720ae477046479a8a191c67949038c464a42322c521071626fc3228647120647aa540c1f50abe) (ReplayFast.packedGroup 6 0x4b45b18a0a838f138433e81c713a503560f5812905f6297c4a5867d0d1e20843b282dd15be208c35280d5095e2f3471840d592da05d44e68976801f00e4347882110021a942b08d43216a07b440b80d506d2003c627494b8cfa07ac347882b0f1e207c3b788210ef61d943f78823064a0b6c16e8adf03ce03bc9a284c3098e0e0469489990c420ebc956820b1296253c552c6131399082e24f866d16ea091c10592870f91297e09482fb114e1a94270867d03d61a3c40f876f10421d9416e8adf025a05d45b1837b1c6124de09b82dc914f07ac435c67d0eef297c34742fb92b619f409481eb09c21ddc17d8aa5163244643478335025a21aa17dc12909d20bec33e81eb126e2cc23bbc12909c22c5c09484e709d20bec192867d03d61ddc33e8b25164e3ff23bbc2f50eee1bbc3478937195e229c5994c07848e28c2513c1eb0df24cf45134a8ba67a2a2a4f4c9e917b9269e8da8bdc9133450c4be41b183622d6a094c12903d6256c33e868d103e1dbc4108765134e0cc437cc67d05b61be410f937c825322644fa81eb0cfa1a3440f876f10421d949428128913327d433e8899162d2ffe36f918297ef0a2c946828c9737475c12f8b6f8216040c6824b43a3ae097c08581031de63412596d1b918ee114a27ecb43179d00f633e868d10421fbc8e28d291002184440f876f0ef61d943528cf3257e13f401e48a7914e207c7f5882110020f041c983a5165a4d3c9a849fd8292324a322c1eb17ee2ffc3228b9a92cb146428b89fc89b7136c5b7897c82532fc4094897c913322644ad47578c723eba379c615147d1bbe3098b0a89fb18447f1881f0d4a19f42548cf289f72c4495f8a36807b00f46a185610d4a19f416e81ed1a164b641b480d50dde1bac3ab86f309f613f44b28ce9243e0a748bd460b8c22182a5e3cb8f139a2f1a5e6c61312e9182e93a856122a2079c1c0860a863301dc058424d849a0c625d6c56725a12dd624f8247232527c650f8e21136d16862d089f096b7277c0dc8a18954302d45504b578ae2301a59bc68b0309191626c8644964702d48e44721803a1c82528c3c914a12c766898b1b8ae638323efc05b0fbd2bee24e8bac95a31aac92b4ab98c224ada364c5250d912aae28d8ca088d70a5c2354aa1806e325a390c0171c2104e609c872094df03049cf42d183220b42528c3db199529269ad92a6948f1aa4807408181022942518d35b26c9182e525860b2379289e1958a308ad3019400d80a5014e4b5a040ca470ad2138c53240198032020402390ce8a97152c694932326310ee602383b886e719bc1b984bf227d20f6345883c8b8b07ac8a285c48953158485a84a90f6d25365ef92f9143d1e7e0f58e308ea741e406f91368c8f0d7c287d08305ed0f9e1c0850e873b30d47218bde84a32fb45688b1923a629ba0f5caab04a20f04128839d03d630bc1f386470d4a19f412885c9197a1d4c962894d1b211d4e63d8cbd19e50f9e34583e726760942301c6bd0d7e0a122e9c5151a790f9e128839d03d60f04301908307ce37dc2e98da087cf11e41cf83e68ba7330419888510ba636442909011045a403a301c39d03d6214484182510dba189c2ad8461078237dc2e98d910a424104856881b01de12c42e5c7a920f201a421145c597d22fc453585c5159d0e76513839d0f3e09441e08d2d0c06172c07784e724850e76128879f144e0e7434587771a5a0f04077885120b6410428b82dd0ec63fac3b78a490ea62aa4550811916c63042554c52724323042550d24d0aa929268e88527182230249718c04944f0944761879e93ef243c6a189008f3f09441e0879e85a709dc169479f9bee38f455445d38ba62ed2323c5d318810e7630791fb08f20e7436845cb8b9626622ecca6b23a62b3a0f5c5d9144e2ae412881eb15420e7482e91dc8b63191c29285b08bb30944513885103d617641ce879f0c1e1b4682e84348bb31a2c0f58ab904a2289c3ff85c914921b4442891fb0bb21fac3b88789104227da524c27b1e11289e5248a271bee148c57d4aa98ba62672513ca491572094434592f31bee2bec8a1876d144e346c6c84a2790a21aca502cb9d0c2630224fbcc3d066245b2313c6dd1df50d1e0ba84d9184a184c5d441eb868e09440f5839f0b924c5c2ba8e130c3e2c6c313834704a207ac23c8aa883d72a840f545a18a2627ca20fc41f140a14844fb441f8a4614945c7441d9cae289a0f5c34703d62c6c45f885104a20e8c2e48d390b4203bc99241eb84a22c6c58e8461117e2144359876d10361ea4418876f0a8219f41e490ad20820b6c96c8b6f03d6281c4fc8a25096210741f98a1283d7450c0788a6b11a22e4427681eb221e01b43e69279083d2c7642888bf215a4cfc42888bf0d661db48a1937e8f3f1e7c8204b1b84a20d1c55c85c90c423c2423c8851078236446fb90d515f7174c511434784a20d1c1ef8cae868f0d1c1288ab908f247ec2ec8bdf21aa287a55cc25115560f047618c7e95570944345933a8f3f03bc3cf4aa99c6631fa524c3c104a129160a380dd0289289e5c88525140d25ae351896a812b19b43309185012927ae26190df26a927a630b8b8e92d71a944419143144d25267578aaa90c32cdc97a4855891e21523a9c5d91799189e5ad81fe8c0717645ba458580320212284c31b16390d1e2ec8aa684a3)) (q (ReplayFast.packedGroup 6 0x1a940a98515204618543d3888b0a5a49fc5b1862d0a5e4b2416e41538cfa1a3c415878f103e3fac53c88e318222384296927f243218b415f81c681b707ac33e868f10561e3c40f876f17e2446c9ce852c81ab00e4008803d265e041c007812702a601ac0b4867d03d61a3c40f876f1042035430a93471466136406d415380d619f40f5868f10421dec2ec403d820e00f4881867d03d61a3c41086a51c6221ac4f8894d0a46126453540d58cfa07ac34788210ef61a942ec8aab15ba474c542403d82a61a940078107220607ac01c8e3101aa14540089083007a19f4347881f1fd62aa42aa8479166e3cfc26e8a0e82a71a94083910303d600e471880d50a2a081c60040d58022041c01c90830cfa2f7c10385c4807b1a9488181eb1c6219f434788210ef601ac01e806b0cfa07ac34788210ef603542a18250820f07ac0088127001e041c01c932f02a603c6078867d0d1e20ac3c7881f0ede3fac410876505ba450c0798873145614b493f8b630c5a0baa078ca070cfa1a3c415878f103e1dbc7f588210eca23445f8852d24fe2d8c31680f105d718ac8f0416f90a647a407783e6820f041c0a9867d001e07ac34788210eca1a94175816f1c622684912416f8cfa1a3c410877b10d62b3c503816f243d041e08382eb82a619f40f5868f10421d941759143244d0bae33e868f094a20843529023129a19f4347881f0d4a12a2083c1530072003c0f586a50022049c0839225068e38c433e81eb0d1e20843b2817382e60b72083c0050936130c9888caf0ad20e5c9a7810681b71dec195921f03161dec33e921f0bf20bac06d848f15e50da6032806105150d1e33e868f10561e3c40f876f1fd620843b2886514160b74296927f25962d8a01ecaab007a2b6c8e98a7e807b19f40f584ad0079071e0c88e2a801f00e40f5800f038e0d1c997867d0d1e20843b2933d09f50d1e33e886b0d1e20843b284fb257e13820e3c00f0022420c0f58b170cfa1bcc35290230a2a2c7a007c03903d6003c99781530cfa1a3c41087650ac5054e01c81eb0cfa2b1c88c400f83d6003c33e868f10421d9443584e1216a2c5c0a984ad0966490a007c039002207ac841800f010619f458b8b311e7e42d417a83810dfd003e01c8011210607ac33e8127001e071c2568aec838f19f40f5868f1042200400890830072182c1ce400f8cfa1a3c40f876f25b220843b2816916222c3c88c82db001e071a0a9c6a50cfa1a3c81188210c221d94270412d8ace18a457440398cfa07ac34788210eca1a9401c88a7083a38c43098946807319f40a981eb0d1e20ac3c7881f1fd600e42a08011024e05a4841834712962efc93f92190a5a18b431588c1118604b21a3c1690cfa07ac347882b0f1e207c7f585410d4a05d4718837b24fe4864296862d0c56064446888cf128104b6060812c82a7229c0f58f7706d1035653291d301a900e60a980390d4a07ac45389ef068e38c20a9c011210600e4352867d03d61a3c410881f0eca054c27e84dd12962d1c1e082dd174a129c5d644fd8cfa07ac34788231716184c4e68bc282a707ac0088039210619f434788210d4a136437d81750fd500e601c81530d4a19f40f589f513de253c67c9245129618544d541538022420c01c806b0dde3f8c41087650d4a07ac27e82dd02a63f8c410877b0c2a2de4517832b243e17e446a848f22e513f63528613129638c428e854b159100e601c867d13ea27bc492403983d60044841803909fa252c88d81e70c421a9433e868b0df6309c67c86f924a62e7227ec1eb0d4a05d40a9c6fb1c6100e60089083000a1bbc7f1882b0f1e20843bd876503d613f44a5895922360b740f3803901e6054c30792ac82a7184445d88bd02d23f8c4108779103e1a9433e8b99091e1edc2b6856f0bee1b9c67087350316054a4acc94b0d4a19f4555803d1745252e352894a89fb1a945008e31007a13f2377c6ef26061a9433e81eb12b11bbe00890830d4a19f40f5868d104225b437787eb15561484582496d8d4a2c3c58086130a3a408a4acc6ef19f1255e310867317fd12b63528611095a42d24a7c1eb16f2408a2fcc67d20ee17e4711494b8c261484718494782ea450c4fc49418182314a49bc68b0bd9249e6ec8de30c02370a492c6a519e6184c0ba924513f122662f690048df317dc1798fa08a9719f434788210eca207c3b7832b0df112b6256902285f7152c8114107820e0c746f482fb26a9158e4ef9143162d0eae7798d3f07564cda27dc9a9228628da270c9d922862c42257cbb70f6d0da633e86a50dde408a17dc2d5048e41546b58da483db187c8e19304838f19f4346882110021d9435286110c162aac27d412d8322314a008c011025a267a094c67d0d4a408a008c12d114e004433e86a5025207ac0e3868f1042207c3b28feb12fa07b430a8e31095e0b720f6c563128e49fc31483c11281071e09688a7002224d430a89570cfa1a940f589590a2a408a096c12903d619f434788210eca24da06ac06b1591004606a812903d604b4453867d0d1e20843b2911b05ba079c008915f0c4222643458925124e09d4253867b1259004633e868f10421d9416e911b0072207c3b792d910021a9430885611a8642d40f6800f25f238c440b80f10a320042096c0d5025207ac45381c709c219f4347881f0ede20843b291191daa) (ReplayFast.packedGroup 6 0x44ba36ac21117cd107607c88f110e21a32094c8a7083a07ac36a8be902ea04a236ac67d03d61b5434788210eca450c37146d5914e10744e881eb0da927464e88a248dab19f436a49d183d604a24dec0f91742450a4dcca6b228626da4d7c67d21164cf24d6cf251bba08ac7b943eb85420faa4d5c1ef223526a654284e3149d269e4438d630142094a124c2490a11265e7488d7f04423a0a4c0cff31e4125ce1148f3c92db0194030809d014e3bd2045c08b0ab525ae3aa927309a91dfe3bf8b3c92b32ecc60183f3186d255e58391c4929f1af42d1494da07e32e24a5d20906810b4e02082d2926722fc37d8932928f08444a0cbb50c2e30c2499cad90f3d24b64968a150a2e27ea496c5250a322e7a162c2c5169d249e1c589bc924b311c3088c3a90cb123c4f342e590ca0b92400c8011779248e71b8e7700cd038e01380e301ba135247fd1e9172123f62a5896891c32384291851914c523a65718619146523864d68515135d23565fe8bf90a2a2f52195d3970655068618881a120a91efe3df8a9a8c17182c2ab48c1866a0cc455148bd815e4a4a422cbf124be2fa2195cae106562caa369c6810da6457442248bb8d4623a2443d371050921d62f3821313012196432887517c1220e9c78331132d21d61c28389176521961c383891725175e2eb89a490c725d430b89988baf175c4cc48618a3e2e5a42ccb7f258d163e2c78ec507162ed2429cba909b22e42426c1ad229120f65ef8853180120061c58bee8eaf1d5c4a247bf8c3230ea3abc61913311cd69e082828dff38e45ef46f9979e0e145d146ef870e0e245c544a98d6e047498f84a88d9317bc36444ad895a3ae2375cb7f078e15b62b684d48a5f08444b944b38a5e12ca270c4e10dd60f4c1ec8f808dd737341e58dca89c313846e744a78dce1aac58a8411094e1b82373c18b031a0fbc643871a8d93115438a4645885e035c699460b88a212122fcc999071225f2133c06d04cd17de491856f866a24ca2b1c5631ac914462828df887a315bc28883dd07a20f5c6f645d993a2361a2e9c3d31ac91746108892c8b8b21347288ea88b0f0abc10445819aee087c6bc456f8a2215bc1e983cb1bfd15be6f983d91f9915b605690d2876f008c1db412f9be604bc76645118a2215b41e683cf1c0115b66fd83d51fb515a62e88fc08ac7218c11088608a97152c4c943e787ce2df22a5c46312e9150e7a481331d7d14be2978dbb07a63d4a297c3d9079636e2296c21110c114467e88fc907b637ba27ec4fd234e36b41128f1a89fb3cf44dc8f1089f7011c1db44e19e263e22259cdbd1eaa0f3c7ab425b9e16391c12d8f36895b12b41128926895b3d8c43a8f78895310f41ff4269883622b20eac26903a9115e2278456894f0adc88f4421805a00ac03341c5817a071220fc0cb197d10561d4848087cf498c5c243ab88be452c2aa439d88c62ef21cbc0af22390e0e0d68756868f0f8465742eba4ee20f45ac42bf8ba61efa152c51d0a2e1494506425196962f1428c8a02838f146428b89f282a7270c52582a52781041e1c086c88073021423e855a80233bcc8eb825f02020424682400f8022041c007803903d619f488c80ef0d1e20843b282db03ce475c42c8be88073003c0f580110cfa4464077868f104634b43588887178d00460f5911b03de003c0f5867d007244640778011136a03e40e34011801e00e4083867d002207ac0a982510d1e208440f87650ede289c33e81eb0d1e20ac3c7881f0ede3fac4108779223203bc88d81e723ae049c18f818110a20524718934d0f4e192c2478ce124fe2d8c296851101e6017c14b91e084a328f433e81eb039b1a3c41087652679054e0f58039117e214471841078cfa041c0f5868f10421d9401c800f223203bc0a981cd03d619f488c80ef0d1e20843b28499136a450c0e3415382a607ac33e868f10421d944118a8b03d612641038a5b14ee29644e641cd943a450c6968bdc838f34b453441538cfa07ac34788210eca207c3b78a26820f003c597800f007228f4078c1eb0931035603280611ed100e606a8039001e19f400881eb01e20eac933911881e3003c01c867d03d61a3c88c88210eca229c07880f9134d03c650e80db8cfa07ac34788210eca46d206ac67d03d61a3c41087650072003c453841f01aa450c0ba867d03d61a3c410876512d638c206ac00f0072289201ec64d097500e633e81eb0d1e20843b28adf007219f40f5868f002200f4007854110561e3c40f8feb02d2049c486890f189249fc90c852d1812112c06082970a62314a01ec03d0c42003c01c867d03d61a3c410882b0f1e1dec192868b2236079c956895715dd00f60089083001e03545c7803d174e13645d785810842191201ec00f01aa0044841803d171d03560089083001e19f40f5868f10421fbc41180d5182e2f4c30b838b0a42161a06ac0110072003c06a908313d2185c47e88ff09b21ab4307867d03d61a3c415878f10421de43bd8765064a446c16e80f301f6079c9568645091e10846858383082a07343758ce10e6e1b3206ac51d0022420c33e81eb01aa1364441902281ab14749a1403d974e2ebc930864480732ce4007c011001e00f401c932f01aa049c0f580f081ab035401c8011007a4cbc083800f024e150406d867d03d61a3c415878f103e1dbc7f588210eca))) (q (q (ReplayFast.packedGroup 6 0x1ff42d9484b964a2ddc5c282ef15fa1f0437e884b07ce49fa593cb85164e25a41778afd16670af4597c1ef25f52c9e5928b77170a2c9c3b4876d0ffa2cbc5ac8b3716d24b3c2e48b32966f095450b851b1c9a1aca599c12d16f92cbe0938b251657126c3438caf09860e6c3754b27a50a0b748f38b5891470844451933c964b1a142ef8699170a1af436d86d9196a2bf45b481e721fe2c662948b60956b084499e82bd15692c462ef92ce961f1d948a14b0983ce0732583c33520f52c1653b8b3096030af453c45f783fa07ec01345d983ae3c5227bc5d915f500a601484f702220a9c2fb4afb96a62bec11882291e752bee6e482271b6d2bde35e843c95e7172434e4aed8b924b3a51dc1f503de28ea574c6db068106c65ad81b303622ca2570c5df1e3926be59889af143d299e0f78a6695b701ac1274ad39bbe14146cc4acf99620f42478c51711e101ce03991b495930d0c08e46f18ce61bc2563c5cf0abe16ba562c4cd099240fa555c85720d1256e220840d107524d601880bd00a91b2e4ad8aab12690a9e365813702760a9a555c2bd1289256e15e895a8e1b02bc3864aa9844e373a552c2ad24120a0a1dbc015076d2a8e15487c88bb3176401445a58d7a1a5c2d24a8b87524c12544d1d701f50a66028829894ff17a4979871494ef0af45464a65994a3b822dcc5b90901298e1239338893f296c24f84c08533073c14c875e94c30c9431180831a3121ee43d8e3b1cf5297e802802703fa2c7252ec3af251d296e310857503f6168a24fc669247e127a52cd03f05490dee1d4837a87430e848dc41ed875207b2204c59108111bce3798b38947b30345304a378c3e3462510ca2101f22f8a517c1f52539289e03d80cc932317d44c84a0198f22bea446ca1514011316085888d098928560858fe6941f30ac28e8bbc941b137c8d449278a42249a430c55f1581041619181048b432f041c58bf2873b30ac1ce8b82854b43d444341c7854a16840e388609417091c8dd4a058cda4c4213fc06504fd28065eb92c29347127c4f548ef8eca1dec47743a181060c947f789a3030501fe03f83a082bb057482a49fb864a3fea4fcc15d01fe06024f9c42d151127c60d18ced09a927be19a88ee9347037c4d146d7a512268c86746518cb61942082c1050dad27a6012924a91df0b74477830293c70a047fd47338e6643140c049e183462a1a4ecc2010399274e0fa911a93a3269c0f3911a935f06d460c49a9800a0c9a24bc49717ed269e0e6800e931b173c85b45a1854a16820e3c513038d127624e89e28d9f1b3c47b4933a0ba04740d4912491ff145458448f18d4a2fea438c6a7195921968a9898c90a7030c81344038816100a161c5710585205e0c380df19b51dde0f78a8c839b07ac3bb81cd15a6185c5df4777839a03ec61e41cd81f61ddc62591fb183207345d847a5878230c23bbc77710e2312c07d91fb176248dc2908bde8eef19e407d87770f4a45bc41087650bfb17f450f47a5a3f62b4a37dd1fb20451be666f91268ddf4db416d4499987a126454e46e389c6386a33dc6ef0df108866718cff044231ca25ec10516e5125e01f89a68847211426e83e6881319a45b784c487cb219c7f887fe85d704540a342bf90ae18d2135cc270239082e025802683e71d4c57b41cd8a3a48da094d23f1c3903ee33e812903d603ec0f9820b039a1884613868f103e1dbc47881eb039a273c9c0837b074619f4347882305d6139c271908312d1073633e81cd13c234e20e6c67d039a26a2105c1f3025203ec33e81eb0d161a3440f876f057e188461388f1139e4e041bd820b03d619f4346881f1fd6208c175826b173a2efc3718ac486f71c745b791da8417273c9c0867307460e6c1d7934f04160dec2c8922e86f74e048028a9685d730945fc8aa5175109ae33e868d10421dec28e826a857f19f43468823135e01ac70c88bf150a38d452e41f38252003c43880fb81f60dec3108c270252003c33e81eb0ce60afc38e86690cc619742b88d6f24de214c6a98127081223445f48bc917ca0fcc347867b092a125c108881f1e1a1dbc0f981e925990afe42882bf01f60dec3108129001e448c0f5867307ca0bac13a840902ea38c2204c4d9184a2fe49508c2087cb35bc8e887ff08a212141f2871481f704a4007837b0c4219cc61381eb0cfa1a3440f876f11e235bc1a6816910a207ac33e868d1042188412a80fb07021c742ae85710846205a07dc1eb0cfa1a3441087bd01f61022211c1eb0cfa1a3441387fd0846123c5f889d11721108e6088c09025a3012204c8ff173903ee0f5867d0d1a20843de886512661bec41487e9104e1ff43d289d1235212f48f480fb17f230240968c0504ea2d842e68e1b0812108a4e8c1eb0cfa1a3441387fd17d22f545e4812d09162f9413a889c926705d48f48a0491e30474194937d07f2327487d841090cb30448f48bf084d72b6433e9119215a03bc649814904d62064609482b8c2631221bdc37b11e224ca1bdc00f03d6219499e87630eda1f4441591d122de149c1bd4865a3a2149c45f8a9514ba29ac53c82bf07e62192478c129001e07ac03591d10a4e23c499e87630eda1f44415916f06f72efc5f8837b1892215460848f1825201ac00791d10a4e19f40f5868f10421de454a8a5d14d629e415f885490e31a2c32346e3866a) (ReplayFast.packedGroup 6 0x1c238bcdb51e9200ac32f8e090e06400404e8f47013e106c63591d909511b462678ebe8533461c7a240c5813a3d1c7a580c50a8a3d22062cf4b0532031482e8f44872305b476d40c5813a3d1c221865f018a1ec43d787050f2a0d941c88f39018e391c6da802b1c123d221c8c29705220ae46da8b131e9e197c04e8f470b924e4c7a18031081a0d9c87783910456255a062c65f013a3d1c05984690826391c06380c51e710a6604e8f471e96110c3688e47018e3ce436b8db5013a3d1c32f80b305320b4602687b10f5a1c14168800100a91b5e32f809d018a3d1a368cf4b0322016404e8f470886197c05986950f321eb421384688d2b01346da465f813a3d1c322cf49095f0f646da44a987d63a3a213c40b08260e7e82f8f44813b02747a78db5073e3d241f6c3d307ba3d0c9c98f4c87d705a40b68da51db50e7e06580f507c62c4a1cccdb5053304ec7a4409d9e920a647a180cb1e720a5c6da804d0192391c015805901660f4c7048701013a3d2c22581910f31027605980cb0192391c14c8f431b6a00ac1e98e0914fa1c0c8008f390142027476d816d164601bc79b825519ed027638190010e02032c79c82971b6a01340648e4700b202cc04e8a6f0f323d040c68ebf249243040b48b23061a3cda04ec09f014202742248f4520be0994829429987be028c1b7904f01963ce414b8db50192391c02c8cef19e23d2409d8299099e3afc1cc844920263d121ccc36f013a478453e80cf158a406a14ccdb51e9204ec0658f39052e01340648e4700b202cc04f8f4b0a8e112c0c88c5302d205b44b58eda826b36d4750813521a63a3a0fdc7ad23e906c652d90050bca456a0cbc5c708ba070a0b3c1b1272900d609092708013198c31080090b3a0e7c005842f0e561c5407a83d70e59002e82e8b6c80130024005859904de07ea005c6ab001248b408286b90cce198c32d86650816188412a86e907324b7c38f872500a20a64146871702ce00d421283ed00161cac398819707d50a66355922d0e4a09b410f84108013198c8a786b9020a1884004828b1ffe190421381668013166400481fba0ba3312004c1050c42095400485990da1002688b90cb023a4b7c08d8411047a45340c580c10e620024300844905321c92082c673064a020c0828fef12ce037c0fd91591ce628dc66d8c0d015602b4254825314c907ee7f7832512ce037c03181fb149617dc1cc905d237907ee0fd86b51fde0c944b380df00c619cc25785f7073246f48bf830f24f640ca257cfef064a259c06f8063020a270c9b78d050e3a0e640138247095d07ee35a8fef064a259c06f80630ce6197c330865d229e07ec58e871d0d2a0e7c5ec85ec895f345484c41fb83f63fbc192896701be018c2fb8399237a12bc93d9098895f3fbc192896701be018c2fb8b1b0d2a07ec082815b095e1b7a0fdc65d229e19847f7832512ce037c0828a4b1dc207ec68a8b2d194a2a8c84c4105820a219c7f7832512ce037c2fb88b50b320ddc8de437b8d5649ec84d410590ce19cc04183250c42292c1bd8fef12ce037c36b81051a0a168c1cf839919a2009c6b782472132191493d84388daf3fbc192896701be020c31086d6916b219c58d832514be3fbc06f896690df127418e9191140a4d72425cfef01de0b743b1876522421e244df830088e70cb404184730f121d943bd82dd24d60c0a239d1750572259c4e18149201101fe311847300fe2cb2409c681066a21ba2c6c2df22aa1dac2c6803d8f8600f23fac5e925e63eca3e2c0bd18a51d4605e936a8dd319cc2d186b70cdd172e3fa80ef0b95193e9038dc50c9e28f410244b981ee1f1425c464f93c608022fdc01725d9147e02e8c8283ff37140ff41f783ea07da104d19f06c107de0f78a8e839f44cc0e787510dd1073e0fb87250e620a8402886ab004a104428f811d047a0abc224811b041203040e7860121461b9c12a875e8a3f0fa437441f7804a43b48cb40f581ea2e0c0f58b8501ea2e0c17a80f5170645bc4108765254a07dc4f680f5170645bc410876501f607440778fef267a293a257c245048e4dbc1328b2c83ef03d45c181f7134e079c257911a83ef03d45c181f716b203e425781d1170912be07a81eb170507de0fb932f16e10f9e83e82dc83ef03d406d8b8281eb2e141f38b6901ea07dc3b18feb225e2d820fbc1f716810f9e96785c903ee2dc48508b7c81eb07dc5b88b850ce20cc419a8afd15761b6c18d86ab07ce03d40358aad0c9d03d65be81f716e22e141988afd07ce293c0fc833515760c6c34088b5142e27b428f8b690bf62d6425780f512d20bbc6a544af8ac207e416f8a83095e1d8a2fdc0f905be1da43f98aed2389147e0fb8b7107ce293c0fc8ab1142e147c80743e787ce27b45c2833115fa07dc5b891b50eda07d419a8abb0d560c6c36d8a17156617ec3598b590a6a27921f3cb8506622bf40fb8b71236a41bc36d8335157619c45568b4d0c2e27345b041f783ee0f9c2d9c5df0f410f9e1f38afd16ee16cc4098b850db22c645b4481383ee44222d9cb85066216ca1f3c3e714ad16ce10885b287cf0f9c5b481f7037239d457e45b38d020ba449c881287cf484c0fbc84b164a2ddc1088969164e293c5c28a1716fa18e41f385670b663b544f68b2b16b22d84247873125a227043dd81f716d116ce2b386810ed2)) (q (ReplayFast.packedGroup 6 0x3d1a01bc08102d2150401b8f431b6a01c47a38097016a0e6496e82990e0e3d2c3a289ba80e302e476d817b1b6a00dc7a180811e9205a4001807101c30f7c85f4071805602d46778cf1081610b403885510e223d2c3a29254817336d401580b500d202040b485410732000c0a4928103061d0c3a086bf0e0a400496e80710792102c305855a812f0f647a44037816e3d2401b8db51db602042a0839907a64b743838745250100de05c8ebf006e05a404085410732025c20580710e221d140df81910721025e031803702d202042a0839900060384038870b0e221e443a281bf012e06440c78f4b1e82116c82f835918da3d1475c93a6817300dc0b480b90e2201c420580e1882e0e7a05cc169010215041cc87451c2d02061cc80810792043c0fd8f4301c202e40b48135081610a472380371b6a066696e80b5192904d6087819901c102e6070810f000602e42148d62817336d472380b901be3b6c04083c907324b74380910501ba0a4205cc10f01c21134040813523fe0f24723839925ba1c0c80080031e16121c20588ad0172095412d8f39233e1e72070cf49042a391c09a80e104b203840fd8db51e8605a4705839084b30374722421587d63d3446280e103f602046da8f431e8a0d9c08783c907322a8496e80b5082e1c0445691af0f2209542be85831e1601141018f3702da096410a8edb1e723d3c0cf90d087d7043c1f1808085a30a3c05840e1821e02041f18f4901c2011411140e19d7e3d1404083c9026a0e646da82d107d61c04882828701c10fae6da839925ba2c4c11191171c8d0b460fd8f43006202041e4839902d22a8472381791db631a470441fb821e0f7c040410f9e8e3d242a68f4705a23d2c1fe8f43008e3d2404083c91b6a108c0fd8e47021e0a640a281a707d507ee0618399000601849968d63081610ac7a2805f088211a43d887af0e0a0d9470492ef000e3c2c1fd911704de3ae479c8c6d03f63d02211cdb51e8e0b447a583fd1e863d2404083c9073205a414c8e4702f23b6c0c58c630e861d8421182908533030c1cc802b25ba1c0c800807120d6102c14c442385a20e462678f4a85a33d247a3808105a205a46da83c924aa42543a3410f826a0e64087839112510b467a38f490a8a02041e48db51072064406183990f621ecc16887050e8a4b7497781c51c8e0aec78591171e710ff67a48f4707320ff47a58545088636d49af8e0b0e1205a43da83db10750ff63688db51e8e3d242a680c301020f241cc935f0e0e1c243a287b51c2e05a423883db8006102c20d8d631c8d0d3e8488222865f17bc22a8f4c8617393c16e40818102092e7a18f491b6a05661e980f481c348ac76d4081808e04d46778cf114860dbc1d9840b04963b6c0408db30042033c07080dd1d7e05642b88e6482b3064c1b783991a9a0f1c5bf8ad51e8a02bc21f8f4b050e141439490f106ca05641fe82fd04a63ae2040c135008e0dbc1d98a4311ca04d40238a4306de0ecc082808119b204d40238a4306161644111430b808e290c1b783b30c3e33bc67888570b3e16f49c98f4f0d0e3d2421181ac810304d40238a4306de0ecc0138d05020a0c2c53e87211e163d2400182cd015e328c2d981ef01010c2e1b7800301a62c4c16680af05564692125cf49026a011c521836f0766187c03180df1a0a18d409a804714860dbc1d9861f00c6037c125802719de33c40bc810502f64dd436384cb09a616cc87b908904b60202125c04701be044e0a28112826b0e6409a8f471e92092c18584af065e05144b1432f826a3d1c2a68f4886173d2409a8f47095e3d2409a8f47094a0e642678f4b0a8a13b43e590f284970d1c1254291850e3afa125ccaf07460f0434e92f31e9904d609a8cae8333000c2268486826b04d40018482826b000c2278960818b0f6c07a409d88361c4a001c09f026a12a47238db5018e3ce40018f4b013a3d1c32f81991e6e03141378a7c8333013402e829110a503162548e471b6a01340638f3900063d2c0c8809d1e8e152422180c50cd6198433680b3014233bc0f0824b10ca0c2476d8f4100b60d3c8724135824e04d2001c0c5013a3d1c1858f43065e36d49af87010e0e44143a284cf1e923afc00182871e823b6c0cc80eb0a9a1d64376432f899e3a82185c09d1e8e0c2c04b84451e9e4e4c2678f491d7e36d42a18db5013a3d1c2a6832f0e021c1c8828745105a0a1c37680cf0eb23b6a197cdb50cbe4b7472380c716250c2e7a48db502760cbc6da86d1013a3d1c001872f0f6a47d2001c18d018a197c04e8f47016620b414380031db60c2c1a686d6865f3d046da818f0e56391c02c865f013a3d1c059804d00563d2436b8e090e020cbc3cc472b8cbe02747a380b3018e36d479c834f031e3d2436b800103f51b5e2a6813b19ba3822062c09d1e8e03142548e470dae3d0c3958cef19e211142208f4f1e8a1324266842b22c91cae7a48db5027602747a3854d1b521cac7a786d71e8612a472380c727262c4a395c00300023d246da84a91c8e04ec0638f39018a0a5c8f086d083f7013453781fa8daf3d246da84a91c8e04ec04e8f470a9a031c79c865f126a1c1c38487450f6a1b5c04b81c5069a0d3c4b88f408e2f11047a244a99b6a00ac7a480c50cbe02747a38e090e06400438b8f430952102c2098298895302cc04f91d90952) (q (ReplayFast.packedGroup 6 0x123c968403789920f041df880f0d6a1b6c96786870ce649bc29f8d1511e900ce1f09382805b15d49d4400d81420aac6b04007861a0aba001c03300e23d1c2a480c3001a391c01b8f43000601342058cd502d2010c044803b00c241747a280071d1e0dbc04b83b5094a324c0488ebf01fa00b46da4091a18203949a78a970bee298a026c695006601c47a38549018641747a284470322017c0038e8f07320134629816902d63b6c0388f47018641747a28033088e064402f80071d1e0e64939919d1d7d0136038800d1c8e00dc7a1804300760184003800319de33c4147804d1d7e02ec7a7829701223ce205dc36f15aa4e4c22e86890b8202c4265866f02461f8c9a781d705b102461478071001a391c01b8f430086000c6778cf105460a747a08f3721ba09b42198353059d01360038e8f006601c47a38549018641747a2844708da392c3d8403780e200cc7a3854920ba3d141cc80371b6900ee01980711e8e1524061905d1e8a111c0038e8f079201347a1803b06ce103423487b10f2a49047a4404d879201c40068e4700663d1c2a4819120ba3d1402f80071d1e000c7a48db5009a02e4070816919a9020621888b31a9101c67a4905d1e8a017c0408f430066111c0c88071012202046da824b000e3a3c0408f43007600cc1cc83c900aa1c1c3e68f490a8e40e2040c0330322001c74783990102033c75f91cd0ec21d0c05e828f012202ea05ec033019e3afc0038e8f01a241747a284470322017c1cc902d017a36d2067c0811b6a033c76d8063033e3d24026905d1e8a00cc223819100be0e640018547089e0b443e240cf9b6a02f40038e8f009a020482e8f450066111c0c8805f073214140aa87370296101c39f828f017706f41a682bb194a3ce205cc02d013b382450886ec8103001c747816902e24bac7234033a0ba3d140038e8f1e963d2401984491e9e02046da802d1c121c0488284cf019d02060408f4880673d2404e8f4f006602061f68db4806702747a780331e82063c7a48f4b20ba3d1402f80071d1e000c6da802d017a382405c87030e0e0a5414d90010e8a3ce415880bb0102068c723854d1db609b47a3816b027229b47a140bb831e001c747839902e200346668501037a095479c834d059102e602680ba813b001c747809d1c8e02dc0198f410546063c7a48f4b20ba3d1402f8db5009a44441ba86d0813b02747a18f4901be36d400183d901723d1a06fc0331e820a8c0c78f4920ba3d1402f80071d1e36d4026802d017a02ee85e8e08813b00cc7a082a3031e3d2482e8f4500be01c66da804d07a602f485e807080673d247a5905d1e8a001c7478003035200cc22890591e6e02747a1803b09620d9c6da8147009a0f4c05e80710e061c143c9838f082e391c0308c6d1e9e147c0c5818d1db63afc0728c8c813b36d47a581a9000600cc22890591e6e3d2482e8f4500be001c7478399017a02741f68f4f099e0a7455b8ebe813b02f40038e8f005a3d2c0d480030066114482c8f371e9238243819001013a391c0b8806f1646095479c82a919750276380874f0e0a02f402681a90006114482c8f37065241740308a6d18da054463a82551e9e3ae41478f390a3e09047fb818b103900ce7a480071d1e0e647a3854d1b6a00b46d4400d800e3a3c0b880071d1e00cc1cc800d013a037c6da93a1033102761cc80071d1e00cc7a38f491e8a104c6da83d9033100367a38f43001a0f2c7a4400d9e8e3d0c1cc80071d1e3d24635870f0e4602ec2588c4f001a027206fc3c9000619148c78f46819f473475f40978816104c1d980431c8d02060038e8f0732069c0d18ebf1db605ac70b4037a6be34844ad4007806e001c7a180cf1d7e03740408f4707b632bc6da809701bd02060038081195e033c75f80dd000e3d0c7a48db507a6043a040c44f000e3d0c7a480810a820e6438387cd037e07ec6da83d309e608540f58f4c842b001c7a18f49006e033c75f8081195e36d41e984cf078e03742da91ff0aae253c17a41fb800e00dc1bc84c1047d06fe0018037010211e46b18e470e0e1d140678ebf0a820e6494092731db504d622783e32095033e0038f431e92033c1e98db4821f00dc1cc92dd01bf391472340cf9e9204640038f43006e02042a083991b6a051403887070f9a13b4252811080e300c470440079b6a01c401b8081000e3d1c1ef92131b6612fc0679337065d033e1ef844f00061212003c0071c8e01c4213809787323d241ec92dd0e121ed43838745016a00dc040854108d2110c7a5921b25023b6a003cf49006e0e64001932d1ac64bac215840b1e8e3d142208db5017e0f6404b87b10f5e1c141b292ef00aa3c2c003911704de0fec5899393095901c61cc80cf01ba037c75f8edb032601c472391290e5e1ed46da8097806e4bac7a380031ac63d240408541017e0f6404b40e188563d1422083c907c236d47a680bf012e1eb43cc828f069e190a038c0dd1d7e037c76d8193019e02042a08399104a44a201bc0711e8600dc72381791db6062c04081690a820e646da8031017a06fc3a1870500aa0f4c7a44071806e391c0018071017310bc07040719b6a00dc72381791db6062c0408541073205a47a380c3037e1d1c3da87430e0a05f40018cf100e24bbc7858a392506025c1698b1307c2327a04bc40b08561c5c2344071812e) (ReplayFast.packedGroup 6 0xbbc3ff80f50db61a1c34c85c90ce227cc5308caf040204dc02982590102434c0df81f51b1901d636d86870d32177c41f85c91cea0bbc338807502fe32bc1c081cf025626620e7c6710d0e1a642e4817f01ea014c04084e51832181c612417f81ea04dc02982f501031cb40408e7304022a340f78dac826f26642fc812b853e072a03ac6db107e03d434386990bbe39d4177893d09020ec4095807512ea13d44be4075907e120434386990bbe24f407a84e5026e2f7c5c8889d00e904de07a84e5076213d45d881f516f612e2095c99318322f5433d82f503ea12e2005c00b0db61a1c34c8e7505de04ac09b85eb165603d44ce8be5176a137c1c280f70a424b4a09bc12b0db61a1c34c85c91cea0bbc6ac8347133a30c45f2894103ea03dc8aa858e82571b6c34386990b9204ac6ac8c3121423102095c6db0d0e1a6409585ea81031cb4739820103ea36b203ac6870d32177c41f840b070e24f424083b11f91002e00585a71cea0bbc36d86870d3217ac595834b010204ac03a92890dd504ae19186db039e1bc203ac5a7039e01d433885a70d0e073c93786db0d3217ac0958b5709aa19bc5bf806b26e504ae73a86db0d320bbc676817f02560e9c574912d19b2070409b84fc874f467c06383a68103002c1a585a709420eac73a86db0d0e1a642f583230cca1bc4251866d0cd20bbc595867101022aac1b988f90b46449c84c806b09924742040c6db1cea169c1ed84cb0d0e1a642f583230cca1bc4177808100eb01d48e843db8566252a03ac53b00e9020634c82a7025501d619187ff250641e4242807501010eae05683c68697169c36d86870d3217ac0e78e14825703d4240854b042203d42d384b327261b947ad400b9cea0bbc005834b0b9217941a3812b14d62a341ed894485db1d8c099c6830f0a16ba095ce750b920bbc0f7868304224cf445187690ed61fcc3a587c3241608d44cc812b026620f20c5c28d0df20a0a005ce7505de1b6c338834b0b9217941a383ab031639cc041800a8317062c0fa897d17221a0c10882ec8317169c1ed91f710c61b940c543db84221a0c0fa855f01ee46fc3fd85ae875739d41778bdf133203dc61e8c35025a213c3fd42ed8c2e3b143f687f70ede1d343b682ed046a04ac16f43a799da434c0928bcb02fd0e7e010801520da2b420e7ce75039e0c8c177905d023a1ccc84b439981ba15ac42b4259864639d41778258872b073c60541c18382160411582251cfd0e4601b8d97043e36521c7d1c71bb50de615e8a8486eb2bac29689c886cf2654296892a86cb03dc488435d8bea307a1acd1fb18860d648e087f1177a273460743599766300c61b88f1187d0d4e58d89e8869f157c8da81f50b9e3b8a19fcd811d560f64756432f8a4603e401ec1f505c2345c01e876a865b430c8cb405780ae03ea17ac4e509be2f52168c6cf16550b3e0f380ef15110b263079040858b145c42a41b78db206da15dd20315490ade1d1849e85630c7c4fc42918a4a0a42147c517051d0abe28a8ca8855715c457042a38a2a411214ec35d05890a6e31c8874807f129c1b14039807e00e2124c0a704910a6615b83aa852b148c4de42918c3639ba147c61316d509be01480f484bf0bbc1af425b870a03d212cc18119da0a9a125c1cf201909062b3885e812f1ef43bc8096847f184c71242159636297a0fdc70d191106fe4cc84df17bd06f65ea88d5071228320dbc6db0655069e626832d1679066612f80fa831f1e5c98540298bca00a20c5c98d1aba47020b8c045244105be48589210c52244a0aac9ab11c105462b985a282970cfc8cd41398ce64a6a091c1f503de2a42026c1f50099043e4d9936d036a28ea07fc1f71e5103f636386590621039624e8b6681c3148c20e40df8af22802040c0c90101033e3c184b51a6902f63398d548177189c0074097891e05ba048cde3044a3de2038c14d103101360f7893e80870134021807113562a32038c04d13a6010a026c1eb00870b2c3bf820103ee0bcc78b403ba68e309201bcd931da6089476b4035806a00dc702822b1e6900de118822d1b6100d67c68dd3045e3c7a016cdbd15523802014c029101e1afc35e868711ee1b6c34e92cf20ba00d4016803709aa40c424684a302c6167401d89d5117e2354441838110a20bc440d87c3097603bc09f4037806a00b440786bd07820ef435a86870ce6132c860926f006e19ac2ec859e806f203c36d868706521ad434e86730cde00dc08f82f0806f15d419986bf0db634141ca8e070b4a32442fb8041059613da01ac80f0db61a74178880f0d7a00a41de86bf0db61a7496780370b4a167433590311bd200d408f85f700d500de4078029077a1afc36d8687074e00dc2658121023e22e41ca8a49014e0d2201bc80f0d7e1af436d8687259e135496390310946167c01d882f231601ac94f402d80520f041de880f0d7e1ad435e86db0d0e1a7401b82f1009a0e9c01684d52062128c2cf803b2406010a016c3bd0ce6132c199811f004e40fc016404d8d7a1b6c34e85a50b3a480c8188333023e17dc021c2cb15f500ee06a81b6806f203c36d834280530f041de83bf101e1afc35a868711ee1b6c9678673099e132401b81e7270649bc29f9201014a068c68a813f01de0114844935d10ae03fc2ae8afb15b225241958883005206d41708763163e))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc10b834906aa088a074cc7121060efc07380e90936438c4d1849b21c60e4c9a78021048e4acc18b40e9a152442c66a90590505039e63889a7077e0f0462883e1093606a40d284d50d0e06b401a40e38d5631c46579335023a0d0c005909d078229fa059c0b3092d031e87a8b5c8167005c15240a9941e410204cc5eb0d39021e013910d0219020656780f480cf175c07a4053941601aa026c925227a04149a5404780160bda01acc99241200d200ac2ad24120a12005c0470016013436d86850d32177c73a82ef078619c400a85b500a6126c26a8d2d10664c342fd83c5021a006c42b8ad120ba24cc2c38c0a80a7019c36d86850d32177c2f180f51cea0bbc088808100a606fc6c240819cea0bbc36d86850d32177c4cc401580ce1b6c34286990bbe178c07a8e7505de19c4676808102221c640438099120608042ad8557191a005409585390b6e26642b18053136635da04cce7505de1b6c342869900ce02042ef85e30ce2044438c811101ea16d4267812b024a035c04c8eb305ea135c4bc4099931e2f545fa82f512fd021e2ef85e301ea0ec404384810dfe0cfa043c7190786178c26786710aaa4b6c09284a301ce04d2040d3131ce9019e36d86850d32177c73a82ef01de34b48af404d808e002c0338e7505de1a1436d86990bbe178c338804d09364c040fa85c9237e1d2411a8237093634b441993110b6a3274973404d9cea0bbc08884db009a2dec1d88d80809b39d417784db0222020438c804c8103172407a838921422fa2026ce7505de172407a84db009a04440fa8081140e137c25c40818b92473c0fa867103660b843b4876b0fe61f0c42081bd20a23efa026c04d125d019e0fa86db0d0a1a642f185c91cea0bbc07a8053194e267a026c97d0bf2148c01e404ba69e0b62023c0470db6203c1a38e7505de013400581110102011c36d8d590d0e19c438c80e9009608040e0919f024a008401184a301ce32e2025c6711cea0bbc343804d0102002c088871901d233b402586db008e3564002808706aa02a404c9117132e02cc7388e8b00ce0bfc4a940b38166084419a8c448167084457540a99cea0bbc08886710d0e1c640748ced01520dd2033c0671af102a673a82ef02221b6c6ac8005010e0d5433886870e3203a4676880f0b9202a40fa82dd0ed21d2c15c8233042231144578a22810f0d84043912c815333b408880a91af235941088a1a815333b4088836700ce0844618406782763a5a026ce750096002c177811101021b6c023880f0b9235641e4868b069a0a9c4a982dd0ed21d8c3f9874b2242483c0268255000a02a403382bb07c20f8c0598995042235e474982691d2902ce03381f5016622b403a86171d8a25ea059c0671ae636046c182371af2063420d82b901c602cc22c8360815339d417781110e321b6c3388281000a1c64054827d2521013615383c9040201346bb8e871cce06341f18e850a9a13cc3e781c4816735e46bd80511b1211ac6c140a98382087410c821b0576190400b8c14810f008490382190381012e73a80870636002c177811101021b6c023880f1ab21a1c338804b01524de405983e1077a0efc0e0839f22d6031c18a87c919da068c96340c7848e026410540b386361b6c3438e7505de0efc1b09379063645ac0ea8d6b062a19b44f840a98016011c36d880f010239d417781110096021c18d86ab0ce20d5477c81c107c60efc19e82810199012e73a80870db63564100804b06aa0702025ce750db6356410080870636203c34383c905de19c49bc80a900960c4c6768209038239d410082ef069a0264673879d0166032c153804d1d0e399c6bb8e85031a108436b404b8cd60b541f083bd03822b4404c804a815339d436d8d590402021c18d82ef062a15fc67692c703823fa4153804d0dca3a22043c21d243a0acc2bf4085843a487415987c88103002c04040478016011c040ce7505de03bc69684da808f011c10c821b004a02bc1e34069810a021c0028640808f1a1c0058e7505de011c63c8111078e2dfc24d856c808f1a1c73a804700d2001473a86db0d3201a438c86db10da17aa034c2ef0e321b6c3388069024a02b41e380811da101a60118cd9078e339c0e04047854e39d4177800b026e174438c80470db61a1c3388069063602a401184a109aa05dc90d80c7038227a443690a2818f0c6c1aa80c682ef39d417785d101ea486c49185d3208d02a63388e7505de1a1c02387190ba201a418d80f519620f1c5bf8859015a13543aa905506260d540e084e1231a08946b24069898e353405480691da232c4071c5c5086e14ba063c0c706264ddc42c826d0b0902a64a982dd0ed61cec76883c71b8223540bb814d0422261a023c6db0d0e1a6473a82ef0ce2328c1b780a9014602b422d80470e32038c09284d5258e126c3aa80d303820d6c1aa8313054e265c4a9856f0ac640bc6ad40e38946135407389ff2409011e2fd804701c504de343800b1cea0bbc33881370e4a405c1b7817f07324c1a0bfcd791d2e3a540a5c3d901e904de0058e7505de03d42598cb118f23a4c6bc83d31d2d01d629081f50c2e0e2c2c6400b80ea002a095c0e71cc902068cf814a80eb1b6c34386990bbe20fc1918e7505de19c403a91d10ffe14ec29e8081127a121432780cb01920d0468c818b0c4902068e8853d1cea) (ReplayFast.packedGroup 6 0x21c0548519252d02a648c86710096016c02f805d114a236469d8eb5112a149485d88b6810f188448c86d9013a20243c086710096340c04340a580b6017c46e851914ea143204ec9f7121e246402f805d0c1a2c444834007812606d40034093800221ca043c05b00ba226c69d88a8800f012c45440019232012c000805b00be23cc454891d11c6344429487d910924862000c001064a001c36c80870151001e02f805900ba1aac6408007190a02c464540079902303435580832356001c129811d015e0ffa000c6d900be016402e80011902454c6428d09219605042ac40018096478c05c810b014a11fc2a08169227204a40bc83c920be0004049805f00b2397c04e8d6c82531b140c38a6d09fe237c31240b98216029494191e3017205ec09a831f218102e618f8565079215040b4812902fa417c049805b00be3c0473c80b91b3904d609f82a710b504a6483805b00b2017471787df0eb6141c7168e410b520f8c71f410b8db23bec052c6d902164a0c67a92cf02521bc42ca8caf014904a696785c902164a0c67a805900ba04a42058521127a233444088b1070e40aa094c8c30db219c44808aad111604a444d410b863e46c4293805b00ba042c43f887d11221a04182410b80b6017408588931712227a094c05b00ba042e0f7924681634a2c1bd40a98ce24a0c7398cf5014b234429088c280f7485c640404b80162462006c07b0aaa01ec006932f195e4cd4063931d1a5a493406e839b265e18840318005093619d480b84d30272296406a804a80f70034002932f195e00cc99a80c70736188498e8d2d00c6126c33a8b7f099a15c452c885701aa009a006c0a90c4632bc019800d06e210942008554801b00cc03180a91a5a0294085853d1b4a001498e849d00c20fc443781850a7601ec0588caf085e031c29a8623001e2be414d800d0aee0be47c98dd507b23e42006c6891a5a00cc33a88570252415c006410b815232bc2178554814b031c0548623000a19d421c8551001e0292063c6ab1591029605486230872018c98e8caf006600149268557240a49cc35a80c700ca029405392d70665031e054849d0c4600cc24d867501ca03a41a18af905361a2481f80c6815300cc49e40638936130c09a9083010e018c17c800f134a0d0c57c8f9302763752031c49b09820dbc09a886715b2126c260810b020603bc04380330cea018c8448153031e02f407d804d0151018e344849b000a018c262810310ce009c2608033010e277444c8c58826b126c2608103000a018c2628135026e219c074413789360dbc2604135a19a0dbc0744129800a126c33a868925320b640eb8bd08217018c841849b10d2196c355905d023a42ac8ca8343072e135438d83ef126631b4900819308221b841af408780160cb465790831a5a126c343836f0206001403184c5006619d40718fd9010e03a484490f51496063c15582d080c7126c33a80631a5a042c081817902521a1c6578cd106de038c01390890d7a031a094cd2d02f2040c08580630066126c33a850f02521a2456683f9253204d416c81d721ea054c5ae8621158632ba09ac06302160f0c9a74129995e34b40858033025235341b7901708a60ed2094d08319da018c0198b57113204a2095c6df139d039e526828481c7001429a803310da24f2059c211184101ce17b8fa880670f0401980b301b632bc1d18073035a18e417b87f4816700cc65783a3187632bc1d1867d154e07ac0598c7123f60e0434788210fde0bea05fd199051902ce65783a301660e9403980e30cea34b436e8557017e04342bd84cd10ad02fe05980330c8d02ce059803300e60be46578c71094a15041e4800f070606b431c84eb0f961ec499a8fa307be3eac6f180bf088211ba059c00f016600cc65783a30702455c6388bb91886283c9799074816700cc0398caf074631c424d80b317722ecc60d851d260241043538c02816730644cc84e7112d00ce65780730065006e00e801b010d01ce657800518e2039c09589a700e6002c48d80b323a21b7429e853b185102ce6389083025602cc1d189a700e6002c5dc8ad9125a0e041e08c4325e641d409b40b380e6002c638812b134e039c1c983a30936438c002935b14624d3c12383c1170e310c31c81ad25e617a41088f6080e7039c1c9849b21c6001409a8c071a5a420c638812b134e039c1d1838101c6001424d8675078201cc05983e10d7a203c979835880e731c499a89a707460e043438073188504d6095839312da1bda095c0e707260e8c24d90e3000a04ac9148a308257038c1d1849b21c619d462f812b023e040409f412b8d121a1c33b8c7121064cd456c800501c6039c09581e707460e040b28135125a2ee4621807302ee05bc29e81aa80e72be41798f8f00e625620bbc6890d0e310c8418c71125a0e8c1c0800502de352c36e829d06c105be43081379836300c61f881315c904d656c80db03d616c437d412b87260e8c1c08c71003a006c9ad83c1025604d40ce800e8257126c33a812a826b2314343816f118e241447583bb122504ae16c894c81d3009c9a7932081cf0e8c24d90e3210631c488080e7075a069409f8851038e47ec89540e781ce0e8c638849b21c644041c99083000a394c074802125660fc442887ff038e47ec44240e9893627aa073c3e10782039c074801d014e)) (q (ReplayFast.packedGroup 6 0x17bc3648e73014a326c1ab813d1dc20ab42b440a59bc23964015903d18dd01c602c80db0d162d9422a85ef03550166038801903d6098c8b788210eca029406880ef00b1034607e86ab00321b74190818705020732052c07103d6098c00c86dd0642029407781872722071c58a8329072e472c29390a6814b01c40f5826322de20843b2801900b32c2416f401981fa1b74190862303ee0164739808313ba0064606820517ed01c636e832101b607ac038867d223644640f380ef144205044d3407183d61b7419080db014a02a40fb8ff9013645bc18388210eca1dec03880ef09862b2a054c1eb13a102960f580db143a45bc410881f1fd627443bd86790dba07dc4e2809b106a4d8419a93090bfe140a04dc09b001605ca04dcb1f02e602a4608809b014a03dc0b280d106da46d20b2c6d901a103de60880f304d602a2079c6a30339034684188d48153029404d9083180205cc1378c11180202a446a80d102e60cc404d8127014a05a41e48bc909ae39ac53c810503622e7424085cd070a3eec96990ed01e63d5c07b8dfb044a0d42068cbf9015305cc1a680a52362034429380a92345034608291e3138212d4063409b931606e404d8c1102e62fe436c836d1341026e04d80d11791026e04d8c1081a305cc36c898b18220db4942409b91aa0cc404d81b912ee06bc3b8878910862d8c833835124320a4c295854702ca036406888aa835f0cc435180a502d21d943f582db05ba03bc07980f706a2098449d8fef12de184c4c440f7837606bc3c587870f1a1dcc7f587e916c6419c93f921918aa153c150813681370cc446b8bd513064a1407b87630eca0c2c7f5878924fe48641a882a10322112c060809a834b112c0d24173981e036c6078c1103d645bc410876518021f4c0528c0f020a03ec0f38c1102d707ac1b540a584b2303c11486d9045e029460883310d02284c53d836d02e502960b580a501522c7c6088b2f14f105ae12c822902d61b64607416b81fa05ac3078d0282d7029458f816b04b2303a0b5c16b180209ae3088c0882d72fac6088a1315ae301420c821102d60c2a12ec38901e90966052800e845f029458f422997f2284c05281b5163d07de07e90ba82833fe426140a58016029460780db180102960058c0f142607ac12980a5179104d640687e1026a050402882e683870f2c07a40fd84b2070c339867101fa07dc62d8229265631ca0fbc6730ce208c4112932b19fd03f607e8673038609643388ceb04524cac68f41c381fa19cc33881f70bd24bcc10e8c731a3e070c1158ce2838703f433986c30d82074c0e1422183ea1dda0fbc22f03ee16fc639822b0442338a117c1f701fa16fc68f41f781fa19cc36186c103ee03f412e8c61045e334a12ec23101fa19cc36186c1045a07dc62b422981fa08a41138c60844303f433986c30d8207de0e982ad03870a2410040fd8ce603f410082590ce219d412e822103ee036c53383c1038509761368258838719cc33880f50bde115426e8d5681fb09ac07e82c704ba096433986710bde115469782f704e245ac090935909120f0c0e14271878a0962136c6730ce20f0422a426b87820962110c6730ce24cac67141c381ea19cc33a83d109f604fa07ec0fd04d61b0436182590552329427c93b50782088207ec70d04b219c41798d250ce6195436186530d761b040078af901fa0ab40e1933084d7345433882f30ce6080466b8a3b196e048c1988d24844319c433980f50bde11546a88c7314a2088212cc6730ce217a4339867125e609643388639035a357a134cc350c5230f212cc1eb0c72357c12c867301b630c212cc67304b218a4131c0db1879096633980db186906760ce86b2810f1aac0434253a2360b3c183423791aa1e7a11ac18b0dba385458a82d3016108ce192847284470b2c78b421786022b72078ca6b01e22f7a0bbc4dd02ed06360c68a3284172a04356834e841323f498d8f70840749f44e540ff840203fa0ffc03b09b2192a0c7c1b303de063a0f9c6a72581075652282ea839f23540f591031c61071e13b81cc838b481c0e641c18646205c89b41bf943e03845ef41bd9a5a38a20d9c615137106ae3458b20834b066c09b419d86621e3c3b686fd22e20d4202fc66d167500b602f802c82a30e6c0a84193a1264d542ba859d1196167a0c7c9b501c229a20c6c61515dd062e00480bc830b08044d3417f864635bc0c08c0d03fd05e633982be82ef138c5ea40018002314a04dc001013505be00092fc82cb00048f0415580021bd20a0c001230104de000902c826b000419d41298002101a085c001231102e64aa8adc802b480c00a40b18c42002413540a996022c7a052c0f904e502760aa902281270c6c58a81d5237607fa043c31f250501ee07b884e80bf017c11282311eb9017e4b98f8a80bb09c4101405b8dba44dc4f081f280b3020c83c404b8c423e5405e40018002012c33e868f03d60002025c04b0002036c480404b90421d9439c804b267a222a025c00100b6016416d82dd03ce03bc07d810523ae21cc67e88d0800f044433a92e68003012c45480070002222a003c05900ba0af40f782628003000402d805f00b2021c4768879000e234c67087db0e7a33f2003c919000e021c47d86d9000201ec0714087800e23cc48c86d90126017c02e809d1012201c3c087d9014a) (q (ReplayFast.packedGroup 6 0x206352933d153101d60f58afe80df07ac037882115fd01be35787a714564be45f8405b80b200bc0c5800e80b300bc07d81e700ae026c4288059001e00644b28bbf00ae20ac807405980b200bc07d800f0dba0c8c6e280cf00b6165c0de80f1023a2db4854808880b7016401780fb001e07ac38a81df0b26166c1918dc50dba1ffc8e884d11a921d4c0c19079153e068c89888150126428c124845f07ca250c040405980ae026c4b288c910a21e7a02bc06f00b207ac8b788210eca1a8c017805b267a015c0e880a501f226da02dc059005e026c35881eb22de20843b2851503e6016a037c02f001e062c07d81e702d5016e02b8a0680b302a4017809b265e016c8be8e3308f20fa402c85270aa9016e01781050c3e07ac8b788210eca003c038923901f901660f5916f10421de414082af108900be02d8185005e31c402c402f83d6036c0378075005e48dc61e402f805e036c5a5407581b62f7a037d10300b7098c01781eb22de208402d806f01b6287406d8b0f17b901be019805880b700bc02c81eb22de208406d8a1f0eca4c3c2fe8c71176100be0078059005e006436e8efb13b100be06d8059001e2a9c01789d918e2073a017c0db186a026c06d8c1901b601640f5826322de20840079251065201bc5718053005e07345d8805b040a351c3368a1517bd00be06d802f18e22f7a037c0db1b7e1e9202dc823064a036c29492ff11fe018c5ee83f31719015e16d81e700ad012e0ff92c4807f3bb44b6402f8a26136404b402ba286286200cc02b0032188405e8105037a00bc02d804b04ee00fa025c00b003202f4310810501f600bc01581bd00b608d419189a507f21ccc4e3402f8032041405e8621001600bc13a80fb109a02c2017c01910ce0adc05e802b13f609dc01740198032002c01582f706c500be1b18b1500561b9c20886e108be474200cc01910ce0d7c8e8853d05390066005802b00320bdc1b183f904fa05da00cc0630016006401583230dba09640e683b10306269422a85ef05ca33b4097402b84be420c017804b003200ac02ec05905c900ae025802f210600641d886dd04be049c2a0825502d20d3422a85ef1a82023c0bb87412002017472e80b700de00ac6f9405d9a82055c13e8df31e5a08ac7c2404b805e188405e8105037a016c11a8077072e1214810402f84be1ffc23b91d1005e17240f5804b0c4202f41bf8637078206b2025c25f0ffe189c841802f03d6012c026846117de30ec6238bbd0a4207d403a85cb2161012e2e4838100960a7a017c7ff005e188405e866302c500be01791d10a4e1ffc313847708fe420c12f886706460a7c06d81c5039a27a46e28491004e07640e9805d181618dc32d8329053209a49b385c7239630ca02ec3231b8a219c36e817702ae017413c850903822c5214fc801187500be0b481270a820d343ff83c90dba0f7c39383e304aa37cc41b87511cba00bc0ab8f2c83931a8c4f381c91175092601280a104910a6e010877c851b03e4691428183d611d213fc62302ed09ce00280f084e33e747cb85051dd509be0e58a8c84db03e4535426b827e0a9c365417f9b3614146f540fd81fa05fa073c0fd01cd098607e8a5884b303f4327425381fa2b12128c0fd129908de07e8372845f03f4659422981fa1cd2107c0fd2091054e07e8152812b03f404a41df81fa35ba0e3c0fd211106fe07e9158837b03f470741bb81fa083a0dcc0fd199d06ce07e926e835f03f442b41ab81fa47c20ccc0fd2305063607e8c9a82ef03f4828417381fa077a0b7c0fd2309059607e90f482af03f4140414181fa40fa094c0fd0aa103de07e902881e303f436340e181fa19ba04ec1eb04a60162038c05901f601c404e819915163bcc204409d80b203ec038810503d603d404e88d500d605dc349882115b2003c1918cc90f4e063419a88ee814b192c3f5409d81fa003c07d861f1ade199432d86630cce1ba44f987fe80e3016407d807121ae24dc545407b8cfa1a3441387fd01c228945118a2b0ace18a42d5407180b203ec07a807109ba1a2c30f928f070207ac34988210f7a47a404d407181ea01640f580fb00e21a94007867d0d1e20843b2807b02ee062c0d9809c80f701640f580f501f601c4352867d0d1e20a43f4881f1fd620843bc8765001e2fc4467933d05ba29ac0c58bd5046e029404d407197d207ac26e80e11449019e225800080b3003c07a805900e2019c06d807b133638f45f1407b81b638a4351867900f625e43ab8cf301a3145404d407b81b638a47f1882100f603c2033c07101b61a2c07a89f509d206f40778067060d02962948fed0a2614a4897895109161b8c19c83370a9e119c0b7812902ae1cdc3668d110a1617cc24a83fa80e303d44538071014a01c406d88a700b203d48e8852701a213745ef40d181fa036c12892431442488c3078fed1c1e23a2038d08300b201c434584550d9203f424c8323060e03bc0c380d11ade10c43ff40d18d46073a038c9d900b303d402c8071014a177443540a582ee036c2ee81be80e3016406d80f500e230747f288210eca2b7c07a8c1d0bba138c33e81cd03ce162a038c05901b61a2c03880a505ee2d9403180f50762120486c40a5a106016403883b10d1603d424085ef07a101c607e80f500b205a412a834d0d16188c0418071024e4ca47f7817708aa) (ReplayFast.packedGroup 6 0x145403a40778ac234c41f480b104ca114a02ec09b00ba017e247807480bb00bc011830f01360524007805d00ce1f5430885611fea02c452581e70d4e0b6c3dc87630a2a1edc340808080bb00bc011830f01360524007906f00ce158416d895f03ce292c95a808e804700bc007831f0136008c18a823900ce15844ee805d100641bc8898c92804727740548023003206a418f805f0152008c03e802f001e00640338561025e026c86680fb011601dc11c805d0ff21a9c03a8515106101f60d48019063e01f432480f5167503ee054802f003204bc194809b219a03a407d83c300ce07640c78241054d03ee12f80a881eb0c2465b828280ef0084081888d0535008e4ee80a900320c7c0c18077117a008c242855480bb08fc058402381520c7c7038023003243341de83f080470ca404d80a900324334017800f063e02b455f89dd1c0e03bc0e08023080a4d3c07483170562040c033823905f20ee407a827104060aa402e4023863e02a470389dd01360064866802f004a008c0068a71077a01741d882130bce0ffc52040f5811e02040e88517122102a604d806701f602a404980970a5200bc00785610d0203d207dc9dd012e00bc00780930292019c2b080630a521a8c03a8681091e41cc9b140f581620fcc438848f00c601d2017c6ab009a041412c809b01ea04ac049806701f607640c7802f016103ee058806700ea0fcc1e081cd052214a404b40f58136096403386a5020a013418f81690a820abc15980b10a2e206c3d480930c5a18ac07d800d078201d4118825b0a620d9414780f500010ace31080b10a2e0fcc35289cd103620c483787d90ff21814304864d04723fd416d814903ce0c548bc8532855f026c12c8067020a01340ec818f055e090635282410a2e33ea157c5670d4a023c33f800d228202da153c08f016e19fc28a8b0284b3096404d429184b60abc3eb828e84b3018c082801904b2073403382a707020a42153c1cd0902019c058807504b60a9a12cc25905530f040ec42598b4e063c00c8067020a01340588093005f0fcc12c802f218d0a9e1f9840306ee3f12148c0b107e60a3c3d187d10126025c92c807484cf12040e68095812a3e7a118d06100e9083642580ba83f749f403d41a382ae09443b340df82c64102023d1e7008e002c0e74047a3a203bc9a9804706bd035e70185111b4502567d385051ddd01b61ef809508a2172403690170d0a4ae480e40958b9201b480b868525721a7424d8d2d2032035c31d406d80da0e941d7845480db01b41d483a325b60a9c46280df23a2114424280a1012a0fd40648d070495025603683a30752037c15391d108a2121405090170ae2172494c8cc30129037e179806d07460ea40fd839b054e23142e481c71a8a40140d18f7304d2371a036c455006631c4058800f054e11841c08a6d00b607c403680a501be010a036c5c9052201b43d5875d04ce0ae41188d69041a359a153d01707820a7c22a42a5961a0be214fc3a30829071e1fc829d118a1a7c0f9829f089e0dbc80a904f1a5a126c6c784cf01ba155c0e386bd0dba3c946e8800d04410a7e14e869f03e609a46c784cf2026026c6ec8ced15a50a7634f81f31bc204ec7d640a98a26145c05440558792015206dc3c901b503d623280f485330f3c07a428187ae03d213ec5d501e909e62ed80f484ef0f3407a427587aa03d2134c3dd01e9057626b80f481bf002c323401f803e037a045c31f02b900e601c808a812b199c04a42638d5244ea12fc019001909662b3867f0d46090424788051005094604d8519014909267bd8ee50a0a3df211ed06500cd08d64f4920704a2050416c420788c603d20aec2d702b9080e341884681bf009406f400f801e30ea0ffc00f040503fe00780fe83e7003c4d241a7801e069a0f5c00f141d07660078c4283a3003c2d041cf801e48ea0e6c00f0739071600788008383003c5dc41ad801e1efa0d1c00f0efd06560078930831f003c0d64185801e418a0bbc00f15f105ae007915682c7003c9a54157801e4d22097c00f124904b600788c68237003c43b40fd801e246a07dc00f122d036e00784f0819f003c27740bb801e2cf205bc00f172502c60078bbc8153003c5d540a5801e28a204ec00f111d025e0078c2a8127003c626408f801e2f02040c00f17e501ee0078af480eb003c5f74071801e44f2037c00f040e4c5461d404d801e0132033c00f188d016e0078a9a80b309a4618405781820a5c033404b8a8e43fa017c52917a900ae54982bd1669003e017800f1d860272007c00f07820164038400f801e23540f5804b15b2015c0158c5d1c6100ae054800f005e07ac01540578152012c007802f03d6015c015c1050055015e0f58aff104e207c3fe876f00b62a5402b8b071539016e56c867d11aa07ac02d8aef204636fc3d3405b91aa18547184057825a28d2025c02f0096015c08280fb00b3079c02c405783d6003c015caff10421d9402b81eb00f61364015404b801e07ac57f88210eca01ac46a81eb00b61fac0ff818f0095016e3b286a3010101660f5911a80af07ac57f88270ffa21145f4819517c9003e02c80bb00b200bc037936f01ea0164017806f265e016c30f8057001e01c40ef918b23a2046c396905d0c6e137411e860117d901be02c802f265e015c02d87a700de01d441087650fd6)))) (q (q (ReplayFast.packedGroup 6 0x1aac05e800f008e09fc00391d10a4e026c0e282a30f7600cc0584027800e01d2011c00700ea009c011804300d6026c03386a50c3e1af4026851510361f642ab8527058a02c2019c7d10589009e003801b839e09440b580de800f006c003803308aa006c01a8063004d00d600d8007035a308c0e5800e804f32bc1c08251000e08f400740119e063f742828fd4800f34b49978caf0022006c0138007006616642cd8043006a00dc14f806d038e2bc438a82a4806f01cc17b8ddb04d23e9201ac01b006611840e687ff05f20d0c0bb829d05023e4a008c0070022009c0b840118036009c0f98007008a00cc24d8063000a1e6c01b82f707f204e40ec85ed04fa0a740084027800e006c0808caf0736009c07e85f6804f006c0039083265e079c077816b0345001e019801b03da006c003825101de01c40b59040802312040e68026800f006c0268011000e2d0c077807c804f3b1c0988fa4800f420c00d8a2d0036001c841801103e60d0c17c8177123d0046031806b1212006c0218caf0b2a00cc84188db03b20bdc13e829c800f006c003932f0022018c841804300de434a008c01b00ce001c0088109265e126c01384d31171009e3528caf0736006c37b8065025a046c04d83f3020e02743108005110d004606e8ced232a434c05585fb021a0ebc126866b0b461c743629070800f0ccc00386c5000a054401383a900222e6c86990b9015a432421d4027803600e400380dd0d7e00cc00d8027210605ec8698c8d150e026c82f8266804f001c35c803f006a0ccc06e86c502a2009c24d868902e634142d1800501de00cc00d8cc7228e0c9c02f87ff083e29f202fc157053e0734128806103fe05b4777403f800e1b14019801b14b900d600d80070d8a0ccc06e80331a0a2822003c0330036126c65783a9075e001c01f80370242017c09c85ed031e18e401a405fa1c2092a01bc0dd19da434c086809f006d00fe00d8039827a0bda003c49b195e0ea41d7833301ba0e6c01386670cc2341400390d3210600fc00d863b03ba00e46a5834302ee260201fc62104c100e665783a906660ebc1cd80dd1a0a001c31d802703ba00e405780a3059a29f201cccaf07520ccc1d780dd1a0a001c869863b022e2454267809b003600cc1d48266800f1984333809f033e0484003803780c644d2019c3c1003600cc638815703b23b0c00785e925e6157c00d800f0442080402f858919ca420c3f982511015006e00d8d2c803f3c640a58da680371a1c00f808f0036002c24d931105e20fe434e81b90bd616d42df800700c602da00fc08f0036002c01b801f0db224f42ab81f701c614ec1a18394803f002c00d8037003e00fc08081090936340434383c30072135404c814f035632ba04cc49b0d0e00e426a800b003600dc00f803f07864d541e28101021234040748343181606e40b2853f0156027c68a8069045100e6005801b006e007c01f83c326aa0f140808109159a001424d8d01011e1a1c6478121099e442434e80f70d7a1ad487b85bf03ae4d3c6d780e70686026c34890c9012a00e46ea89db036d00e60a58b50803f042424d8d01011e006c3438039003e0d146478098814f37d42828dfc8073023c00d893c806f006c10081010936340409386870016129405385410db24ae49098caf26ae00e42ab813d0a4e14ec165816124d213f406787c70f9644143a1803714764e8c0914037806e0a1c9408e26814f006c10081010936340404786870016040c087871f01ea23d40b78173127a029c07240f58016006c24d8d01021e080408180fb011e17ac0ad85bf057a13f407f8da7029603d20adc08f0936040c005801b1a02043c10085eb0b7e13f407f80f50a9a2ca2095c5290135040e00582ca81f7006c1008101011e1a1c24d871f01f603d407f816f02e6029c0728abc81ff1a1c24d8a7d027a135422d808f203903ee00d820101f613f42a68a8481f71c7c24d8687036605bc0b980a707864d5207ac08f003636ac7978f1904d208947988f0f0b7e17aa047c08f068e203a047c6b50066006c343820100160b2c24d808f216606cc53e408f8d6a00cc00d86870402002c165849b0d2e0f040d988f48037006c04782d08037023c3438beb0bbe15c41e186bd0d6a1afc69691670b3a167c00d88ca811f1a1c005808f17d6177c2b886bd0d6a1afc69681930b3e035442e408f8936340499786cf0d0e32bc6969311073604041a28c8f22121a7435e86b50d7e1664047800b195e0e6c24d8d011a5a4c4434386cf068a323c884869d0d6a06cc2cc80b7859629f2054d0471aca052c43d408f86d20984013408b9616184c59c4081a4fa02e203ec1eb03f501de999806680c307342408e5480871aac03081df0085018605d805d1666024a011c00d004601aa02fc2f701fd008e011805f00c2024a037c09f02b644e2011c6ab03be008a030c09b00ba003c03080670d4618640fc900f0a2a483405b406180ce145c007805d00de07c4030406f87020e2c657807480c3158435186191581017e35e800d00dd0176006805a80870034035402f82ba01d2011c00d008500660308318801b019c01180a900320034686815b196e3b84017800f0c22026c04980bb0162145c079400d81520064006805d0f9208e4122802f001e02a400c8023013604bc02f806702b60524866895f00ee) (ReplayFast.packedGroup 6 0x39c60580e1269e05940088093000e4e240a0817302c6133c06f801f0146027c05080191955007e00388d515b2028c03e91030f7241bc377801f019a4324009401f81ce032403c80ff003e3ef4103810882c7001c05084d50a4e01ac06e813901de03c4002817d00fa03340a8847d0136058c28a8517016a2e545c48a5482c7440c56c904082a3440c56c88d5208101ae35f80cf02a201f453e40118176034c35e86b50d7e00440b98165028202840a8807d11e9004605d801d0042005c566801103b6065a008c0070cda01ac06b801d0042005c566801103ca132c8ff81388023028c04f80bb01a6031404d853f000e1afc35e806b02c602840128017114242949c48151219216e40084163813e1d52035c0bb003a008400b8acd02c6034c06286bf0d7a027c84c81670196032405f806a82cf027c01090990176034c06286bf0d7a02ec051809f0142008400e80170c7a01ac70f8019276a43a20b1c66d01a61afc35a81810306032403c823709920df4008809a82772bec016813b02ba03ea0b0ca470171056e4c28c2c82af086c03d8a7c81ff029407f8fc91f6a03ec0ae810c81ff02940458fbb02b23792045c0fb04ba03fa011c0231f95002e005808a821f002c0874151801614ca043c00b04d500ae005802a801b021c006414f962200320a6c00b081d050e5f5800c818f002c063413d80161f7209dc1b7001904e6005824282630aac006412f83620032096c00b160904a600589ae8243002c27c411f80161c3208ec00b1a29046e2d9800c822f002c3794113801626a2088c00b2731035600580d4821b002c195410980162302083c9c10019040e2f0800c8203002c9cd40ff80162b9a07ec00b129103ee005888281ef32d400640f5a5720032074c00b2529039e005897081cb159400640e3a3aa003206fd1b100190376884800c81b7002c4ae40d78f420032069c6990019033e34b800c818b1b6400640bd8d0e003205dc685001902de00589d6816b002c58b40b180162c2a053c00b13bd02960058342813b002c598409980160d2204bc00b167102560058b348127177c006408f8bc6003203ec00b059501ee00582f080ef179400640758d360032039c00b147d01c60058b2880df002c59f406d80162aba033c80f001901962cc8c66805300a40064063807e280a030c03f140d01767dd8f5705c63b3a02ad2cf001900c68f1800c801f00c479181f5001a003c02085e50bc6015402c8faa80ab0034005800f0082178c0188f23204a3dc410f92d50005010634e800c80630034003800f0d0e01847d485e5240e34ac1f08f991bb600c410281410996044c7d2805d1d46050c258897c806300c40078fa500ba01040228e551d4602d42588055210e036a030caf30019003e003800d001e1e847d28ddb0b7e000c0ac8f9901a60e3a007c00d1f4a018469580071a9a376c0ac82691f323ea480a80ad08b61a1c04d809500c6128c08f80eb001d018e00691090d7a0dbc0b08b81087244fc6a740619bb600340308fa500ba05641348f991f5240549c9845b24263eac7d38547132101860068fa50f4216cc6ed81591f3216fc001838f00bf001c633405d9bb604ec7d2405b84fa3112026c025008f4d3c12387c88087002c3ee8222803f002c10081230fba0b2c00f800b0402048c3ee82cb1e3500fe01f8519013500fe01f8bdf17e2002c58b833100861f948d0821f0da5010e0058b17274621140068b1102562f5201fc03f17aa003496785c9145e2fa201fc00b036a2c5a01ec00b02cd00e612e803c8037484c006400b80160032009cbbb0901004600880130036008c13a8027814e367a011cfc50a0a3bf200dc0c504ee05fa009c013018a09dc6f840139bfa09d47e5401181ae290414c8010801f08bc1078344801b001c0498075001a235400980970d02026c294848f0392019a006c01b00ea003402386dd001e062c30f805b037a01ec01183230de247443f3865700ce1944333809b0476294c1f38381065214ec374811d21464322011c00d014a187c0de807b0316016c02382dd0ec6026c890814d00ed003e00d800f001a1b7402380750136294c77d825c8037006c006832104aa01d405885210026024c35186b30f021db4011805d13de01ea011c013004d006e03a80b10a42004c04986a30071003600d800d04a2004c0e7927d007d006e00d800d80860034011404380ea05dc02180bb1cd6016a021c17700f6004c10680b10a4249f407789fd04c500be10886d2802701c4097802f009a029403a809b002601ec0a681a70519004e0b1802f002500fe009807a805f058c049800904fe01340e780a500ea183c340803f0ae238cc344802f02f2450c3b1876f1d4a0bdc0c68e9f027e3614112838c807f019c049800904fe025c002804d014a01d43078639030a076400a914304221d8c7f592e30a8e3d7a017c02f012d00e63dc906f267a016a01bc00711a900d60f7826e80670a240e98602804f09440e790408027004c097800d04a202ec07980928027009c355831d10da1b7c01982f3006a051c0098555006a133c0a24013806a40ec0a280ef0046003401a8005000e047c722811523fe004c0b580370aae1af41458811048a0fda01bc023001a094400286ab059204a201ac023001a001c019819502220be475281f3027635f2019c02300ce)) (q (ReplayFast.packedGroup 6 0xcc40c8830b001e049c0128007111209b40958000804b188401282fd010a0c744868285021643c43668db7061a0e42012c90d15de1d7c9844021824e003a00fc55f066219fc17487750ffa16ba001c0cf0005007605a82bd14d5006e87f8b550fca4bec0c8804f00ad005e24780c5002e30f41b69142802f097414a4013a746149c06f401182564e8a007c07b0005001610380b08007037435e86bf0006003c1568005002a046c019811f21ce4ed2002c00301ba1af4020801b000e00142df85eb0432004c00b4005800600c404d80050036003c081800711aa1a8c02091030f7241bc3778529043602bc29f807d0b9200d47ba400f8156000c02085bf0435000e00e811d031202b405580410b92006c00380050d46000c02880110062040c31f8bdb01220a8400f83e3001d007e061854d088a2f546108c19124e055200ec0110206006c00388d5000a0074351924f01e6027200ec011003a29f4001801f01ba1af435f80d5020600c435a801b017a009401380210079009e90380831dc202fc102807f0c9209148f68234804b040c4a340218206481c00391ff028d007e0088103003a043a008c01d01ba1af400d8021003e003c0088025021d004600f800f01ba1afc35e801b004e113c24480c9002220441028dc5008a051c01e40278036007c00780dd0d7a009608d801280430104003801d00ca29f200ec01b000e047c0108457001e007c00e811b076e4e241d8802500fa037435f8027097a2cb2013c0071b66051a012c01b08ae003c03e811f000e00f400e801f0742046c1d840218086040c0188c3100620ae4002809503ea4bea002c025004200c408e811f00fa037400286bd004e000c1088c44804f439c6b84021808e001c5f88021023630f40fa825d1e4a017c7cd4021803630b40128457001e261406e86bd023e0082012c03b01ae023c05d8075018a001c08d8c3d004a2fc412e80271f3500ee62280410086013415a80530076006c024403b843a00ec06e4053a406087409e860301b900ee35f86bd00ee00cc01d40499ef23dcc0248c2c809b086c0214049800e05744224047800e006c01240438422000a009d017002500ee1008123008500d67d88077040204b40fa8f268063023c06b402797b601244d64013889e35340094025985a05745f84023866201c2010cd4d202a10d200fc01f0386052c6eb401f9f360a646ee401d803a377414c90151f3500760e1814b202a375a00cc0ed01d6038200bc02500d62dfc2aa802500d62dfc00b801d00464d3c56c81e103ae19b41e380af015a026410d80bd1a9a031c08f80110042006400f80311f7a2354013403182a604ba013cadd00761acc5238781042e0c0c0a4809b0492095c542401f822a057c03480a91f7a0a0c00f4023804a01ac1e380af16fe02b404c80bd1a9a031c08f80170aea008400e80e10996008c026802700a6045409f808700f6011c7b94027818a154a011c02500d615d46a680c7017a038404d83c7015a132c0578b7f0132086c010909900f200d4040824f03ca079c2cc8597011222fc011803111aa0582011c023004e056402e40899a9a10d2040c12f0c4609ca01ac07900d600941e380af0436047c6a68011002e008400e80c5019e235401a85f7025e04140ea8156806b033c00786bd0aea005c12781e50b3210d4044803480f3009403583c7015e02b404c821b023e04ec033406b802e15d4010801d0176024c0a190050d7a1afc03e88a10b3e078c70f81d700d60c4409d406b8d7e02940d080da808f003c0a58dc6806b005c00e80211a0a031435e85a315ee079c05c88bf148d007e4d88e6b016d0046051802500220f1a00cc10d01f6057427e4011808e006401a862300d619b400880e901761b14049809f000e007c6d78079019a061c23e80ef02a1007e00386230d7a01d43628021002e007c2678139022a01e4893401f80ea01ec26a855708f6007a035c019006a188c00880930402006401a86230142011c1278011003a008400b8acd0b7e0792023c019006a039c36286b7003a008400b8acd0176027c012934f26ba0384035847d008d01ae04f827b008f16ec3aa403581ce00640088093004a007400b8035008e189201ac0190d7a1adc00880930176028401a80cb019212042ab84c904a608a43124035804a001c0088093002e0ed407380bb00321af403a860f0b9209ec46a80ff010202e403580ef148e1aa426780350532070c0458de6806b3f3c01a8bd52722435450c406b824a04e200cc0110126008400c84cb0b7e001c9c4806b01e201f408780cd011a423c03d8e45027d0236035801101e201f40668093003216fc26485550cda00740108017159a02840468adb257903c60038019099201ac2aa801101ce024c9c485bf09961994050801d002e013400280ff01e2048421e81090225049607780808227363c0a288fc81e3289c07880cf1b1e0514104406b8196032403580110126006426585bf0196043c06780070cda00740108017159a0284100813903ca04540cc824e821f080453e406b800a02fa00cc007004a005c00e8021159a02ec05180e7181603849a7814102ca05cc008809f01420064089811500d604940ea8109819e03c200fd103003d01ae035813901b9007e00388d515b21ee4837810f05b500660128017003a008456680bb0146) (q (ReplayFast.packedGroup 6 0x24c00080fd002a001c0048d370126000404a80070012024c00080190056000c00b400d800e00240498001001a05746104019800e002404991a12746026c29485c2802300543518007006e00240498001003200446c5819d0129006600380090126000404a8017944606d46104015800e0024049800b80023112003c8510016001400b8019000e03bc61e80f3066239ac5a28a8c800f005c00c80070016001461e801514ee006a00ac015003a2ec200ac01504662b8a00ec40b04b647ec488401b987a001411092fa803303440034017800e002c00485c904ba07d400b86b114e5005e0188b49249d001e01a801d000a004c00485c9006e28bc00340038006385200ac003037d00460019314800f001c5f4400d800e2f92005c007001a018c0028a1f002205740058c188023001c50f806322861dac3e187630ede3fac07c8523096e12340138c3c801b00242e48005001a097419780251455001604e80090b92428404b4001802e004404e8007000200641928011016a169c0148621020a00541088725020e0014240801f00e1006600880090b92084400380b5014e025c8a1856705d9004600d80111456000c0008325003218842d3801504221c94436401f82ba3d5a00ec00717bd006e00380090b9200fc07c821122860c2c3b18c490ace04ca00cc011002e30f2000c001001217242d3803c8003000410891ef0012172400c85ad0ace025a00cc001042247bc0394017800e005c05a8011002e00d2001c0030011005e2af85cf03ea007c105821103ea1a0c25591bf0ff62b1a008c001042247ba007c08f0011003600380608017005c04d4009800e00340058009001e009405a400f801e00340058009004a0154038400f801a002c28d80090d460094022400d800e003c03e800d00aa004400d860f00322de200dc00700aa235400781e70a6e0022006c00f040201f430f801b003a00340a780a50066480c57d401d800e003c0f38009004202d400e92fa8043003c100861f002201f400c401b800e003c100861f00fa018402a80110033239c42e8cd9040202f403380290d6a057401681bb01c6480a008c00f03ce0024011807106f23192005c0070022003c0f38009004200e40b4800b013a2ec45ef82db25f62d5487f801b0a421dac3b2803b0a8e1f0c06c400b801603d432d81068017003c00c800711aa003c0f380090d460b6c3b1876d0ede1acc017800a807300440078039017603d400c81288073001c00781e705b61d8c3b7801100c2395c01780a701f2003c0f382db0ec61dbc01780090d46002c3b3402f801203cc3e08d8a8033001c0fe862101c60dbc01483b28023001c008801900c2188c007835303ce00bc05382db01f2148c3b18feb0ede00e4071814f1c660e04038815d25a500e6003800f03fa40140048095043200041088b0721b601b4194831d26ba18e49158e9a805f001c0088061001e102c12a81e700120084351868127461f9416d92fb16aa149c0c8844b052e1d8c83780c1009e010408587b90c3a17c43db8493026d0066004809d2746149c06f81288023003c0f38009004205a4082809d21fe04ac00d400f8022003c13c83c10b9e00240128094802300bc00c802f017603d4004809d00223062017c0390012010c6188001005d010e0078043008e0252021c0090072003c9d185271cd60104079860f0b3e197407a8043234208b43f24043801200041ae8a931b1606d40828a228083001c06f88d48073003c01c8041000e0024351809d008e02540a7813111aa010a023c02904f901060038039001e0024351857d236a09e42e7906f012a039446a81010f7100e619880088033374435e8066801f015400781690032010401c800711aa0024351809d008b04449274041800e235400486a30082010c0989005012a18e410c821100023d82021c117271a01ca020c00f02d2006401cc011001100660048021004601c400d8e6b03ea2a1460c81310b8602cc369400f800e00240078bd5004601c450c80f91cd60c2c01c8a85016604c460c400f800e018446a80670d7a003c09481f5145e3ccc00c81b5012d0066004804b014d003e03386b5017a03dc2cf80290cd205740d98f7e80132144003805511aa002461e81f5274a403a004c0550086006402080290086401400c8219008e002405e8043003240140078219008e041431080d30d7e035410a82c30089011e0038c2d02b612047ed8f5902ba1b52022c00700863c740f38621001e23540bc82db0eda1acc5af80070c42034c35f80d5185a08540ad84811fb605740ba40198c4202ec2b881430262038c35a86bf06de03542fb8019035e324c616806f036a28aa021c00700aa235454e87a727190106014805a807b01bc6228ab5153900ee060877110862d8c833927f24320a4c0d2403986620b7418587630eca3fac3b7878924fe48645b183510002112c14b819b0182087c09a8ab90c6500d60038bf08067053419886a0806309e401c4027817a2d8c90c811922d100160028070804b07d43f28331000246d40fa93a30ec64bec225876f03220a5c0609067026a089c850863280030844000401f98fa0b6a000c001004a173c00f400180020096314809680030cc473586290c5e18c42d38211012e0cc43e087710ee61d943bd878b05b60d440f381e90456016416082b92746) (ReplayFast.packedGroup 1 0x3001e001c000800b000a001c0128c30800f00a4001c001000e00240498003012a004c6224003801a004405280070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34394 : (runProg 6 (evenMask 217) (s34394,get4 s34394 0) p34394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h26 h27 h28 h30 h56 h64 h68 h80 h84 h90 h91 h99 h107 h108 h109 h110 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34394 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5014,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1898,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1898,Z1898⟩,⟨Z2735,(R (R Z6879 u68 68) u108 108),Z2735,Z2735⟩⟩,⟨⟨Z292,Z4215,Z292,Z292⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨(R Z2077 u120 120),Z6048,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7084,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z470,(R (R Z4683 u56 56) u120 120),Z470,Z470⟩,⟨(R (R Z1469 u25 25) u30 30),Z5598,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2306,Z6448,Z2306,Z2306⟩,⟨Z3351,(R Z7384 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4867 u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1712,(R (R Z5704 u117 117) u127 127),Z1712,Z1712⟩,⟨Z2572,(R Z6740 u68 68),Z2572,Z2572⟩,⟨Z3596,Z7707,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z973 20),(R Z5046 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1949,(R (R Z5844 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u126 Z2816 126),Z6899,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4429,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5509,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6168,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3124,Z7126,Z3124,Z3124⟩⟩,⟨⟨(R u107 Z526 107),(R Z4732 u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u126 Z1541 126),(R Z5630 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2365 62),Z6528,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,(R Z7522 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z745 71),(R Z4899 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R (R Z5731 u109 109) u127 127),Z1751,Z1751⟩,⟨Z2610,(R (R Z6775 u68 68) u108 108),Z2610,Z2610⟩,⟨Z3670,(R (R Z7755 u28 28) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,Z5245,Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6931,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4541 u56 56) u120 120),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u20 Z1199 20),(R Z5534 u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6256 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3204 126),(R Z7244 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4779,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1600 u91 91),(R Z5652 u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2454,Z6624,Z2454,Z2454⟩,⟨Z3470,(R Z7588 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u16 Z781 16),(R Z4971 u109 109),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5752 u127 127),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u99 Z2651 99),(R Z6817 u68 68),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3712,(R Z7792 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4071,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1089,(R Z5267 u127 127),Z1089,Z1089⟩,⟨Z2030,(R Z5986 u68 68),Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z7032 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5571 u127 127),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,Z6392,Z2258,Z2258⟩,⟨Z3318,(R Z7333 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z647 u109 109),(R Z4841 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1656 u80 80),(R (R (R Z5684 u56 56) u109 109) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2512 57),Z6712,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7632,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),Z4989,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1847 99),Z5777,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2695,(R (R Z6846 u28 28) u68 68),Z2695,Z2695⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3809,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5019,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2743,Z6885,Z2743,Z2743⟩⟩,⟨⟨Z296,(R (R Z4241 u56 56) u120 120),Z296,Z296⟩,⟨Z1126,(R Z5297 u127 127),Z1126,Z1126⟩,⟨(R Z2081 u120 120),Z6068,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7094,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z481,(R (R Z4700 u56 56) u120 120),Z481,Z481⟩,⟨Z1484,Z5603,Z1484,Z1484⟩,⟨Z2316,Z6472,Z2316,Z2316⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R Z4879 u109 109) u117 117),Z705,Z705⟩,⟨Z1726,(R Z5709 u109 109),Z1726,Z1726⟩,⟨(R Z2582 u58 58),(R Z6747 u68 68),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3615,(R Z7723 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨(R u20 Z980 20),(R (R Z5054 u56 56) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1954,(R (R Z5849 u117 117) u127 127),Z1954,Z1954⟩,⟨Z2836,(R Z6913 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4459 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z5515,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,Z6188,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7146,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 Z547 16),Z4744,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1553,(R (R Z5635 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2404,(R Z6548 u28 28),Z2404,Z2404⟩,⟨Z3424,(R Z7529 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),Z4924,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R (R Z5735 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2620,(R (R Z6796 u28 28) u68 68),Z2620,Z2620⟩,⟨Z3677,(R Z7761 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1060,(R Z5250 u109 109),Z1060,Z1060⟩,⟨(R u7 Z1993 7),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),(R Z6967 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4552 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z5544,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6280 u108 108),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3228,(R (R Z7253 u28 28) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z599,Z4814,Z599,Z599⟩,⟨(R (R Z1604 u91 91) u127 127),Z5657,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u16 Z2463 16),Z6664,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3509,(R (R Z7593 u28 28) u108 108),Z3509,Z3509⟩⟩,⟨⟨Z811,(R (R Z4976 u56 56) u120 120),Z811,Z811⟩,⟨Z1818,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1818,Z1818⟩,⟨Z2666,(R Z6830 u68 68),Z2666,Z2666⟩,⟨Z3726,(R Z7808 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z247,(R Z4092 u109 109),Z247,Z247⟩,⟨Z1103,(R Z5273 u117 117),Z1103,Z1103⟩,⟨Z2052,(R Z6000 u68 68),Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z7041,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4643 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5577 u117 117),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2262,Z6404,Z2262,Z2262⟩,⟨Z3322,(R Z7353 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z652,(R (R Z4846 u56 56) u120 120),Z652,Z652⟩,⟨(R u1 Z1668 1),(R (R Z5690 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),(R Z6718 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,(R (R Z7648 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z4994 u109 109),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1871,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1871,Z1871⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6854 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R Z5032 u109 109) u117 117),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1927,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z1927,Z1927⟩,⟨(R u62 Z2777 62),Z6890,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4251 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5302 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z6104,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7098,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z489 u90 90),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1495,Z5611,Z1495,Z1495⟩,⟨Z2321,Z6488,Z2321,Z2321⟩,⟨Z3376,(R Z7497 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4885 u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1735,(R (R Z5714 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2589,(R (R Z6760 u68 68) u108 108),Z2589,Z2589⟩,⟨Z3620,(R Z7736 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z989 20),(R Z5231 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1966,(R (R Z5854 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2843,Z6921,Z2843,Z2843⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4475,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1171 71),Z5519,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6212,Z2151,Z2151⟩,⟨(R u62 Z3191 62),(R Z7159 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u16 Z553 16),Z4749,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u27 Z1560 27),(R (R Z5640 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2417,Z6572,Z2417,Z2417⟩,⟨Z3441,Z7559,Z3441,Z3441⟩⟩,⟨⟨(R u16 Z770 16),Z4930,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1759,(R (R Z5740 u56 56) u120 120),Z1759,Z1759⟩,⟨(R Z2638 u35 35),(R Z6805 u68 68),(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3691,(R Z7766 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3996,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u117 117),Z5256,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2012 71),(R Z5960 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6990,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4579 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5550 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2234 107),Z6356,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3232 u64 64),(R Z7288 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z618,(R Z4822 u117 117),Z618,Z618⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5664 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6682,Z2488,Z2488⟩,⟨Z3519,Z7603,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z830 1),Z4980,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1832,Z5769,Z1832,Z1832⟩,⟨Z2674,(R Z6837 u68 68),Z2674,Z2674⟩,⟨Z3733,(R Z7813 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z269,(R Z4108 u117 117),Z269,Z269⟩,⟨Z1109,(R Z5285 u109 109),Z1109,Z1109⟩,⟨(R Z2056 u56 56),(R Z6020 u68 68),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7055,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4660 u117 117),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5582 u117 117),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2266 u43 43),(R Z6412 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3326,(R (R Z7358 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z663 16),Z4853,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1692 65),(R (R Z5695 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z6729 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R Z7692 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u20 Z877 20),(R Z5004 u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1877,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1877,Z1877⟩,⟨Z2720,(R Z6860 u68 68),Z2720,Z2720⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5039 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1934,(R (R Z5840 u56 56) u120 120),Z1934,Z1934⟩,⟨(R u62 Z2790 62),Z6895,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4408 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),Z6136,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z3118 u108 108),Z7105,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z493,(R (R Z4723 u56 56) u120 120),Z493,Z493⟩,⟨Z1499,(R Z5616 u127 127),Z1499,Z1499⟩,⟨(R u62 Z2358 62),Z6512,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,Z7517,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4891 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R Z5726 u109 109),Z1744,Z1744⟩,⟨Z2602,(R (R Z6769 u28 28) u68 68),Z2602,Z2602⟩,⟨Z3661,(R Z7743 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5239 u109 109),Z1023,Z1023⟩,⟨(R Z1974 u110 110),(R (R Z5859 u117 117) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6926,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4524 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5525,Z1182,Z1182⟩,⟨(R Z2160 u58 58),Z6240,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3199 126),(R Z7178 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z561,Z4774,Z561,Z561⟩,⟨(R u27 Z1572 27),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2427 u43 43),Z6592,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3452,(R Z7578 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z777 16),Z4966,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1763,(R Z5748 u117 117),Z1763,Z1763⟩,⟨(R u99 Z2645 99),(R Z6810 u68 68),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3706,(R Z7783 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4036 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5262,Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5976 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6999 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4627 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5565 u109 109) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2254,(R Z6364 u28 28),Z2254,Z2254⟩,⟨(R u126 Z3302 126),(R Z7316 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,(R Z4830 u109 109),Z625,Z625⟩,⟨Z1641,(R (R Z5669 u56 56) u120 120),Z1641,Z1641⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6700 u108 108),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3525,Z7625,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z847 65),Z4985,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R Z5773 u127 127),Z1836,Z1836⟩,⟨(R u20 Z2681 20),(R (R Z6842 u28 28) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3739,Z7841,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z288,(R Z4119 u127 127),Z288,Z288⟩,⟨Z1115,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1115,Z1115⟩,⟨Z2067,Z6030,Z2067,Z2067⟩,⟨(R u57 Z3019 57),Z7062,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4667,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5586 u127 127),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2299,Z6432,Z2299,Z2299⟩,⟨Z3333,Z7367,Z3333,Z3333⟩⟩,⟨⟨Z683,Z4862,Z683,Z683⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5700,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2548 121),(R Z6735 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z7696 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5009 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1893,Z1893⟩,⟨Z2726,(R Z6872 u68 68),Z2726,Z2726⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z5015,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1919 u109 109),(R Z5826 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2738,(R Z6881 u68 68),Z2738,Z2738⟩⟩,⟨⟨Z293,Z4228,Z293,Z293⟩,⟨Z1123,(R Z5294 u117 117),Z1123,Z1123⟩,⟨Z2078,Z6052,Z2078,Z2078⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7086,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z473,(R (R Z4684 u56 56) u120 120),Z473,Z473⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z5600 u109 109),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2308,Z6452,Z2308,Z2308⟩,⟨Z3352,Z7390,Z3352,Z3352⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4876 u109 109),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1717,(R (R Z5705 u56 56) u120 120),Z1717,Z1717⟩,⟨Z2576,(R Z6743 u68 68),Z2576,Z2576⟩,⟨Z3610,(R Z7708 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),(R (R Z5048 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1950,Z5845,Z1950,Z1950⟩,⟨(R u126 Z2818 126),Z6900,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4431,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5510,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6172,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u107 Z532 107),Z4737,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u126 Z1542 126),(R (R Z5631 u109 109) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2367 62),Z6532,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,(R Z7526 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4900 u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,Z5732,Z1752,Z1752⟩,⟨Z2611,(R Z6777 u68 68),Z2611,Z2611⟩,⟨Z3671,(R Z7758 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z5246 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),(R Z6955 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4543 u56 56) u120 120),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1206 u56 56),(R Z5538 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6260,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 Z3206 126),(R Z7248 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R Z4780 u117 117),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5653,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u16 Z2458 16),Z6628,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3471,(R Z7589 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z782 16),Z4972,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5761 u109 109),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u99 Z2656 99),(R (R Z6819 u28 28) u68 68),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3713,Z7796,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4072,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5269 u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2041,(R Z5988 u68 68),Z2041,Z2041⟩,⟨(R u121 Z2958 121),(R Z7033 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1358 27),(R (R Z5574 u56 56) u120 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2259,Z6394,Z2259,Z2259⟩,⟨Z3319,Z7334,Z3319,Z3319⟩⟩,⟨⟨(R Z649 u109 109),Z4842,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1658 u80 80),(R Z5685 u109 109),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2515 57),(R Z6713 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,(R Z7633 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),(R Z4990 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1850 99),(R Z5778 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2700,(R (R Z6847 u28 28) u68 68),Z2700,Z2700⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5020 u127 127),Z917,Z917⟩,⟨Z1924,(R (R Z5833 u109 109) u117 117),Z1924,Z1924⟩,⟨Z2744,Z6887,Z2744,Z2744⟩⟩,⟨⟨Z297,(R (R Z4243 u56 56) u120 120),Z297,Z297⟩,⟨Z1127,(R Z5299 u117 117),Z1127,Z1127⟩,⟨(R Z2082 u120 120),Z6080,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3071,Z7095,Z3071,Z3071⟩⟩,⟨⟨Z484,Z4704,Z484,Z484⟩,⟨Z1485,(R (R Z5605 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2318,Z6476,Z2318,Z2318⟩,⟨Z3372,(R Z7491 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z4880 u56 56) u109 109) u120 120),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨(R Z2584 u58 58),(R Z6748 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3616,(R Z7728 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z982 20),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1957,(R (R Z5850 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2839,Z6918,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4460 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5516,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z6192,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7147,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z548,Z4745,Z548,Z548⟩,⟨(R u27 Z1554 27),(R Z5637 u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2409,(R Z6552 u28 28),Z2409,Z2409⟩,⟨Z3425,(R Z7535 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z754 u80 80),Z4926,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1756,Z5736,Z1756,Z1756⟩,⟨(R Z2634 u35 35),(R Z6801 u68 68),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3679,(R Z7762 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3886,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1070,Z5251,Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),Z6969,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4564,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5545,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6284,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3229,(R Z7261 u108 108),Z3229,Z3229⟩⟩,⟨⟨Z606,Z4815,Z606,Z606⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5659 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u16 Z2467 16),Z6668,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3512,(R Z7594 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),Z4977,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R Z5766 u109 109),Z1829,Z1829⟩,⟨Z2668,(R Z6831 u68 68),Z2668,Z2668⟩,⟨Z3727,Z7809,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z263,Z4096,Z263,Z263⟩,⟨Z1104,(R (R Z5274 u56 56) u120 120),Z1104,Z1104⟩,⟨(R Z2053 u56 56),(R Z6008 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),Z7044,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4644 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z5578 u56 56) u120 120),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R Z2263 u43 43),Z6406,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3323,(R Z7354 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z653 16),(R Z4848 u127 127),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u1 Z1677 1),Z5691,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2522 57),(R Z6720 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,(R Z7656 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z869 26),Z4995,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1873,(R Z5784 u117 117),Z1873,Z1873⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6857 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z935 27),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1928,(R (R Z5837 u109 109) u127 127),Z1928,Z1928⟩,⟨(R u62 Z2780 62),(R Z6891 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4371,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),Z6108,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7099,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4716 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1496,Z5612,Z1496,Z1496⟩,⟨(R u62 Z2351 62),Z6492,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z7499,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4886 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z5715,Z1740,Z1740⟩,⟨Z2593,(R Z6765 u68 68),Z2593,Z2593⟩,⟨Z3633,(R (R Z7737 u28 28) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5232 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1969,(R Z5856 u127 127),Z1969,Z1969⟩,⟨(R Z2848 u56 56),(R Z6922 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z334,Z4487,Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z5520 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2154,(R Z6220 u108 108),Z2154,Z2154⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7163 u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z555,(R Z4750 u127 127),Z555,Z555⟩,⟨(R u27 Z1565 27),(R Z5642 u127 127),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2423 u43 43),Z6580,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,(R Z7562 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u16 Z771 16),Z4931,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1760,Z5741,Z1760,Z1760⟩,⟨(R Z2639 u35 35),(R Z6807 u68 68),(R Z2639 u35 35),(R Z2639 u35 35)⟩,⟨Z3692,(R Z7768 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4012,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1075 u117 117),(R Z5257 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2013 71),(R Z5964 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),(R Z6992 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4587 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5559 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6358,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R Z3233 u64 64),Z7307,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z620,(R (R Z4823 u56 56) u120 120),Z620,Z620⟩,⟨Z1634,Z5665,Z1634,Z1634⟩,⟨(R (R Z2501 u108 108) u110 110),Z6688,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3521,Z7607,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),Z4981,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R Z5770 u117 117),Z1833,Z1833⟩,⟨(R u20 Z2675 20),(R Z6838 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3735,Z7815,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4111 u56 56) u120 120),Z270,Z270⟩,⟨Z1110,(R Z5286 u109 109),Z1110,Z1110⟩,⟨Z2057,(R Z6022 u68 68),Z2057,Z2057⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7056,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4663 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5583 u117 117) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2267 u43 43),Z6416,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3327,(R Z7360 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u16 Z665 16),Z4854,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u65 Z1694 65),Z5696,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z6731 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R (R Z7693 u28 28) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z5005,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1879,(R Z5788 u127 127),Z1879,Z1879⟩,⟨Z2722,(R Z6861 u68 68),Z2722,Z2722⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5042,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨(R u62 Z2792 62),Z6896,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4411 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6148,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3120 u108 108),Z7106,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u27 Z499 27),(R (R Z4724 u56 56) u120 120),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u126 Z1530 126),(R Z5625 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2360 62),Z6516,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z7518 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),(R Z4893 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R (R Z5728 u109 109) u117 117),Z1746,Z1746⟩,⟨Z2605,(R Z6771 u68 68),Z2605,Z2605⟩,⟨Z3663,(R (R Z7744 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,Z5241,Z1032,Z1032⟩,⟨(R Z1975 u110 110),(R (R Z5860 u56 56) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6927,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4529,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1187 20),(R (R Z5529 u56 56) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2161 u58 58),Z6244,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3200 126),(R Z7184 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 Z564 16),(R Z4776 u109 109),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1577,(R (R Z5649 u117 117) u127 127),Z1577,Z1577⟩,⟨(R u107 Z2432 107),Z6596,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3456,Z7579,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z778 16),Z4967,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1764,(R (R Z5749 u117 117) u127 127),Z1764,Z1764⟩,⟨Z2646,(R Z6813 u68 68),Z2646,Z2646⟩,⟨Z3707,(R Z7787 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4039 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5264 u117 117),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5978 u68 68),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2954 121),(R Z7005 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4628 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5566,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2255,Z6368,Z2255,Z2255⟩,⟨(R u126 Z3303 126),(R Z7322 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z628,(R (R Z4835 u56 56) u120 120),Z628,Z628⟩,⟨Z1643,Z5670,Z1643,Z1643⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6704,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3531,Z7626,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),Z4986,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,Z5774,Z1837,Z1837⟩,⟨(R u20 Z2682 20),(R (R Z6843 u28 28) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3741,(R Z7844 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z289,(R Z4120 u127 127),Z289,Z289⟩,⟨Z1116,(R Z5290 u109 109),Z1116,Z1116⟩,⟨Z2069,Z6032,Z2069,Z2069⟩,⟨(R u57 Z3020 57),Z7063,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4671 u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5590 u109 109),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2300,(R Z6436 u108 108),Z2300,Z2300⟩,⟨Z3337,Z7369,Z3337,Z3337⟩⟩,⟨⟨Z684,Z4863,Z684,Z684⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5701 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2556 u117 117),(R Z6737 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3591,Z7699,Z3591,Z3591⟩⟩,⟨⟨Z897,Z5010,Z897,Z897⟩,⟨Z1894,(R Z5821 u109 109),Z1894,Z1894⟩,⟨Z2729,(R (R Z6874 u68 68) u108 108),Z2729,Z2729⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5017 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R (R (R Z5829 u56 56) u109 109) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2740,(R Z6883 u68 68),Z2740,Z2740⟩⟩,⟨⟨Z294,(R Z4237 u117 117),Z294,Z294⟩,⟨Z1124,(R (R Z5295 u56 56) u120 120),Z1124,Z1124⟩,⟨(R Z2079 u120 120),Z6056,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3046 121),Z7090,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z477,Z4688,Z477,Z477⟩,⟨(R Z1471 u30 30),Z5601,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,(R Z6456 u28 28),Z2310,Z2310⟩,⟨Z3353,(R Z7393 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z703 u110 110),(R Z4877 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1723,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1723,Z1723⟩,⟨Z2579,(R (R Z6744 u68 68) u108 108),Z2579,Z2579⟩,⟨Z3613,Z7710,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1951,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1951,Z1951⟩,⟨(R (R Z2821 u117 117) u120 120),Z6901,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4439 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5511,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7133 u28 28) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z4739,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u126 Z1546 126),Z5632,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2368 62),(R Z6534 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3417,(R (R Z7527 u28 28) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4901 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z5733,Z1753,Z1753⟩,⟨Z2612,(R Z6793 u68 68),Z2612,Z2612⟩,⟨Z3672,(R (R Z7759 u28 28) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5247,Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6960,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4544 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R (R Z5539 u56 56) u120 120),Z1210,Z1210⟩,⟨(R Z2187 u110 110),Z6272,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3208 126),(R Z7251 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R Z597 u68 68) u80 80) u108 108),(R (R Z4781 u56 56) u120 120),(R (R (R Z597 u68 68) u80 80) u108 108),(R (R (R Z597 u68 68) u80 80) u108 108)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5655 u109 109),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2459,Z6656,Z2459,Z2459⟩,⟨Z3472,(R Z7591 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u16 Z783 16),Z4973,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5762 u109 109),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u99 Z2658 99),(R (R Z6825 u68 68) u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3715,Z7803,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4083,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),Z5270,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2043,(R (R Z5992 u28 28) u68 68),Z2043,Z2043⟩,⟨(R u121 Z2959 121),Z7037,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1359 27),Z5575,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2260,Z6395,Z2260,Z2260⟩,⟨Z3320,Z7344,Z3320,Z3320⟩⟩,⟨⟨(R Z650 u109 109),Z4843,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1659,Z5687,Z1659,Z1659⟩,⟨(R u57 Z2516 57),(R Z6715 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3564,(R Z7639 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z859,Z4991,Z859,Z859⟩,⟨Z1856,(R (R Z5780 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2706,(R Z6851 u68 68),Z2706,Z2706⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z5029 u109 109),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1925,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1925,Z1925⟩,⟨Z2745,Z6888,Z2745,Z2745⟩⟩,⟨⟨Z298,(R (R Z4244 u56 56) u120 120),Z298,Z298⟩,⟨Z1128,(R (R Z5300 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨(R (R Z3092 u58 58) u64 64),Z7096,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),(R (R (R Z4709 u56 56) u117 117) u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1487,(R Z5609 u109 109),Z1487,Z1487⟩,⟨Z2319,(R Z6480 u108 108),Z2319,Z2319⟩,⟨Z3373,Z7495,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4882 u109 109) u127 127),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1732,Z5711,Z1732,Z1732⟩,⟨(R Z2585 u58 58),(R Z6750 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3618,Z7732,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z983 20),(R Z5056 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1962,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1962,Z1962⟩,⟨Z2840,Z6919,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z331 71),Z4464,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5517 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2147,(R Z6196 u28 28),Z2147,Z2147⟩,⟨(R u62 Z3181 62),(R Z7148 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z550,Z4746,Z550,Z550⟩,⟨Z1557,Z5638,Z1557,Z1557⟩,⟨Z2411,(R Z6560 u28 28),Z2411,Z2411⟩,⟨Z3427,Z7544,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z761 16),Z4927,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1757,(R Z5737 u127 127),Z1757,Z1757⟩,⟨Z2635,(R (R Z6802 u68 68) u108 108),Z2635,Z2635⟩,⟨Z3689,(R (R Z7764 u28 28) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3958 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5254 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z6978 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4567,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5547 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6292,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3230,Z7270,Z3230,Z3230⟩⟩,⟨⟨Z609,Z4816,Z609,Z609⟩,⟨Z1606,(R (R Z5660 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u16 Z2472 16),Z6672,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3515,(R Z7595 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z821 1),(R Z4978 u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1830,(R (R Z5767 u109 109) u127 127),Z1830,Z1830⟩,⟨Z2669,(R Z6834 u68 68),Z2669,Z2669⟩,⟨Z3729,Z7810,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z267,Z4100,Z267,Z267⟩,⟨Z1105,Z5275,Z1105,Z1105⟩,⟨(R Z2054 u56 56),(R Z6012 u68 68),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2963 121),(R Z7049 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4647 u109 109) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z5580 u127 127),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R Z2264 u43 43),Z6408,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3324,(R Z7356 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z654 16),Z4849,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u1 Z1678 1),(R Z5692 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2524 57),(R Z6725 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,(R Z7683 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4999 u56 56) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1874,(R (R Z5785 u117 117) u127 127),Z1874,Z1874⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6858 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5034 u109 109),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1930,Z5838,Z1930,Z1930⟩,⟨(R u62 Z2781 62),Z6892,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4391 u109 109),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6120,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3102,Z7102,Z3102,Z3102⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4720 u117 117) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1497,(R Z5613 u117 117),Z1497,Z1497⟩,⟨(R u62 Z2354 62),(R Z6496 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,Z7500,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),Z4889,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,(R Z5716 u127 127),Z1741,Z1741⟩,⟨Z2598,(R Z6766 u68 68),Z2598,Z2598⟩,⟨Z3635,(R Z7740 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5234 u127 127),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1971 u110 110),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2849 u56 56),Z6923,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4504 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5522,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2157 u58 58),Z6224,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3195 126),(R Z7167 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4771,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u27 Z1566 27),(R (R Z5644 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2425,Z6584,Z2425,Z2425⟩,⟨Z3445,Z7566,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z774 16),(R Z4933 u117 117),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1761,(R (R Z5744 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u99 Z2642 99),(R (R Z6808 u28 28) u68 68),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3696,Z7771,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,(R Z4020 u109 109),Z163,Z163⟩,⟨Z1076,Z5258,Z1076,Z1076⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5968 u68 68),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4588 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R (R Z5562 u109 109) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6360,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3234 u64 64),Z7308,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z621,(R Z4825 u127 127),Z621,Z621⟩,⟨Z1637,Z5666,Z1637,Z1637⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6692 u108 108),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3522,(R Z7608 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R Z4983 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R (R Z5771 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u20 Z2676 20),(R (R Z6839 u28 28) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3737,Z7835,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z284,(R (R Z4112 u56 56) u120 120),Z284,Z284⟩,⟨Z1113,(R Z5287 u109 109),Z1113,Z1113⟩,⟨Z2058,(R Z6024 u68 68),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7059,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4664 u56 56) u120 120),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5584 u56 56) u120 120),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2296,Z6420,Z2296,Z2296⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z667 16),(R (R Z4856 u56 56) u120 120),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u65 Z1695 65),(R Z5697 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z6732 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3577,(R Z7694 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5006,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1885,(R Z5817 u109 109),Z1885,Z1885⟩,⟨Z2723,(R Z6869 u68 68),Z2723,Z2723⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5043 u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1945,(R Z5842 u127 127),Z1945,Z1945⟩,⟨(R Z2795 u56 56),(R Z6897 u108 108),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4412 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z6156 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u108 108),(R Z7114 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1535 126),(R Z5626 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2362 62),Z6524,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,Z7520,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4895 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1749,Z1749⟩,⟨Z2607,(R Z6773 u68 68),Z2607,Z2607⟩,⟨Z3666,(R Z7745 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R Z5243 u117 117),Z1044,Z1044⟩,⟨(R Z1976 u110 110),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6928 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4531,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u20 Z1193 20),Z5530,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2162 u58 58),Z6248,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3201 126),(R Z7211 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z575,Z4777,Z575,Z575⟩,⟨Z1581,(R (R Z5650 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u107 Z2434 107),Z6600,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,(R Z7584 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z779 16),Z4968,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z5750 u56 56) u120 120),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u99 Z2647 99),(R (R Z6814 u68 68) u108 108),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3708,Z7788,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R (R Z5265 u56 56) u120 120),Z1086,Z1086⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5980 u68 68),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2955 121),Z7014,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4635 u109 109) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5569 u56 56) u120 120),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,Z6380,Z2256,Z2256⟩,⟨(R u126 Z3306 126),(R Z7328 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z631,(R Z4837 u127 127),Z631,Z631⟩,⟨Z1650,(R Z5671 u127 127),Z1650,Z1650⟩,⟨Z2507,Z6708,Z2507,Z2507⟩,⟨Z3534,(R Z7628 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R Z4987 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,(R Z5775 u117 117),Z1838,Z1838⟩,⟨(R u20 Z2686 20),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3750,Z7846,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z290,Z4199,Z290,Z290⟩,⟨Z1118,(R (R Z5291 u109 109) u127 127),Z1118,Z1118⟩,⟨Z2071,Z6036,Z2071,Z2071⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7064 u108 108),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z462,(R Z4677 u117 117),Z462,Z462⟩,⟨Z1447,(R (R Z5595 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2302,Z6440,Z2302,Z2302⟩,⟨Z3339,Z7372,Z3339,Z3339⟩⟩,⟨⟨Z695,(R (R Z4865 u56 56) u120 120),Z695,Z695⟩,⟨(R u65 Z1703 65),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R (R Z6738 u28 28) u68 68),Z2560,Z2560⟩,⟨Z3593,Z7702,Z3593,Z3593⟩⟩,⟨⟨Z909,(R Z5011 u127 127),Z909,Z909⟩,⟨Z1895,(R (R Z5822 u109 109) u127 127),Z1895,Z1895⟩,⟨Z2731,(R Z6875 u68 68),Z2731,Z2731⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R Z5018 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5830 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2741,Z6884,Z2741,Z2741⟩⟩,⟨⟨Z295,(R Z4239 u117 117),Z295,Z295⟩,⟨Z1125,Z5296,Z1125,Z1125⟩,⟨(R Z2080 u120 120),Z6060,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7091 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z479,(R (R Z4699 u56 56) u120 120),Z479,Z479⟩,⟨(R (R Z1472 u25 25) u30 30),Z5602,(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2313,Z6460,Z2313,Z2313⟩,⟨Z3355,(R Z7394 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4878 u109 109),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1724,(R Z5707 u127 127),Z1724,Z1724⟩,⟨(R Z2581 u58 58),(R Z6746 u68 68),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3614,(R Z7719 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3862,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u20 Z977 20),(R (R Z5053 u117 117) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1953,(R Z5848 u117 117),Z1953,Z1953⟩,⟨Z2825,Z6903,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4448,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5513 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2140,Z6184,Z2140,Z2140⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7141 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z546,Z4741,Z546,Z546⟩,⟨(R Z1547 u90 90),(R Z5634 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2401,(R Z6536 u28 28),Z2401,Z2401⟩,⟨Z3422,(R Z7528 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z5734 u117 117),Z1754,Z1754⟩,⟨Z2613,(R Z6795 u68 68),Z2613,Z2613⟩,⟨Z3675,(R Z7760 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,Z5248,Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4548,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5543 u109 109),Z1222,Z1222⟩,⟨(R (R Z2188 u108 108) u110 110),Z6276,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7252 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R (R Z598 u68 68) u80 80) u108 108),(R Z4783 u127 127),(R (R (R Z598 u68 68) u80 80) u108 108),(R (R (R Z598 u68 68) u80 80) u108 108)⟩,⟨(R Z1603 u127 127),Z5656,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u16 Z2461 16),(R Z6660 u108 108),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3475,(R Z7592 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u16 Z784 16),(R Z4975 u117 117),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5764 u109 109) u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2661,(R (R Z6829 u28 28) u68 68),Z2661,Z2661⟩,⟨Z3725,Z7806,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4084,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),Z5271,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2048,(R Z5996 u68 68),Z2048,Z2048⟩,⟨(R u121 Z2960 121),Z7039,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4641 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R Z5576 u127 127),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨Z2261,Z6400,Z2261,Z2261⟩,⟨Z3321,(R Z7349 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z651 u109 109),(R Z4845 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1666 1),(R Z5689 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6717 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z7643 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z864,Z4992,Z864,Z864⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5782 u127 127),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2713 u120 120),(R (R Z6852 u68 68) u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z5030 u109 109),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1926,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1926,Z1926⟩,⟨Z2772,Z6889,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z5301,Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6100,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7097 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z488,(R (R (R Z4711 u56 56) u117 117) u120 120),Z488,Z488⟩,⟨Z1490,Z5610,Z1490,Z1490⟩,⟨Z2320,Z6484,Z2320,Z2320⟩,⟨Z3375,Z7496,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4883,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1734,(R Z5713 u117 117),Z1734,Z1734⟩,⟨(R Z2586 u58 58),(R (R Z6754 u28 28) u68 68),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3619,(R Z7735 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z986 20),Z5224,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1963,(R Z5852 u127 127),Z1963,Z1963⟩,⟨Z2842,Z6920,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z332 71),(R Z4468 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z5518 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2149,Z6200,Z2149,Z2149⟩,⟨(R u62 Z3182 62),Z7158,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z4748 u56 56) u120 120),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u27 Z1558 27),(R Z5639 u117 117),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2415,(R Z6562 u28 28),Z2415,Z2415⟩,⟨Z3430,(R Z7557 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u16 Z768 16),(R Z4929 u109 109),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1758,(R Z5739 u117 117),Z1758,Z1758⟩,⟨(R Z2637 u35 35),(R Z6804 u68 68),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3690,(R (R Z7765 u28 28) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5255 u56 56) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5956 u68 68),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z6988 u108 108),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨Z387,(R (R Z4577 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1232 u120 120),(R (R Z5548 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6352,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3231,(R Z7283 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z615,(R Z4818 u109 109),Z615,Z615⟩,⟨(R u16 Z1614 16),Z5661,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2475 u64 64),Z6680,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3517,(R Z7596 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),Z4979,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z5768,Z1831,Z1831⟩,⟨(R u20 Z2670 20),(R (R Z6835 u68 68) u108 108),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3732,(R Z7812 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z268,(R Z4105 u117 117),Z268,Z268⟩,⟨Z1108,(R Z5276 u127 127),Z1108,Z1108⟩,⟨(R Z2055 u56 56),(R (R Z6016 u68 68) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2964 121),Z7054,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z440,(R (R Z4648 u109 109) u127 127),Z440,Z440⟩,⟨Z1439,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1439,Z1439⟩,⟨(R Z2265 u43 43),(R Z6410 u28 28),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3325,(R Z7357 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z656 16),(R Z4851 u109 109),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5693,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2525 57),(R (R Z6727 u68 68) u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3572,(R Z7691 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5002,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1876,(R (R Z5786 u56 56) u120 120),Z1876,Z1876⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6859 u68 68) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5035 u109 109) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1931,(R Z5839 u117 117),Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z6893,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4392 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5308 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),Z6124,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3115,(R Z7103 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4721 u56 56) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1498,(R (R Z5614 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u62 Z2356 62),Z6500,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z7512 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R Z4890 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z5725 u109 109),Z1743,Z1743⟩,⟨Z2599,(R Z6768 u68 68),Z2599,Z2599⟩,⟨Z3641,(R Z7742 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5237,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1972 u110 110),(R Z5858 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2851,Z6924,Z2851,Z2851⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4523 u109 109),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u71 Z1175 71),(R Z5524 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2159 u58 58),Z6232,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3197 126),(R Z7169 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 Z559 16),Z4772,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u27 Z1571 27),(R Z5646 u127 127),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2426 u43 43),(R Z6588 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z4934 u56 56) u120 120),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1762,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1762,Z1762⟩,⟨Z2643,(R Z6809 u68 68),Z2643,Z2643⟩,⟨Z3703,(R Z7772 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z194,Z4028,Z194,Z194⟩,⟨Z1077,Z5261,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5974 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4621 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,(R Z6362 u28 28),Z2253,Z2253⟩,⟨(R Z3235 u64 64),Z7309,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z623,Z4828,Z623,Z623⟩,⟨Z1639,(R Z5668 u117 117),Z1639,Z1639⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6694 u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3524,(R Z7623 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),Z4984,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1835,Z5772,Z1835,Z1835⟩,⟨Z2680,(R (R Z6840 u28 28) u68 68),Z2680,Z2680⟩,⟨Z3738,(R Z7838 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z287,Z4116,Z287,Z287⟩,⟨Z1114,(R (R Z5288 u109 109) u117 117),Z1114,Z1114⟩,⟨Z2061,(R Z6028 u68 68),Z2061,Z2061⟩,⟨Z3018,Z7060,Z3018,Z3018⟩⟩,⟨⟨(R u26 Z456 26),Z4665,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2297,Z6428,Z2297,Z2297⟩,⟨Z3331,(R Z7366 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z677 u30 30),(R Z4860 u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5699 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2547 121),(R Z6734 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z7695 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u26 Z881 26),(R Z5008 u117 117),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1888,(R (R Z5819 u109 109) u117 117),Z1888,Z1888⟩,⟨Z2725,(R (R Z6870 u68 68) u108 108),Z2725,Z2725⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),(R (R Z5044 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1948,(R Z5843 u117 117),Z1948,Z1948⟩,⟨(R u126 Z2815 126),Z6898,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4419 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5312 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6160,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3123 u108 108),(R Z7124 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 Z1536 126),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2364 62),Z6526,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,Z7521,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R Z5730 u109 109),Z1750,Z1750⟩,⟨Z2608,(R Z6774 u68 68),Z2608,Z2608⟩,⟨Z3668,(R Z7754 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z5244 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1977,(R Z5862 u127 127),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z6930,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4540 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z5531 u127 127),Z1196,Z1196⟩,⟨Z2171,Z6252,Z2171,Z2171⟩,⟨(R u126 Z3203 126),(R Z7217 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z594 u68 68) u80 80) u108 108),Z4778,(R (R (R Z594 u68 68) u80 80) u108 108),(R (R (R Z594 u68 68) u80 80) u108 108)⟩,⟨Z1582,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1582,Z1582⟩,⟨(R (R Z2451 u109 109) u127 127),Z6622,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3469,Z7586,Z3469,Z3469⟩⟩,⟨⟨(R u16 Z780 16),Z4969,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2649 99),(R Z6816 u68 68),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3710,(R Z7791 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4068,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5984 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R Z7023 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4636 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5570,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2257,Z6384,Z2257,Z2257⟩,⟨(R (R Z3315 u120 120) u127 127),Z7332,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z646,Z4838,Z646,Z646⟩,⟨(R Z1655 u80 80),(R (R Z5683 u109 109) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2509 57),Z6710,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z7629 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4988 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1845 99),(R (R Z5776 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2694,(R (R Z6845 u28 28) u68 68),Z2694,Z2694⟩,⟨Z3754,(R Z7851 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z291,Z4203,Z291,Z291⟩,⟨Z1119,Z5292,Z1119,Z1119⟩,⟨Z2074,Z6040,Z2074,Z2074⟩,⟨(R u57 Z3029 57),Z7082,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z467,(R Z4679 u117 117),Z467,Z467⟩,⟨Z1461,(R Z5597 u127 127),Z1461,Z1461⟩,⟨Z2304,Z6442,Z2304,Z2304⟩,⟨Z3341,Z7375,Z3341,Z3341⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4866,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5703 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2567,(R Z6739 u68 68),Z2567,Z2567⟩,⟨Z3595,Z7703,Z3595,Z3595⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5013 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5824 u109 109) u117 117),Z1897,Z1897⟩,⟨Z2732,(R Z6876 u68 68),Z2732,Z2732⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34394 ok34394)
