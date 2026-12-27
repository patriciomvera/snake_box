import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31523 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116553870016519) (lf 8560226090190170095654) (lf 155653)) (node (lf 102816082665643) (lf 11543150636) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 981901273710936148) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657385143260282928) (lf 6051198663690790535176) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 24740957921293) (lf 868363) (lf 24740957921293) (lf 24740957921293)) (node (lf 106114751783085) (lf 1035933474257109044) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 8560289124092278980616) (lf 1007725) (lf 1007725))) (node (node (lf 5704687637) (lf 9150503880653881835548) (lf 5704687637) (lf 5704687637)) (node (lf 12685107373) (lf 981884781439172662) (lf 12685107373) (lf 12685107373)) (node (lf 1126020317460381850) (lf 1130522264061280282) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162407) (lf 7010510426915794632724) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1116994970222805032) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 918839884214009920) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032807) (lf 1130522265135022122) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 111062083518506) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 8781623053369664536624) (lf 1597587)) (node (lf 11068532859376786292772) (lf 8043681230626878980140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 14630551642) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 91268592222216) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980976582794) (lf 10469310492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 981901273039798324) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109332) (lf 9933119508) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162371) (lf 111060070252556) (lf 3162371) (lf 3162371))) (node (node (lf 5972877333) (lf 1116978477548732444) (lf 5972877333) (lf 5972877333)) (node (lf 106115691372719) (lf 7822284280641524072506) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 16443326538) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211569) (lf 8560172037099036901396) (lf 3211569) (lf 3211569))) (node (node (lf 29140078370853) (lf 1035937872303685672) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 9150593972437638709312) (lf 57729796874309) (lf 57729796874309)) (node (lf 16644907238) (lf 1103509463866605616) (lf 16644907238) (lf 16644907238)) (node (lf 3391851) (lf 118760409858116) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221568645) (lf 918836587893719098) (lf 8560199085085080240196) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 1008900881645305900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 16643981412) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 828753600028393480) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 1116978477548339228) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 7114358836) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 972858891627593748) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 1044936278015803404) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 94565113888808) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421873) (lf 918836585679126586) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 1130507971080994852) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 7453277321781414592534) (lf 3244351) (lf 3244351))) (node (node (lf 56628540137507) (lf 14227767336) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638143177) (lf 9150539933640156676168) (lf 15638143177) (lf 15638143177)) (node (lf 7315742765) (lf 1130522266477199422) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 7969741127546529169444) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9664798852) (lf 981901276328181844) (lf 9664798852) (lf 9664798852)) (node (lf 12819243183) (lf 12214255668) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 1103473177297993736) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775456441) (lf 999900281473581064) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 9150422830154240180278) (lf 16644571321) (lf 16644571321)) (node (lf 123709622493385) (lf 1130514567211335702) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293463) (lf 111060607123476) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 918834384642424872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161584323) (lf 9150593969139103825978) (lf 14161584323) (lf 14161584323)) (node (lf 15638257891) (lf 1130514568285077542) (lf 15638257891) (lf 15638257891)) (node (lf 3195211) (lf 8560172040397571784730) (lf 3195211) (lf 3195211))) (node (node (lf 26940786663433) (lf 126450951569448) (lf 26940786663433) (lf 26940786663433)) (node (lf 50032947060803) (lf 9150539935839179931724) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902862) (lf 1130534362313244752) (lf 16040902862) (lf 16040902862)) (node (lf 100064886702087) (lf 7969876235535350530084) (lf 100064886702087) (lf 100064886702087))))) (node (node (node (node (lf 286739) (lf 123154631229480) (lf 7969786166841337839658) (lf 286739)) (node (lf 783720904639398026) (lf 8043600165833586163756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 1035944469373681748) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 828743704423596040) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 85765396955164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457409680) (lf 954873077803057204) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569923) (lf 1103472078054785036) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 6493920523659648335884) (lf 2056381) (lf 2056381))) (node (node (lf 85771907383428) (lf 954848889621086236) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 8486511180285328752694) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 16845668388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 828759098391920660) (lf 3309863) (lf 3309863))) (node (node (lf 6644097059) (lf 954868679756480552) (lf 6644097059) (lf 6644097059)) (node (lf 918844288368394372) (lf 954868680830386240) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032805) (lf 1130534359763107882) (lf 8121032805) (lf 8121032805)) (node (lf 3490145) (lf 127555160834096) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 119856096297012) (lf 936856486981271620) (lf 872488965)) (node (lf 97318390292645) (lf 918828889097732140) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 1117012562409242714) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056419) (lf 111059801817096) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 774704904928591900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 116555346772020) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777875) (lf 1130494775867523092) (lf 1777875) (lf 1777875)) (node (lf 3252619) (lf 7453223273088327909388) (lf 3252619) (lf 3252619))) (node (node (lf 153937533632520) (lf 10469851164) (lf 153937533632520) (lf 153937533632520)) (node (lf 7084410014100092207262) (lf 8486367067296275890234) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 193520556769360) (lf 16846094424) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391797) (lf 96767089967126) (lf 3391797) (lf 3391797))) (node (node (lf 55528894275589) (lf 981896874993221672) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852041) (lf 1116998268758032448) (lf 48933703852041) (lf 48933703852041)) (node (lf 16644907208) (lf 104465953677374) (lf 16644907208) (lf 16644907208)) (node (lf 3211631) (lf 118760812511306) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074183301) (lf 1035930178205564986) (lf 8560289157077627813956) (lf 11074183301)) (node (lf 3288719403) (lf 94565114347564) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 137998776573974) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 6494019600652427411464) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 819740900799725596) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 15435874356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1103512760522489876) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 82473304375316) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 102258474123304) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171377) (lf 8265096210403906191418) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930430971941) (lf 1130517866685792292) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375425) (lf 8191264178321450680342) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120685952352403462) (lf 119853881704488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 981894677043822664) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693645) (lf 1103496271069052996) (lf 7315693645) (lf 7315693645)) (node (lf 3506553) (lf 8560054952304818077732) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13422952585) (lf 1008926172627337306) (lf 13422952585) (lf 13422952585)) (node (lf 16040452267) (lf 981886979388424244) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 1130500272620437512) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136904835801273) (lf 7969876220142187741192) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 864776897073512476) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 900819988146356278) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117015867454554312) (lf 1130534358420930582) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195163) (lf 127553281785876) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 100062269456424) (lf 4228112411) (lf 4228112411)) (node (lf 1859779) (lf 12483067962) (lf 1859779) (lf 1859779)) (node (lf 15638257831) (lf 1130525563401519142) (lf 15638257831) (lf 15638257831)) (node (lf 3457357) (lf 12349374500) (lf 3457357) (lf 3457357))) (node (node (lf 57727649128485) (lf 868392) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 1103512766159634536) (lf 131407076245678) (lf 131407076245678)) (node (lf 819740903416971292) (lf 8560262117887677497380) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1138821) (lf 819749699509993516) (lf 855785096081817648) (lf 1138821)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 126458065109076) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 8559955857719852957704) (lf 1007667) (lf 1007667))) (node (node (lf 112711552868493) (lf 900805692213231644) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 109958276907060) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623812) (lf 1103478675124649996) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007277) (lf 6493929530858903093260) (lf 2007277) (lf 2007277))) (node (node (lf 954848892909928580) (lf 8486484144393913319452) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576148527) (lf 100062672486454) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 11812118576) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 8560081965106489327636) (lf 3162411) (lf 3162411))) (node (node (lf 15235063971) (lf 1035933474257109032) (lf 15235063971) (lf 15235063971)) (node (lf 1646787) (lf 8265123235300205346880) (lf 1646787) (lf 1646787)) (node (lf 66527500738601) (lf 1103489672657010736) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391845) (lf 13960151120) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 837769595577647158) (lf 1044949475108126800) (lf 1409392645)) (node (lf 130303739125901) (lf 954857685714108460) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 15033204832) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 6125057697579801018376) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 837755296490618908) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 119853479051316) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 134702523645972) (lf 2023641) (lf 2023641)) (node (lf 3318163) (lf 7969759128750899150860) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 837764092583575592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 7822320309438543102010) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958062288) (lf 16846274670) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522869) (lf 114359276273686) (lf 3522869) (lf 3522869))) (node (node (lf 11544076450) (lf 1117004865827602472) (lf 11544076450) (lf 11544076450)) (node (lf 99135754527527676485861384) (lf 1116998268758081600) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61030076604459) (lf 138002669437008) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 118761215164496) (lf 3457393) (lf 3457393)))) (node (node (node (lf 73735) (lf 954873081494143048) (lf 8560289163674697580624) (lf 73735)) (node (lf 3154468903) (lf 1116987273641803820) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 666607519896076296) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 828759097586614280) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 7379535384781250838556) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 7084387493895012302902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 16845553686) (lf 8120967257) (lf 8120967257)) (node (lf 3211535) (lf 6125012668180596998164) (lf 3211535) (lf 3211535))) (node (node (lf 156132597514260) (lf 119852807651368) (lf 156132597514260) (lf 156132597514260)) (node (lf 1153027620231151800) (lf 8265123232001670463546) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 107598678076773038304280612) (lf 1103512761596231716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 12349292570) (lf 3506497) (lf 3506497))) (node (node (lf 100067236438178) (lf 1035951066443415592) (lf 100067236438178) (lf 100067236438178)) (node (lf 128106595131529) (lf 123158724870216) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906472108) (lf 1130522267282505802) (lf 15906472108) (lf 15906472108)) (node (lf 3375485) (lf 8560081973902582349860) (lf 3375485) (lf 3375485)))) (node (node (node (lf 352267) (lf 123154631311456) (lf 352267) (lf 352267)) (node (lf 8781505959783715651750) (lf 102261695397940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229187940496) (lf 1130514566271811592) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9187586568371679461560) (lf 7969903241739952013320) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013723795) (lf 7822320292945868685340) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 918834386655871030) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 765696606900404250) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 828752501322055700) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 864793387331960872) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 136351925076026) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 1103478677137915946) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 118758262374436) (lf 3424597) (lf 3424597))) (node (node (lf 10920940888539839889416) (lf 900814488306352172) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 113813212455107) (lf 13691027532) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449944113) (lf 6272523563778688778248) (lf 7449944113) (lf 7449944113)) (node (lf 981870490002604060) (lf 7674638259462424887334) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1204363) (lf 954857688331354156) (lf 7969876242132420296752) (lf 1204363)) (node (lf 59926403964965) (lf 102266124582956) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 1008926170010091610) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 7231817306008113594376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552966797) (lf 1008892084880736284) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959840787) (lf 112156897542196) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486509076) (lf 1130525561656688652) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17249018081) (lf 90169349013516) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159251) (lf 1008892085149630492) (lf 12282159251) (lf 12282159251)) (node (lf 11732412989545260630046) (lf 12214681654) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070879) (lf 2056376) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 1044936278552674324) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 918844280247222312) (lf 12013887651) (lf 12013887651)) (node (lf 1892559) (lf 119859653066816) (lf 1892559) (lf 1892559)) (node (lf 7047028777) (lf 1130517867491098672) (lf 7047028777) (lf 7047028777)) (node (lf 3539301) (lf 15973417070) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 1008906381418037302) (lf 7674755366246876266558) (lf 4630814725)) (node (lf 130303739076749) (lf 981879283881033772) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1117019159478976612) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 7674584199774221926408) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 954848888547082268) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 123152013983796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023647) (lf 1130514567077117972) (lf 2023647) (lf 2023647)) (node (lf 3514795) (lf 8560081960708442816524) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 981879282806915112) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369022) (lf 9150485882748046737466) (lf 21475369022) (lf 21475369022)) (node (lf 1859683) (lf 1103478676735262756) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 6493992586751244533782) (lf 3391803) (lf 3391803))) (node (node (lf 11544076420) (lf 116554944118824) (lf 11544076420) (lf 11544076420)) (node (lf 13490495625) (lf 9150503904843137646664) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 138004280049768) (lf 1941613) (lf 1941613)) (node (lf 3391859) (lf 127558247841886) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2751602697) (lf 954875280517398604) (lf 2751602697) (lf 2751602697)) (node (lf 7449468967) (lf 900819985864507444) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 16442785800) (lf 6510223437) (lf 6510223437)) (node (lf 13872496543863466164312) (lf 855785093397463048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14027202705) (lf 8264979100320919928860) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 8264979114614571089974) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 1130500273559961622) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 96766955749396) (lf 3162391) (lf 3162391))) (node (node (lf 103914386137229) (lf 7113965608) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 9150566947541339553850) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1103478676869480486) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 828753601236353050) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981531652258) (lf 126450683117608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906121) (lf 1117002666804592712) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960495) (lf 972891876976427088) (lf 7449960495) (lf 7449960495)) (node (lf 3473789) (lf 972878685588357156) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1400971) (lf 819211) (lf 1400971) (lf 1400971)) (node (lf 4362477613) (lf 954868679756480564) (lf 4362477613) (lf 4362477613)) (node (lf 6107586579) (lf 1130525561388253192) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 8560226073697495678984) (lf 1007707) (lf 1007707))) (node (node (lf 7748434236364146507923) (lf 9150485866255372320796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 8486457137089800208438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 138001058578458) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 7674584206371291693076) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 1008908577555300392) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 9150485886046581620800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274597) (lf 1130507971483648042) (lf 7047274597) (lf 7047274597)) (node (lf 3359067) (lf 111061815083046) (lf 3359067) (lf 3359067))) (node (node (lf 90067113590792198824411146) (lf 94564711301164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 1117004865827848268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315529777) (lf 7674476113383164837896) (lf 7315529777) (lf 7315529777)) (node (lf 94560953106443) (lf 972878685722574886) (lf 94560953106443) (lf 94560953106443)))))) (node (node (node (node (node (lf 286725) (lf 116553870016523) (lf 8560262118987189125158) (lf 286725)) (node (lf 102815948431523) (lf 6863008545114027376684) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 119860995244116) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657384043480219696) (lf 6124985639985762959368) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 24740957888517) (lf 1138794) (lf 24740957888517) (lf 24740957888517)) (node (lf 106114751766673) (lf 105560230330420) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 1130485979237498892) (lf 1794259) (lf 1794259)) (node (lf 208915397509228) (lf 81373255860236) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 46732801187861) (lf 112160655638556) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 9150566945342316298294) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 1130525562596212762) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 7231871355800711905300) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 12482723880) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 112163071557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274569) (lf 1130525563669954602) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 12349472816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 100064886702132) (lf 882809992917844030) (lf 1597603)) (node (lf 11068532859376786292748) (lf 8265042159511796252716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130305886822541) (lf 1035947768177016922) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 96766150443016) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 774704901304713244) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 1008922871206674484) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 16845537300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 114358605185036) (lf 3195139) (lf 3195139))) (node (node (lf 5972877321) (lf 10469802012) (lf 5972877321) (lf 5972877321)) (node (lf 106115691372703) (lf 8043645209526441345082) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818520) (lf 13556998218) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244337) (lf 8560262109091584475156) (lf 3244337) (lf 3244337))) (node (node (lf 55528357437477) (lf 1117002666804314152) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249672) (lf 1130531061630828592) (lf 15638249672) (lf 15638249672)) (node (lf 3441003) (lf 122058944790596) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 981886982677020730) (lf 7969930296323065118788) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 9150593961442522431532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 15435907174) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 7674593206973476683784) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 10469408796) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 136347495727156) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 1103509461987557396) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 7453340366678639755276) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 1116987273641295912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 9150503897146556252218) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1103489671851704356) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7674638250666331865110) (lf 3277119) (lf 3277119))) (node (node (lf 88858040197222780681601030) (lf 1008926169741606952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270217) (lf 116561655005256) (lf 14564270217) (lf 14564270217)) (node (lf 893029) (lf 1130525565012131902) (lf 893029) (lf 893029)) (node (lf 3424633) (lf 8560036937906308562980) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960827576452) (lf 1008922874092453972) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040468655) (lf 864793387331960884) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1130494775062216712) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185305) (lf 1044936277747367944) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1812127763) (lf 7822284264148849655836) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (node (lf 136904298930389) (lf 1130517865746268182) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408153) (lf 114359142055956) (lf 3408153) (lf 3408153))) (node (node (lf 103364630315148) (lf 954863182198259752) (lf 103364630315148) (lf 103364630315148)) (node (lf 15235326147) (lf 123157785346106) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 1103496269055787046) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 8560226083593100328986) (lf 3244363) (lf 3244363))) (node (node (lf 57727649128487) (lf 1117019159478976552) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 116561923440716) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902830) (lf 1130525566756962392) (lf 16040902830) (lf 16040902830)) (node (lf 85771235426332) (lf 7969903257133114802212) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 548883) (lf 9328951336) (lf 8560081977201117233194) (lf 548883)) (node (lf 837765199746654346) (lf 819749696892747820) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 59928820162573) (lf 116555346903124) (lf 59928820162573) (lf 59928820162573)) (node (lf 974899) (lf 7010429355525432049672) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 819740897712603164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995960976) (lf 981894675969933364) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 1130493675819008012) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 7453151215494289850380) (lf 2105589) (lf 2105589))) (node (node (lf 954848892909928580) (lf 9150539909450900865052) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 1008906379203444790) (lf 1564735) (lf 1564735)) (node (lf 1576312102422429726) (lf 16443031590) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3408169) (lf 7231916391796985692180) (lf 3408169) (lf 3408169))) (node (node (lf 11208532131) (lf 981890277923356712) (lf 11208532131) (lf 11208532131)) (node (lf 954873085387358340) (lf 954868681233039424) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258185) (lf 101166881923120) (lf 7047258185) (lf 7047258185)) (node (lf 3514795) (lf 12752191550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 123154631229492) (lf 972885284000301124) (lf 1409359877)) (node (lf 97318390292621) (lf 9150503889449974857772) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 14630600794) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 114358336749576) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 1117009263874179124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564352151) (lf 1130496974890811412) (lf 14564352151) (lf 14564352151)) (node (lf 3260675) (lf 7969732107153134878732) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 864796144299327662) (lf 864793390150582330) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025179345) (lf 16846143582) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 12349259798) (lf 3424565) (lf 3424565))) (node (node (lf 88253503491431971867082756) (lf 1008918473160097832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874249) (lf 12885721152) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030211084331) (lf 138001461477438) (lf 61030211084331) (lf 61030211084331)) (node (lf 3285391) (lf 122059347443786) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 102263910383674) (lf 8560226109981379395658) (lf 13221666949)) (node (lf 3288719399) (lf 1116987273641754668) (lf 3288719399) (lf 3288719399)) (node (lf 1827023) (lf 138002266234954) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 828755799051681800) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 9150404801462079504412) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 136347495776308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1130534358286712852) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 6272568606372032331796) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539877081226) (lf 105557411659816) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 954865382295502906) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139018789) (lf 1103500666968145956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 90170288537626) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360931) (lf 1117012562409111592) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912455598217) (lf 9150566955237920948296) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 1103509465208782916) (lf 7315693613) (lf 7315693613)) (node (lf 3539321) (lf 828759099465662500) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 119856096378970) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 1008908577555300404) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 138001058430984) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812360920) (lf 8191237149027105013768) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013707411) (lf 8486367050803601473564) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 109963377180726) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 16845586458) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 6125057704176870785044) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 1035927976698888232) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1035930175990972474) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 1103509463195516966) (lf 16040911075) (lf 16040911075)) (node (lf 3490125) (lf 107763145932836) (lf 3490125) (lf 3490125))) (node (node (lf 57727112224777) (lf 16643981352) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 1035940071327170636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976913) (lf 1130534363923857512) (lf 7449976913) (lf 7449976913)) (node (lf 900805696709787676) (lf 8781623046772594769956) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1204357) (lf 837764098019508268) (lf 972878686393663536) (lf 1204357)) (node (lf 26941055131685) (lf 837764095402262572) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 1117009263874359380) (lf 130306155323595) (lf 130306155323595)) (node (lf 811091) (lf 82472499068936) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 918820090991149084) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959857203) (lf 1117002666804314164) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 1130507969470382092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007229) (lf 6272586616372495335436) (lf 2007229) (lf 2007229))) (node (node (lf 116558702747780) (lf 981870487788011548) (lf 116558702747780) (lf 116558702747780)) (node (lf 96111964126363120197550110) (lf 12214632502) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 11812167728) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 855785094202769428) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 105560230330408) (lf 11476983971) (lf 11476983971)) (node (lf 1695945) (lf 981890278594658368) (lf 1695945) (lf 1695945)) (node (lf 57731139051561) (lf 1130511270421233712) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424613) (lf 14497022040) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 918834388870463542) (lf 1044953873154637912) (lf 2483134469)) (node (lf 97318390243469) (lf 954857686116761644) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 15033253984) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 6272631650169745866760) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 864776894657495068) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 119853881704500) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777815) (lf 1130507970007253012) (lf 1777815) (lf 1777815)) (node (lf 3416479) (lf 8560054939110678544396) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957989897477251082) (lf 864785690750451752) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 860289795624386718) (lf 8043681238323460374586) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140752589668568) (lf 1103473179177041956) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359031) (lf 118757322850326) (lf 3359031) (lf 3359031))) (node (node (lf 94569074278532) (lf 13690830888) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399365) (lf 12885770304) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133265261609034) (lf 118759604838488) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3482023) (lf 127557308317776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 981894679258415176) (lf 8781695128555888640080) (lf 188423)) (node (lf 4228243499) (lf 11543593004) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 1130484879457419272) (lf 5436465225) (lf 5436465225)) (node (lf 16577781943) (lf 7674638242969750470664) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 7527109337371195686940) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 7379535399074901999670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 1130493676490096662) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 90169885884436) (lf 3244303) (lf 3244303))) (node (node (lf 156132597514252) (lf 123151745187880) (lf 156132597514252) (lf 156132597514252)) (node (lf 1153027620231151792) (lf 981886980059775034) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 107598678058756990325784612) (lf 1130534359360454692) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 111061009776666) (lf 3522881) (lf 3522881))) (node (node (lf 126455515504802) (lf 123152416636968) (lf 126455515504802) (lf 126455515504802)) (node (lf 128107668971721) (lf 1117002666804543560) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 1130525565817438282) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 8781442902787499622436) (lf 3391869) (lf 3391869)))) (node (node (node (lf 614411) (lf 126453166162020) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 12482723892) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1103496267042521096) (lf 1728595) (lf 1728595)) (node (lf 9445854496202495295672) (lf 8560199052099731406856) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161207443) (lf 8043681221830785957916) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 112162400469046) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844703002698) (lf 1130496975293464602) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3391773) (lf 7010501419716539875348) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 900822184887795752) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 8043681241621995257920) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 1130500274902138922) (lf 16577781927) (lf 16577781927)) (node (lf 3473749) (lf 127554355527716) (lf 3473749) (lf 3473749))) (node (node (lf 10920940892388331913224) (lf 954857684640104492) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 120410416455883) (lf 1035940071595622476) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449747505) (lf 6493884492663606050824) (lf 7449747505) (lf 7449747505)) (node (lf 1008892087766876188) (lf 7969786164642314584102) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 1335435) (lf 981879286095626284) (lf 7969930285327948841008) (lf 1335435)) (node (lf 59926403964941) (lf 864785693166534700) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 1008926170412744794) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056437) (lf 7674539163777948139528) (lf 2056437) (lf 2056437))) (node (node (lf 6346382602072256233604) (lf 85768618180636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 1035940071326974004) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1103509461450686476) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018049) (lf 91268860657676) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282224791) (lf 9150593952646429409308) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 136351656640566) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 16845881406) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 1071957876316946452) (lf 3457325) (lf 3457325))) (node (node (lf 15235113123) (lf 954873077803057192) (lf 15235113123) (lf 15235113123)) (node (lf 126457663258818) (lf 1008911876358930496) (lf 126457663258818) (lf 126457663258818)) (node (lf 66527500509225) (lf 1103500667773452336) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359079) (lf 111063425695806) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9463472261) (lf 100064887078966) (lf 8191264200311683235902) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 9150566939844758159404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 15435874404) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 7969732104954111623176) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 981870486713958428) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 123152416636980) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 1103496267847827476) (lf 1826967) (lf 1826967)) (node (lf 3383707) (lf 882806691430170636) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 1008900880973791272) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 109963645616186) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 792723702625468452) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 7674584207470803320854) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 1035944469373550632) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 112163608428616) (lf 14564335817) (lf 14564335817)) (node (lf 893035) (lf 1130511271360757822) (lf 893035) (lf 893035)) (node (lf 3506547) (lf 6494001601647080685604) (lf 3506547) (lf 3506547)))) (node (node (node (lf 40134926016521) (lf 981896878281670732) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600047) (lf 981884780365135924) (lf 7449600047) (lf 7449600047)) (node (lf 6510223433) (lf 16845438984) (lf 6510223433) (lf 6510223433)) (node (lf 1693419988264583272) (lf 882806691161735176) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 936845489248239752) (lf 837755299309240348) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 136352328261814) (lf 837769592960401462) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 101165137092630) (lf 15101272265) (lf 15101272265)) (node (lf 3211543) (lf 12349243412) (lf 3211543) (lf 3211543))) (node (node (lf 86321998758028) (lf 136347495333928) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 119859250413626) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 1130500274633703462) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408201) (lf 828755800259641370) (lf 3408201) (lf 3408201))) (node (node (lf 26940786663461) (lf 7114358824) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 13422641224) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927759) (lf 1130525566220091472) (lf 7449927759) (lf 7449927759)) (node (lf 3506557) (lf 1044936279626416164) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1663115) (lf 1138788) (lf 1663115) (lf 1663115)) (node (lf 3288702993) (lf 981890277923356724) (lf 3288702993) (lf 3288702993)) (node (lf 1745107) (lf 1103509461182251016) (lf 1745107) (lf 1745107)) (node (lf 1007675) (lf 8781587002582412951560) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 954863183674900534) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126021967331868874) (lf 1130507970409906202) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178789) (lf 7969732111551181389844) (lf 3178789) (lf 3178789))) (node (node (lf 14966579351) (lf 102261292744744) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 8265060184905422045248) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 1130511270018580522) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 114360350015526) (lf 3440987) (lf 3440987))) (node (node (lf 90068884478223274941366282) (lf 1035922479140732972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982156300426) (lf 13691076684) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7047094321) (lf 7969624018563054534664) (lf 7047094321) (lf 7047094321)) (node (lf 94567328481320) (lf 1044936279760633894) (lf 94567328481320) (lf 94567328481320)))))) (node (node (node (node (node (lf 548869) (lf 116557561364520) (lf 828759099868315690) (lf 548869)) (node (lf 102816082649251) (lf 7527091331768779194412) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928551710789) (lf 1008922871475208276) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007735) (lf 6272559592575707807752) (lf 1007735) (lf 1007735))) (node (node (lf 42334217805837) (lf 16644137080) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 12885426228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 1130488178260787212) (lf 1728707) (lf 1728707)) (node (lf 2105595) (lf 6051198665889813790732) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670547) (lf 8043735265026314502172) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 119858981978166) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1130534358689366042) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7674593213570546450452) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 900825483422728232) (lf 2886000675) (lf 2886000675)) (node (lf 954875284611965122) (lf 8043735284817523802176) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7047274537) (lf 1103509463463952426) (lf 7047274537) (lf 7047274537)) (node (lf 3408225) (lf 111062486171696) (lf 3408225) (lf 3408225)))) (node (node (node (lf 873787397950750852) (lf 102263909990452) (lf 936853188446388286) (lf 873787397950750852)) (node (lf 11068532857727317475340) (lf 900814490588217388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062963875027697860) (lf 9150621008329054142554) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023651) (lf 12349145096) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 7822194192156302082076) (lf 385041) (lf 385041)) (node (lf 837769598262853778) (lf 116554944118836) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098995421161226388) (lf 1103472078591655956) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3219847) (lf 118756651761676) (lf 3219847) (lf 3219847))) (node (node (lf 5972860937) (lf 126454307012636) (lf 5972860937) (lf 5972860937)) (node (lf 105015911309487) (lf 8265006138411358617658) (lf 105015911309487) (lf 105015911309487)) (node (lf 193520556818512) (lf 16845979722) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309873) (lf 6272586621870053474326) (lf 3309873) (lf 3309873))) (node (node (lf 55528894308389) (lf 13422362664) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 1035933474257403968) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093896) (lf 1103512762401538096) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457387) (lf 127556503011396) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 1008908580441292858) (lf 8191291225207982391364) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 123156845821996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695947) (lf 136354877866086) (lf 1695947) (lf 1695947)) (node (lf 8121147495) (lf 7969741112153366380552) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 7084369465202851627036) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 819252) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 1044916485665652756) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 7969876222341210996748) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 11543085096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744825) (lf 112162668904506) (lf 141300197744825) (lf 141300197744825)) (node (lf 126459072495778) (lf 1130514568150859812) (lf 126459072495778) (lf 126459072495778)) (node (lf 3309887) (lf 1044936278686892054) (lf 3309887) (lf 3309887))) (node (node (lf 88859811084653856798556166) (lf 119853479051304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012041) (lf 8265123239698251857992) (lf 15638012041) (lf 15638012041)) (node (lf 893005) (lf 1130531062570352702) (lf 893005) (lf 893005)) (node (lf 3449251) (lf 828755800930730020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109960827576452) (lf 116557561495636) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 900822184887795764) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1130496974085505032) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 7453367386077380771848) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570256915) (lf 8043645193033766928412) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 105565330604086) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026697) (lf 1130525562327777302) (lf 136903762026697) (lf 136903762026697)) (node (lf 3490073) (lf 118757188632596) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 981884780365135912) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 102261695742010) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1130517866820010022) (lf 16040927463) (lf 16040927463)) (node (lf 3260747) (lf 91270471270436) (lf 3260747) (lf 3260747))) (node (node (lf 57727112241161) (lf 15435874344) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979639883) (lf 119860458373196) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040706222) (lf 1103512765085892696) (lf 16040706222) (lf 16040706222)) (node (lf 774704907143184412) (lf 7969930278730879074340) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548899) (lf 136348770959400) (lf 972878685991010346) (lf 548899)) (node (lf 837764100167843978) (lf 819749697295401004) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249124497688531386436) (lf 1117009263874310228) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007715) (lf 7674512142180183867400) (lf 1007715) (lf 1007715))) (node (node (lf 95118293082253) (lf 837755296490520604) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995944592) (lf 1008916274136809524) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 1130494775330652172) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 6051207673089068548108) (lf 2105581) (lf 2105581))) (node (node (lf 116558702747794) (lf 116558702215196) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356244535) (lf 123157516910646) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 16845684774) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 7674638249566820237332) (lf 3457321) (lf 3457321))) (node (node (lf 11476967587) (lf 1008911876090232872) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 9150539929242110165056) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258153) (lf 138001058758704) (lf 7047258153) (lf 7047258153)) (node (lf 3539297) (lf 13154844740) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483101701) (lf 1138740) (lf 1044942878038360132) (lf 2483101701)) (node (lf 130304007577771) (lf 112161729380396) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027648652) (lf 136354072559706) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056371) (lf 118756383326216) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 14227767348) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1827033) (lf 1103478675661520916) (lf 1827033) (lf 1827033)) (node (lf 3285391) (lf 8560027917512914272268) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 94561490010152) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299327646) (lf 9150449853951027707962) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 141302345490641) (lf 16443572328) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 107762206408726) (lf 3473717) (lf 3473717))) (node (node (lf 88255274378863047984037892) (lf 112156897542184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532535098593321028) (lf 1035933474525855808) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 59930564976683) (lf 138002266783818) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408241) (lf 127556905664586) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221798021) (lf 1116994971498381370) (lf 8560262142076933308496) (lf 13221798021)) (node (lf 4228259887) (lf 11543543852) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 134705744666728) (lf 1958095) (lf 1958095)) (node (lf 2040055) (lf 7674611221371986198536) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 100066027552796) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 868404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 1130488178931875862) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 7010438369321756573716) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 109955995041832) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 9150539925943575281722) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162274341) (lf 1130525563267301412) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 91269800181786) (lf 3440961) (lf 3440961))) (node (node (lf 127005875298467) (lf 14630469672) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906181) (lf 119860189937736) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315497005) (lf 1103512763743715396) (lf 7315497005) (lf 7315497005)) (node (lf 3187075) (lf 7674638258362913259556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 119856096428122) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 102261292744756) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1130507969201946632) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360888) (lf 8560172030501967134728) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276715) (lf 918834386253217846) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 1130493676758532122) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 6272631656766815633428) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 100062672109608) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 126456320278586) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 1103512761730449446) (lf 15504007335) (lf 15504007335)) (node (lf 3375445) (lf 111061680865316) (lf 3375445) (lf 3375445))) (node (node (lf 57727649128457) (lf 819749693805723692) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385855918090) (lf 112157300392012) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449976881) (lf 76974940848136) (lf 7449976881) (lf 7449976881)) (node (lf 918820095219302428) (lf 828759099599880230) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 1335429) (lf 900814492802809900) (lf 1044936280431722544) (lf 1335429)) (node (lf 26941055131661) (lf 837764095804915756) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 14227947604) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 828744803935240200) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 954848888546983964) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 13422362676) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 1103496267310956556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1941693) (lf 828747003226963980) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 9150566931048665137180) (lf 1237015) (lf 1237015)) (node (lf 11732417495893935505438) (lf 1035927976967716918) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321375) (lf 16845766704) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 882806691967041556) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 1116998268757737512) (lf 12013854883) (lf 12013854883)) (node (lf 1892553) (lf 8486484164185122619456) (lf 1892553) (lf 1892553)) (node (lf 8121032777) (lf 1130514568956166192) (lf 8121032777) (lf 8121032777)) (node (lf 3457381) (lf 14899675230) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 954863185889493046) (lf 1071975470918910040) (lf 4630618117)) (node (lf 130304007577741) (lf 9150539918246993887276) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 136354475212896) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 6493992579054663139336) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 900805692213329948) (lf 1433739) (lf 1433739)) (node (lf 65425170161703) (lf 1117012562409111604) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827027) (lf 882786899080019988) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 828759097855049740) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 900814488306286632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 8265042167208377647162) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 1130494776941264932) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 127553416003606) (lf 3408183) (lf 3408183))) (node (node (lf 11074289796) (lf 981901273039798312) (lf 11074289796) (lf 11074289796)) (node (lf 14564270277) (lf 136352327729216) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133265261609002) (lf 138003608961118) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539313) (lf 127557845188696) (lf 3539313) (lf 3539313)))) (node (node (node (lf 319495) (lf 1008916277022687304) (lf 8781695132953935151192) (lf 319495)) (node (lf 7449468971) (lf 136350985551916) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 1130485978969063432) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023607) (lf 7969786148149640167432) (lf 2023607) (lf 2023607))) (node (node (lf 11879456905) (lf 7822257242551085383708) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 7527109351664846848054) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 1130494776001740822) (lf 15101272277) (lf 15101272277)) (node (lf 3260687) (lf 91269397528596) (lf 3260687) (lf 3260687))) (node (node (lf 156132597465100) (lf 6711312424) (lf 156132597465100) (lf 156132597465100)) (node (lf 1153027620231119024) (lf 8486484160886587736122) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076771388835266596) (lf 1103475378334548006) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 114359544709146) (lf 3547567) (lf 3547567))) (node (node (lf 126456052375714) (lf 1117015860944044072) (lf 126456052375714) (lf 126456052375714)) (node (lf 119311039013001) (lf 13422592072) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960551) (lf 1130531063375659082) (lf 7449960551) (lf 7449960551)) (node (lf 3416479) (lf 855785095276511268) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155211) (lf 9329000548) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 900825483422728244) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1130517864806744072) (lf 6107603027) (lf 6107603027)) (node (lf 2056315) (lf 7969930263337716285448) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 8265042150715703230492) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 8265096208204882935862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844703002650) (lf 1130500273828397082) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440925) (lf 7231862348601457147924) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 954865381221548072) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 900825485301841984) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 101166479269930) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 96768163708966) (lf 3490133) (lf 3490133))) (node (node (lf 1400875) (lf 981879282806980652) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 9150621000632472748108) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315726417) (lf 7231754255613330292744) (lf 7315726417) (lf 7315726417)) (node (lf 85771235917852) (lf 8560081975002093977638) (lf 85771235917852) (lf 85771235917852))))) (node (node (node (node (lf 1597579) (lf 1008900883859898412) (lf 8560226095687728234544) (lf 1597579)) (node (lf 26941055082509) (lf 9150449846254446313516) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 9150593986731289870426) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 8559982879317617229832) (lf 2007267) (lf 2007267))) (node (node (lf 7526974222789667537028) (lf 1035913683047612444) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 1117004865827602484) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 1103512759985618956) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248821441) (lf 93467883945996) (lf 17248821441) (lf 17248821441))) (node (node (lf 100066162565266) (lf 123155772080156) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691405487) (lf 7379562422871689527354) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 16845930564) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 7969849205141493235732) (lf 3522861) (lf 3522861))) (node (node (lf 8338730055520019054755) (lf 981894675969933352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8486511185782886891584) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1130522265537675312) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 111063828348996) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 100064887128118) (lf 8781695118660283990078) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 119858310889516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 136347495776356) (lf 14027448523) (lf 14027448523)) (node (lf 958517) (lf 8560027915313891016712) (lf 958517) (lf 958517))) (node (node (lf 1695919) (lf 1008892084880834588) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 15033172020) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568621060246) (lf 1130517865612050452) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3178761) (lf 909828289194442764) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 94564711235624) (lf 120407060603027) (lf 120407060603027)) (node (lf 21475369008) (lf 8265060181606887161914) (lf 21475369008) (lf 21475369008)) (node (lf 7181475939) (lf 1130500274499485732) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 6494019608349008805910) (lf 3522875) (lf 3522875))) (node (node (lf 56627600613411) (lf 116555346772008) (lf 56627600613411) (lf 56627600613411)) (node (lf 15638077641) (lf 8043735289215570313288) (lf 15638077641) (lf 15638077641)) (node (lf 7315742821) (lf 1130514569895690302) (lf 7315742821) (lf 7315742821)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899282953) (lf 1008918476045942860) (lf 4899282953) (lf 4899282953)) (node (lf 11879702699) (lf 1008906378532012084) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 1103472077786349576) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583256) (lf 936849886690279432) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 837755299711893532) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 8486340043499488362550) (lf 16644513974) (lf 16644513974)) (node (lf 16711950553) (lf 138001058545686) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 104463537258516) (lf 3227927) (lf 3227927))) (node (node (lf 103364630364308) (lf 426024) (lf 103364630364308) (lf 103364630364308)) (node (lf 1614019) (lf 1008908577824047162) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798886) (lf 138001058676774) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 7453277323980437848090) (lf 3457353) (lf 3457353))) (node (node (lf 22542605918217) (lf 136347495727144) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 1103509466014089296) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539325) (lf 7453340379872779288612) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1155085) (lf 15436177510) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 1008911876090232884) (lf 4362477609) (lf 4362477609)) (node (lf 14698586323) (lf 1130531058946473992) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 8560262102494514708488) (lf 2056411) (lf 2056411))) (node (node (lf 3557007381) (lf 8265060165114212745244) (lf 3557007381) (lf 3557007381)) (node (lf 9224227823600260169882) (lf 9150539923744552026166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331868826) (lf 1130514567479771162) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195173) (lf 6494001592850987663380) (lf 3195173) (lf 3195173))) (node (node (lf 14966841503) (lf 1035930175722176552) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 918839883811356736) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498697) (lf 1130514568553513002) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 127554489745446) (lf 3473755) (lf 3473755))) (node (node (lf 90068884532267570048622602) (lf 94565113954348) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982089117834) (lf 136353133035596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657385143260479568) (lf 5682263782215928414216) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 9328558120) (lf 7674728331454972461094) (lf 9328558120) (lf 9328558120)))))) (node (node (node (node (node (lf 548871) (lf 119856096297000) (lf 7453277332776530870314) (lf 548871)) (node (lf 6862972516324592599178) (lf 7822239236948668891180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 123159530176596) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 6493920521460625080328) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 774704900767809564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995961004) (lf 918844280247222324) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728659) (lf 16845471756) (lf 1728659) (lf 1728659)) (node (lf 2056429) (lf 6272559594774731063308) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670533) (lf 8265096193911231774748) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 1008906378800791606) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034767) (lf 16443015204) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 7969741118750436147220) (lf 3260711) (lf 3260711))) (node (node (lf 3422871587) (lf 918839882200645672) (lf 3422871587) (lf 3422871587)) (node (lf 7822338331541218279556) (lf 8265096213702441074752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273269289) (lf 1130531061228175402) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440993) (lf 114361021104176) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 116557561364532) (lf 972881985465417790) (lf 1089541)) (node (lf 11068532859376786243596) (lf 109962706092076) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 936861435992506508) (lf 126458467762266) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 107761266884616) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 774704904525938716) (lf 385055) (lf 385055)) (node (lf 1387172460461703204) (lf 1035944469373550644) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098997070629994644) (lf 1103473178103300116) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227907) (lf 828752500785184780) (lf 3227907) (lf 3227907))) (node (node (lf 153937533648916) (lf 1116978477548781596) (lf 153937533648916) (lf 153937533648916)) (node (lf 105015911309471) (lf 864793389747929146) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315920) (lf 16846028880) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375413) (lf 828747003898052630) (lf 3375413) (lf 3375413))) (node (node (lf 55528894341157) (lf 954875276826345512) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 105560230625344) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 1130534360165761072) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539307) (lf 114362765934666) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221601413) (lf 102263910334522) (lf 8560226106682844512324) (lf 13221601413)) (node (lf 1433647) (lf 1035922479141126188) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 16643981418) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 8560036922513145774088) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 7527091322972686172188) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 126450951569460) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 1130531059751780372) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 5682272796012252938260) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539944263818) (lf 100059182432296) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197744817) (lf 8043735281518988918842) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930430972003) (lf 1103496268921569316) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 7674755344256643710998) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952419553286) (lf 1035947767908483112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311039013061) (lf 981894676641169480) (lf 119311039013061) (lf 119311039013061)) (node (lf 892973) (lf 1130534361105285182) (lf 892973) (lf 892973)) (node (lf 3473785) (lf 7969759141945038684196) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13422895236) (lf 14228217940) (lf 13422895236) (lf 13422895236)) (node (lf 12819226795) (lf 954865381221548084) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 1103478674856214536) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956054201) (lf 7674728314962298044424) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 8265006121918684200988) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 8265042165009354391606) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904298930377) (lf 1130531059885998102) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522841) (lf 122055723565076) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 1008906378532012072) (lf 2080595991) (lf 2080595991)) (node (lf 1728707) (lf 1116994970223149114) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1130522264866586662) (lf 16577798375) (lf 16577798375)) (node (lf 3342667) (lf 96768029491236) (lf 3342667) (lf 3342667))) (node (node (lf 26940786647049) (lf 136347495776296) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979607107) (lf 1008918473428697164) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 1130534363252768862) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235524636) (lf 8560226089090658467876) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328546860) (lf 1044936280029069354) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 100067101294636) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124496039062568972) (lf 14227898452) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007699) (lf 7969660047360073564168) (lf 1007699) (lf 1007699))) (node (node (lf 112710479126669) (lf 864776894657396764) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 109957874253876) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1130496974353940492) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105533) (lf 6272568601973985820684) (lf 2105533) (lf 2105533))) (node (node (lf 116558232961156) (lf 8265123215508996046876) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356211759) (lf 1035927976699265078) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 16845717546) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 7969786154746709934100) (lf 3522857) (lf 3522857))) (node (node (lf 12013838499) (lf 105559827677224) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965060) (lf 116561118134336) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66527500738633) (lf 1130507971886301232) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375461) (lf 13557497930) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 837769590141796359) (lf 1044946176573243466) (lf 4630585349)) (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1035951066443448416) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 127552476479496) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 819740897712701468) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 1008926169741606964) (lf 1499191) (lf 1499191)) (node (lf 14967054487) (lf 1130500273425743892) (lf 14967054487) (lf 14967054487)) (node (lf 3293443) (lf 828755799320117260) (lf 3293443) (lf 3293443))) (node (node (lf 85231410240267290920763402) (lf 819749693805658152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 105565599039546) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214564909264) (lf 16846225512) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506485) (lf 111060741341206) (lf 3506485) (lf 3506485))) (node (node (lf 94569074278532) (lf 1035940071326973992) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532530700077006856) (lf 9150620994035402981440) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 61030076801067) (lf 114361558278224) (lf 61030076801067) (lf 61030076801067)) (node (lf 3441009) (lf 130855440597066) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7231862348606289805445) (lf 12483387450) (lf 8781623070961850581072) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1130480481410842632) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 7969759126551875895304) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 7084387479601361141788) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 16643981364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 16442900502) (lf 6510288969) (lf 6510288969)) (node (lf 3162383) (lf 84672327663636) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 116553870114856) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 116560715481146) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076773038304280644) (lf 1103509463061299236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473729) (lf 93468823470106) (lf 3473729) (lf 3473729))) (node (node (lf 127005875364007) (lf 123152013983784) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 9150593976835685220424) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906480301) (lf 1130517869235929162) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 7969786163542802956324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 14630871130) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1035930175722176564) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1130511267736879112) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445854497302812229816) (lf 7674755336560062316552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 8486421108292781178934) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1130494776270176282) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 6493992585651732906004) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 12214255656) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 12483117114) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 1130534359494672422) (lf 16577847527) (lf 16577847527)) (node (lf 3391829) (lf 114360215797796) (lf 3391829) (lf 3391829))) (node (node (lf 10920940892388331929636) (lf 864785690750517292) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 99740291233317385788735498) (lf 1117004865827799116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449944145) (lf 6051162634893771505672) (lf 7449944145) (lf 7449944145)) (node (lf 954848892238331932) (lf 7453277330577507614758) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1597573) (lf 918828891312324652) (lf 7453340386469849055280) (lf 1597573)) (node (lf 24741897609229) (lf 9150422824656682041388) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 136353669906516) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 84671522357256) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 981870486713860124) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959840803) (lf 954875276826345524) (lf 3959840803) (lf 3959840803)) (node (lf 12544308434414017740820) (lf 1130517865075179532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153058959936815292) (lf 7453178237092054122508) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10256632915856606773254) (lf 119857237147676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732417495893667069982) (lf 126456051843126) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070927) (lf 2007224) (lf 14967070927) (lf 14967070927)) (node (lf 3260715) (lf 936849887495585812) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 12885426216) (lf 15235080355) (lf 15235080355)) (node (lf 1892547) (lf 9150566950839874437184) (lf 1892547) (lf 1892547)) (node (lf 8121032745) (lf 1103496269726875696) (lf 8121032745) (lf 8121032745)) (node (lf 3506533) (lf 15570763880) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 981884783653765174) (lf 1071984267011932264) (lf 4630683653)) (node (lf 103915460010125) (lf 116559775957036) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 126450951569508) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 828752500516749320) (lf 991349) (lf 991349))) (node (node (lf 1695883) (lf 918820090991247388) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 14630469684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 1130511268542185492) (lf 1728663) (lf 1728663)) (node (lf 3482023) (lf 7969786150348663422988) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 954857684640038952) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028272) (lf 900822186766958650) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589619408) (lf 1130496975964553252) (lf 140752589619408) (lf 140752589619408)) (node (lf 3359035) (lf 6272631657866327261206) (lf 3359035) (lf 3359035))) (node (node (lf 94569074278532) (lf 1008922871206674472) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012101) (lf 7822338331533634011208) (lf 15638012101) (lf 15638012101)) (node (lf 109412288167125515646877738) (lf 134705745166440) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359091) (lf 130856380121176) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 109960491728968) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 837769590141796404) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 1130488177992351752) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 8560081958509419560968) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 8043618171436002656284) (lf 14026940553) (lf 14026940553)) (node (lf 12886417590) (lf 8043618185729653817398) (lf 12886417590) (lf 12886417590)) (node (lf 14564368585) (lf 1130496975025029142) (lf 14564368585) (lf 14564368585)) (node (lf 3293455) (lf 93468420816916) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 126450682724392) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620096901296) (lf 981886980462428218) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 107598678076773038304034852) (lf 1130496976098770982) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178821) (lf 118757591285786) (lf 3178821) (lf 3178821))) (node (node (lf 126456052433063) (lf 15033172008) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035209) (lf 9150620998433449492552) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960527) (lf 1130534361910591562) (lf 7449960527) (lf 7449960527)) (node (lf 3441021) (lf 909828290805055524) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1269899) (lf 136348770959460) (lf 1269899) (lf 1269899)) (node (lf 3288703017) (lf 918839882200645684) (lf 3288703017) (lf 3288703017)) (node (lf 6107586627) (lf 1130522262853320712) (lf 6107586627) (lf 6107586627)) (node (lf 1007723) (lf 8191291192222633558024) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 900805694092541980) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 954863183272247350) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 101165405528090) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490077) (lf 7453223277486374420500) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 981886979388424232) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 900825485704495168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 138001058709546) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 12349390886) (lf 3539285) (lf 3539285))) (node (node (lf 58827831877675) (lf 1008900880973856812) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 126457528238156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315726385) (lf 7453115184498247565320) (lf 7315726385) (lf 7315726385)) (node (lf 10470121500) (lf 8781442903887011250214) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1335443) (lf 94567328989228) (lf 8560262124484747264048) (lf 1335443)) (node (lf 59926403915789) (lf 105564659515436) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 119853881786458) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 90169080578056) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 1116978477548240924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 13690830900) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070630109380) (lf 1130534357749841932) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303889002688) (lf 12349177868) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1543675913) (lf 85769021325340) (lf 1543675913) (lf 1543675913)) (node (lf 106115691405471) (lf 7527136375461634375738) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 13556949066) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 7969876226739257507860) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 109957874253864) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1008911876761583680) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080093896) (lf 1130525564072607792) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359083) (lf 114362363281476) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074084997) (lf 900822189384204346) (lf 7674755369545411149892) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 1008900881242652716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712335) (lf 868452) (lf 1712335) (lf 1712335)) (node (lf 2040053) (lf 6494001586253917896712) (lf 2040053) (lf 2040053))) (node (node (lf 927837191354318986) (lf 85768618278940) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015777091735) (lf 126450683117620) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1103500665894404116) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 972878683977744396) (lf 3211529) (lf 3211529))) (node (node (lf 120409073885339) (lf 1035922479140667432) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691421881) (lf 918836585276473402) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 138001058660388) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 828759098526138390) (lf 3211583) (lf 3211583))) (node (node (lf 56628540153895) (lf 1117009263874179112) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399305) (lf 954873079279550536) (lf 14027399305) (lf 14027399305)) (node (lf 7315742797) (lf 1130517868430622782) (lf 7315742797) (lf 7315742797)) (node (lf 3375481) (lf 7674593222366639472676) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760605864921497911300) (lf 112159514984524) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 100062269456436) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 1130493675550572552) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988130267224) (lf 972878683709308936) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1543675923) (lf 9150422815860589019164) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 837769593363054646) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885001) (lf 1130507970141470742) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 107762072190996) (lf 3277079) (lf 3277079))) (node (node (lf 103364630364300) (lf 837769590141796392) (lf 103364630364300) (lf 103364630364300)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238713586335782) (lf 1130507971215212582) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3490121) (lf 7674728324857902694426) (lf 3490121) (lf 3490121))) (node (node (lf 57727112241189) (lf 819240) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 954875277900152908) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503516619794991923246) (lf 1103512764549021776) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 7674728330355460833316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 24740152582149) (lf 136348770959466) (lf 24740152582149) (lf 24740152582149)) (node (lf 91880723694654925561987088) (lf 105559827677236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 1103512759717183496) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 8781623031379431981064) (lf 2056379) (lf 2056379))) (node (node (lf 5704491029) (lf 918820093004709916) (lf 5704491029) (lf 5704491029)) (node (lf 12953559227) (lf 116560447045686) (lf 12953559227) (lf 12953559227)) (node (lf 1126021967331803290) (lf 1130517866014703642) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227941) (lf 828753600833699860) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 102261695397928) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 8486421113790339317824) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498665) (lf 1130517867088445482) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 130853024677926) (lf 3490139) (lf 3490139))) (node (node (lf 90068884532267569981440010) (lf 1116987273641361452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 8265123246295321624660) (lf 1679437) (lf 1679437)) (node (lf 1657385143260479536) (lf 81372987424776) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 102263909990440) (lf 7969930279830390702118) (lf 102263909990440) (lf 102263909990440)))))))
set_option maxRecDepth 524288 in
private def p31523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46163448013007600fc01e911d2256321c0af8d09194633ac0a7821d03b6221a8c1c7bd0d81460633e90b718e145fe66e8d0ca2fb19f421c917ba16e3582392c0530e4945e63ef8736a2ef02ec19951758cfa42da8b9c0c918b545c60b38ceaa2df084c64546c78f9e1b1a8b6c2af220541b630c868320da1eda8b5c4bb1bb545a60699167808a026a8b2c07100aa06148a981fb0e06458e3e78712a2c301548a9515f815202248aec6cf0f9a1b128adc0750076026a8acc689007600f40b05113887a444a8abc6d3015145560bf820ea2a706140e2511380ea19f4889515184ce083a8a7c67d0872450685b8d94a20301dc8804cdd9a6233748a08d18a29b42dc67e508b807e422a8a5c5f31b61452601e8060a28f01ec21e80bea28344ac88a826b0cfe19f415e833303a202cc05d817d02ea008c0c583fd1a2a343c692914104260854645512f8f7a1b7266ed12f19b91c9605486d30d531aa436e81168d631ac43925143a286340c0b78ccca287059c0b58ce4a27b16c4670512980de01c46794dad819a032463a4cdd84d61a24342867f19ba0cbc19982bd06ad363667a816719b11b663e686d899bb342468a8d3104d601d489c8cdd1b1a05d40be80bb0d121a1c11e8213225201d433e85f31b6245048898daca2530af40e84d8d84d6074415e8d7699bb1a24343826b00ea44e411e8d310cfa0054011913d1b1a02b405d816502fa027c04d83fd07fe0534687801f223a0054344868704d644e411e807119ba34248a18cf51b3e3654071843b09de16c41f69129026145163d586eca287079c109914100c231c28a0c67d0b6228e467590ed89de34aa6c6c26b0cfe0ccc15e90ed00c234fc6c681e718d53376344868704d644e411e867f22820ccc15e82c719b9450600f911d004619f405d817d02f20ff466c8cd3199a338467282130b6213bc51c513d8d121a1c1358075227208f4698913d057a25144f4913f1aed43b634486850cfe02b4876513f8cfe07dc4c1513d804609ac03a91390cfe19f419980bb07fa343c692913b8b6227a289cc67f0326083a89bc3b3071144d633f8343057a0caa899c2af066a42ca88cc24b00aa19fc05490ff0da60cd4354832b0e0a0abc0e14701a2321c02898c26b059d44be022818b036942ce13f90b3038544b63e68700a2571a24343867f0482091403c82670d591d9612286ad831a083a352c7cf0da1001e09886e90dda1a9435686d10eca02a400383e8a2531bb43d58764a1df1a24342867f21dd449e33f867d224b01dc0a351238d121a1433f832b22430ccc1308356a23f033c030511d82ea439288dc0e7023944663e686bca22f0ffc1f451158cfe442603c9108a22710541fd509380f6424a888c03b00c11e863ea87a0a21f0afc08e510d81a20a22885c70901521ac436b51018cfe19f4880510984ce082a0d8c1b1002a06e2883c3cf00cd441603b9100a20706140e1510181de052a87fc27f01521c7c3e686cea1fb19f421b8dd7a16e375a87dc67f21f302b487bc0af066543d60c581d0a1e709ac878c18b03a51ec62ff86b78d6e1ec2877c0af01aa43b61ab832e80c7010403150eb819e01923e8c7d10d0543a606a8288a1cf114421250e58cfe19f4871c077029543863158623065b0e6c22584bc86570cb405c832aa1bf02ec19750dd8c820dfc24f5099a1321cda86dc64109b219ba86cc195032e18d286bc3070d414356047842ca1a704b40a850d18f821ca63ea87288d6b1f0c35a874d066d432e341852521961f4a867c64f0c7e1a6c16a866ea19b425c0124749808a06ca35dc6bb0e920ce2399c7df0e65432e3ea8784a1331f7c393501985521cae34190990e551ace19c874b0d661f4c80c465d8c6e19723b8c6f50dcb1f143b846b98d721b9239dc77f0f161cea864c76d0ef31f7c3bc50c78cfe0bdc17c82a1041143163ab8634a1871bd4860c7c50e551d5e00f80210a891a86047815e840f099c103447984ca08221bbc47508f20ddc00787570f9a1a82238c7c30f8a1e1a233c467016211c280cc5c50d053b16762821d203142fe17b90af00f206341338208a17b035403050bb81d6042285cc365210542de03d844506ca0ff25fac0e702112fae5f585790b122fd25f5cbef0b022faa339c6990ce542d6084801f036942ce38090b18f9a1c7a17dc67f06020bea857c67f05f542b63268670a1570c1434b50a98ca20e6a853c7ab0dbd429622290a38736159e2b085670c69428605b8024a13f170c84ec6390aae426e341879321331f143eb5097831e064431a50958ca211141cd5093888e0ff2848c64d0cd5423e22780bea11b192c3384b2d943a0c04596508b87ae0192844c67f16dd421e06a8064a10b098c2f3508380f611141fb452d8a5a1a5a840cc7109de31e283fc4bd0ca241f283cc07b06be41e283ec43f076641ee1ae839a879710fc1df839a80c7035c1e58062a0f3104421e83f6a0ef1a0c19b87d30faa1d2a83ac64709a2197230fc5cf0c56187c839c3090d2d41c61838696a0df1a0c3bc906d8fbe1f42835c6370cb61544834c7c10f231f543c850678cf20f8c27b506588be119405f506381ee0512830c6370c8e197282fc47f0902009282ec5c704f2180a82dc67b052a0c3417341d9832609940ec50598b8a103282bc2790b8e088232cc6370cb12fa622b845b17d1) (ReplayFast.packedGroup 6 0x5d488081650166014433e867f240e473468d914b1946094c01480e901520524367814d0f9a1b140438211042e474468452078186481a90ac2530492363a8a5cc872296328a903c12b1a5e02ec05c80cb1a4e321c88990f51a4947460c591d1035d477e0bb8d2aa33b19f48ce50fd8876179487e515584b6362287ac5b1241934de05c90f4991f02ec05c85e98ae217a22eec3350515072602b81c90bba45cc68a45dd839217740f08d148bbb481c0bb910102ca01442ee8257239a328c695914b190e01b464591df0e11322e05c80b30cfe440c0e187a9a2aa343a3a0c43b21f907260e49207220205d4316862303760b4c4b741c9817202b40e4828a862f19f458241c983ba1ea4903817702ca02ec05c80b300a219fc19a85dd04ae07246478d371a9a47ec1078c8b02fe01b43a08316991f05dc8f58d8323d6059405d80ad01720a242f282331b12323c21d806d01520c5c36a92138f561d0a908cd0f23d634223d4c0ad0172030c68487a9190d072612b9207025634bc0bb8165017602e402881c90f561d0c18b520d8bca34c2903d2072419483e05680b9051548368808cd0a41747ec64152098cfa10dc85b8ce0a40f05d41598d1a8bbb05d468d41c984a2061403886d50e0e02a40e485590bba17a487e8de6a40b19fc13091a2a4071e0c38c4d3d8cfe34f46b986ad80f21ab23a0c7410e8a1ef43c187050dae072405485590876421487e51eb831a47aa900c0bd08dd1d663de8758a3ff039c3fc51fd86860a2a8fdc0750cfe08ac10551f984c617928fbd15d015147d6022822f031a06ba8f9c6d1015147c66b982e51b1d47be03c8882a3db471419e51eb8cfe01e4114820ca39b047c6684d29a39a34a28f4d1830d91479e33f817523cb098419751e380e207e28f0d0e501d2058a8eec2750679474603b86890cfa19fc0098049008a474289cc25d041d220e33f88829a5f33ac880807706220abc4f4862d0c4634bc19a91dd017205940ba817705a644e402c888100a2346c6958d0f04a60c5c3a291df8f061b5c054843722ea34928eed08b19d51ce63ea8738a3b31eac38b508ba1ca03a4880908b19a134be6759101062218b4311867f1a5e0b34167817504d60cba697cceb062227a48808d2f23b1476e02481b4a3b3440403b867d0c5a188c33f8d1519a2047c651911901d20b4c0a5825f23af02b41454d2f80ae473469481ed1a5e19a417051d58e321e0c366516780ea03441199166a39f443c49451c58f861d328d7c04100cd220e0c98265041d1abe38c800f0f061aba3d4c23305111cde32d870d8d061f043ea87d28bbf1cb41efc7b30e190c468e78737211242c48d7830b13d21a2433e86850cfe47541888c2b110622041a98ceb220233441598d0d04be075c89c91c503a215646878d09003e008c0bf8acd034205240a58a5303f6058c05d80990e260ff42f28bfb0f9e349469883df0f52177a8eac83d239e1cdc85891af06161a2433e86850cfe0d4c6758ca32202334408f8c5b01aa01848e9c013007647460b18148a39f1cdc4f48ceb00ee44048a580e921ca02e48e48cd1239e017458c82b317b634341ca81d6a39f1a1434490b1235e0c2c1a98687189e2c641598c63238a44e462f8c650486085c52951cd99a2048c62d51cb8cd20b728e4c0ad2291471e2f28ce8a38b097c87a51c385ba0d4239bc7372111470633f834306551cde39b8b18a37f007c00981b4a37b0ef42354737852a2b3431e89e90cea0ba439b87df0e4e2b3415381a5187d46ee323865b056e078c19b51b984fa0cda35dc6bb0e6d1f0e3e287c2a36f1b5c05451b599f6440466f51b3a20233e23b7c7d50edd46c631e8293055146ae06a9148a1630cd48d590888e231c44858827ea35f19fc8d58b2aa35b0d0c67c51ab96320c345d951a98ab217828d3c293054d46966de84391b8d468603b867f2341468e0ba8332a3430834105801f01724392880c1732201452e03b867d0cfe03a40ab8148a117047c6514db984de357622185e4828f051c4a241b999e616c467e414784e606e466e8d31028e35740ed81e103c634fc6358db9211643be05690eea117422c8a541b9828e09bc8d089451aba076c0f08d3f18d600fc0dc5081a102315a8d0c26f0ae2178a8cfc44f0bc94626124824b1aad051e1398147231245fa8cec43722f546261378d0d057a15c40eb515b819e456a8c2c26f0bc94466074911ca21f328c675814f190d051e0a3918904de09cc8c281b980c202c42f24147828e462488a91730372004c88e91291a1e44640f08c5a8ff305e488741b9a22a1fe488e9129231245cc0a38d0f223206e48c5511984de06148cc91188ff3462413787f9233702ec2f247f9803e46241379173028e092c02a867f065e0cd40d7918b0ff243fc8ccc42f0bc9462689d8147a31246640b290e501d2004c03b867d0cfe051c344911f02c546660b291990026443c8b85199a2e20afc87d8060a2e345c4668518998b607844a2513b84e644ea352c0a90d4a1c4a8b7d18922de323a8cbc03b21d5465633e9187a16e35f289fc185223244fc4f4513ba2fe34c433e918722e6316c0f0913b232742dc692513b80e610e489d8d0f232301e4133867f0416083c108817f2231463e3de8704a31b038c392518b83b6078462f5189843a085469b5187a30a018406b85f31a4d)) (q (ReplayFast.packedGroup 6 0x60410781c3003e0abc159811d19d1487e13685e4a3f7113c25d84ad039236040918cd6a38f093412b8d5aa0db335c6a6c0e305661c926a2c25d23f53476016805e8e9301ec3a44b5786be2d06068842c8e9310f406c80be8bbb177418a47438052022a2f6c929056b1754492418981521b4c3de87052216071c0c482b50bda41b2357c0b1051517a6028867f00f2220c1078d61004605fc0c682591a8a02a40ee802d238d0456028867f1106083c6b4818d04ae04546a6455b889a17920fec6890d0e19fc03c820b041e02fc0c681fc87c3084c0a341fd81a609120e4c2690bc9045605481dd005a1b4c8c1805e814b02e405d81c903fa030c06580a5190a33fc88985e5243d02960fe80c9022a345489a81fd0186321c0658d272226349408a91ef1a1e354c69885b10cfa19fc68d80a505ca0d6c5ab8d1d07c2107c5a040a583fa030c64380cb1a4e444c692811523de343c6a98d310b62032468a80a5039244a468d855b05ca34ac0bd8cd101c617a4684818b04661d222f4c051005a060c35781fe83fb045405d80b90cfa07f485b85e9243d07f608a874303fa47bc9179135a26a3462917cd0f1a3648b633e867f24570b945ad522785ca485e33f8d36a27b33942778ce084ab379c2778dd683fb045405d80b9232605f412a81fd0bd2323a6e3cce90872338212ad13d04a609542f48dc6a27b47bc6bc85e922a907f60fe919302f6072408a91ef2252059405d80b900a219f405486d10f9e1ba438990b70bd248ac90b812f0012038c0ff913d19d1485e8c9922b02fa0b9468d41fd83fa354c647d2191a6107f68c9817d022a47bc64781fd1433455491341fda326323c096814d039204548f7912902ca02b405980510cfa02a436887cf0dd21c4c3b0922b216e34c490b8d25143216c41f581fd07fe021410880a1190d48ae8a58114991f323c08a51939a5619f427791929baf19f46eb52298cfa370c85b84ef1b79489e6bc82551b8d48961088288a44702b405c8288a43f04548f781c9243734bc0dc8d0487df16c41f7520b8cfa13bc48b515584a64552904c10b221d34de2d88b6e9433094c172800b001a04d41f381fe8e87345405d80b90bca045466e8d1b0e8604548f78cdd03921a24342867f19d6343c1a982e5165d1d0e69880510392045466e91ef23a2346c33e92091a1e16c490c914d05ca072408a91ef2252059402880a90daa1eac3a18319055e47bc34486870cfe34dc684823d04262862904d12919d64824687518da31a335a904c16505ca482438987cf0da2486405452098cfe07f413a897ea40f09dc13c8996a3fb1b3c05451d1a42a09346bc4115817602e42f28114991719f421b914c989715946d142b18cfa10dc85b8dbc822b04540bc82b109db13b412c825b1abd13b66b782571b8d0ac66988c8b022a05e48e881c90cfa0ac46b48dc31a0613b46c182e51896339e21c87a8989713b46c181850392340c037816500a219f405486d10f9e1c4c0ff85b10f5342dc6e944ed8392340c0378165017602e405980510cfa19fc107802302fe06341fe8d4d1ba607740168439240d0ac6645811519ce0ac490d84ed1a1a02e43d48c4b03c2077469e47a9817202cc33f87a8989710ec0b2805100de02a436a87ab0f021b4c3de87050d0a1a240bc835303860abc62591fd1a4a13bc18b4c4b887605946258dbca3fb01bc21d867d173247f42778d94856307241588cea99cf10ec64581c90cfa339c6978cef241242dc0dc52098392059405d80b90166014433f820f23f647ac011817f190a33b4036802903ba481e05491c7a2161b3c2ac87cd0d7a481a673c43b19160594028806f01521b543d58781056213b46928c4b89de142a276c0bb017202cc33e867f07ba0ff4011820f23290ac621d8c8b02ca014403780a90daa1eac3a1811502f219f485b81650cfa0ac490f8dbc856319f433a867f05ca2d6c18c8b6f09de13b42d785ab1ac2312c15a82b120d9156e33e867f0ab6346a645c11502f247440e480b90cfa19fc06480c3019633ac68d8d2b1a6234546438d2723f6444c687855b9a4a0b942d884ef16ad04568e881150392059405c80b300a219fc6668cd519ca01bc6459209238e335c1078023031a334c0ee8d5319d209642ad910b0192030c9058cd88ab702ec311862b0ab2156c673839b24430f0425e510ba21607128e3c115017602e48e3811523a233940e48ccd0cfa45d4670921f89de48762d88c2aa3a304540bd8cd0991702e4059867f02fe06141078cd6822b18b431181151a1a474418582d31915486633e84392325322e12b82b32432322c90dc1c919d548660e48ceb03ba0784159867f1a2a48441728ae2a3a3474468d520d8b6235e28fec25900a2032405486d30f7a1c140e285d51765474690b8d2b1a1a072467591fd23a20724675806f02ca02ec05c8d1906863454064920d1a2a10ec8c8913f1a1d47f605680b903c234648fe8d14a42f05f468d520787360e7402f51df8cd20b6a3dcc7d50f7218628e8cd0d017602e433f832b055e322c12c920c99170144071816519161c243c186e1022d0c5e33e867f062e0c345ad51cd8cfa2e628c3c5d7160143f617283129aa702ec05c85e4994736248f58d528393072468680bb017247bc8ef918721fa328a8c3c67d00e201cc8c34ca39946452e8f78d0e9947) (ReplayFast.packedGroup 6 0x7e238fd1f116b5093e1278d3089e346241288d5a822b061c052867d022a097c50c842f0e3e179469884391a9a13c46e7471f885e10d4218871e9af716c46924d199b7e34c406c87491a3202fa6a6c0d910de02fa6a0c44f0886376a50cca19226a045268ccca31b79286608a91ef030e19f450c8d19022a47bc0c3867d0cfe2d6c1728d0e943328646a681149a4f100c42d4a19822a44d450c844b19cd286608a91ef089a061c33e8a191a3335e469890b7243a36f250cc11523de113450c806f00a202a436a87ab0f02061c33e867f0a1648ac2258d828df702a436a87ab0f021bea673c16902d6370a08ac11518970294130867f065e0d0c68c450984a2440a08ac1150a1236fc06c8187014a19f462591f91a6242dc6de8ca3017e09746e94ca38cfa01e4906886c989704542848741887e36fa284c1870cfa18b43118509085e1d048fc90b709760b4c6e38d3122fa0acc8c347418cfa312c3a08ce71bcd312e21791f88a1314240c48509022a112c05291f909da19f428d850500ae19d49218c4a8a1305a40378051022a14248fc84ed01521b543d58781030e19f433f922b014a328c6ed8d8301b22f92651c1690df7061c285450982d204540c3806f00a219f433f80b7017a113427680a90d9e1f3436286fb087e35945ad82e51afe359c8f5820f041600a46a48015003e05fc10881dd0356021c07e814d021232f208ac11508a2029433e86850a12326691a851a97cb01e412e80be8bd301ec1fd450988960456228818700de014433e81150f5214246e18d5f02d642dc6de91f909da34c405486cf0da21f343e786bd0dd21d846dd8359001a35041ce85e88f5319f421984310f51142608a91f909da343433e90b700de05a402880a9030e19fc2848c9924561b543d587810da21f3c3b08169030e01bc5f24c99873a01bc0b4805106b200342f4c39b0ab2017488545098cfa061c33f8d27245619f485b86d50f561e0436887cf0ec205a40c3806f194632642848bcd0a3e35ec12e85e908b20fa26bdd1951b020fa41da84011af5378e06880be9b83014405486cf0f9a1af402f8003221504560c3806f00a219f405b80bd085e04546e1816b216e11346de84ed1a6202a436786d10f9a1f3c36287611b7600146e08dd3a43a35e26e0c67f1a8a082c64982110806022a6ddc3ef07d235e42018d451925350633e90b71b7a061c03780510d0e0d64002800b06b6017c0988dbb03ca07740a68dc51a820edc026916708520e225f2c4510cfa1a1c64c850908aa0fa45f291951a8a10a264ccdd31b060fa46a28403193104560288187089a10bc037816909da02a436a87ab0f02370408a83a902d210bc33a850b19ca12cc6f14dc182d210bc599c50b1ad10456693867d216e1b543d587810da21f3c3b081870cfe045465182e507262cca08ac169085e02f405b818700de142c08a8dd307de360a693c6d10f9e1ba436787cd0d7a05a40c3806f00a20014005805f026a07741729210830f02948c981871b82030406480c30196346c68a8c8704c201d4693913f888202fa6e0d193227e45ac6e0826b233e33728b5d13f0cfa464c052916b0a36015c33f825f1b820ccc163923b0a5634a289fd23d0cfa464c052916b0a36141402b92391b82490489f92438a5612ec694513f80de19f46b28d991896078485b81671b9e10e489f91911afd49066e09193014a18b4311867f04c20cbc199834309760b3a91cd16b247234c291fd1851a6148f6228867d232602948b5851b24771a1491a5239a30a37068c98187097612b466f81231b8148de068906ca46719f4917c07b07f945ae2259192849f093c12c8d5a830f464c052862d0c4619fc1858187018203240618d151ba20b946438075089641b48ba8d251a1a12ec8fc82d319a234c4870c2b3216316c456f506d84be02fa6e8cd0f1a8a321a6b3cc971a8a35fa0c3c67d216e061a5a0c4350e3f487c6eb44f180f619f41fe835f07f61a1c12f8749168202fa0c3d1931ace464c0c384f1085e0b9421c83e50e3e487c6984b2b897612b4694471f8cfe10bc185862d0c462cac8fc871f1ade12ec15982d315bd2cae18586890c5a188c342867f09760b4c8588353165513c60c3919309e2489c6b3c4bb19c212b40918dd089e3464c2258d31243e13c26a6c25f0bc913c68c9844b030e094c037816905ca06240c286750e3e13c468ecc490bc1312e8b58ce2989301442ac910b03c2079462544f184c613c238fc4bb19d119d60b4806f1a9913c6225830b014a18b4311867f0bca12ec91882d319d20acc418420d816202f414441878cfa42dc9178187087234920c3d193030e47bc25d8cd7095a048c6c04187a45e096c0378169232641b49198189030e12ec6a68ce0830f464c0b4806f031213c40c341898976335425681231acd061e03c825b00a202a436987bd0e0a1b3c3e6871f061618b431186750cfe12ec25682d31b3a078468e820d042209fc85885d52216071c0c382b31892062268ec6d30f7a1c1436787cd0d7a0144011817f031a07140e1855905664384669839d1a3936766ce812319b148d62568536a46701e48c980a504ba48c633e86850896146c05f84ad01b214da836c25b00de05a46ab84bb20d948be8c991fb1a61328e36987bd0e0a362403c88831ade0c2c27680a500a219fc651825d03ba))) (q (q (ReplayFast.packedGroup 6 0x19f433f8077014a052c07491010dd209b437dc67d0cfe01dc052814b01d244040048d2f0b62061a374c67d0cfe01dc052814b01d244041f646d7801234bc05280511a0a33bc67e855b00e610e403c91eb1a8a09749188ced190a002c0c081dd01861754885405b8d1219f433f805a8ab7002490d41b9801234bc0528cff1a0a1d240dc450b8012142c05e80b70312029433e867f0ab610fc67f450b817a02dc0c48009014a19f433f844b00161b5c8f791550a1644040a5801f01d2074c85b91ef001234bc2b486e907da16c42f78dd48dd336242f78d868daf0024225800b031213b405e80b7014a19f433f850b0ab744040a5801f01d2083c85b80091a5e061c1f685b104d9142e065842f017a02dc0048d2f00a219f433f8d05216e06e467e91eb1a8a082c0398ced190a0844054802d0806457404543ef8b62335a1f6cce90563047c665426d99c2047c65c424fa36a33ec33e867f00ee02940fec14b01d2047c659418984c6156a0c3ccd7022b047c65540a184ae355a02dc077224e052c07480bf01a2058a006c44323f1002e0b6817119ca440468140098012032468a8c4b0012032468a81870012002c00680cb014a016c12f87411a31016e08a81870012032406180cb0016028433e800d192634c46af91131b7a16c44e48115001634c40c380090192030c06580a11926444c6de85b10cfa016c0f28bc9077a3712099c7b50eaa1d4c19e400d8cfe19f40c3800d022b00240648d150012030c6e840a18cfa19fc6cc8dbf2456359a005c0a1088647e400480c9014a19fc33e81870196002c0068d8e8143002406580c30192061c33e867f1b3236fc6b3800d85ca25dc02c8009830e0454004800d026634c466e80a1143245f2099c00d001210bc8c2400d830e19f433f800d24560024099867d216e4692099c009026609b48cc41338012015c09982b11656370a099c115030e1a2431686230d0a06241a9813309760b4a0c4c1890cfe19f40c3800d05ca1c7c6b481e112ed0626004871f233a078400682e50cfe061c33e897682670c5c8e6400d8012003464740a1a29e369a006c009001a465421b91fb1b05003621781c8801736646b9826903f9002608a81870a16002400586fb0cfa2732005c00904de093c052867f0666142c0058249001a3574157806f1aca0b1c67180e302ce1c92006c50b0016092405280090cfe09bc19982af049e01bc02881e122061c243c186d7015205ac6a085e48017142c127800904de36e4052867f06660abc197833500a235fc03c8883222a083c6b2821102fe078412590b28013142c1278115030e01bc028867d19be06248f791d101521b443e786e90e261d840048133245a36fc69890b71b7a328c2d883ef07da002c00683ff026207ec0a68211042a324c06980a0826706248f78d77031247bc6bc8cdf0a1604548e881870d121a1409986d5862e0d4c8e64133a3de01bc15782c1231900261278cdf00de01442858115031247bc8e880a90da21f3c38986e90f02002436a8dbe801309b4127818700de19f433f82e5108604d4099800901c205340fc8211042a084c6ae8cbd192e352490f80490162026a3c0d1ef1afe1b56221921e8313337c03780510f5213b405486d50f561e040c38b4103122cca5a0c50b030e286633e81e113991ea666f811500de11343d49215168228646dd8d5e943301bc02880a90da21f3c38986e9089a142c08a81870cfa19fc1728843026a04cc004814d03f2084410a82131a3a28625a0c24f19be01bc08a87a9242a11346dd8d648f5311343d481c91af11ea63d48cdf089a142c12681c9232a355c6c0839d00de014405486d10f9e1d842268115030e17942f080af189211ac0069116943332348b48d348f53142c127867f1aca35fc6df825700f209a4107820b02d205fc1088dc68a17093c08a8187014a19f46cc850b0f52369c66e8d5b143210fc5a08d730b6227240f28da3077a01745e44b4184ce07f23d4c50b049e04546cc85d3088648fa285c11500de01446c781690e3e369c12d80a90daa1eac3c08d8f02d2061c6ce850b1b3d1c7e12781151b32110c0c3867d0cfe072438f424f830e19f431686230cfe093c217843508621ea46eb8b41230a42dc25d8dbd1ac247ec1698ce11a7b0b941598ad6943319f48a0424f943234c42f9824e8df707848bf424f822a286437d8cdd1a62093c037812b00a2356c69e80a902d6363425d8d9e9a7b0294028867f0da21b4c3e787bd0ec21c146a68d7300f2099c10783331a7a05fc15781dd0385353633e90b71b2a061c03785b107de0fb44e4835b03ca115c6c98da3076e2f2237dca191a9a1bea6e3c06f00a202a436987bd0e0a061c0f090ff03860abc18b46fb822a28646c78da71b3a1bec6cf4d9d897612b46ce46fb82d201bc028825b0df5286650c8dc1889a461250cca1919cf113490f4a199432337e0b4816719ce12ec66f4a199b82113408a806f1432357c0e4824b1b7635e250cc06f00a2370412680a90da21f3c3b087130dd21b3c3e686bd089a04540c3867d0bc2371c1728a19026a002c004845718920fa48bd4dc79b8211342f085e504d236042b283ab1b0d370608a806f1b1e05a422681c9243e35cc6ad91c71b77061468e4d8180de355c0f091a91b8135362f98d309433061c0378051026a0004004805f04ee) (ReplayFast.packedGroup 6 0x12ec66841b9801a029c0a580af0d12057c1638d2b241605968a4910e829701e434486870cfe1d94105407f801a045413880a3058e01fc03a80cf089602fa03fcd0d001a471c03f4115801a0454134919b0d0e1a2403c82690cfe082c107818d048a0b1c067844d017d045608a8d24819b033421980a8822b343400691c700fe029e05082c680ff01540b4806f0d121a1c33f82411a1e0b940c28d1500fe321c10a80c5142a07e41f286a48147003416380a10d121a1c1208d0f05ca3454876807f8cfa19fc5088215190d00366758d1b1a4a0ac400680b9016618a4311867f0146083c011807f02960b1a03fc67f001a02e405980a3041e008c00f8015041608446a291eb0c460ac403781650176186c31486850d0e18ac03f842904da15d41cd83c3077219ac24f80a70d12057c90485ec814f378464f8deb08062faa051c00d0c5a188c05182d3056202b408a81b9077e029c316862305a60454344867f02be343c1728d310b622374127d1c9221d06e608a80ad049e00ec12a8d0f05ca485c31486230aea1a1c33f8d6f19d237ac1598add037210942c183b915a5052e13685750795028e006817b056202e4059867f058e052c0518d0e858f000c62d42b19aa60032127c6870852343c17281b919a20acc68641b98cfa19fc56f8ad707c62b520c3c2e5216104560018c6505ca0452006c00d000606e462b414b830e083a006c00d000606e463640a58cfe01e412e80a5041d0036037814b0cfe003403c825d041608446a291eb02d207240dc824e84db035400a8255878a0192127c00300fe31c20e4c0d9087e02fa0dcc00d00f219fc12e820f002a035405f839300c901fe0018c810872318c02a807e8313036489f418781aa02920a5c00d089a09742f240a5802a018203fc00318c631d462f8c4f04ae00cc20180c700b747dc045400d801a337c675400da25202940068ceb1a1e346c316862305a619fc172805b1ac233841598ae280b718b431182d300b60b9408a80d500fe3434159922719d101fe172867d0cfe20bc4188ad715be0f941f785b107ce038c6b781850cea045c36f86dd0f561ef435587170dd6003c0fc812f004e01fc108814d0136327a08ac0030cfe318c62a90e11901029e01d8064801b33ac00680a50cfa1a14053844d19320034131862d0c460b4c33e8687022a035405f80750852052c6de92291b7e349c649414b8cfa19fc17288311086212c420913d07c60acc6b041158c5a188c16980030cfa19fc6318c5518da420469e40a7801a098c316862305a6000c33e868718ca35e46be8d5719ae0354159844d017e01d441e883708520f8c41940a59a1e062468d8ceb014a489c69240a58976095491640a385ca19fc69b8de709de48b2050c03b223d016e02d825304a2357a02dc0a11af1002e2778db48013098c14540038cfe02940018187014609ac19982c70012002c8b880a7088e016a005c0090146002c00140098006028c052867f04d60ccc15e832f0d121a141ab81150006028c052826b23de016c00480a7089e34c208ac0030146029433f826b06660b1c8f78187228604542ad40a38cfa42dc00180a50cfa19fc05180770296007c8a880a3037234c4004c0091a5e35ec68741b9800609bc8cf80a7a202061c668816f1a55028e0dc81870146029c0018009014a014433f8cef19ea07840e48079222a099c1078211065e0ccc0bf91328393000c6e0855a8017002c66e4187a2ea061c00181c9014a19fc1358333057a002467c41c9800618b431181c9056244041fd81fda3ce48141a182ce8393000c052867d0c5a188c33f81c9048e0cbc19981fd00ee44040a582cf003e0d0c10784f11a1d07f633f8003014a091c197800919de092c8d68cf48393061c0dc8003001233d467e8cef039210bc21c923e839307840048cfd00e6000c05280510cfe02a48c886d30ab633cc3de826f0e0a45b419941b980060024052862d0c4619fc130832f06660d0c8d982ce80070024001824e822b113c90f400b8892487a001c67d216e002c00191ef0ab619f433f8077014a052c074910104da002c00191ef0ab619f433f8077014a052c0749101001234bc8f7811480070ac488083fd056219f433f8077014a052c074910104da002c27681b905624404316862305a6142c00184391a61000e8d0867d0cfe01dc052814b01d20fec88083ed039207f4039805101521b4c3de87050d9e1f343628211001234bc0f090ff0baa0c5c88581c707c6000c0c082b30116334c1178c828a171bec37442b1801233aa08ac3ef022a16c415843ef87de33a20c3c0a52115002e226921f089a06e4005910107fa06e4226800b00ee4404052867d0cfe052c07481fd089a1784226867d014a06e4005807722020fec33f814b01d2179413480dd238e01442ac850b03c2061c8a98071030a1c2462487830dc21b5467082b3022d1b56316862305a606e40048d2f0d121a141f286d48a1706e40e4ccd9023e32ba005d1c7001233f4677800b097612b466681231a01002e00481c919e606140398cf50192002c6818c8b1a390ff60b68cd087f7032468a41fd99aa047c65441b98012029433e867f037233ec8da807703f906e60c480a50cfa1a1c28586d723de097c02d81b90ab6114403d83fb07fa2d5c83646d78cfa42dc0c484ed0a16029436b805b04ba)) (q (ReplayFast.packedGroup 6 0x45612981148ebb18fc84847558c7e42b23a9c04921691d2633f90be8e8701b43a1474784a2459202fc00321010146028805e8b6f19dc2db45b58cee16d22d9c6770b6513ce33c84f28aa718e42a945558c7215520e1c0550385022e036808a83f701c40fd413180de04c2043c06d010d0fae03983ea838b01540e241c780aa071a08bc053022d0fa603983e8811301b4044474588b24162155c63d05550aa631e82a8855b18f415644958c76125224cc63b0931125e31d8496892718ec24942a78c7a0a9a0ffc07103fd196e31b865a85cf19ec17344f78cf213da27ac67909e90bae33d82ea85d319ec174465f8c6e197a248c63b0921155e31c85568a9f18e42a745518c72154212bc63f04ad1d063e287928dbb1f5436e46f38faa1bca39fc7cd23f91cf63aa87528e631d5439e471f8eaa1cc238ec7550e391c3e3aa870e8df31d5437c46e78eaa1b9a38dc78b0f111c663c5877e8e271e2c3ba47118f161daa384c78b0ebd1bde3c586f68e0b1ecc3d246ff8f661e7237ec7b30ed11bee3d9875c8ddb1ecc3ca46a38fbe1a8a375c7df0f3d1ba63ef879a801f1f3c00746e18f9e1bf2341c7dd0d051b7e3ed86828dbb1f4c34146d78fb21a0a36ac7d70d0518663dd86188d471edc30c400f8d46003a189c2e502d2094c189450980aa1422369c63d234d1b4632690da88f301e423c420780f2081a339c63f0ce51b3e31f908c8d83012485d43f780f60fda04fc075013d0fe603d83f8841f01e4107420980f20822105c07904150bde33f82f68cd718fc33544a18c82128227ec67d09f913fe33e84fe8a0319f428044fb8cfa13ea04ec0750139026e03a809a894f190425344a38c82128a24fc641093d129632084a48cdb18fc33646718c7e19c2337c63f0cdd0bf633f82fc85f319fc17c42f58cfe0bd2355c07720c5051603b8144828701dc0a1414980ee0522281c67d0a05002e1ee800a87cb01e41f246a980064602353c00319011a960018c788ceb000c63b461b800631d22f6c00318e117960018c6e8ab7000c634450b80063192278c00318c513b60018c5e889f000c62a444d8006314a224c003189d0ff60018c5686ab000c63e40a981523e6a1a6c71103f502a67c280a91f0105b634f8696825f1cb4066c7b30e3502a6097816d1ef23d4c0c2805500e209340b482e503fe1c5438987bd0f9e1b0438286d101523b84073811d02f638a406481e122a615647d580cd1f4e12cc83e8fa91f3a00bc1d2805e81530934038818505ca07fc38987cf0da21c543de87050d821a9c0b4805501c238a406481e1005602a48a9800f00be10bc2ac8359073a0e6a097cf8502da3de40978f8084db173c11e425789be42420c3c055030e1c52097c0a1025e3d4a12ac0dd01ce04540fccea1029e3b82097c185025e0854750412f849a3a840628001029e04bc01e8ee0800301c417281ff0e321e0c36681150002021a097c14d1d42053c5fa8ee0822b01c40b482e5022a04ba0b6cf9b02da3d747f790071e8201bc0b482e501c6015412b8185056607e20b6cf791f023cbc7a982b302da0614038824d05ca07fc38987cf0e7e43f419a824f85ae3e3a09ac06f0269029608b86e1014a0c620fec043021107e60ff86a90e2904d609a8115822a07fa0d6c2570a3610bc33a41658a36120c2804115a3b21bb2052c7830e8901fe1aa868f0699002e006862d0c46002c88081fc80171a240058d4502be01fc0fc8cea80ff003405290fb04c219fc19980bb0016179405983e5002a0b1c1278d310cfa059403f400b814a06b40058165001a470433e8b01079600ec87d89c9022a093c61181bf1a19093e314862304aa15d20b2cceb001a098433f80a502c9002e0d68ceb001a098433f80a506664704344867d02be0b1c005824f1225002e006867f066605f40054115801a098433f8115066506b6052800d2382098433f8333017643d46bb4165866605f48e0800a814b09b406a80a504da02840b281ac83f319f46159089025a24a20d6c68902be03548a491ce82cb188c31681ad059e12ec675800d04da09841fe868902be035433e81f909de05943f841f9816e17940fc43fd801a09b406a86230c5a06b4167817904c202fc68785b1089a34c21fdc7470ecd09b61e581ad801a19fc130834323ae0cba0c3c7bd0dfe1c140d685790389003600682c707f609b43448061223e02b40c343fb81d2472487243ef8486034414541f983f2360a1f6c02107190f9633f91388797000c635426d807a01dc344867d0cfe474a0c3c163224d045605d91f8801b33ac00691ef00061a24343826d079631b46de8d8f1af2339c69885b1022a035c0c38065007a00fc01d9159047a45bc88788a8830f34c46c7800318da0f5c0c34115879600341368ce702290f2e692800d0796452c17292171a610f2e673800c84db003413682c6862f035488842b18d4a07fa136c6890372035412f91ef0d0e0a248888242837300fc85e400d99d6003468d41878be2371208acd311b1e17cc6df40a3807e019203fc5d5184d0036692807f017202cc00681150c5a188c33f80a302f60b4c0c3820b029608bc6868d1519a2342415981db12dd061e316862305a619fc6868d0f1a6233441598186814706e405141f98b62379a03fcd25001a045403f8d150372029c8e38d0d1a62486464380c50cea) (q (ReplayFast.packedGroup 6 0x1092129c047013908fe2f4922f06be10b20ffc6d90d8907f601d809c83f7145c24184fa83f305cc0778142835b173c215417984c20a220acc17302390306241850d09f5016606380350812022a004c143224a03dc27d40019f0200047bc8009018205e402c80cb01863e9c7508f8f1a423d4c0018251030a06b402187a903f23cbc8ff80e71f360b940ff8715231e07f42848159055e1a5c08e834b062907e60fc87df1f3507e6128818505ca0acc3b541ad8e863b84092878882f33d4c0048f79000205e48d58e2882f306147148f8f01820c5c0fc87830fb504561ea8068801300247a940a5815a0a22004c1fb1ef2000408a882f00023de40fd811502f2002405c80a481bb036414440a58f6a09440c28f9b05ca07fc38b92131f3603642ee4055805a0142004c0a50f6a0364128818500aa3e6c7d5825301ba10ec00440a59f360b941288055014a3cba0bcc7b500023de40fd811502f205ec12a4179897605e2004c0091f5d05e63da8f9b030a09441728f2f01c6048c09a8fa909d614ac0d64115847e04540bc82d10f6e0984128818500aa01c41898f8f236e0d0c3ea4179847e04540bc82d1a3fe3e3a11fc11504a2061402a80710f6a08fc05c80ad05a205ec18c9039207610cc8db92030f750c660c280550626094a168c7b504ab09547cd42858ad615bc31a4255830a094417281ff0e2a44bc1428f2e847f08fc073811d055e0c647cd423f8f6a09440c280551f360b941298179047e029607182b3014a3eaa0bccf2f024612b47d4411584a206143a18f8f022a09540bc818500aa0b4418ac0b90fb10b463da8f9b04a610bc06c87431dc204941688fa91d4212bc03a8fab017e10ec1318fae84ab01540c28251022a3e3c3a1877f0e861ed47cd825304aa05ec189cfa708663eaa12ac42f1dc20b447d38ea1086a01d40688faf04c602fa08acf8f06860cd43da8f9b05ca07fc38b92130629037619a82e504a607fc217871724260c4c157811d0032004c06e8255022a03440a680bf0502026a3a1cf2f023e3b82366c5450c690a1607182b3022d08fe7a384331e9107ee71480011ef246ac7a981b904a206140fd80a103f21d0a0fdc1b901aa0c5c0fc87cd108209841a18285042207ec90186cd047d1d0e75e87431fad210676187431fb91f3608a87cd01c21d0c745483386d20ac61b3863484a701c412982e5056120be7c787df84c20d0c3ec47dd88f6127a3d4c2350f511f6e77080e1022a3e6a3b5c76b03fd05e61308179057e0cc23ecc0d905151f5e1db839a8fab480c0fd8211050d1f4e00f81088f9f0d2434b47cd9d520b4477b47c5846606c23dec17b02391eee91281fa8f6f059c797478b865e0cc4181878a877f0efc03247b582d23e6a3cfc3310f170a6c8574783868609841454781863e02fa0c4c26102fa0622137c17d04dd1d1e26b847b21b909be137908e800300047c24743842e1e0a383c02901861e02360c29305cd1ace1e8806680033d4c0008f808bb712741c54239887e11a211bc239046e1a5a1a2c34505c10d361a28696849f45e43e8418780460e22054c26f0bcd00067bc8185049200040ed81e103c602a47508e291eda3eb410a80c5007e07ec90186cd047e1d4c033814d07a2021c01a8f9c815307843cf40019ef20614124807100020c2c12780c90152347c6918ea1042a07ec1a692030d9a1acc3a140a9849e3de4000878b1dc23e3c8ff80a91e5e034c0b380e302463e9c7d487070bf6472c7d640a980023de4127878b1dc247fc797816701c6048c7d485db017605f47d587070086348406480030002061c0ac8747013e02a47d384210d821a5a054cd210192000c0c28055049201c421991b722ae480c8c181fb04263db4360869701523e7401783a300a11d1e0c28055049201c4108809903f6458c8f984331f4e0eec2354707855e1c1c28445dba3fe3cbc03a80c90bb6084410981b11ed91b061a2866705b5176e0b3818500aa0924038874703f6458c2ed91f2830f010c69080c900060614124807101361b041088f6d03f60d340168187066a477c7d6478b823e0494797878989663ea2360c78b0d8208e411b90af0f121a5a3d9c0ad06651eae3808508849f3de40c2824900e21e7c7508215018a093a3b5c76b0e291ea6210809e849f07ec1a68715066a463c0e182af049d1e960bc911a847f3a840fc8ee10062021a11dc23f0d2a08ea3cfc0a11c51176e21785db017e09bc7d7479d8b861b723cdc26f065d1e5684d85548f270d741c5478b8086042400f81b68f130d1419547838066060c3c0c08723aa07ea3bfc2bf05ad1da6341873d06710d861b183610c6902a602282390846027a000c0a9055e3de400090171eba401c18cc25305ca05a40c281ff0e2e484c18c42d1829e0b42000c0011f011d9e36f871b0a4100067a98f7901520abc0c2824b0ece1da438a918f0386076c7508f9b018a0854000814d03f21d4c7b6476983f61da410a8e968eeb1c4436f47078e0e429c08b476ba31e14223b4c1ff03f60b9410a8ec28ecf3e147c08f79014202a47cd876703c238a23b3c18504960abc284870322c607fc1728f528ecb195416542d181c20452164c2c90c4e0b4223bc0e3022d02960b880a4800f01cc003434d84920d32000c2530001016e036805a86ef11dc1bb4761a12a12f23afc3652149) (ReplayFast.packedGroup 6 0xdbc814408391ba33ea040c4dd195101ae3f18cab00f620640428d0504361fa441c87e7104e20d441d86370cf604b423a87d10ef21bac18984f5086e04b441d87e100ea01ac03c8077107a07dc1f38e931e4a093c040808302de185414c82970b6a003c2ec91f28fcf210c41b812d00f201dc7ad81f71079086e65587e31032341443287e70436171c42188290c6e19ec341871f1a4246c210dc637016a01d403c801b00ee04b414a867b1eb63a54793821b0d061cc417482b303a23d623f3c7e710ae18dc33d86830e3e217c3fa486590ce19ec323863719a61b743e084cb0cb9208e23085368c331c4c248421f821e058210cc7130c31021640c80851046087c10c485f834e1b4a42bc5cb0fe9087e28e86370cf6215c05b80ab00f601d42dc85cd1a1210ac6a08428843334143f188230c8e18dc33d807500f21fbc26187e70cba1f0439486dd0da6087c10c8eae90471fa41838822810b1f8c6a68085106a210c6a28836810b1f8c40c8d4d0c6e19ec04285cb10af1b743e09074810b191c31b867b00ea01dc2e386dd0f82197425f84cd10ca215c421847b10d64374096885f010a3a526a6c8190c6e19ec2618d4d0c8e19743e085c70db9353641d80ff1a19206640888190fc6210c40d8d051a931f946a2c12d199933563e087292361206640782950c6e2064265810105521cbc38f87130f96124c83a847519a935061bf846e9a7b0aa469bc71f0f961972672c075002201e400d8ce49a6b01d403c8cd9047534c6270849e9a5f1544695c6ed0e5921ce2c485810b2a21cc1ca88569a4f343c3ff4d25852203f41544d2385220aa2668c5cb108d208e33d86371076208c6688cbc9a43209442180fd1051347e39586d28fc71f8c16e4d198c6e346268ec53d0aa121b63f8886d03ee337e03c8cdf1a3a053c76b4d1d80ea01e474e4d1b816a02cc03d8333001934663868d0e9a2b135429b4d0f8b2e196a686c63709861d0e36f86d50e261d0a684c5cb10bd1f8e3f18d05860e33b2681c6790d0534061f185b299ff16342a84cfd82020aa46778cfb898a33ae23a849299a301d403b80fb02c11f8e3f1801900220424437c4d90f75210e03d807719d51f8e00c8011021202ac0308cab104a1f8c4188823106a0a4c154872f0e263b2467d807b00ee11cc23a8501106d209e0608836904b209407f80fd104d20963f381010fdd1f8e3f180190022042405a801b03a232ac40280ab0022018442147e38032004408480b5003607440558061195620943f188439daa37fc76482b303c23b741a18ed8904b0064008810901560184655886f104a1ffc14882a90e5e1ae43898cd100f63b24060884308ea33ee24981231bfd334642284c502523b9402e84df107d21be00c8011021202ac0308cab00ee32e44378ec919a2137c67d812d1d9d33ee403885300ba37fa668ccd1025a21a467cc4c51dc9334603b8dfd02463342437c0b500360744055801100c2137465580b5016601e403b833310de33e4766486f80ee33f41598cfb10dd33f670581231e3933ee0968ed099f33b2c1728ec699eb0f8c2db4cf3892633c61548cef8e3e1dda676c07500ee057a675c47d0a0133a6145823a99cf1b5c35b85fc849f19ec03c807705d633c41274ce5836a090a3d8c7b10dad338e36b8ce18dda153a66fc07900ee3d3a66ec0b501560a2a66cc011003606d2300c6d70d6e180266bc67b0db9335603d881b01822072669c5bb0b8e207a43ac5c30b7621d264bc71f192d334603b8f56999b01dc7a8483b8b9620ea665c46f085132f61499018997301ec03b8cb389061402657c69502bd32ae00c80b3023932a6326866e8eff1dfc36a4ca391ba124264fc6790db932663c886dd0c1a154264bc7cb0cb5324e0a78ea4991f09940c981d2991b097c8784c8b9372269c1b8899a833306640cd8634990f18d40cd90ae8faf0d743eb4c859f42147c7d14c8384ba0a22640c5c3160131f61b9909c98f311d427a4c778b12155c63ad0690cb531c624284b906d218d2637c391004931b629e855498d7314c05f8077215d31a6386906098cb09e483b4c638d6e1f1a62fc6990c9a137416b866e810f08540434c5b8092043a043c08723aa478a62bd1e9010d315638d86de98a701e413380be989f09841984c4b809a06d2624c5410ca618d250cc44514310a3611a80d1013d0a1e14680af050d308e860874c97d70c6c14d82f496af02640b14b419682256c2c68ac29683165c2c48954966709841994b2b86ae06260c48536960314ec2a84adf8d361a5a089c0e902850436089801302192b7623e90dc95af099c1984ad58a1e0fe2569c47d093d28661b2839a9423168c335438f855618542aa4385870a005c1c749778dae1adc301491385221c7c15348dd8e261b7a454c50d0a65220e23e84a0909718542a748418ede1e442a78613092120be23d84d509411f6e23e84a48fab195416647cd8dae1c142db47bb88f612823dbc50509f91ed637b86de8f1304fc27e47838ef61dfe37284928ed7099c19747438f86124c304865c8e2f041c252471588fa13ea36cc13f0bbb120c27e456f86021a5a2b5c4d50a6514ae38286d68a131a0c302865c88771f44149917905d510d63868658885f0a4c17543198f861e8a18bc70d0cb90c5629e85b6862711d427b42d184ce0bc48d142558d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9e2e187a69af716f46dd4033806635ea409c5bd1025209e3208826832b06546e848bf886222fa636c5bd18d91f962dd87e4990315e4640415981de05623d4c0d30f5101be037867d00e6453270bc67d0cfe05240109125017648bc0ba800c9b2b158c6ca40818d32020268dc67f1a3537f62f483f908fa0d7c2524ded827e13fa6f5c4d70fb937863468de09bcf0bc41a94225834e08926f0c4e10a5d33fe09f8da28a5718f429547a7834a33fa111c7a70e3a088a6edc57f0346172c5804dd784be075a6eac7910e15374e073801300421eec1c54dd1857607526e7c18b03a9371e2e1854e86330c6432e4dc58c06318c32f4dc382fa146a6e0c049022136fe3b784929b7b40bc81b85b1201d36ee1ba8c6c9b7316ec2e285c317d9324e6498f569b4f162c6d34bf38b8632042a8853d17e536d62c585830b2a30e25ebcbd70b02165c4d04bd7934616145eb4daf9b4e2f4c2cb899e9b4f16642ca89dc93330dd41b98998807700ec1eb90ea83fb033c0fe4da388fa13f26cfc1770225367631a83611b33150c01248bf86b610041f44479832611e2453c0ef0ff1178e2f188bf1146069445348bf8342068c45f45e3910e226c0d388888bc3178405e85e29b2b189430e86290c5e436412f81d290bf035442f4d938b92153a41ac6450a7620d432d4d8f88ea12426c6c7850a51362607d882e98ab31542944d87867a14a46c1c71b0ea136068e2865e9aff09e419e4d7d88f61292128c24b04a239226bdc21d011535e63e3865e8f9f0d2c3e741c38302070a6bbc303028935d638f82ac9ae7196c86882a89adf1a742994d698b96069c15687219a56155a370c25122c117b6370872087c30f84285400b801617b26b3ce6f080e37e26b2c13f05360bda69bcd372361358630582a89abf14f42de855090db21b47234d5d8a76153a6adc7290559355e29e88350cbd354e17782a49a9b173c04c842c9a931f046a2c729054d335666a865e9a8337fc6f6814f1c2d349e0d385cb0aad1fa62e587e89a43193c16a82b29a3f19343364d098202126267bc4910b86237266fc7290e96336e13e833c99a7076c0ee8e5499a33204666cd2b054d2fae34d8ca890ef3b6c08f8f2a90db076c72b486b86122d5a434c7290551219e17f835290cb07b4700486399de46c2430c1e103ba3f2a42fc3d900d1217631786330339216e07a80eb02b9216618082f690af127c08747638082441a3acc7590ec52156850839a87ef0d7c1fb4853a1b20742428c3030d2d021e124808688ef059c23b484d890a0dac31a484b802a0422424c157022507ee1f981fa908f136c832852e908b0c240af816301d2438a41fc6d70e0a16ca41ec7050ef920ee09582e890730bfc5f54837906e03f40808908906f22fc07f8aa4906b1f043c8854e906319fc17f86969053191432c482788f6195431a47f38b921fca40dc69d2155206601e8066892b193c508438f86e60e3c24a86130c2e155469582a8871f1dcc3bb86ed0e3e0e3a40bc6150555204e1b9880d8a7a153a3ffc6090c1633ca3fbc483143213ea3f9c3710b1e153a3f8c5890fe21bb42a886070c2a196c86882aa8fe31cb43e382ab0c16196a3f7c68d06a51fae2e181a505561cb439786ed0e26154430984928fcf1eb43014775a1821d0442582a88e8b1dd43a247e58baa14fc2d947e18612173c04c824087db004c1f647af8c7a347a3b3c7410f5d149634d825689e720342c68876870f192c159c69b0cd90a66061802900b5061636a8135a1820a9a035c6dd0c1e124a000c00100d621343f188310c8e32ac14c830b1a4e191c31b881319a201e403b87c10f7e1ccc36e86790c2219dc6ba8cdb19ee0adc128818502ce038c09a429980021f8c4188813195602d4055801b0ffe09dc0e882891e7e3fb41599010852f141429241b38c6e133418b406b800220c43f1869b053201ac326866d052e21244238813016a02ac008801b0ffe0a240d98277034606fc7dd4297908a204c05b80b50156004400d859d0ffe20fc144846f108e06cc13b81a308b63f32035c69b0fc60202000c7e300021a74040806b1109000603580011109021610e8eae80031f8c05b80ab00ea0074008869b00021f843268ca919720f9c33684bf052e11a41c3808510c62154434885d08ea0dbc2488ebb0eda1de42798403205102163f1869b07ce00043b387e1003a0044654864d0cda0a5c1c380b7015611a425f8cb9060e18fc33d8d1b0fd61f9c04288171a121f9442d47e790a61f9c3f2c4750fc91fae42888590fce115429087851b5e1b723f4c1a30aad1f9e2dc86968fcb18ec03a80770dbe1c4c0ad80fb09251f8634d86d08ecf1f8c34d86d100021a6c33d87e30fc21fcc65483e7097e1fbc31d87e510ae1d9c22d87ea8fc31f8c34d80b7015600640088cb907ce042c666812d10d2218442980ff08de116c771400199721a6c3f1801d003200443f087e700021fc436883e710c2042c429838b10d603fc1b98ede80030a6403d807700f200042778ccc8fcf1a6c3f386d11a9207dc00c80110216337c3fb47e78d360064008881b0da2042c43647e1860e1a6c3f180b5016602ac1998289069d0f9e26f8ca8853302d400d81d0852f01ec03a829707a60f342134297816e02ac03d8075003a00441c5846f084d093e152863484373154291408588aa) (ReplayFast.packedGroup 6 0x492633b86dc8dff1f1c37f855c99f7040467d524785224062922c18d2411490e265913ca483474c5864a5b98d2296a91fc67723a541be8378c78983719e433b8c1aa3b319dc8ec523d8a121c7c15386110c160c5a91dc611054d48e660384cd178548d62688c06856f0a4432382b6a463043c90d51e78166479a916c27912ed332e03a807b015602dc665522b80ee485a0cec19d040a02fa914c0770036466a913c063085148963238645162d20ae4159212a43f116422d8a86a43b19e433b8ab2a17b18dc85e521b86060572886c2f506a6097488652198c6e36ea90bc2f705f201e4906521580ee01e417c52138606483401292118276466a906c2a10546009280cc63d2031482e33c8677185114263e58508a0eb41d4215520984ba0822902c7d10ef2419a901d1c71a7947f61af83f8a3f7165432f51f981f63b2a8fbc4cf18a947ce74984f4a3e316ec2e38a38a39f16ec8e745cd8b7617328f6c4bf094d47ae0d082a6a34b11ec8d251e7817205f486351e38c7a47428efc1a51281476633c8c2aa3af03ec0ae51d5834243aa8e9c647214d452e33c914aa3a31b743a5833ca39f171c52851cd8cfe00941508d9ca3970d7c84151c78c8e2c628e2c4a5093e03ec25f8ecb9d9618143088d3c9a8b41ac3e086151a8931de0d385890b8e31dc69391b78c1633327a3cf470cbd244e0d38912a36b03ec3dd51b3834a0ab28d6ca530b9630fa8d4c63d0dea1be486086830c220aa28c8c67f232146260d39188a34f069c0d2893aa34b136424f51a3834e45828d0c6530a8618d28cfc1a7034a250a8cec05d0251466e85782f704ce0822765c6371d95466631b8316930b163c4c25195834e24e221ac6370869464e25f87dca3230a6c413518d8522462636a90c10e820aac8b58554a30f068c4ae51858b2222828c1c47d093e220c8c0c35f22ff012c1c4517d81f6348a765d0a70daa182c765517ba14e1914492517586da03ec8b751718342273a8b7d10b18d945b60d18952a2d70db407d84a49a5f34bc15651698536459619282f4a2c7013402484a4a2c318f4489515d8c7a303c89c8a36a2b30bfc05f8209063e0bd235ac6b50cb531d62de8c751019455e0d38a0ca2ab203430cc6190f2d24ce0d381a51265454e1ba8f2ea2a3426c4064d0d82063432248c4c106e61242428c67f10a1453e0d2838ea29b170436f514b88ea328a8a0c375108144fe0d1906aa27b04047ce5139834e423a3cfc1450f3e0be289ac1a1137144ce0fa831499e333c424c50bfa17e1e5a894c29b10720c6c32782d508f20b2a893c1a51289103e33b840ea23f0c9c62951178c9e0b541655113852219243515111834a24da887c1a3129d442e69582aca20f16444e051038536440632982cea1ff1cf48ee50fd87423ba2651c63b1945087e047821e9d5f040c1568eaf0e5e0db437b842d00fa055287ac7770dce04a22a5c2ad0552185c30584970a96196a878cccd0aa942c632290b0a1db069c875c291054d1c462478c6c881f0dd42df863b0dbe1b5474587110e82103c10b8d7a9aeb35d43414bed85fe2b7a524c1a70559244e489868294530bfc14d831b05ed17362e685cb0b9228a22e6ca490b9a2fb2870c4c302063e7286dcd2b055543462618f9d8ffe3e72864c0d3013942fe3898498a17b19dc54f8a610b7e31a285ad0d10cb142ce09585dca16315ec32d50ad8e5e1c7c38986830c1e125a41ac5c9106942ae7498496a14f18f418b48dd91ba1262852c67f0536312284cc365088a0fe23cfc1450f3d425614d832705e94246379874aa11f19dc29e85bd211b426c2a8483f8cee14f42de883ea117194431a456f8cfe15ba844c43d08dd420603d905f093e12841af9077820a009283ad22f087a10b238bc3830e2d41b61828adea0c718dc31c8ac2a0c3116c294505984ba083a81dc26702ea0cba81cc12b085d40be2618f798b863de280bc021002e043a414c8291591404614882aaa00f04041544fef8c7e1a6434b4fdd890a00927ebd1ed0cb90c562de83149f5f04dc0af4cbd8cf618f42e18cbc9f5b19ec7d5c63d19793e8e24b87e58e261e5a18cc64506321f92077c17301de05127cec65d1f371f0474ac7290ede3a527c2c61709253e0625f8cf29a93352432f4f798b1236ea7b6c7c10cbd358636e86d50f8243046b0865a9ebb21349174f5b8a7615e42e18ce29eb3432424b4f5391ba125a7a7c45b18a93c6e78d85f31e2d3d2686082ac9e8f356c3e04f41804a0a8c79fc4870c693cbe23a831321921242793c8410f8103e608c848701f13c96611833c9dff3c2477f81db1de132166428ee49e3b005c0da4ef78b1241aa773c28304893b865f2835295bf18fc56f44718a5211c432f4edd885e42643694ed18baa3042766c5290bf20cf2750c5bb1d413b2e86082a89d8f18dc31d8aaa8f9b19dc3e64ec384fa25da75ec7c10cb13aee38f91b09d5f126467782ac9d5318e474548138b16204a750c45b12ed3a760c98265041d3a5e8d88b2c9d1719dc2de8e8a9d2b124c749c617055110ee33d843a9d1714f43e64c3d8b8630f26ddc70d0cbd321625f8dbb0a3e32142478ee69b7736ec7cf4e478c8e2982714c6470c860b4c5304a718cf619dc5384dd1a0c229826ddc48f1dc52b062e185bb158133462bc8cd0906b15ec41a4087818a021a3f8c5c30fe1)) (q (ReplayFast.packedGroup 6 0xa9c07d86150aaa12923a4c19d0c8204d490886390cfe1d2423d819b156a482c51d8c29034e435c58188390caa272c0cc8c250f76135c5e58593211d309651d81a70c820c0c914867f01f6041c15692130e5a31243768c24a1af14f423d863923192e7e24f836d22dd1d263a4819d0c8204d4181847b0caa321c09f8c2c8e93067409a83030e922e7c817ccff027e3a2e28c8ad6973f449c55a4749826a11e617081b11ed111ce26b87ba8107067431b8479173e11cc8ec87491856020c566474989863a2c3a48bb315753a2e26186370b1244e48c38aba88e711cc0cdc3032452066a5cfc5bd235911e623c819c9493164489f4473833a18dc23991d9205e11e23a4c591128911e631b8a37182a2ab4883913888e7067431b8479098611cc52991ad22da2b32239c19d08f2130c181813f215e07d431b86770b7a1b5474586e507ba140423991d688f30c0c09f90af03ea2e3c51b8c15173e2ab40d39194833b04d46208135186a04d45248a54833704fc8578749233611e4181813f215e066c01182f7063e1b6424185170a02067486b83f89493292409a9211051e18e42909277159d29265248135242248c431c8521159e020c61650ed959e43b458d5289827e0c0c1519264a46304fc91852118b9616f45284a49826a305a388c6390b96069c5248711247946562c4928920ad296e2e5863914b645b60d3923c94b7487452d51618f4e250a6bcc6ed1af145762e586390dba1f4484787ad0dd617fc109928e95772aec32f4c259bb63092894cc6d18cb123c1564b9f8b9616f45194abba0d23472438ccef092d061692c8726826b061409a8c30830b04d431c915d1482172c55d81a7173e44a4585829110e2319460d818498cb19fc09f86d90a2e146484c816490e304d48ae8abb173e44a45858a41034e172c4388c1b052218e40c24871973e44a409a915d1576290409f90d706062c2c14881a70b9621c436c81fb0a3202fc153831d0e5a0be406681f5044209dc4e94b9fa51604d48ae8b9f14822aec1818c1b034e172c31c86d722c203345858c6520ad457609a916d13ee14f42de86770c7245728b6c135232a069c8b651958c72423c2c689d6a2bb1b5c37687a71275401e181801f2421025604a8162881f1d046404135826a103c61f441b81f64062207c135081e44a434d863f0cee457420d8ac50c7a1b543728c2116260a4467d9019181e28b607d886e883718fc207869b22ba19dc09a864d060604fc2418c871062140414790990836058407d90191589244e1489006826b46548ec8639081e44a494a8135235a294c4898b18826b1a6c2de8a2d0b7a18e436a90c10dca4a5c94c8291026a4a6e0d38bb2a53333ec57f5297947a300c0d3924ca52b18e434d8acd14022adc2de8a2d155a257426281a32296423c1b9857704ae2a528cac40f0d3618fc181813f090620c428090990836057a8aec5b910a1449e0d291948fd716343f547098b26017438487e89aff34ac3d34d7b8b3a095a5d9d1271401103e94591d91afe103c5d585cd252d28b6326863909b24694335836d0aee4542207cd7f25162ecc94a86390b9a47642078a2d14a60f8c3a2836d06ea469451b440f8c7217348ec8279081e2fec22c89770b1a27a2207c63923b2173436b86ed0a7a103c0d387a718da0db44d98d7b234a4572207c63923b22a7c1f18745081e0db48d28aaca52b4a2c6bf8bb30b9a4a525d9c5cd0c7247645c18a1f17322ecc1f18745081e0db48d28b8e9aff4a2c8ec92911afe2eac94bca4d158a478e13c91e2a2eb13648d291750f754a4e94891d0a4fb13140808f858daa40643728f8498cb07d414d82f506163192041c101010549ee26f86708c030f7413c86390d061c74113807d20ae1b5c3768c6d0b620db493e8600a2bb2ab460a915d0b1a27026bfd2930c724a4494591d9252a35fc50086d50dca49ec513874719f628da6bfd28b25224a4c31c91d91afd4a5631c91d9147a35fe36e874b1afd4a4e31c8a1f17662a1489c858d132d4a462dd91ac8aab0db42aa413384fa116c099528f8a7a16d2944d2891a394a362ea8ac8a51718fc181813f2516193436c84830a2e140464383f90546005c1af815d234a043a945c13f0c7e0c0c3268cb9090614041fa8c87241a02540af4c878cfe321c8cd51518cee4542944c71d0f314a1e38b837d24194a166958d1c947319e433b8a38a5070a44940c1a724ff333468e41338266180a3b3c7670c05307e33c8677183d266e2c5858d133549f62288426a4f7116c8fb4c238672308c15446e38e521b8a2aec53f0c9217540df855ca4630c0c918919aa4f3125c3f2880ca4ef069c0c250f19472069c878440d87c6103293ac373229549ce5e48a3924e304040d3838ea4df0404923513390821d6c1d847098f2e1c241d84f2f87c60dd46c78f2f0ee604ac3829133215d49b631c9138a4d71f942ab5269897a499e225851aa4cb05740af92638086043a930c29119f9453633b914c88d302ec234525f89922a32873c3dd21cd43fe87f8682a4bb111c2f4525b84ee3712300c2790c0149663bc84f4a4af005492ac01f021d2ede22d8bb6a4a7011c0b051d7a3ae124a56bd0af15ae0bda928c2790bfd48c600a801f2461493e0809018a49b040415650c78662431a290c677188d01ae29087850ede01aa925c44707f1) (ReplayFast.packedGroup 6 0x4ac0d8846308421414034816301f61db43c192728edb2efc51989bd034e017471d470989ba1a6455489fd103a14dc4ac8a9108a21c221c7c0830d32189c26e866b0aee088c181867f1fde16e4151828f10fe207429b853302561084282816301f60e3c41e92810ed920f641e8a36871f2ab455b8475145e0e3a4cdc1a7222120f60d382a713364a121c7c83d13e1087e556928315fd066e31c80830336087c111838f241627d45fc8c2906ea363c37285cd0da927d60cd821f071e020c111830314110e3e0cd821f182d088e28686d8843f020c181867f0ba23fba0cdc08313ea484410f819b0446304c6148acb071e118493a8bd8871f29440d380830d3a484429b84db17b204041c74223843e066c9088083182e088c2308c2d08ea20f45ee422381061a740cd9211200e0c0c29a85370a0a136c932812b044628ec55a92711795088e23a84f50ef61b946c7837317b9087e29092110c72020c10f8c17044630a423a86d50fa2452c372877906e6124c5ec80fb09b6118490d847515eb04ac27a85050a612ace4ff86d70dda4582111cc1714b611d41114a5b843e30b2511c5310a6e144c346868b1eba10a24fad007060648a4041867f1fde1a6426e89f510fe14cc29b81370a26118c2108163021e00548ac831d14433b8417a49f581061a6432684dd0cd615dc33f830325223fbc10f91d9144627d4510845108c210840b180fb14b628944fe914f1281296e31c922d14b52886041869909ba14da4fac083036219fc18182870d32193426e866b0aee4a447f78ab308c2108420e853302be058c282812b01f62bd43b6c9f508ea1db24fac9f51442449c1c74af5945e2bd41b98bcc95eb3b147f04a2f88ea28ba559c5370105296e4c98b770e130dcc3844a4998be020a3b6d15509260dcc3b69259144128be8aa849306e61dcc3b686ed0ef2347427a81a71515288e04184dd141a2e2c5198279050e06c44de81a31f9d283604186990c9a13743358577146e18e48479139221d28266168f2f17f91e0e23a878309e91806181813723cd088e52a8bb50a42484431c8279044630b48a687130e32124c07d921b025613dc30081a7159d088e0418303027e0bdc85781f504ce1d242888ded02be0f7403e8223062920ae325882a90ff0c0c932483d86e6162c8aa482b8d32139c2ce866a903b1a6427388228e930c0c9148083027e1a8405f83f30a1e37b2388c373177115ee2bc85d522b91556231845d017d14263199286826b20f48334083810630c40418c3f026a020c28485c1149914262688637158a293491e81a113bd111e8e98b12833b0a4463491d2826b020c09a8c408107111c619844701060a8c150828f0c6606745068509097e128424f80fb020e0db42aa8c6d103a0094269837b144515560ce80830c66142425f84a1020e127c5068447054220ac269837b151914262848a49141914260418447141a0a6c52e864714b506762aa8509088e020c14d857b0a1206742238a2e8af716f433b8ab323462bd22aac19d088e020c14d89f714ba191c3a44509833a111c041829b0a1216f433b92408a1315ec0ce444781060a8c1508633026a306c7458447097e128424f810709a221fc01284cf06f62f62223c08318363a2c6668555088e0a6c14792910c72142438f82a7034e28e4504444785360a3c3198303027e1e2428084470e2203ec9014555999a3a2c60d80830c6604d49088a510a421552745c0830536306c6668e8b14a647642e591a31631333660d8acc98db069c86d8c6c9493020c14d828f149233345074a498b7a19dc524457b81060a6c2bd4e8ba512020a60dcc1b141933362de923e98d312fc20d84a09837134460d457b8b7a19dc31c857a983719dc4ce4a498c7249da520c28f20312836520819d01060a3c3198135141a2952520c135159d283629e85bd0cee18e48c44711894a058420c8dfc8107020c5228a4101062834388847b0336306c948855494831c4450680831492333460d8a410b9631a26ccc677240933360418ccd148935e62c784d318ea45ac69e4ccd8e2211ec2de86770aaa2832635d1b70aa131a623d85549577194431a85418a823662388c0831866067450680830e212ace2de86770c72069c36a90c10e8244a252dc5bd0cee18e418b47118b7a19dc31c8c07148a1b5486087410e212926320830308fa04fc643865514b51d263a48952843f087c52d4a2f899628ba51ec37d094928360418abc9413474c50649c78b9615523a4c53d0b7a2922041c74909a2020c33c8749133b18e47bc457b98d22982041c74909a2020c0cd8c2b138e020c948819b0e9214f48938a090b1e16442bd8395133928266bc8550938f020c948819b0e9227d455984d112a2068c2c88aba8af715ec4e340838606020c23d8a090caa1904643813f23b231ac8f88555147931ae181847b0caa1904643813f156d087e8038303027e120c36c82f72336140428c8517064a005401183f9043e31aa581cc492342484a52dc303027e3a2c36c4a098e92020c52d8b0323e2333451c8a090c8e13448534ccd960611ec2aa91c50c1a184433b836d21e130966668c6c94b7020c3a48a5b16070c0c8174a5b93ea134452d4749826a067458187488aab18e42aa4b038cf211ec908863916062b3a2aac1a70aaa1b52581c6d5233e15563a090c1055a))) (q (q (ReplayFast.packedGroup 6 0x18ec035471985260a4456c462181d2057a300c6692051118e046815e88bb122c27e43f1837e295a113c4c12085088e13e87b0843f0c743c04209833612fc10f87830412020c0cd84bf043e1a7429b929108c21e0c1f8822323b2089c22e84c7182911765128ae923462a42113c083097e1a7429986010a6e117423187831a0a0c0c113858f098e2ab42aa831d14420a3c9408a36844f020c25f869d0a66088c300853708c2117423187831a0a0c0c38c8a21051e1884428842102c603ec2c482272502289a3a4cbe505e91c6618e855487e3020c0cd84bf043e1a7429b929108c21e0c11183f123b21c646098a5115962f642c5881e8e33020c25f869d0a66088c30085050a6e11843c18d050c720c0c33f8fef0c9a1084335815f02c615dc09580fb0aaa0c741a982730e321d243b684c914651db60d38b8b0e5a1bb41ef8d2706e60e940f989bc8e9313245544719a3b22efc8378bc887e3020c0cd84bf043e1a7429982230a6e4a44300850508c21174231878306060fc438c8621182e2144616842108ea057c0b18bdd025603ec1b98f5909e91c6604182230606203c60b812b185a11d45ee84f50ef61d0440943f1810612fc34e85330446180429b846108ba118c3c18d05060619fc7f7864d084219ac0b1857701f6155418e835317ca0bd41478227107a4a042648a26844f2adc556847524f20dcc54a421f833612fc10f82270c820fc4181829b2452020c33f882f08f6195441381071411089e948819b043e1c641138a33097e0fc48ec863913fa1b548608941020246ca113c19b0e32089c60a8acd034e31dc24787f0844f020c0cd84bf043e0fc48ec92910caa1c6460a874906060a6c91486390cfe09e43b68acb034e1b5c0669057044e07d403e909514451db6948819b097e18e404186990cd615dc5064749897e18e45418bb1034e1a6433585770daa42748608c648e334a440cd87191492132c29e8589155a069c77b860b24fd1c6629e821f2522066c25f83f123b218e404187191566195425f86990cd615dc31c8bb3211d1c663b6819b043e4a4432a84bf07e2476414d8083156a296c5da83f123b218e4341873d0dbe1c6436b86ed08ea0a6c041830304f2204c43f8748956b12fc31c86990cd615dc89c8a85141b1b5c35b905d08a214da3b6ca0d182d1a860d38d2e87e30a6c0418303027e0fc435090af05ee117488f4749866e0c2c57a82f687e30c0c09f90af23362ad41028748847f10a411f83f12125087e0cd84bf01061db410f882915aa134c5134ad5833612fc3b6821f010620a456a84d317b52b5604184bf10522b540d3882f08f603ec5cf4ad589a62a5210fc76d0336087c524c4cb146d087e3b6819b2522087c2658c14843f132c2c4821e8edb4a445248a550a4218e43b6441388261a5a55ac0830606479c298482995ba306a40fc1a718f9203e17b8c53215d142632885748337020c181867f03361904284869d0d2e203c2e847218e420a9a408c58f15d5203e041819b0a1213543c1c67f01061904181869d0d2e14dc20e87dc8a13066c57e88290c662b5424f84a10f06195c14d82db0542041c0db8fd9034e14242e691f88a130a6c147863306fe14244088815103e191c6bc478383362bf4414863315aa127c32b829b09420b6c1508107036e3f6440785090b9a0db43208639060619fc2e886970f06162432f87c10f22153c3038ab4901f01e403a880f201a085c75f47f38a7a1fca55ad21d062d20a657e819b0c724a446348829156a47646dd482998d22bf40cd8ad510524a4458184a706da197c3e08791101a155c69391de9607066c083808315aa2c0c61483032452190433f847b0caa209c504c49f1412321c1b18545026e055c0cc8a23a2ca288a634c58915f930a657e858903362bf456a88292522197c61487c10e5246d45c54c298cbe1f043c8880d06da1f72414cad525222bf40cd8c29159a1eec29e8589200e0c0c91486410cfe041c23d8655093e0db46ce854f20d220a2614cacd15fa42f456a8afd0cae066c0418b031836162416d85a92065306e1bf846121ba11fc29b868d084a424c2984b8b85520ab41489156947707d451d4b77827e1402511c55514452ad6041830308fa04fc8cd802315692c0e0418303027e33fc17b90af0d4218042878c5295fb2bf456a819b188e020c417847b01f6127c567836d233e45ba57ec083060619fc7f785d10d322b540cd91a5083a14da56ac19b09aa020a55accff15aa140251dc3dd0b6d28be05780ad0661282618192290cfe2c0a4fac2e1059d021e7e38fe30b623faa01ac035010d25662c58a928f1314f42d942098536401c041869d060620e418d835304ba08248868711802a043c0b1419b8e22066c8ec899c8e23088c04147098cee30521c7c3750e21066e0cd838f24221884181867f0e12174434b8783182e30b48a5837517f91e0e041869d053618cc181813f0f121404288850f00f60fe40af90c7002e02bc04f47098106088c90592110536188431c83030cfe1c24616847522961b7c1b683730e261c6424980fb02ba058c09584f5062614141ee87830d1a109443fc46117b91e0e34b84210a691db6341871f21d91c269059211146a2aac8d18afc871f020c181867f1fde174404183030cfe3fbc2dc86990546088c26e838f0e1221fc40e85370a66) (ReplayFast.packedGroup 6 0x13ea8d3c301045609848578175017d2b1e2c88ac69bcf0c046f3824087e7173c1408f590aaa0fcc21451a386ea20328b8c3a323bd345e06580c91b2d341e49181a51141325e3238c9721d527de4a98ab9034627da667c5c304fa1d9a51fd1a722e228fa62cc1a5113d301630a82a695872b0c25f86930d1618fc09081252346132c2688d17199e34b462c82e105ba0afc1a981b901aa341c0348c0507ae14da8fcc1a313e530163208c05136e069455151e1827e28a28d1c12501f6468c34991f902c5468e8f091a2a3f3028462c51f1834a479e2e185570f321c7c91d909e882b1054069843d08d531ae2e58c6aa3c318fc265810101fe23028efcdcb009a46b28ebc259049636928e2c1812377092c0e251b7883e094a8dac5c3236714ec67151518b7a45428d6c6410f25211e2898846a34718fc3208aab01fa242a8cac90b02022302561d19509962b0a8cfc10311312b0e561863f232a04044ad4ac38b1a465431f859702022b0a8cdc63f13c5465631f8641232a16342cb8c0ca32b18fc32089b90b1226fa8c6c1f705d5177e1ca85a883df177c0f751898dd21c9a7f4c2731fd145be3209072a2db14046cf84fa98d7069c63546018c02410a8b2c8411d793fd610182fa830f00540c34fc3a2ae1eea563c1a518d5289633c86d490db289401247678ece155a3acc75910da38f23acc75903c207747e847599f86079c7fa45ed8d121a1c11e83e0868b199c1a243eb93f629bc0fb8ac6835703241248183005a084c0f3827f0bda06aa1bcc67d0d2d0d6e1ad83eb0eb20de28b0cad506be00328aec47b0f76127c0258bf4a2b320bc26a91578096127a687c6471a1d282e5058e9ea2ab030c028426984d2083a8a7c63b0db9453634c84e30cd530e62c491509417053c7a849e3941630e44ee857913c5452e0d081a31585318e63186029417165c2c4858113b127b64f68a5f0342282a4f6c1a5034627b261cc58d0b0a30e2161c1d703a60b0c86c513f803a0e2289cc679203144a684b91daa24f038c098511f860e057a88ec4eb028944563b68108a223385c1fe510f815a02ec235510d887a47f2884c69d1a29441e0a190d78026435a174c29505d143c65f2883905b943b60bb8142a1af00841c44783804600843c150c780c614da08ac0d70229430e01f81b4a0df035c1eb846f232e119c21e842a84cb1a6429b4193832609940e840f3a0de075c07980b9023942f601e8bf4a14f00f408743bf81b20efa850c2630d5e421284ec35f2495351686190d298d735143038c6a9a8b351432d41b7809a06da79fc6991e7d4256326927a86d718bc27e850106d6492a82fd05f093d3fa629e86ed0e0a3fa42a85093809a2c0a847c69909ce19aa39dc73b09e941be86c81d48ff701e403a823b0ff5418e03c8265017d41760648050a0af1414291502f834a33423a2c5c50e8940268618150a00f0c347fc483b852a20ea802c30305ed400e0818d229ff30a4c1744ec589a23b12631cc630cb53fb608f8e2e9fd718c431282ce9fd33fa40cf81f504793cfe3268f3e835b02640d647898b7a1e227f4c5bd251d3f8e34e8534901b16f44064033818a00ca7e3c63d20c52b6633f8ad89f8b18dc8dd4f5d9e4a46c246ec63b11b9326631c8c989eb30a0c14080be9e7f13743354f2f807a019277bc10323613b9e10082f89dc317dc19e4ec7a18646c2762c0fd1a791dc623a80ff09261dc48694bf98b7617145fc4eb7811a3b9a758c07500f610aa755c07700f61402196c11906593a2e08c82ce944b288c5124ded8c661f526ddc30300ee01e405980b50f1648aa6c7c6310c4a0b326bcc30702c5347623a849699ff14142994ccd82fa0cba643c177017d120623e848121c531f6841800c94b7296c0124c7782c6057c0748c5a98db0a7c8714a8395062ed2158c655056131a67f48e7d03ba400a110c1f7044121de28685dc889321dc71241478ab6051c2244c6584260cda629c67b0cee2dba614c6790cf62d6a60dc6511e7d304e03b8079215d2f663478162810b40140428fc4902b1fec02e8814960701ec5814bd197a2402475b82171f9d2f465e88213043a3ac25e8ceab042a3f1a1f0c55b001a0f842764bc985c20b2a22ec30d14c104f609e845c977f1a5c8f0815e9767059427f4469815a11a2285c27503e5051e88a8147042a142a5d8c17521c52e7e0fb8edc9717057c0b1807715b203a488c804b001a2c0e1af802495fb3b947998af5823e38b256ec267041d0f8688483e095b3008c00f867d21c6447405d8ad5a4660032565ce5f202607847fc4ab58c7a3b1a559c26b03a52aa6225839a95072dc41868b1a8917122c09e8a831523492c2804a8389f613f41fc813d214104e609c84fc94b7041409d921a94af194c511863490ab0d7442a486192de260c18689968fe31fc471b88611f7907be0d081ee949306843694a27815e02b41974a258caa3cfa18bc637244a0c5a511c29d144527f605d839a895712ac31a47f193fa1fc2511c29f0049288617083ca941b11f42808157110528267fc8fd903ba397a4fec1e703b6390243fc655090e0a7c31a4813a0be009408284a0901f204c4079238907b0a4c6a4481f813210a221dc63d0875204e5ee8c17098230d2407c4c709862f423f8cfed10c239423c1c2a506c11e06025810e8edb03ac076863480d7)) (q (ReplayFast.packedGroup 6 0xd061a083470d2d0f4608381050a8109ae1eb83d11a9909564ef86390baa16ec33b857704d615ec8a8883f0dba339c36b894507ba10043d68451136617fc2e782551fd109ae31c836d2369075e13581d6a26f0d7489b516b8cbe1f043c887c30c6e3b2c8b59240894718dc36b86dd0dda1f0432d86070c16153c80c836d01f6128a8b2c37509864592793cf270cbd4ae626c9296a56f020c2e78850a56b09cc04452b38b1a3ed2958c59d070d4abe7d986691f212cae34e8307165612aa956c309013231dc1224eb38c763aca955c5cf0add4aa62e386d4a54f040c0a84b01834e2c02952c1a719a14a8e2a88d2b253d3a3e616812d1255311e62285d5188d110e221846e8273146409c420f8a86083a746c49d1e6d176e02585da843b08747468e8ea0e7135428680c120e614c2950d1fd106515762c2855ca53f0a4c1554e938e3e3a4a885d10b19014a760d2910b0f4d19ce16682cf04d648a2198c1750661138e2718672826b0f8c09a85b2a53314ec91f477f8c761dfa94bc47b0f76127c94ac04b06ba0e2284fc6470e6f18dc39b4817834a170c31d86d70daa427c37690c1091e205c3d3528b834a4a2a3dcc67b052a1ee2945c63d0dae1a0c376871f25154a3e2e581a70f221ca4945cc050aa14a268d88d2b10192c7e3a38b1ea4fb18f493e43e987d215d2943c16302b60c0c24052858b1616245ee528389c2043a93dc0fd0202238a93bc6d3055a49d607e810111a9212e75685450eae212a390c2930e413a8633b8ea098df27cc08c8c6e9e7b050c0a4817709f5267e73384031cc926664cc899f13593cde02590170715087603e8e8d1e6e087479e421580fa08540425273951e49c65438c8b86ea2a224cfcc8b13320dbc4cf49999332322a418c69d106149660af804302b9490636a860d0a9d46661ba92789fbb03b47ee50c9898218f422d908b8b8631527d3c5c90b7e30fa3dac7b521a5051607481449eeb010c8644f679f4e101c7514db580860272697c6e3236126860d285911a5d160e4d085790b06267a4d0c9a10b1627625ebcdb517ad3d960d2908b055910d626184349c433d947108e2303ba3dd2710c1e703b638827b2cf671c3e07847b24f7d807e019a7b9c67b233121f643e8f731c5e07747be523f86ea364a91cc383094948c6306906aa28b03f47ae51178c16181c6108ab71aff27340d28d7f054d422e69585529d73170c5634d779aee0bd2759c0ff0efd3ab6010801702112a8645d890501fa2a8245dc0ff020222ea641cc831d723ab41098eb2a01711842164d9582ee438a636c29b18d912ae34e830706a10d3e31f864f0d3634848679117059a0d3c6ca84aa8933040c43184989f9306944eb481f81a6026a39fc3030cfe1b2e32086968867173c40f43e98c6218941654171886605c439f4131821a1122044c30706a5001621980c7080613bc09886ef228a0fec36583e9000a0222641cc832016085c7e84c83843a08547e4422b81a208ac641402f805e0e8c8454c4b8316312a916c46b08de173c40d522b8baa27a2914d0d903a5430e0c590c2a43b0f5c90246b380821aca90dc0d90fb21f3c2e78288a42713f491745738ada15cc31a52118a1a438a82ec1e120b9481606b8068a407066410751ad90660e6a380c70100a1443606a80be838f1c040e3508b81960142839c4112219282e5058eda9e732c4c5d5830d16d13b2625884a90c693a667c98e2502463caa6a1c123024a3b22644cd471a8610246444e9186023a62746ce8d042e084c7484e8d9d1a085479c4ffb898629f4261810311cd3ef651187d49f77046c4f9c655097922964f988a50202228a4f9c0fd01fe27ca7a5c017073504460258110996318fc1708cb09daf0b843ea4e9b808e46b2720ce411fb63fec0ee8e629c8339040f281df1c6d39067de81eb1c813a6617d817505e939260808e3581fe230a43ec87d1eca079470f487d83d6077c71040b38a3602cc05f487381ea050a3acc75910fa3924439875910fa392471a4e3f81ae3cba6cccaff169e0c345c74c93929624cc4c74bb38c9a1364335487d8eb207a40f581df1c7d21ce0f18e30908703540344825802a008c1c548158b7e3662405c47b2115202622c8528900f040c80c480588ea03fc24947fd99263b923aec0fd1d95000643980008a070a4c67e44f38c6e474205bc4e10941000600084f2816719f405b80b300f601dc5d9400190160004008857700ea01dc0ad801902161d7426c810e82171a3c67640018c963a6405980011086136423d915d24d1000600080ab016a0a2c0088019021620942818395003606d400880ab00ca01d403c823b1bfe205474d887c8a0701e476b4001803a0e5474c80b5015601ec00c801100f2006c03b85771a421a6c1c3800100ca07443ae87e3215e485c25484ad09b20a3c1a18503021e33b469a8825035e1ff47248e0103d2381a3fec7fd1012201467e88069d37085c10a8eee9d3315dc79f84f29d1318e441f4e878b9e41ca000c30505fe0002742ce991e96053c7694e4983ca07b40f58fba9be719ec8e84df1829e3a6a6f7cdf11c9237bc1098df29c93085410b8e3490fb01d403c8e871d0a084c744480b901621f2719c07900ee0bfc17c4df19be238cc10e8e48901715e42c2880aa3fb008c01082a4a3bf19dc2df86dca1db0084244850121da) (q (ReplayFast.packedGroup 6 0x1cbc30387050e3616cc2f9852682a7220c07d86370a0a111c55e8a730cf6054a223c43b1f5a2d8a21dc4d11d95106e33d830d0ed10f0e2828c35159e2dc431e82930cf6086c0fcc4bf0836220a0a9c4d10435044e1e183090602044c6cf8133246e054c5398b6311c2438444184bf0eb9054e1e1863706020c240898d9f0a0a04ac18292370cf6054c5d18a8503f212fc10d41f991de18dc36f86f711064a9c5c74153a46e0f0c31b8301061219ec36e87850226367c2828153157a148c25f84c311062ab20a9c67b078618dc18481130a0a48dc0a984bf04361d7448e41538cf648dc180830907861ebc0cf86370fa245e40958ff9061610ec0fa81130a3221cc6cf81f90906220c0a9891d052e243426192bf22f5054e31b86df0dee054c279807d04e608ea1e1c3090602044c6cf8505025604cc91b892b186a2b3c5b8863d0cf6086c36f84bf0dee220c9538c16836724ac5678b71182e19ec968411389060c2418081f9097a044c1e184d7060a04cc17081308227120c184830103f212f425f9237022615dc223865f0f82174c25f8301061248dc0d9875d11c106ce2bb92370365174e31b8cd714e5111e1808133246e2b3c25f863d186a2dc45ee82698cf63d3a0d9c67b2431044e184830103f21fdc089848302660c140d982e107e906ce2418309060213ec84c81130d261a243fb883f06ca3aac43980f5144609a405c80ad012e06cc241908909f507fe0ff808a83670c1434a81b287eb1a4c3449250836710b414590930475044e24184fb21320c041828309090607e425e813302261d1c1e1810d07e9044e18083090906314c0fc84bd025604cc089857703662b3c91b8a5c83670c141808c53097e04cc91b863d0365044e184830103f20c142418c53097a12fc0958133246e3f1c08981b38366111c62041b398a612fc3e886d522f21f0c0d9865f23a620420d9cb1b16e2401c5da41138602314c5668309060207e43fb81130172120c25e84bf09f60f740998ac50366174c3c487a30f86374456741b386020c14184832b03f204cc91b84830d261a2442985090c6206ca53bc30d05d106ce5678a95157a38a40d94113890613ec089909892b316244ac43f585b61122089c6930d12120c180830910e618d40a18a77060a0c2409982db09060c0408981f907ea12f253bc3950ead21de31e81031ef2237a14bc30d119904ce18483010266193424188770a1a137493f413386020c240999237060a29dc539830506020c2491b813314ee1a3c8b68b4f0d1e29dc47081030c7a193424182970dae1b7c40386ed0e26185430b8493097e19ac2bb927d167a48fc5ae4297820646a43088b4516c60aa40a8872f215a0554095871b08120a5c27e4a778d1e45b487e867b14ee2ab431d8df3a59e37ca53bca7714fa29e431d86d70dda47dc53a8d7b04ae29fc5408577253147de8a7878508aa130429450fda1fa45b624191a510de2ecc26c916ca1fb19ec93c8faa84ab19ec94041338c9a48dc1848301060a1a3c12a8133176619ac79f84bf18a643f48fb9281216718ec8a7878511861a0c37c8abd01fe148c8598150a3ef2ab47d580fd121943f65a7810d0c763e144588a6514d603fc8fb90fd11b93e1631d92751f094b2607e8eb30c2e4062940c293249d49e607e90cb820224327f6cee91bfe07b476c47619dd23fb479a44af8c6219ca099c30506020c2491b813309b2043433484af04aa0fd696484488267095434783f50ec24a04282857721962a1455e92cd151e04cc4aa50cb8aee432a8bac293034a49e2865c63d18a64b5486591748ec3120c3b0517593be30c461f8bd504fa3a82865d0cb12522384683829324f1432e62992d3219630cc4eb8c07034a45d2865c63d21964a2c22d89a4a5ab265c9458baaa5a718f408186df20321c4c30b829309262cec2608b62a5a3040c7d552cb8c7618f44a742558d1e095c2bb8d7b25964b4496989e904aa2792969cc5325a64a2c5b452d384fa18f46f952d1958a4b3631c92cd259f09f44ae52cd9be629ca965ca850e8e314c12b85770c7a1a0c38f8997251620dc8d88b26935b170c4d652c98d2a465c8d792c7822a10b2962c5a30cd94b0e2de8bfaa58309f422d8d86a57f1a4c344857305a53b1e76392a6a57b3b6c3348ee8a1c323845a790e116e14aee93a8f9c8ec31d8427d528187ea0304286852f08c21d8293fc1f9097942ce28290b2a4a315cc16752378b76170c61f5183860a0b828b6d16d076e460a3b0c4830bba07e43b04e9d91d2040c5c444af895e07e42ee47b782561eda46dca6d16962d7446d90e116cd297631b86dd0f82486432d864714ba133452c42698c62189c316863303323a741348574a28303d40a4512b8b8e4942876c5c92281202e320880a87eb0fd487642218b8208822f6c67f0bd9122e00f848a9d6f0c1c75b4b8b8cfe2e2a414c4e11051110e06c8442828f44ac0a3515980ea48da8aac191036d00a601491549b7700746dd4e3f87aa38fa882c47b22b105ce0b991049bc7439407486891c2e01dc0108ad502c609846f151b781a646da93cc5bd24fd48f631e923ca34316f493c50ad8c7642b2245c01309152e2e3448b8aa19b1a3c4544fe98b824a02112c5cb04492bd60908af487c319fc1f04dbb802236ea41fc29d234115ee02490cc868f011c1af84190711) (ReplayFast.packedGroup 6 0x1f0439c82e9118604b455b4317861a0a5461142db888e044c1808c290b6613cc5b8864705b629cc1488d7320320c5c2ca8b3a862f1d1c1fa42db8266111c18083090b660c1418b84f316e2044c55a82db021a190a2a3c5130a650b6e3238c2905b636645ad88e1052211d46918d73100e1c9c35185471e71190e2d9830109e60c1418b832b05b23c4a279c301061203ec41784f2888f0c5c18083090226111c57143378bee0cda223cb05119a29841e180fb105e111a2c0c2950e521ce415482e901f604b441785808b670c5c1828c5e8b3714547dd45819806040c55b452783a6323c12f823a862f0c5c0998285097e044c184868f0a4e16042cd85330a0a16cc48684cb125516ce2d984cb185a190c56745b3955a16cc601459b861206ca2c0d105105e042414f80e701f619ec2c08acf11862adc31b84d3152a1ed43a385c5153d160641780fb236218f423d867b0caa160449584d311f61d1c48185c50e551606394874b0e3e1f2c39786f721a60ce461691170616196c95f8581184d149e14284bf06121a4c3448527220a20bc32e80190211149e08983090d1e0a1425f85330a0a0c5c0998527155a25744618ab71c9209f486990910679149e79f85770cf6149c2cd88a1102e248a2cdd14504fa190c4e645279806149c486431782260c04344869306120a1425f831718523cfc2cd865d0aee29cc4c18b4f102e2da238cc63b067a1d2c36e85c314d9197679f865508f6441441787dd22ba12f475683b70a26288c851459b8602213a18bc301109e0c5a218c5891b5d0fd62e185c5167d0c5e8c1865506121a4c344831708f644144178ead0212288c07383f50ce50c5e142830106120c5c21884f5821a3b6a18bc8d50996237a099c689060a0c04099865d0e321d0c34786930612044c14284bf062e20bc07d859b165e2ed415487270ef223bc5cc812d0a66141427a86091ae51d0e147829105261d722cdc7190cba04cc18083050d12166c3a1828f05221d764138ad08e870c14344869306020c240898285097e04cc18b82110b362cb441780fb0cba30a480c8b270b1e172458f8b1c8b370c141848285097e04cc3448693062e166c5da473b90fe04222cdc133105e03ec1828301022619741498c292032166c3a3873b0b2217244c3473b8b8a2df22cdc73b0b22166c5ba473b930a263a38cc133050a12fc3ee85390cba1a24349830506020c24089831706da20bc1088c2901f61c645938ba7052616ec80c47198c7a03ec2e186d70d061bb438f854f0b123a5a32ec30515090c5e3ee882f220a11ec32683171e7d06162e1928a82670a1425f81850265190e09681031d8d0616089830906020c142828b99030a2c8453c88e30a4f04b407e8526830b23bc23a8e49165e2a1409681852361174e09684750e760ba22d9c12d0a4d0a5e05a8a23052d13ce93a8a72888f2984466810315fd0a5e32a91311f790a161848297088e4414417810901d23d5c2238309052e044c1088284853315844054285905e441408480eb01ce00643ee847b0d1e14cc29b851520f2018c8db913707fe15541238f331f5238b4752805302ce0a1414c44478602044c18484f30a2a44940868447052e3b942188f57025a2a8202dc40300b510c607e80ff14cd0a16349868908723edc142907c80b710c402d452782a21bd437890c10ef247ca223c309088e230a18bd15d062d111e14b811306120c0434986890d1e111a279c68f052e14ca223c91711c20a4c29985130836243423d849f220a20bc07d8109055203ac38f87cb088e18d422e8bb31256197c69e8645124a0e5447d858f124511762b087d6888f190c326865d125510ee23d907f093d106e7248152862f12f475683b70212112c07590a2852f135426e811306020a5c18b841b02063e745b887711859106e07e8b4f18060f0e6a291b0862f2ab45398771156d0a5e18488c309ba0c2426a81130602243414b891511ae445c45d8d36852f0a5c95d88de852f054c89e81f882a7218c67541338d1e14ca089c1130d1e054c18481330367067407f80fd1559067686588c2826706cc089819d097e04cc347830102a62ad491b868f02a63b2c5398aad0cf61d0a10dd009236106ce18481330d1e0c040898153246e06ca0fcd19501fe03f4555419d8d1e22a4089415389aa22a2089c305060248dc09981130caa054c10d8643033a2af40fc8b62833b0c14184819d11de0c5c542419d860a0c041848483246e04cc089865502a6086c0ce82db062e0a5c4704317822619541828301246e04cc3218153043607e457182911d8907e633d829303f23dca16dc45d14e5067631b832b033a0b6c542419d862e2cbc0ce8ae4862f18dc19582da833b19ec0ce42db8ed20b6c6d4421b959e2ed45b88b1b0c7a106a0a9c30506020c2491b81330226194432a8153157a24745b18c070e3219ec403415383662ad40a9867b21c229ca0a9c15311de2a146868b8e82a70c5c3b484c31b31044e0998301061248dc08981b302a6086c48e88e1121a19ec93e421b821a03f4650843b180e132c9644153957a29cc556867b098642ca089c483022613f42828cb302660c141808309246e0f0c31b8153097e135c223875d157a29cc33d821a888f0f74241891d1186238447788fb1252111c07d84a506da248c2c78d56888f46c47ae8d370e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a40d5845d099e2ae20d5c12d0cf21a2434784f7035618e42e18df28357194425f866b0aee18e453e84c10b86116c53c8cd70d061b544bb91a505321d6c398874106da0a3c2ab83af03560baa27bca850d1e1a2427b886f234a2ecc14c804b217513de31c867909ee2a8c23a837319ed13de3478d7b08bb4b04096841b128e03dc7ab877109b2253a20dc30d0d7629da094c3390266044c18083050d1e04a45918a7b1722262c6bd8b7307bf03f48d886e308e104a63478d7b067204cc089830108ba03f40948b51178a270c8d8805d0e5a0f7c60c8593034a106a094c0fd025227340d28cdf055911c6267919c825311c409489cc88e31a3c6bd8bc68253133c02e81291a5e2d4a22ecaaf12a21a3c6bd847115150ce60898309122e07fc099830906020c1434986890d1e117419c88d9117a246c6bd88f51132017448c81a50b261b4c39683df083709f40f943398d1e0c141808309026607fc344869308ba13dc33c83391af6237c49085c318b21eba19cc68f060a0c04184813303fe1a24349845d067223e418484cf2582227a19cc3090d1e0c14180813303fe1a24349845d067213dc33c841b0a9623c42c7c4cf0b1d152e34783090d261a2423d886f1766152c07d8ead07322904851458f912a4b04478454b8d1e0c24349868908f621bc8d28bb31d5a012c2b0887514ad106e262841b11c113de4608d7b116a2224238c4cf25810ce634786890d260c141808309026607fc22e84f708e2230445888af1af60c3445a8339099e1d4438d906088e31a3c1828301061204cc0ff84f70d121a4c22e847111be232c149830d24c20ce4611890b0ea203ec38d87bb08e612fc83088f888e31a3c1828301061204cc0ff84f70d121a4c22e86790ca235ec16b84710cd913de46c88bd12360b5c65486d1097e241c251c10102a511c62bb8471111a0a4c448889b0b86432480c8a2d112911c631e830908e223dc13e8ea1123d11c633c818488bb233c45988ed11ce0a4c22e88c51166498447182d70da111764598cfd11c621bc8d28bb307eb012c39d839908b90c5e3238d7285d342d48d841ff862e174c0ff82930cf60ba4099811323621c9c3bc917908e20fd42518d730c12445c0969019085e13dc2d68c328947165418b43f5a3621c7c3e583f488e304cc184891d0ba60ba40ff91b10e3e1f2c18b83f5899a47ea18bc5d303fe0a4c33d82e902260c241fa847123621cbc38d83170946152c47d8deb08e6135c3a3838108f640642c785f70212007c268905718dd17de3fa85c90fd9163e46385c91191152e8d8872f0dee0a4c33d90d32032170c61044a38ba60ba40ff91b10e5e1bdc1fa81130a96434c251454b85d2174c1fa830921a207fc149867b2032170c48444a3a1a2300a238c3f50ba607fc149867b05d20c1480c90d1094611c40ce44a38b862dd2238c5d305d207fc089830506120a4c33d90190e8e11c4474858f172511c62e485bd1701102e22c860287eb04cc61885c30ba607fc1748fac83ff07fc23d85d3060204cc238811316a219e41fa8b350b2a102c5ae44778c6e3582205c6371ef2170c25f84a287eb11ec26b874707ea2d742c484a283ff174c180813308e2044c5a8867905d22d240ff85c316b907fe31b86dd0daa1f0486086e50a962d72093c35d1551032e094812702a2055429480cb005a11dc20581fe88e30c14180811308e22c8c2688b270cf22672238c5d305d21344238833d1fae1d2c305886888e33b2c2fb8ecb0cbe1f2438d84708bf3066411d45d3860229cc0998abd0b02044c174858f156d16ce2fb8d868b1f134433d863721a61ed437a86f90f861e3432f85f50a51160618488c28293018c83740f7829203dc010858e85d316cc1748581155916ce17483091c69160632b80fb05d211cc23d84a506da18dc2c08acd151e25648a8458f8caa450489280ef017605d495f839a8b0311ec252836d159a2b1431b858f22a1111e008913e85d31604174813306120c14223848d1ff6040c74e888f0b22069441e44478b020c2418285b3088e03f4474444781f61eec25f844705d116ce18285811712170c56389888b0303f407d81330612160425f87bb123a130c486458182660c2448e83090b02197c8c289228b030ba433d86370f821f243e586dd0e361cf4766405b818e016a279c4bf0f76203a238c5f90a51111e33d899c866f16ec90c42e981f604cc184830105d20cdc3dd84d7088e11c407e88d888e30c0418482e901f60cdc3dd84d7088e13cc2ca847089e703f446844718cbe1f2438d80fd0a52116c4684447860204cc5358a6508b61654238433782260c0419b8a690cf20ba431b8f7914d90cde180830905d2044c0998657066e040c46b867910ee236a19bc30106120c1414282e9060225d42cb8d8119b50ba6180830901f612fc3dd813305d249d453342e9898623640818a6a85b71cf47704285919e03f4531419d8b862e22099c11306120a1409985b3088e0b6c17480fb105e0cdc0ce80fb105e13cc18682950b02040c39a874b0f823f144e044f3861a12fc34788c3156e2ab467f85d2866f03ec41781f885d3111c09982db061a0a542d9811306120cdc56782a90e4e45e474782e8866f111c09982db02260c0461483090c6e0c5c279830d11862adc09682e90e621ce4341874b066d13ce323830d0cb6) (ReplayFast.packedGroup 6 0x183c6df47778b1231aa3aec69d060e0d5a3a8c1011a6d1d0e2df8d008e77076c6304735899603fc094472b9dfa381c0ee8eee8e3b1f946e34719837e3b5210ecdef17a2048c10e46ff8baa44aa37cc3031ac91bd61868c6520b51bc63c88729180a1e9a18bc291062d1b9e14891388dcb0c2404c85cf04891b7e2e185790dbd0cee6c1833a8dc717248b246df8a76338235dc30d1f151ae624e87808d4714ec37f46738b7617542fe465d83ce3912321c04b24a517de31c8f5a8baf311c81e45d3a15a0aa430886171ea5114e2eb84530bf916b6320876d093615ea2cac1630d2a10b22c7ca3f13ed161e751814f1dc516062f785fb204115fe9398aa506de2a622bac71d044110c62188da71b5e16344d1454b84263a9a28fcc6d05fb0bf4871450786020bd2281c3e322a513de4d8858d17dd0ac6158886c8947173c8054471928609e44ca445d81da3702217c0450369106e33d8b70880b0144014802b1d050fd631e81031ae90f7e317909909f50bf66bb82fc878702b405d846e86b70bfc17a43399f66147c7da42dba536257414cc1a3034a28020ffc4830979067682785f12035054e195920d15ad04ce06c846e82530dd485f923e8227189c318857481ef163494540cb83fe0c24065892b026607fc08980cb02520c0407b8b6101fa0b6a07bc1ff0226032c0ce8129060203dc14c815319be272a14cc301053204b40ff80cb16e10a6609480f7020612340ff83090226032c31e8301254e1bd437886f921821b943bc917902a619e434190e1253e0a6421741539dee2d6207bc1ff0612044c065812901ee0c0418286930d12054c19c8b59130219e417080fd1db60d6c15490190e5e1ae42388b390e8e2d9c2e48b4286b7260423d828f05222b8432a8673023242f40848e25009601746f58b388673032c0ce81ff022604a419c89cb04fa451219cc21b0251054e0ff8c170197067409480f706120c04182868f04220ce40a9835b078619e407e821b021a3b6c16b82af07be49f467d84c50eee1dbc37386f90e3e1e14065927687bf25d466f9277034a2d2a1e1c35b02a60c24347830101ee0ce40ce8129021a0f7c1e1839d0b1e04a418083090d1e03dc19c815306b60f7c08683c30982017467d810121e90f7e446850311290f0e33c83c319fa131408082931dca137c46843c391e2095c2bb818512110d6e0a9811306121a3c07b833902520f7c4828911112e04341ad8101078623ca1adc905021a04041ad43df82a61a3c180830901ee0ce4094811307ea2d1c20284df07bd101633d840487bf2ef41ef89b4880b1a3c326866b0aee30040c289b487eb054c0898309060203dc09481030d1e0ce408683c3179a27341ef835b16a90f0e26f8cf882a7044c09983090d1e0c0407b8339033a04a40a98b511386243c5ff8cdf1ded054e347833902a62d7c46c8b49020625e41428b5c86b70d6c2648ee4850b14ec94e41538cf21934347821b120e04040a985771232061444c421b825a03f410d419d825203dc0ff813306120c04182868f033a2c944738ba1173a0ce45c38103050a2e6a0a9c66b097e054a142c53b050a26320cec113060a0c2409480f703fe0c04347819d172e23945ca8b2306722e140818b93131614ec142c1a50afe170c95142699d761e620cec30503fe0a140ce8b8d08f603dc5d78211165a19e4094863d1752170c2bc91b506da37ac24f8b79097e09a20cec68f060a0c0418481ff01ee0a141e18679025218f419c8b2101fa06743da43c391da0ce44714285898a08441828301061204a4251828519d61ddc3b786e70f0a498433c863d19f61ddc38986f90e3e1b7c08091b1055a032c46743af99de33aa094c0f70266044c1848301060a1a3c0948339075e29e453d88b314fa0f0c53143af8d1e0c0418480f702520ce40998113075e160219cc33917650ebe1d7895312a225244a783c3898a1dc2189c31324be2a8a1d7c3f5075e0f0a1fac6790cf629a21e1c27d0e32299a1d7c27d067a1d2c37983af07850ce643791a506723ab41db8aa887872ac441b90d2875f18e42e18cd686b7161c95e43398c9a11ec26c83f48627133c2628a8885d718e48a8412983fe2b3a07bc1ff01ee2b3c18080f703fe2dc40ff811301ee30b419c812907850b6e1e18c1c853311d46758c790626125c26085070b5a10142a6803906b504a607e833881ef04a419c829901ee0f0c19c80fd01ed0a6607b8339025204cc1848301060a1a3c14c83af01fa106c33c82db0aee0baa16dc679176604345a48f8519d61ddc16d8ee8883718f433c8d7b08362ecc0868ee908ba2cc44028f8505b61dda22ecf4f08b616ca20dcd7b0aee18f420d8f4f2582170c4bd441b92e6061459b43f5a2ba12f21d7cb250cf235ec58e845b0c7a422c593429981ee04a433c865106020c1434784bf0cd615dc14c8b27030a25c2175c979030a2d7214cc0f702520c0433c89830c7a09f48e885c30b762d9207bc1290cf20c0418280f714c6252453681ab84fa18e42e191d081ef04a419c812d0d1e35ec328813302260c2418083050d261a240d58a8d14ea106c52c80f7053212fc262866b151221bc1fa91a4853304b47ab877109b22a220d5c129067204cc089830906020c140d58a7f060a0c04184811302660ce409481ab15720c141808309022604cc19c868f1af6)) (q (ReplayFast.packedGroup 6 0x2ac65588ab318192ad684f8b1295670dbc1b98bee95630dc41b98be094bb2fa452e4aaf8c7242324cfc99f1c492a862ea8c3a8c4f189c31992209523480c11d4a8fa03a40040ed8fe689d316a421884e8839307244c945f589aa22ec1ae85f48bd319f4343800d22c217a2544c5a915112a2e106813289d313a44079032886b191c21a4a6794ce12f252cc5a914b12a26218835494fb14dc2998a7b81b2110423540e1895a426438a400581c20012487c90f1a8129e60ee8ffe94ef0d748544a7589de39ca242cc1b090a0092535cadd0bd929a670081db1c05299e05d911a94cb00841c54a6388b6115c4d54a5d977211645e7490f9d0a07744874a59932621b252bc1bf121d197632e8cd31c7607847e7465d9fe619747e04a4180960e2a4cfc99f1f2117a621685e8947f27dc1e190f708dd28f61149244947710fc09945b19c9e39fc2d88e70945b3d6411d4993932628b41d583a11cb528b673183a3205906760ce9055203e17cc82649f7817a45da4cfc3a31f19265655982ce932740c472e83a72051244e38581f2814b0d5c1a88b3304c20292460cf3f111f0edc8d241298af214ec094433788fa0cdc1af8500906b31242a08a56902f1b94402825d24051efe6c484768f6f196c3e087c30f222612121c07900ea090a3c6d0731175148e148888e82a3148c3db8150866f11f45488da2856f0adc19b878d09a6132c2688ae915f62c2c3a388bb072a2bc41b68b15106a2c423c6c2b709960cdc60a82b7066e191c25f859708f612843c68acc8deb16f437a4337866e0adc2658aff056e134426983370b2e1efc57588bb06da18dc3a38395244a196c63a87c123be2bb23dfc677160e2b9c2de87370c8a0e5458446f58cee1cda2a9c6770b7a427a19bc5970cee16ec84f430d917a31d215bc337056e2b34186924315f50c3619b82b70b2e25b432f87c10f222c440d28d491e8e185407d855306da35f215bc2b7066e165c32386590f821ca44cf8acc856f205c4c985970c8e19643e5873d0f7e1ccc3e087390e520cdc5668913056e23044ca91d513790ade87585970dea0adc8ea830c8deb250437a897e9183165c32386590f821ca419b8acd102e23040414817866e205c56649db8b86276a4e4c32b1b55205e2cb86470cb21f043948337102e27dc61f48178b2e191c32c87c10e52205c19b8913145a36e43e1863713b628944e4847d22d528b660589f71379264e19b89930b2e191c32c87c10e522e9c56689f7834a43aa35ac6370b76492215bc64721d61ad40ed82b69397090c82c8244936f20dc76d43378b2e19dc19b49b1a32e20640b149a383c23e0a499c9331926068c4f7499f9a4a24a24cac9131465263622d8be692b318e44ac426384be098a304c65710d9130e261860893170c14231443b89aa10ea10ac6050429254e1ce895291e71a7429b449b893623ca245c0210915262623f8a3c87cb1a24343824507ca090a4c3c63d19ad0d3e16a834e930b18e492049798cfe3d024b9c5c9233125c603a91a692b316f461c41358b7e04d210ac681246105ae1398214800b05ac0024953875645c24a8c63d22251ebe33d87ae929b201451d81ac861b0c3450a4935802e025c025907492570d841c6c04b0719237e05d88de920b19f465c8904811f023c0b145818b2e197c3e087910f8618dc90c9241118d06762c0819c923f35e4074911e916b138445a491d8d1a1a3c11e49178522235a1bfc37f085924463238645161d0ed61da84bc921f3b546f88f4c921b19ec33b897e9217132c6074909961a130c57f49078cf619dc5b548d7820633c2365c5cf0d9521ce28a856a8f4719043d1451988f613ec28088d70a3221ca482c483157511b6647846c808b0114024816291f71a7483848f78d1a14da0c4c351031214ca479c0ed0f0123c633b89e888db074c12f823c869b02bc05e846c867f0cfc1a6432d865a04220a3c147001923be08c82d291db19ec5a7432d8caa0cb23cdc1750f3523a612f82c290ff1d5c43f48e786f6204a472c1990479231e33d88c691c737b49144139890604e2470d19f136d237e3ed91071b45236e84c800c91b31e0485383da91af190433e847d0c69051e005814691ab3f0c0124327864a0c9c05f48d18142233e0658242919718bc1e884a08fbb03f476d442f847a10bc120465389660b222fad10507121f722cbc5890b2d0fa6832853684c7194c130826307d109362e28a2482e309340b845b38bea16ca464c677187d231e33b8b64918b0c8c05f45978b2e277a242c485157523068be882e917b0db445dc4d50fb922d616e887691630c2404c815e8ea3132c3a8486d90da2f72454cbd5152a170c56389a491231a74044488f820635ca436c7e517aa2bac43685c3213d21de6828b2b1add21b69428bd490d318e4671486386da03ec8f647a388f62aea211c423234910263d18d67080210246fb483d907a2532429d0e3223d213e3c18388907b069c49a4805861220121f7c3ef0479205e69180fb10d5204695582088dc716340c246198b9e41b2304c3750dc6181c30486191b25201e8768ebc8fef132c3fb45758aea357a402c5cf0132090a2bac5750f311fde8768f6c8feb170c39b45f786ea17da3f6d049208213bc7b047e58cee2f6a1c7cbc1071e2f4a3dac37d093d1e8e4cf8df48f1b0a4407d8d728ef3) (ReplayFast.packedGroup 6 0x17fc1ee845104e61fbc21243f381ae43520cdc4cb09a22a8a052c12d1a0a1a7405b8657014a02642e7911f033605dc1f98845047e379c140855487e7026488f81770b9e34141f984f90fc222441338b0a833721ac34e8fe31ade118471f85a91512066c74340a5816e029425f88f308c222a42638553955a31ac51b419b85ba36da052c12d0d3a0c1c32b819b0149153634e83070149008e0118f1c88ff11fc55e4523846e31da266d1ff114e05721f7c67314c10c465868909099a1d1c575412d856e1624188812d0b7a19dc1f785bd0a990c46188812d0a46233429e86470b7a341c83545238aa61642188c12d1c8e1bd2096c1510a46173c3158641159a24a48e38b19052204b44188310825b190458c8291238e2dbc09683119d8a30ca096c3051036201c188812d185518ae56685c30c55148e2918acd0b861bca38dcc6b14a5148e2918a010b96461c10a452398d6283c51b8523115916462c88afe8ce731ac50744778f820bae31c879c82a30bac0a88bf085d7054417585c50b2e11dc07e8922892f0dd424b454d8cee1eca0a8c1510b8619cc54f44e182060ab42a690aa82a3165c27081510b2e172423b873f01f60db43ed91d90f6d1bce39f836d08ee03ec3ed8c6b14721eca0a8c5c911861cfc1b68371152a054439b8645072a2b220a8c6790c0a2adc32d847d15a61f6c3e087c91a6212fc07d86f30e36054455e44e18b2e13842cb85c9158e1ed23dbd1ed24311ed639f837513811ece39f921910c611da270c5c909c11cfe31b87b70c0e1814671447f98d6291223bc4770c0a18446b943bf82b21772199c47f0f69062633e90b7001a112c6e1868502fa12b429b86890cfe098466683430312000431684bb0c460ccc1678011077e0d541de80810ad2169a39ac6871635114e2dd84528e6303444b846d5901a3574621431f91d20b4a186c16301d22ec20e4c2910526257a05bc597016e0c3418f89b311e207244eb431f863e2b1c7d392c2863f2fc44648c3103933e9c18f40b7861a0a6439f87350f66072462987bf1366260c2e486570c6e1b5434190c10e6202da3d9c73f0f7e26cc4e089e906ea256239ac73f061a1ecc39a47bf861a3ae439f47b38b862b1c47887be8e6b1cfc1868735136622844e089e90206468c4b98e930f311cd639a890317c62fec081853d0b7a268239fc30d17e223247d387bf0ffe0c3239ac5c9158d19ce56389b28c572b1c4b788a10a46270218fc4d1243102de34e8305236203ec6bc815d014204ac7fc830b112208d48b7862b016e2a220e4cd050d3a195c39f822d116a16a4454867305ba0a0411a8a7b108612ac6bc849d063e0722339c8910eba0c6c16e459189962cd2261cdb90e6d0fa61688cae861b2b144ae8a9f0b220c3455e84c3155a134432f87c10f222b343f9880d152a0db46f5430d85d62b144ae8591153e20b414c869d159a0c343fb8aad09aa21cc94b8b1d07d20c84448422d8d3a1cfc18d822d10710c364ae85911c8e0c3463a837515591386556837509963c9a175cac5153e25742c882eb157a134432f87c90e362022175ca9f11862b144ae8591159a1cd455688bd05d50c364ae85911c8e0c32269c0af0f660d4a14cc4d3053217342cb8c6b158e251210ac2150ce61cda14cc4d30b2e257414c82150b9a18dc84d82150aa2181c68c44d38b9a2b144ef8a4d03422d242e68a4d158a277c485859709a61384479845104ee318c301860b16661eb2269cbf1149a17342cb84d317a9242e56285970fff303c48587fe969330c4268923c96671ca48f544d389a62cca5a3c37506e22f0a4f0cacd034a27825a2c30706f12c5613e8b149687195408c848724d111b65668cd516dd072e0e5846c8c5f02f486f43e98d3a341427083e8895f18bc31484ae94f723cc53d8d6e967f041c0b1451f860e0d0c88f8163020a147a59ec00d06860f2a3ffc1010ffd0cb623d87bb1f863ab41964b3b86362b7259bc04f0049214e48f885287930f341e440a585ba029259ac1030fff1ffc7cd86588a47191c29148ff8b76171447f4871820621c4801440b8b8a102a06ac0d504892a3622b921f15192cce22b925a96633f6472f81e720250fbe72387368397323c0e583ee9657136c47948078d3a0de217ad20906860bd239ac7350996181c4034a1d9e02382c0ee8ef288e3287423849db8b76276a55dd15b15752b463b18b2a816b00f456840ab80f201d405580b519d12cbe5688818803b006c00e8544965b155429b4b2b8d2a02849634b27814206e4120434d869a1f62116c22d1121287613e8a1c964b425c3664b23852a4632590c9bf0b1a303250ec277143926b62e289ac963f171c2e1893c963b0a041f44ad195a2018258dd22708552c5613c893096230dcc8994b0b8aaa10a2584c5bb18792bee426842a881f103c36a4ae3a1862b8c0324ab1815601924c6c45713190e3e558838e8f2b18e43ca4af19ece3e7a47ec45b08ae23f2576c11d0ec1294652882eb14952ba60c383610a892b9e0128fdd01ce12f2572ced91c46047c7944ae3944e0b2a339c607155d0c6633990e706312b8631c91b28e2b286438a8c7115512b5e1ba8fa3247d2b46232853687930f2429b4abb8d2a10b421583c301ae451a55cd0890855237e8e5909d11be37f22f3c0af0162179a559ced11829175e2cf8bd70bad))) (q (q (ReplayFast.packedGroup 6 0x218c7ed47c386662352120c2d104811b6628b86d88f57465c310431d85fe080418e82f88ed7010c074815702111d360cf8161861202640b088048e6f2c5c2ea8b188e3b3df43f740f78b86069407b861119a111e60d2827d0b863264489447188f20b6c238871d050e1ee439b876b0b5206c41708fcb10620cf43a5874d0e521f0c32d860b078a394409282a915891dae3dc871d050e0b8480a47378f721c7414382e1202a404c1e085a88e3b165c23846958e3a2482238c287036211c443182e11f9512e64a189e71302218c5cf895a80531eac01441798d2a1a342c8817906a10ce619c8fb8896b2a0c7c5431991fe22dc3d788d2843b238c1db82570d36042c25687550d1e1a14346863f097212d425d83b906ba112c89488e721ba0c6439b819905ae288c169909902fa370c5bb8a0d0ed647943ac821d1289239e47183b704ae042c342863f09720e541ae9255004a1d5c3b648e3895a12ec466c3b90fed230e275922e917b10fc1de90a2916b10fc8de43d399b20f4a251d1e900b10dfe6638cc30d2d0c4604c85cf06fe0c44251457584ee068c2c6857482c305840fa903890b3225407e894e8ecb288c3b2414b829609021f7c333060221641f792168ba718ec2e947518b42278c81b4045a37e011429187510369148e29181b08e6f190412b864d08f60e44239868521b2153483b46a38c721cda322c6450d4642c23e9c0150fa522ae0d888631a9d06be02281ae91530e5421848a783f2043444fcca510c70b6c4314873a4460d4a14ac293052a251a431c9dd2296292a209c01708260b1a426d0b70019104e33f919700ca02c406b90f90bd1030633e80c10a1a4334209852e8fff13743ff476f94fa2242270c76f0e5213848a741ef8b0a09dc0df81ef23a904be13b81a1044204bc52447b98f72263c13b8a1a80230044558484785ae193c170431f8c4a18c418f8d8e8387092c0ed81c2907b1a34216483b92d249844e246218c42058a418c933192629fc0d08a1a8efb3d2c033477b8d3602223a0ca31226a2a9237ec04d008e272a37ac6f5107901ee03a807b0851103e0918e2e881b170c20741358a7a16ec83381350ef61df43a086fd1b8e17bc206482986560032230c63d1ae90dfe230837e8abb15748c48d228fff14346b747f795fa350c3fb8af51c251fde6a18dfe8d5f02f435747f597aa2d1c5dd4265a43a09923f9c01314c91fbe05080d500d11f7647c87dd15251f2678d8f088c43188485342cb853e4312030c061218643bc165476b8ed6479412047bf87ce4b123dcc27d04f224f23dbc3090b9e02645df45878b0e3d52158ca23004a0ac470b80f88f6b23f447a47b38cfa1862304c6550c111e761888d4c8f13211c05f40f9853e03e23c0d28709491d4656c92648e7f18f44aa47378c7618f4552471d8b1a227a38dc103137d1bd60d281a313e11bce0d291f88dab328c3098868869f19fc1a74659959a069432c46ad8c660a7414f8fc309420c6408446739572119a32ccacd034e2502321c64f0c7e238c164462b81fa22aa304c29f1d1517f686d8c80869f0a6c18d82ff069d176642690828b231a3434a83568b13135c2a683188aa7041c32184a48a9b041c1c084a489d30dcc54b44918e2e296a23fc33310260e0c08384a688db0dcc11344538c1a183c3f284910b161c72113c45b044d10d65fe8375182d01e603c80750481109606b842c87e7024c59f43ef8c663f0a18cc8e720bd02561c58a4101290c5e00382b686230264184886b086a057a174c13b215d03962659234800f162400340a5a2420d42003c12d060e195c05b80a50c82001c04c85cf05d2206c2c8882917160392174c0b7025a029400383110f821e441838d0510d6164407d810505d20db41be880d004a1ca45668d5b034a46c40cf8805040625fa174c12d014a02dc00383110f8235340d6843d07ba21ac07d8099223e34143d082e9026e3d643f086e503ea067c18a8d5b15990ba66a681ad087a1d1c099846f0fc21b9405786ac85cf107420f8b8b11f5039647d80e51511001e32b80070d3a02940968641016e20442a6427b872e4832072c3f300c9001e05b800706220db43e08791101a1c6c5664007825a029417480b71afa041407d847b093e1d1c8c980830c120c1c2c8864107fe053431c929106221f043e387390f421adc27483ef08fe11b418c8647062e14f42758905140229cc147842508b6114c0fb87b9164617646e2831505ce03940b4827b000d13a639c812d01060c2c25683ef06320c5c6d1883b14e50c661f7864709d10ba605b82e906da154c834831085d3029423d812d016e127c3a38083060e164432086570b3e0ba44fb90f90bfa01941aa8ec923fa0e6a174c657244a04b405b80a5232619643e386b7010635f407d87c105d20c1c1f791c3062e1a3418c8ac88bfb1894318862913ee46b22c8c1070129154e94886d489d330a43fa42e9959a4a3c1748a14886b03a43c043118cbe196c3238310833704fc0cd43d3804615ea0cdd0170f0241d2052c12d016e10d432b80a510d603ec1e98909062e066a1e9c86b0132447c074878105ba13a46a68f9707a63e4a263c2d10fc110d6052812d0106314c26385bd0869131e0968083159a471c6358a330ea2285221ac3ef08fe10d42a944258f821e44406836d0f8e1adc3d087890bfa) (ReplayFast.packedGroup 6 0x19ac2b08979091642dc6bd8067237e0d0c56e85ed0eda1fda113c69b1af64ae4183863f044e0de41e980830ba22d145d8926487a71a6c6bd822702b62fac18392b9219e26c41e992630fed0f4e1a183071af2316c1f4437997d60d0c34d92b9060e433c31f8d6f11e6144c3ff804524ca365423582d10c3a034c11d85d0844f056c1838ced0d3635ec326866b0c7e022429f827307a6089c09c837903fe145c7ac85d087a70f4c34d8d7b257210e429f869b1af6102a1e9c69b1af64ae40ad843918b61fda113cdb9034a307c20b415b8d360c1c5f584cd01122fac8678159044e1a6c326866b1b7235ec95c863f04e60d0c42184070a7e07dc08e813923b212dc20b840b07a61f140ad44178c7a15dc0d28bd5131a25da205c40b0e2a0e143fa8f6a88170e1471d8fe100ba1fd2113c69b0c9a158433541f781e2306a05ac1ef0572021c05a8c3b219e1a6c326866b111e15dc2e181a503ee2be4577810106ea248430b890883ef1a6c326866b111e304434d864d0cd615dc0808291034a242480883750e5a1bb45f940b5810e02d415c41f18142188205ac69b0c9a19ac2bb90cf0c7e223c40e80b5256e2c3c61b8c09120e16ec93740b59022241c0c240878d361934335863f010e24cc0f88abf016a20445668a6f0aea27ec74387b304d6026485b8146816b021c867869b0c9a19ac0f8888f154e2afc54d837503ee131455e8d6f12860f2405a85152236244a0fbc3750d361934335888f010e24cc2bb90ed0f5a07dc4af8227128e2af2113d2b5081507de35983d711e6180422c8abc810f1a6c6bd8307010e2f5402e81f71362105c11388f31cea116c55e4417a19e13242678aa505ce2af2113cbeb060e26c45ea805d0d3618fc4ac8e8715be06c44fc84211c7609dc6fd8e55042e486c12e8e4e83ef19343358d7b17aa4ae454c8385154a115c264836f1cd2487430040878d3635ec18390cf0c7e021c95c81f7044e35bc4798513008a145423580d901a61dec5df83e90ba1089e6bd92b9070a119c1898a8d0a4a322c82141f78d3619343358d7b010e4ae41c28a870aba017426483731cd2206490e8943044e2af2043c69b1af619343358307219e18fc40889b1010e35bc47980c11286145488d88531a52108456f40878d3635ec18389b1159a18fc55e80870626256474381b1152a017422d8e3b03ee1bca043cbeb159a433c34d863f10221f8c326866b1af6469423d87bb1196159404384cf1529021e19990cf17d61a6c31f88110fc611fc18389b112b23a1c56f85ad0332105c04385b100ba1bd22aed2b9152d14966bd83ff06e24ae42338385208507be0f7855905731a6c0f8c64d142107be4a085250572433c44781ef0aee1a6c31f81f114990aae32486e90abd07c629d81a50f4e07c43cc8a070e3e040436982ab1406204450241efa19e06840f785c70aba47ac15686150c2215dc8678101155e2bda2aec72d0dda376c0f78b1287d309141f4823a85731494447857712820ae40f88c0f0202157461f4493a42a1f8a188c69b0c7e3a1c3d9884c8573433c5898559219e14ec3d3878f0dd60ae46b7850d06222c645828af30e6e088215cd0cf161a14ec3d387970e262bfc08084c50926185c3f541f1837e0a44324853b034a1e9c3c787990e661c3c38f82b903e2047c8084757803e004c3ab897892bf2fac1a1865d237e316c3fc87f692b326c433a49478d36193433588f3077a168a4a0c9411599250e18390cf11e6057490e81590fed25062ea85590bc224cc8678f7f037e2982499d0cf03ae375c3bd4929a37e316a493cef51df60e7c77c441d883a119a469c8d3221524861ba926b092d2466423914c8e7f18e439f472b8e5629a40f381e11dd524567e68ff103be2a3a489cfa11c4e048c79648d5985e246452b8b0690b31acc40c84a6901f04042e9476f86ea479a155c2ab0c2e2b5a3afc5970cb51d3616a83ca8e871f943718bd48e2b133c2648c068e0b216407f810111111b063ba8a248c4b080c46a828b12390ebe1d78d2281eb03d46a943f386120fca257c625095d118e1848462845b1904116461d8cfe2fb22ebc167224d11161b2844524661d7a2e0c03f15c50d2e1a58b1c8b7f17842eb4349807a2cba17ac34905e912be30e84ae8b6f464c407422d8cfa1c52102c3750ba5037618d8839045a2244904820501ba4422173c69d0c82135445d8d1510ee0b9c16e88c10be916d614992cb0cf640643e887af01f621648bc874c8b1320445ea453f8d3613743b7421988ea086468e443990860222203c67d082631f2200c3dd0e89096e2e387ae844b18f495481a11e91088629f874283ef16f42c98b1082d316fc67a414f9d12339c2008868819b11ec2c440c58b96478a01bc1a70a7a170414981f70da63b74612872d0e4e00dc066870522f2089411085b50b6e1b04062814f080e096c21c816922bd1d26193874892171abc90780d90fb22f948b44425a32e01a48d784249213170c2c681a521b6155a482d29d0c1a1b8a481ce510cd2395a2ffd28d0bfd101617089948187030c62b840491ff04b441b48b3a4f622ca47ed197223d1e0e3c1917e91eb072480c48e78206174a471c927122a0f8c4804029855e40c473190331d82403c7bb83a900512356102916891a727b44a3892f034e25a245bc2db13be29340d08ac48fdf)) (q (ReplayFast.packedGroup 6 0x26f44ba926d0b6a24da035c69b0c9a19ac447806b098a2702035c06b08b226ca035c69b135a433c6bd8089020201ac4b589d9135e0a441ba8cf080d7040432690cf00d6141407883bf03fd03c608080f1025220ea078c0f112c1022634d864d0cd6223c4e04037809e022401b89a5099e147434d864d0cd64ae41c28999134e11542338600806f0224183804f134a133c4ac851d010e1a6c867863f256e3a1c948890d11ea03ec4378801137a26e44018975006e24da044c307009e269426789590a3a021c34d90cf0c7e040404492b71d0e4a4448688f481130224080848d134a133c86789610522266467840f1a4c226a2044c9a5099e1a6c326866b0aee11541b78d090ee61bec1d6408792ba013e34d90cf0c7e021c027864b0cd616741cb80f1011203cc42191af232e01a440c80671efa216490280af015a02c400a80130ac2049c55e8313037e075c87d80f5152218d4176823a83af2b54433824e81eb43ec31a82a505da03d45e887fd114506fe24186ab152a1ff423688b8824f1a6c132866a81e703cc093882f036606fc02e80f3024e20bc70784c9155906fe34d864b0cd6167454a41858d36192c335859d219e18fc0fb811d0f7a02b405d922d0a61049e079864b0d3619ac2ce8abd152a01742678e0f0f7606ca079c64b072e1a6c335859d0c7e1d4c1cc856901e62a5455e805d099e1974099845b1ce903ce2b0812702190226867864b072e1a6c335859d0c7e2f5402e808901e604343a985611c5a133c55e81278ad644140ca40f3a19e1a6c325866b0b3a02245ea805d01e6049c70740f3899e132455e882f154902265ea8843235e01a440c80671efa216490280af002a20dc552892703a2132404481db1e1d03c6027869b0c9619ac2ce8087219e03cc5ea812701e2210c8d780691032019c7be9205015e005449381d10112076c7878f0b073e3c32078c69b0c9619ac2ce83970c7e03c42b0818508f612f43fb875322ae06563e9839908f6042400c80eb0eda25e4222818914d62b520c2c0f1021a1fda078c1270d36192c335859d17aa433c31f815922ba043422680f1030a18640d885370a661ef400981f7103e158c487805d0bc638020c2c69b0c9619ac093915d0b3a04345ea815b8e2a3b92078c59d17aa03c4233898d00ba3832078c44d072e167425d863f0a62443c08e848701e222f2093c0fb0f7620da079c04f0c961a6c335859d010e18fc07981270366021c31f804f0c961a6c335859d01e6049c08681a502b63df4769415b810e013c31f864b0d3619ac2ce80f3024e043462886e2824f06942bb88590f7603ec3a98d5b0ad21c2c71881f308f61eec3a98fc30ac2462c88a40f38c961a6c335859d0aee01743f28184809f0ae434d8257111e013a06dc3b7094d013e15c869b04ae0f14867815b010e0434093864d0c7e1134079804f03621cac911811d003e008424380f10d99013e31f8beb219e19340ad8127010e043422680f302b2013c34d82b90196036c1a181d70456459c03e8a1d1daa06fc0ec819505ca3b3a0dfc1ef23621cbc37b81bf02aa24920dfc293037e40bc58941d7a19e043431f864d089a03cc0eb8ed503b207be5b681bf050a2b6a0ecc3f114dd075e867810d0c7e193422680f302b21a8c0eb8ed5159207640df8a5e83b319ec56481bf115e35040ee840c83af0434867869b0c7e193422680f304ae075c33d86e281b70d4c06d87f883af056408683bd076e12ec29888d5190a302438c8af682b7021c086815b0fed065670281dd1dd9056e34d82b9078a095a06dc01f237e0754395404fa19e2fac0ad82ff010e0434093869b0572095c326863f009e036c7198195078a0edc1c883930e561d5c7ac81d705f2141c0ac81770c4d075e101822b166d065617f869b04ae1934867839306a638cc17f8f59147a3a4417c863302b205dc91040db810e0ae434d8257024e2fac086804f219e056c33f863f068634d40ec83c5077a0e4c10f823701b5013e8678beb02b61a6c12b81b1009e0d0c0ec404f97d61a6c0d890cf02b60bfc12b864d0c7e38cc0ca804f05ee056443981d703b30f1439541d7841a097488687f6809f18c415083c5076e0e4439589790456013a0cac69b219e0bfc12b82f902b20f143fb415b83b206540eb835a824f021c07d8127094e06ca093c2b90d360edc12b40b5816a215204ec47b094e049c25e409b81360274065826c81833ab4086839b155211ec53340b58026005c4fe811c812b1f4c0258ae681133c14783839f1e05021e0f78beb219e021c05a815b01120d0c04a84c7116102565f583070c9a1a6c3358d7b13620d0c0d885691c41022634d864d0cd6056c188929117d606c4867830709260e5c6bd89b10c7e02241399223041a089c08e8ad515be0bf400a83d3012a469408781630456456442e8378812b19341cb8d7b136219ac2bb863f012a11ec3d191cd097a0a3c06043d3a4ca108c65740c19b2a03041bc836d0f261eec07d890917aa0aa439686b70c06116c618437990ae1fda17ec20d0c9a0e5c56a92230c7e19ac1138d7b136211fc904926506f2159c24182fc86f306c4152858900ba22dc70f42278042121c42d8ad50acd056e34d864d0cd635ec18390cf0c7e33b40ad8227003e004c2b08379080e216c24243798026008400f8beb060e33b4326863f0d36) (q (ReplayFast.packedGroup 6 0xdb414f829d053618c432a80cb08f6441404b804b0702011c37e80f909b210740b18fc711be054428c8f3d0836050652e85871202049e48d88e30e89025e065847b0b9e025c91c8049139503f62d4899281f311ec7e140f580fe1a7a04dc09b133a2f5206ad19701aa0192079c0b7018329742338fb2813b0094676810881372f2c5498b39043623e200fc341063d006600c809b1bd5006600c91a50026019c32080f305c2030200cc119053e00840098019003e032c23d864101e2027407c82b10942136417080f3052e1f54178820e813b007c86b85cf085d026e07e84d701e2137c1e6809b05c23e5c2cb81f91db5026e32a848702320ed407a80fd079a0f1c1e791bf01e20db41f6812701f2050427c851709be12fc0bb809d02320a7c009801f0caa02bc19082d320c6073c12f809b0852149c4f185b90b02320c528409d81f213e428b84df09b612fc0bb80b301f20504095811902aa314c0ad84290b7216040fc886311ba02720adc0d10ec22b942cb81f90972218c4324155803e032c2e780911395049e07a811901fa0f341e784df097e03c48ec87610b2e2d045908b0925921a5207ec0f10232233207ac0f101f219542438119076a05dc41784d711062d0a079c119053e007c32a84051dad03c607883b9021a190432a8487072a0b1c16540f1a37e00840098019003e19540338a410bb62b9c22580f10cfe1a1c344818915aa48cc56e842f07c103c608c8655053e1904243832d0ae60b4c18585670026019c06d8431006e21f44ed89a50e7e23c42c58769131d036e7da840f1e690306243829f0c120f2c2b940b583ba3f7a04ecaab169a096c51a4089806e0b72043c5e104e1011640c806b008a437203ec1931bae08f2035c1f10219013e0579200808b02848e4848102bd00de0278087006e0114867869b0c9a19ac03587bb0e0a01f40448895113602d404e89a4816b13241b98f1e813b433c044888b0522226c022869b0c9a19ac03587bb112a1c142e1881d016a2262044c045219e1a6c326866b00d61eec38285770112027406089bb12c626e4691872d0e4e1bb406d89370b962c0206dc7bb219e258c14889b9137614ec401880107fe1a6c326866b0aee1ecc4da867912a20aac0e085a3073a0ddc0d485fc818302740448045219e1a6c326866b00d61eec38280c10f66036c4b489c5075e498426489cf103a269206dc0450f66433c34d864d0cd601ac3dd870506e626942e1881d01b60a4405a89d681b7259433c847512ce131475940c1a19e277c06088d312d5030614889e5254a251205ac4c51982406204ec089008a433c34d864d0cd601ac3dd87051af6269404e84c906e633044b483af138a1ecc58f926e813b1a6c02290cf0c9a19ac03587bb0e0a18f44b189b91a46170c38f809d0f66340c4da409d937206c449b81a71da5022603e8045219e1a6c326866b00d61eec38285771e3e32dc0448d7b134a13244dc8d690c3224da044d0cf0d361934335804500d61eec382807d196e3c7c2bb8089098a027458f85d2813b032c3d985cf016a3fbc23a887112cd02263dd80da80fb0114867869b0c9a19ac03587bb0e0a15dc1b686b3089a01f404480c1013a036e4dd89631372348c36f872c813b027405a40c183f61f5a05ac9c512ca35a4148893911ae032c2e784c51fde270a04ec47510e225a48d0896c811318f444588951136227414886490a7635a444387b3112e19e410c407d808a433c5f5869b0c9a19ac03587bb1af60e5c1c580150fe6269438286b3089a18fc1cc85610fee12dc08e87f9017202b40eb8289030a056a035c64d0c7e3ab408687d308f61d1c24f838310b2476c0608bf50ac2065425e40458d36193433590cf008a01ac26789a51af626b404480fb021a02741db8ad3217202d422c807d11161b9c44b407d81f646a40aa807d15e10226326869b0cd6011403584c51382133c06d89a480d7011428e869b00d635ec4d2846708b63ec2035c0450d36193433590cf00d6022407d810d01820edc56989ad08b202d64b086e7135102264d684591126258407e8cc1248d01ae022869b0c9a19ac8678089013a02d40358705070a266478f40b58c9a1a6c3358045077a022204ec3bd0181022631e8dd9135a3152035c0c1094e027486b818701690116022869b0c9a19ac2bb90cf00d6301c44c8b0d1356273c07e8d230b921cb486086ed011226941b889848113193434d866b113203f4691872d0dda43042e4863d0aee35ec4e88d5d06da2b4c044406b80d623044e0406ba19e4ae4086870512c6269c4dc83851332172465a9246808b26cc34d864d0cd615dc86789ad020201141028968808b2284801872d0e5e1bb438989df247e184c24b4037809e00dc02290cf0d3601ac183864d0cd618fc4eb8d051ade23cc4a185470a2a487488d8d2911f6148c2e88f5911220fa406988b4811309344e1406b8c9a19ac44792b8808b00dc043869b0c9a19ac2bb804f219e18fc022806b234a1eec1b680fb05ce273c95b89d325122d8a035c69b0c9a19ac2bb90cf0c7e301c4b189b9137a35bc1488fe90a2a1edc49b4045860e1a6c867863f091a01ac6b7881d008a14544d287b7099222dc7b8406b93b618fc4b392b7121a49ba01bc0870d3619343358577009e433c31f851d006e223c03592b713b60724486924f1372) (ReplayFast.packedGroup 6 0x4445d84a5093e370c88c84b300de3df48a1844f0d520f2c35283fd057a10dc071814709e2002c11782510ab645cc392401195aa11ec00c91630d0e032c1c4801b002201ec03c87df0795006e23d801922c60e2456a867d216e000c157801b1b86007474684b31efa113c354844d07961a9406f8073057a05bc21b814709e2002c117841f04a2156c6d68724803b11ec33f86550196128425e8095023201140aa401b88f600648b1868509aa166c4178b2d0182098413387e08033025c32a847b0c82007c00c801b00ea00741f286348033007c00c80471bd60dec23d854d08e6041402080ab0caa19040128029191e4364170868711a20f2a014c47b0032011c2a68deb06f611cc0828025003e010426b87470156025c32a80cb0c82026c1da8fbb076e0e4c1d983b92132021c0cc82e11792390405480cd23ca1cc44f18028819b08f46f089e3067236f44e9409b808202ac04b8655097627d2043c67f02aa00345139148808f0064021c47309ae11ec24f8fc30181010600c8473003e025c0208827003a00643a3865508f6190442580cd033220e4021813906d60f7c42485171459010e23d86410caa010400f8097104e007400c884b019a066441c81971bd621fc26b87470bb2010c16989f320fa0c8c5d8839311e60592021c6410082195400c809708f6007c413801d109603340cc8839032e046c0b9898b07263d6405f8321010d010600c84d70e8e1954065847b0d0e1a1433e82430942127c7e191cb018200340828eb706460c843c492692292055200fc395003311ec02184a5003e02ac04b847b0c8246bc00c8a890ae5006600f8109003246bc05580cb012e010c417865508f6190402085cf2472090c02383cb0c123672023c0cb0b9e090c32a8a89067e23bc6ce4041886203ca00cc109003e02ac04b804308f6190400c86870b9e312425284a10712010417084311e32398c08f84b31e8900660218d7d0196090c00f80970156195423d8641013609148cb804701aa1a146248d9d07121b9400c40d594421a5a04dc47b0086128406586410136465c1a380d50d2e0f2c00582bd0019035600f80970d0a209c2b680d48137010c0658109003e20bc0558641013605b206ac655096603e47f5409b919e18a433e83e523de14240c390b7088610a200fc0ab0b4a010c04b8655019611ec320809b0b9e12844c480d5104e21fc2a28199032e08f440288270caa11ec320822d073612cc05e80bb05a6007c3cf91e481ab010c0558bd701a9026e02180ab17ae026c06ac0cb08f61a1c1aa84a50082035204dc043012e195423d8641104e2ba425240438c8211ec32a809700861a1c4138185015616e42e785f5106645fc2db849f01c2056c8ec8fc701e201d48cb828d04621dac17d81410ace0f443ac81510136298c62a89d48283465c2e7859f17ae1d640a089ea830b20cc0c940f188f6195404b80ab008616e434385cf104e17d4320883322fe16dc24f84b301c2056c0658feb01e2150c0cc87d3073608ec05e80b10176147c14540f19f8e476404e810501e1056e8ec81071f8e03c60a88a5d18aa30d2021c0ab012e1954065847b0c82056c0788015002e010c46789cb07ca46442a285731fd60b4c59d82e081e3025c32a847b0c820614413819101e2064e86c85730a8903c604b8185104e056c07886551fd60b4c45d80ab0196190434b833f0d3d064604b81850caa19044194185819603540558a8881e3032c121809708f612744f9835d08962aa41c480f10d0a19f40c48ad5047a099c6e1817d165903c623d8641104e20d41e880f082b7032c12180970caa11ec320811902b6012c06a815506c20e240128199100a03020aac67d216e05520adc47b0966127a0aac3cb0ff20032093c199119d042605585a881f30d1416940ab90de136423d8fc3234a195406080ab0d0a19ac07c8099171503e61db92968157025c23d86410caa469426c8fc310de03041b08037225202ac4098199100a45fc07c868d076e19aa07cc0cb0c8203e423d865510de44a48d284d91f86025c0608361006e02ac4098199100a36e48bf8827032e041441a80fb1fde1a5c11e88cf0cca03448d5834d0ed6189419b821d1852042455e8fab16c504266148db9067221f439f89df0d0615e438f897d2362255a07cc0970caa19048d28361104e21bc26c847b1f86032c0608105006e1b4404e8ced0d1a06440cc81970eca08f44678feb04c21dac08d878a818303c40844097824e03046f580968183049c14f847b09b203e442b84a6812f025c06080cb19da0a7414f847b024e1294083802511760e5c2d28bd70282119c52e8c470bc2414a0a0c0b705c23e5a04bc127053e0a7414d80968183049c45d81510b5210c406040978b9e3ac404b8d7d004a04241b281ac824f0a7c14e8155024e01d40a0412782aa0a7c14d847b024e13542cd882f0f1a2114084412782aa0a7414f812702830d74012412785360a7414f812702820554065844719da04242394141819611ec2e787c319b2272a093c29d053e0554581829b0c621954065847b09ae136424e81630a323cf40a08127131233645114127853a0a7c0aa8b03053618c432a80cb093a058c28c84d709b211ec79e8141033e0db4233829b1f8e054452e8587063230a4093414198520db44e585cf083a05447e3814082ab))))) (q (q (q (ReplayFast.packedGroup 6 0xc4522405b944e17a200fc62d003e34fa007c05b001d03369038a1f04fa2512065d1050181031e37181a5247501f66e7807c815749c41b884e881531b4426c803705ad02760d2876e8137336c2c685c3034a32643a5408b8116308204bc9031ca902566c6809182023a52045cab7139a1b8c30686111afd021e042816b042e3f2a03dc39d0e0101e6050830510863df42c8824480ef1c6c4ad40758882321a039c0991af101c607d816080df1f0431b8c9e80db0434320911480cb04fc4584061980e040455e405b80e601c443c8ea91101011e26e8036808b137c01b40418b2e134432f40318062084445b40318b2e172c10a4025997632b42f98cc880370c8446240198c7a3152002c0050f1a173c45d84d5005200641a38411047e14c200cc00b0052001c002878d105e006400d8515028a13540659105066601d40a983ef10da024445d841f056e2a0c16f8f2f204e39641d490248037001445d841f09aa14c200cc00b003600142e780cb0c8210a429682b70031006e33f8828803300142e78429000e1e3488288bb09aa00a4005843b0a66374c07786851956001419985cf0052002c23d86410f8600441958a830b7e194484b8126800b002c16c8005004a001c014800b0032011c014918111763a7c005821108ce00c200cc0251d3e00140038029001608447c7801b1f22100c00c80319f22031c03692951f1a267c02c839f07421b147c98f971e5e12cc256885f145e3cac7ca8f831f16014c0b8401b805217d4233401997aa04b45dc4005804a002c00c82df105e00a40058211096612b484c80050472035c22440059f1e3cac7ca816f1db6037c0298e9f006200147c880c700b6100c123808b0d9244bc08b801b06623e2a00dc30f17050066003802908f6129c441804100360064022401b8052129c86b888308f6002c012882f0082018408e401986da0e640a8920b188a2fe400d801880c302ec23483f7008a056416f800594163b6c7c88f951d3e3d440028f8e808b29dc25e4041801601040bd82df1db63e4c0908f2a808320bc4419266804b001c0fe8029001600946da8f75015a010488d8045133e011e5ea812d17b9011624e8e988083002c16f402580160b7c41780070052002c0fe802500822f5409687dc8083267c0698238804b07f486b8253015a04742244007808e0184022800b000e0b7c15b8040800f11ec003849f06ba11ec065806f0aa604140038d05004a127c01488b1030d018623d8007093e0414065806f0aa601840328d050021019623d835d093d01866dd835d0021001e03788b100c20414022847b019601bc2a9800700ca22140084065808a00a426a800714ba119c1cb85e10b4e311c5eb9052800f00a426a8467001600a402280cb00de11ec2a98065093a0adc003807b17a9018624e80cb005201bc23d855300ca01dc022800b0c82018419590f913ee48b40434061893a1354065802900de11ec2a98065008a002c03c80610b9e119c043c86d00f70b7407e406180ee01bc4c5849d09aa032c014847b0aa6019408280450016190403d846700c2025404387cf14b10256672854080c300a426a849d00de262c03d8045001602dc03040878016032c23d86410ca2202c152818f11c901ee04c86731a9901e624e84d5019600a4037847b0aa6019403b80450016190416f82b71506408c72c8bdd074640942318239087e12c425692a1242606b2032c065019e057a03bc04500de00a4005847b0cfe01dc26a849d00f20b7c15b8a83139101e603b898b11fa17941fe867d029a12cc25690b70d52113c02f81ad0bae08e4377861b07f622fa03bcd1b0cfa188c85b800d21f61e9479784bd089e0ff40c4826f02ce44ec2ad40458052002c23d864109b200dc022867f0d0a18b41958bb3088a0032022d1a510de002c23d864d06ba0414065806f0aa600a4320804502160274008857b033220143c1406f88f6190403b8047020e04140ab806f0c9a46945c5835d008a00942bd868d024d01be0238105020e01dc014800b08f6190403780790ca2150404390870796202c04b82a5031e205c436884f00f603f2043c0cb0016011c0ab806f00ee041c08280790a82021c15b8095013619fc5418daa813701dc0238107020a15043288157001611ec320880b012e0a940c785f8812f01dc083827a812b446419582ef1015021e03f8591048101ee45d806f008e055c08280290016032c1e1846700f643943f086cb05a203d203dc0d908ce173c339407980de00a42cf8bd71f2d01be00582dc808f11ec252835d10d611ec252802907e60e22022c0cb0d964ae4014c3950052002c0228047000e018662385e105ba1d42023c0291882002c48888c90b2e1d1c2614045808a00a400582df1bd60adc62385e1188a0edc2bc9036808b002c01482b71881010619584b4805337ac26b800b006e007632683b705ae19c200ccae118810046012920d1fe9002e23d809701560064005874709ae37ac1bd80110cfa420c00683950cfa1954879801d076a0b3c225817d20fa146c47982e0803b013432a811902aa0afc030401b988215f45ee400b8c8211ec32a80970032002c055801d0035007e33f85c1079500765eb85a51efa0d5200dc0231649002e00580118c82195400c847b212e458c0da400b800619f400c82af08f60e5c1cc90b715aa) (ReplayFast.packedGroup 6 0x5ae012912882cf00941614165804a3a1a0b0c0250ed9056e01290a482b3009441f4155804a21420a8c0250add053e0128d9c828f00943e74145804a206a0a0c025033104e60128696825b009431a412784c61f62092c99b0e81009e0138b128243261c5b4411f962622dc64b4073804a1a7418285cf006601cc74380991162201c49a8ad9036a272a08ec64f0cd9042618489b081cb170c2c6802f04fa1f9a071c5c324f9037633483548197163423c40c3899e041a03bc31b010612ac4488303053620e451482f5045604ec06e871080b30c0c7d7405588ae041a028c373020d01362dd8040807f032c8d24033804a4aaa017c1a50de100ae0d1850a804f165c01382af0c8e04b432d87c10e5234944914027855e04b45624025804a1a443498027036200fc0da818d164d009e0158027004a038c349863f0d2200bc1ea83cf07b20284122842d0212218c644811e805f00bc5618027004a038c349863f0d22352c43180a1048900be01286930c8201ac34880e30d2600bc12280270c7e227a015c027004a038c349863f0c821a447be91970f56091445340278c82009c01981b2804f009c01286930c821a443d5842502a1009e32080250d261a2c348802b0066009c65f859706fe0f5c29b80e48057009432083d507b200ac019810c8057038c34586910d2600aa019c641004a1a4c0f8402f81420092015ccad197617ec1bf40278c820432012c139024e038c31f81450ab200bc026802518ce35c46ac8d170dc244b435e8027073a369c2d48da0804f038c320805500a234e4013802b237e043c65640258c7e013401781450ab204e409380e30d261a4401981b1237e0844217801502fe016468b80251ac6092c8dd918f225a1c8c35e827f066a01dc1ce8da70b523772012c0e31a2e1a4434981b1085e05fc00a8211237e156434586410bf6030c08e833502420144015810f06fe159401241218d7a1b0c89686b1237609fc1248d54823b030c31f869101c61a4c0d8842f02fe00548df855900ee1af489691bb05c23dda061c63f073a16a44a940778c820144015810f196101660a2812702a901360a28139024e013402c81e11a1501360718139028a18fc6ac81410bbe3682017c139024e038c08e818d036a0134024802f00ee365c6338d591b2232b40a083a31b42041c09283c11b3501de017811d031a06d402481450272049c31f807703da07846b18ca71ad616a409285f30aca0f046f24077824e00bc0a2813900b331cc6308141028d00be08e91f5024e06340da804d0092009c0d88211028a04e40a781550d2210b42ac863f0c8200bc6b18c951b9232ec4cc839d0242030c157814d11fe01da017c5fb0be600bc6e585651b9900be01786bf0d8e016464d85651939053e0718d9718ce32446c884a3005d04760a280e30066053c08e8da0829f038c0198d39027235640c08c67024e345c31f814f028a15642d4839d00aa1af489681c50aca475a019c145024e00cc0aacc730bf6051e2f98c7b0aca31fa019c1450272049c0198d630bf617cc6b585651ad900ce0a2863f0272053c0a3802d0ab2049c8e28703225a1b1c35e905d073a369c2d48ddd006600bc74d8dca828f049c6a385fb0be6051c6a7414f829e055462e81e11a6505560f3873a829f038c6338d3903ba35620a3c5651aa10516093863f13c616846ee80e31b4217cc2f08de88273049c07186930c7e1a440dd81450b42278c6478c7b1b4237740a381391a9e08f40f38863127e24f42f986448273038c3498691031604e20a3c2110362038c6d08d4f042636120a2c147028a049c2b485711bba17cc6f44147828a038c2b48da0828b038c0a281271b2e17bc2b88da4828b049c2f885fb0ae2377a093c127072a051a093c1270289051e8cd8145828a0ef469640339a9e038c6d086930c7e1a441228c9b08e2218c14c83ff0065051631f85a91a59050607181e503c6319a09cc42f0361049e31f84308243078412581c720b9047e31f84f681c7047c071863f0bbd047e696863f1152038a08ec63f1151038e31f85a101c5042631f88aa81c718fc4f180e30c7e17846238de881c7165c2f08de901c628f46a781090236175456681a52455046e2ea8c3e8213165c2f08de9021204665508c368213165c51e8d4f03ea19042f08de915661a4418b80310f821e443d089e1101a468c18a836d17ee0f74115842a81c7165c2f08de9189a09cc6c280e318862a842d586411566165c18b80310f821f1c3c886b723462fdc08c81090bfd04662d585970b5e0c5c01887c10f2215440cf880d06da1e844a68209149e1ddc1f5410989c20ad2071c5d5187e165c62680e2820f26943a18a9481fb246427140f98a7a053a071c0e3062d02ce09f831d131602ca07ac2871f95038e2e180e281e718dc6dc86dc810f298c4d24085810a021c2a58eb481e306c43f740e38c6e038a077c307061a447a071c70d006103861b08afa81b3268c712406f80de00c206ac6650cce39f2063c7a71a56031a020d0190c2e1dfa018c0d5006222ec1b6882f01f6002c2cb875f0c16181c0208a4d1b8e1e6438f800b05522802020c0d5006222ec1b6882f01f61d7c30586050c0e165c0208ac50b8e21a2020c5c7203100c606a800b008200c206ac5970cbe132c5568c0f0ebe181437189c0819f1b8c55640319862)) (q (ReplayFast.packedGroup 6 0x9c08c843101110016002804280cb21bc417800b038e009c32a847b08e6129410184f306da01bc08d81b5037608e40388065023e19ec390808d0eb61e1408388090006070438b8989144604b429c8868811b1e44406811880e3046c0f785290eea1e1a037c0a708f612941b6802708e6080c0d38d270f321c7c1538611138d00964f185a105ba03c2002c0050106009403780050ba1009633f802480df00140794065800a02ca012c18508e2001608c8065027600f40378071027e04dc0958027004a313c3f0800502690096032806f05de04ec01e8071027e04dc33f8dbb064a1954046803d0b9e02643f0802516161abc461408d827600f4002802700ca04fc095813480df04ec01e800500de141c0fa8201004e04ec01e8065027e02dc0468119026e04ac6dd8639102a14f431c87cd07ba06a42aa843280df019409f806f011b11d4090406f80ca04fc013806f023218e42de8a2480df029c03282f3051e04fc09580270c72430408c82a7102a067c40281a880cb22c40498027023214f405b8065011a07dc05381f500de1bac33c81ac81270c0c92c408d827600f405b80651b7600440538397023207cc0eb815d035101be0b481a880cb0c0c0af813b007a36ec1818093011a01bc1118065043e02fa032c13b007a36ec049806f04460234181817d00ca0c9c069815280df01bc0458219002101960329098827704ec0d4813d004e18e40b18175039e085c003822703e210020bac13b027a04640d483e3004e19e40d486390e8a001c0f84163827e04ac09d80270232001c09ac1a9024207c409a413b860602644588163000e02642e7813a82bb19dc295822081bb04fc11540d38432089a044c53d01661a84053401b9b12006c044409f86a60c1445282771f11022602381d880ef07643828037079608bc06e401b81f6006c01e869d060e05740ba8d790a6a034c6b784db09ba1054044807702ee0614210809f002608d20bbcd79232e2a22044c3070d3a0b74255912302f1006e07d84ad060e1a7400d83531af223cc183815d02ee1a742a38de3030a1ea400980d310ee00dc8789210803735e447980d30d3a151c682801b011221da11ac22d049105e61ab813901a208d40bc424d9d0229d470e424b8aee278c847864f049625ac2c68b0e849716142bc8968806319540184249842e051209ac4750269041e1d88106848f0e8c08342458756041a121c3a5020d017602e81068483164c083423f8742041a11ec3a7020d08ee26481068473116c08342378752041a118c4c1020d08be2cc8106845b13ac871408b89fa022a115c4ff0115089e280808a8447143c045421f8a22022a10ec50d011504fe09f808a8433122404542178906022a10ac67d0115007e311801e84271a244ac40c180960302107c29b041d07de18181f6841f304c3a4417582ea21ca106c64d0f7d082631c840c840b170c3b342038b16041a0ffca13034225ea0fec99115022e945949175175907ee1b88106838b043441b8ee4838307040d381c483f3115408341f785460ba2013c027188103c601380f083e7009c62241f1804e10d20f7c0270c550796013841a83b3009c0fc41d7804e311a0e7c0270a41071e01391ce838b009c51541c1804e2a720dfc02713d506ee0138a42836b009c41041a9804e2ff209ec027186904860138c16823f009c50b411b804e27fa08cc027159a046429086e31881046601389e681e7009c1048c40817f3b9c05f40b7804e2c22059c02714a9029e0138ace80e30bc481d406f827a022a02dc11b0231016623e808a806319fc14d812c805f02c433f805a804f009c01887c1005e1ad461f402780b200bc013405981e600bc61f8071007a30c402c81a9005e01ba038c02f158a30fc0798597014e047c03b8b6880b300bc61f85bb158a03cc02c803123c204843e040598a3a00bc56280f30b2e06d4589811f1a1e1f043948739016e02640388b69027e016405985dc816f02dc07940b38db202ca0d4c02f035103ce32b847101e60adc01781b5037601be0458c3f0b7601ba0ddc2b700621f2c39e87c10e721ca40178bab158a46e4038830b0df22da2079c2b700621f0401788c901e506d601789de83371f6c045402f862e06d401887c1005e23c4175413b8276066a0dac31700622b3433b8476828b13ec045412f9b46022a077ca47157e04bc4ec40a7958a293409789de80eb0dbc083407380e61a1c1838075014e091203ac073060e01d404c80a107960d0c46d40758d0e19fc4e58ad902bd01ce16381b90cfa1a1433f830706a60284077403d8d3a06d403980a1123e35e41a4803d250501ce0398891028a06d40dd875d1a0a06fc220846500e906fe59581b4828b06d403981bb11221d746828fe308ca117c03ac01b05b901ce0da807300ea05140df83bb1fc506fe33e925d1679051668288771ade14541a5407585020a0c6828307028a08d40af81bf11e601d46b741bf89b606d20ddc4e7006d06d6003804700e602dc1c284310b520e3c7d241ad8c7a1f42032c065011506a62cb85bb0cee2ad20d1c63d0445066670c84ef1cc903862e7842480e31b4c8d8819f00e1013633b804c804b00940704195804a11120c9c0250f6d0646012892a831300942b34187804a0cfa0c2c02511f505ee012881082e7009495b4171804a15ca0b6c02511d1) (ReplayFast.packedGroup 6 0x12644c14079800e018c01d92b1003a022c01b84bf00020d3c45089c112de014448b4063803a00ec44d80011372022c081801d000213d201ec001181d00ee00e808b00760694031808b0076069401e404d8102001a01ec0070002022c01b84bf181e013461f403b800e00ec958801d000204347788f7d007900ee000801d011620dc01d860d018d018e00088368077000400e808b0dc620da00dc01b003a022c00088e08013001c04080070d360f0c00480a5147e0c14545807e8013001c233803b083e0f0c031874d0c320024099807f003a00043f988250286081c03c4009800e0074233803b00c61d3430c8411083e0f0c05e8441041600245458079803a00043f98825022206dc50580851159018e031803b800e0f0c233801d0d3601e406b846f017a023c1ab80a500763482047c305157500ee00380d708de10f4233803b0e6a18645454079800e00740008037096604c201ec05d1c1100a622c8bb6803b001c05b803d0d36007468f8577006e01e401484670166021c0474079816e007403c40b7800e1a6c183835106ae0984874801d005200041c28f8d133202ce02e8e248053001c02280070d3600040238d1f0aee00dc18387ab00e60d441ab826105122a2c0148e8d1c4a3e34123808e815702ac2bf4047808e001a039c0070d3601cc0b240a984821fa2021c5c300a2114c021405f800e0004086861901c2017a045c007006e13740228abd0472022a053c687079636c48cb806301ae19ca045c95d000e00dc022805d0116000425f8ac5155a01442e1809f820e21043ad408b800e011404540938002495a047d2af000d023602e822f1cf1022e101822f12a901de003800d00021a6c0c38147003a01dc045822f013d022e0068147000204347f68076811301741178e1080ef001c00080370c3a00740868d21097e1c1403b8295011222544448cf100a2226a044c007000200dc25f8ee91bfe08f41228edf1dc6119c25484ad082205143b8821b155901de00380010e0a04346908037097e22344ba894903923ba46ff823d11ad00760228006801b001c02280070d1219fc6908077001a0004086801c80ef001c34d884309a601a202fc001003b01dc226400d800e348431182b3001a104c3448073136206c400e86a9087e0f7456a91c107c1003600382150d1200dc8d784ad0d521a941ee84ef00be00348888ad9238201cc0d783e080e33f9c71c823d1fbd00761aa85e5047e186a005c01d00e20224045823d0016386a045d03f09de3d7a044c245047e0662038c071048a08fc73540719cee08f4822401d849a1fb4123801c80df04fc802406d800e15dc84a822e80cb0154761405980b20512021c23100a2080c36a403f860e04e2014c307011d009e217818b1239001e05b81cf0232009c31c86d70dda14f405387a7037d001610b821d027e022a000c005000e10c4003800500020b742d48f96804b07ec823401d9ec64144277904a800f00a40028001072a0092002c86f000a469494a84d900021934002803708f60ccc7e1801d05ae02a403383cb0eaa1a340b585a3199615840c4856900da4834003832b050e1fc443090271faa030c2c7401d80021a64054400b9cde13bc73b400589b200dc000801d1bd5000601f887b007e019400291a50182012c26c803701f6002c23d80430aee000479f83d122aa0d8c2a28083050e1ee42f0805b032e3f4c7fb809303be2552021c03f001601c44fc800509b200dc53f806f0d32255413a91a5218e19548a680650182012c23d82870ab60224021406f807e001426c803700e229fc00589f9234a25548ee874f0d6e01940608083159a29b403786ff07a203ba038c03f00ca00148d280c109b200dc07d800b00e2020c04682870f72024c0d88fd0811b019400291a50182002c0388083007e136401b80fb011a06c435984ed01271ee44188f5d03fd023623d800b00ca00148d280c1009601c4041803f118e18f426c803701f6010c1e885a30e8e17343dc8461252620c2038c065000a469406086550d324534038808987a20f242d140718016001426c8699036246948638065009611ec02188b709d9010e32a8070807f11ec00291a509b20194025803f0a72000429e80431599000632a8577000219ac3428071825a0d745114043807e185403280fb000a002c154872d0dda14f48d2836d252219642ab403f807e002c0328005234a0db40608043010629c42e188b70f2901be00291a508f6136432a806f0d5a04b434283b7176501be00291a5157a019406084d90caa11ec40c80c30cea04b414e847f252d010e0328005234a11ec005836d018203ec038929d0b86010c09f8089040615e41ca890d00dd02266b4854f04d224c2038c47b0016019400284d9006e4694025803f03620a1c07d865501824a740218215025e089c840835f249605640a08747083210442c185e10b46320c0ce80c31275010e33c91a506da002c23d85c30086080c2bc839500df271c49f40438c721b0201fc005234a136432a8699229a00fc1e49296807f002c00284d90d3206c4032803f020a469432a914d0d6615dc025836d006e03ec23d8747092a0a1c021882d10ea3d9435087fa80870df43a38a23029e06541f0400580160194002802708f6079402189c7014d010e07d811b023e071c7d6400580ca03ec002800b038e))) (q (q (ReplayFast.packedGroup 6 0x41480b8aa90a5d00be0008f3711ee041449480f5022215dc40c861b0ad200bc01a8e431c72076c72980b7021a0c240924049819e303a01ac24314f203b2017ce67016a3ff2016c04500063b8c0008f91020e012c40c822f1cf241341218f37208d008e02e80631ce9000e001804480231a3c03540038002039c7718003021a028418186208007039c0178ee3000601fc721867f05c63e440168e5303b638e402491db004646fc66c81b1010a3704008817f031a399c0a681571c9a00d46fc407f81ce19fc0178ee300063e4403f8107017e04f40a080b7210a0c0473d8929011e043480b8e39041e0594068838d07f2016c20481a5153d01fe721807f125238e2073c0031c5600bc7718f91011e452407e90a701ce03ac09682d281db3e447f380a51fc900be771815122920284057802f0002429c92b80ed01d605c40e94151800638aa004c0091165047600481fc805f00240174007823a001a093c009024d035606a8006803f002400f4097812e001a0a7c0090c5d051e004879a819b002406641458012242a0a1c009108d050600486ae827f1d54003413d8012483a09dc20d000d04e63218006826f0024418413580124282099d095000d04be8478006825b002451341259fde001a091c82b000d04861f38006823f32a4003411b8d9e001a08cc4df000d04463358006820f199400341058d32001a07ec64f000d03e6326800681eb192c00340f389ca001a078c00911d503be004898e81c700245c740e180122dea069c00916fd032e004832e8193002419440c58012252a061c00914fd03060048a84817f167400340b780120a1a052c669000d02563378006812700244f7407b80122eaa03cc663000d012e3338006805b39e472181e31ca5000e0038ee300f6000c016807909be001c004864f00ae0f6c335804b06ba337490786af050e1a3c05b8a230002236407380e905a6057c39891e4805b00b47c34003805a3e1c0048f9105ae01ec00180571dc63e4415d80a50126001c02b807b01290296003825f02da074c24d925709ca0f6a049c49b02e101ee003802d1dc63e44334859d00f601e47bd82c1014a097c04981d2814b406c0918f4280f73b8c02281dd000201ea016c0a5017e00b41578078817f0004771807b92523dba016c1e1019200b403d81c2814b000405240b797ea3ec40918f30814b029405b8045000e3e440f681e71fce3efc334859d1fca075416081231e7502de92b8ee2814b24a47714085800e198433291db02d6063c042845c812b137c1ed408f80120b5a046c1ab1549022e00384df00b902160c8861f0361020603f900103d607a472191ab122901fe0ef81dd03b639e48d5901c80fb3cfc003407980120b5c7c840778012072c03e407382ca0e12032c39b0002405a031c23b0186301a02ac05d00da398a023c009019a03d2022c04511e200144eb895d01c6277a021c009036222dc06682871a7500fe00481b1116e03341438fce800b277c01f89b3008619e4486895d000a011a021c007007e26cc4ef80431056279402a85f7138101560048007008620ac4f289df007e26cc2e489e90c7203f42bb80548087277c01f804312b9017e26e8006807f277c01f895c808f011c4504055a45603e2023c0450b920dd4473403f800e00044e0810100aa0434450804713ae131476d8ee5194200fc334927d08a23ba42dc85491d5d011e00380011382040434c80470b9e054465e898280ab170c02a80070d3205ec4c1800104aa270202ac9d700022704478927c808f00244cb81b1128a0b6c06682871a760312021c9b30086011600089c0808707ec2e4880e807f02544e0403b980e01446038abd00c208ec678403780ba032a012c001180e2af4618805104063f248f3401da35e20640cd401b845e17140324019800e01740448e090cd2383a006cc0f00122e3c556809b13810026003801b003200340008045004a00243a0830500e6173c0868837003900960038019008a022c0d28009800e0064117800d0002011c6038239001200dc334805d004a3f9c08a8e3c804b001c00c822f001a00040238c070472002416a80370cd224a48df8f7d011a0f0c576401b800e00640068001008e301c00480370cd2022c00d8bdf034a1634022823908ce02347be8fe68037001c02280070032006c2c6800d0002011c6038459006e00243348467070a009200dc00d00790066003800d0002011c4dc8019008a006a00cc00700020064382800d1372170c023808b0d3605cc039897500761eba00cc007008a001c00680010012011c60389b90b86022c7d68975006e19a425f869b0472006c1018173021a331400c403b81160004092400d8116003408080070c22183c0458f81006d003604581010076011c02180070b7200dc0048669001a1a6c01f85cd15be2b4403b4043800e002401b8669001a16e4836403b800e00dc25f8041011500760038009006e19a438e80888037001c00480370cd200042338385010e266410190468013001c004869b0419002600392b1000200ec031800900862702004c007003a022c01d80792562002400d8063070e15dc000810d1e2e0154040805100fe35a4443805f1125020600392b100f2002401d801b003a00040868f1700aa018c4d3805f003a0004086808b0362266c778407f800e022c01b84bf00a2) (ReplayFast.packedGroup 6 0x94060827d000500160008005002e00a401280f9157a2b245568105025e08ec0198129153d001602280250052005c002801102462af413e80030b1a2b12001c001001e00a400b8301004a3ba47c4810d028a000c3ce8459153d001600080f5005a011402e822f003e001400c8f21103239b200cc00101550016000822f00ba0c042e7871d011200140aa810c802f009407c8019025e00440178119002d00be0008abd098a253c476808c802f009407c8019025e2af40088fb5002e18ec0228a7304fa19ec01740178002253c2c68aa48023000401280f9025e2af400780e3018a13140188035023204447918011125231a400b80da806b03142c680c28063000455e80e3098a043408c8ee48033009406080f9005a011402e822f00322064717402d800212fc0318105022100a60008025158a2ab4014802d0002009435185c3157a131450080c104f20cf43a5877923a100a603e8001016e009455e80630472000c902802900163e246888d13005f16cc8e840298126031413b8028805b03e4097401984fa08bc00c88431e2100a602e822f012d007693e809100390096012807d0002011413e8905067a1d2c6078091004f13146184025808a241403d40238082183c3088cf280430cec294401f9e6e46bc708400581aa001200bc2c100090056083800480270294002400f811e0012005c27904fa24b2003c00d021a1a8c65091d115820cf43a58105012212fc11d88231b7100160268007001e008c00280f3017e009c0368f96800b001c00280010166009a003c03b005a002c0038005001e004c07e82cd053e0b240118f9908921ae47c685691f2e08f411f85f11f22049c728400b800e002c00986530045002e2b8800e800f008c08c800f0026008c0038467009e0f0c00580cb021600540e68a3b0952004c0ad8491005e020a00ac023001e001c02783c30196004c2599102800f004c00283cb001e008c00a80070d1e005c00f84b32202440c14f8113028e0004932401f858a05c200ac0050029005e2548022802b008c03c8f91079600540b280b3010d005611c80248017119c02783c302e6032a002c00f000a007c011800b232e1d8c0348819015a1e02005c01f232e008c00b885f0ec6045440c8f910b2a005478a8f090042002c01a4017802e004a00fc013004603cc05f80178022001a002c0230232008c00b8e3f000a26dc00b8451000a015c01184bf0c72080c2e1801f180e1c2462a401f80a2027a00bcf910002043411c80611db5003e0098023000204640078017014606e486180d70bce18247c890a7047201843e440178092389200ac06108ce00547c881010051003e0248023095a12a42598119002612bc018801f002e011c83d800e802f1a1409d400f80260abc032839b002e0d640338e5b1c2a3984704803900a605bc06f81170db6003c0c081831eee323c725401f8026007c71b80470ef90126022808b0045011e00980bd029e04e2009c013007712cc011401d8f0a3b3200ac467243e3e42009c0230232013400e8abd0026259c148803b139d004e026801d002602cc01187630142210c0348f7d00ce206405780ad002a1e040e880611dfd00ee000803a804b06c42c78f68803b0134011801d005a009413e82391f2228ec08a805d1ca100be2e792ac8017119c0054025809a00b411c8f91009e0f0c51d802f003a004c01180a7022a38947c18279004a01e40b9816501922c5435d892e804b008c08a84491f2e08f47468f8c802302840088bd8803b007400080e2803b008c08c848d0026013401182391f22029c08a8467003a01e402a8f97040603ba00ec44902ca24a409b8f68802700040124005804603cc8cb881900d21d8c0338115003a02b40588013002e3e4488e8a0b000a230c2134025804a00b608c8022804f04343828eda804b013401184f500c208e47c881150261008e02280250096008c00081330aee009c5648c1118760694482848f23cd009e026800100b2131455680f7181d008e01280231f220ef40994023804a009c0258135206a36cc05b8211008a11442f785eb20660004090804d0d1a008c7bb8259005a17540de8059078a0edc22c8a091cbe067c1148233201a3afc41e870717c60fd454f402d95921b8c61d4025804e01340128a3b0015009e022802701ea046c05f80950d1a04140128001008e09f411c807b01c63e440288231029200b48154047804e046c05f80f5012a04140008025008a404c6c582310091009e09f85a3008a009c7bb83c501b1009e647811f0d1e1a34013804680b32af407b8c30808f06c445b8046809702fc08d4035935609f4070402f810e119c7c8402d9596312c59840238d1e323c01f8077191a009a010c07503f2301a005c2391f21001611c87b48007000c7718f371f22023c0018005014a002c77188190c3612a40108929005d008615d8170800b0114771800310320014011400b805a3e4400181430016168c088400b9dc6000c0008f371f223b8c00188190c360294256802109520e6c05e8167000202ec2598a190286023c086804b0c620b4c06580dd001603a401a404b9f22206430d802100020e6c05e81670286058401acc5b005f01c404080448043286440c8021002e0da41ae8367011e043c032803100b202ec116800a800b017c0018ee3006a00bc00240358002)) (q (ReplayFast.packedGroup 4 0x11404e80d2800f004403d8001000a00440038c0f18620404262802301221a043a5801c800f003c0038005008a005c0088923055e156446480030016092c2f0805b003236e40d14019802a059413586a6800f0004022827d029a000c009800d000a040c0088007004e071200bc011149a00040668045002200140d08c0f00f6040479282ac802b00540014011800a03dc0224005800a0112005c5a3000500165628003000a002c05f8043116e0824564400b802e014406080050016000c0098577007e22dc5008205046e004200bc001155900160018017017e2b242e180050aee18e456686770baa1ec200bc001002e014455640178002170c5568003002a004c2bb805d0476005c084821300e639a200bc001155a04340d98cc10da9004612080a91baa00aa004c0bf0005001613e80c080070004002800302020032002c00f00022ab4002800901810016008800506160a6c037807d157a1314802812b000603ec03e8083159a21ac5628503153d004600081b3000500260228a730cf606ac56240058002000c03e8abd000a003438280ff098a002413e80210472046495981c4800b00140008a01155a030402285c70c76010c87f40058002000c03e8abd01f60c2455680c1008a131413e802108b22d5c54f4003804a2b1400280450b1a) (q (ReplayFast.packedGroup 3 0x29341848bf1000600342e78099017204f40a54011800a1b8c022400f800a002c02280370079003600a8192800700540b240018002000c0078013038a000411d800c801f0054000800f0006004c0058005008a14dc228800d034a000c2bb8051199d003e0018577000a002c02281a5001e0004603823901c9003e02891e6801701140008015000615dc03d800b01c6001c0078051017e00440bd811c80230004001807b01c6003c02880bf000e001407881031209003e000807b0b86000c2bb8005034a155c3cc871f249a038a005c00100f6000c2bb80e30016014400291f10089002e00080030aee038c0038005017e) (ReplayFast.packedGroup 1 0x200240038c3b008a001404d800a8003001402280010c1a031c46440018002003c0808004800300440228001000a002c31e801b044a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31523 : (runProg 6 (evenMask 217) (s31523,get4 s31523 0) p31523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h99 h107 h110 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s31523 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4149 u84 84),Z7625,(R u1 Z5 1)⟩,⟨Z1051,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1051,Z1051⟩,⟨Z1925,(R Z5762 u114 114),Z1925,Z1925⟩,⟨(R (R u56 Z2902 56) u64 64),Z6734,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z261,(R (R (R Z4719 u63 63) u117 117) u127 127),Z261,Z261⟩,⟨Z1210,(R Z5347 u90 90),Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z6028,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),Z6881,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 Z456 12),Z5010,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u126 Z1535 126),(R Z5484 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2346 u110 110),Z6280,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3498,Z7098,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z5113 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,(R Z5604 u117 117),Z1753,Z1753⟩,⟨(R u56 Z2671 56),Z6480,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3754,(R (R Z7428 u16 16) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,Z7729,(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),Z5250,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,(R (R (R Z5827 u63 63) u114 114) u127 127),Z1966,Z1966⟩,⟨(R u121 Z2953 121),(R (R Z6780 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z297,(R (R (R Z4920 u63 63) u84 84) u127 127),Z297,Z297⟩,⟨(R u121 Z1279 121),(R Z5374 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u110 110),(R (R Z6111 u16 16) u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3317,(R (R Z6940 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z550 12),(R Z5045 u114 114),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1584,Z5511,Z1584,Z1584⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6326 u16 16) u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3546,Z7150,Z3546,Z3546⟩⟩,⟨⟨Z875,(R Z5133 u84 84),Z875,Z875⟩,⟨Z1830,Z5636,Z1830,Z1830⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6526,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3803,(R (R Z7464 u16 16) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4380,Z7806,(R u65 Z65 65)⟩,⟨Z1126,(R Z5294 u117 117),Z1126,Z1126⟩,⟨(R u71 Z2012 71),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R Z4950 u90 90),Z334,Z334⟩,⟨Z1375,(R (R (R Z5404 u90 90) u114 114) u117 117),Z1375,Z1375⟩,⟨Z2253,Z6155,Z2253,Z2253⟩,⟨Z3353,(R Z6999 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z644,(R (R Z5069 u84 84) u117 117),Z644,Z644⟩,⟨Z1634,(R Z5538 u117 117),Z1634,Z1634⟩,⟨(R u121 Z2547 121),Z6368,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,Z7242,Z3609,Z3609⟩⟩,⟨⟨Z932,(R (R (R Z5156 u63 63) u84 84) u127 127),Z932,Z932⟩,⟨(R u99 Z1852 99),Z5670,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u62 Z2781 62),Z6588,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,Z7497,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4560,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,Z5978,Z2067,Z2067⟩,⟨Z3106,(R Z6845 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4978 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5429,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2279,Z6212,Z2279,Z2279⟩,⟨Z3428,(R (R Z7076 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z703 u110 110),(R Z5091 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1694 65),Z5570,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2642 99),Z6428,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3663,Z7375,Z3663,Z3663⟩⟩,⟨⟨Z976,(R (R Z5183 u84 84) u117 117),Z976,Z976⟩,⟨Z1876,Z5715,Z1876,Z1876⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6688,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3914,Z7542,Z3914,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4164 u84 84),Z7639,(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),Z5214,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,(R Z5774 u114 114),Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R Z6738 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z269,(R (R Z4905 u84 84) u90 90),Z269,Z269⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5353 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),Z6890,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5015 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),Z5489,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2425 u63 63),(R (R Z6296 u16 16) u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3505,(R Z7118 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z827 1),(R Z5117 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1761 u114 114),(R Z5611 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2677 56),Z6492,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3762,(R (R Z7442 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4284 u90 90),(R Z7743 u28 28),(R u1 Z36 1)⟩,⟨Z1103,(R Z5264 u117 117),Z1103,Z1103⟩,⟨(R Z1974 u110 110),(R Z5833 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2958 121),(R (R Z6787 u16 16) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4933 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5378 u90 90) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6120,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3322,Z6953,Z3322,Z3322⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1600,Z5516,Z1600,Z1600⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6336 u16 16) u80 80),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3564,(R (R Z7191 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z884,(R Z5140 u84 84),Z884,Z884⟩,⟨Z1836,(R Z5641 u114 114),Z1836,Z1836⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6535 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3820,(R (R Z7475 u16 16) u80 80),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4404,Z7815,(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R Z5299 u114 114) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5886,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6818,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4960 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1388,Z1388⟩,⟨(R u12 Z2257 12),Z6166,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3375,(R (R Z7038 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z650,(R (R Z5074 u84 84) u90 90),Z650,Z650⟩,⟨Z1643,Z5544,Z1643,Z1643⟩,⟨Z2573,Z6384,Z2573,Z2573⟩,⟨Z3614,Z7280,Z3614,Z3614⟩⟩,⟨⟨Z943,(R (R Z5168 u84 84) u117 117),Z943,Z943⟩,⟨Z1856,(R Z5683 u117 117),Z1856,Z1856⟩,⟨(R u62 Z2789 62),Z6610,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3863,Z7510,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4624,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R Z5332 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,Z5988,Z2078,Z2078⟩,⟨Z3117,Z6859,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z418 65),(R Z4985 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R Z5450 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2294 u76 76),Z6232,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3443,(R (R Z7080 u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5096 u84 84) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2649 99),Z6440,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3675,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3675,Z3675⟩⟩,⟨⟨Z983,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z983,Z983⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R (R Z2877 u117 117) u127 127),Z6710,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4064,Z7562,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4196,(R Z7688 u28 28),(R u65 Z20 65)⟩,⟨Z1076,Z5227,Z1076,Z1076⟩,⟨Z1951,(R (R Z5782 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2944 57),Z6746,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z289,(R Z4909 u84 84),Z289,Z289⟩,⟨(R u57 Z1239 57),(R (R Z5359 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2157 u46 46),Z6058,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3204 126),Z6906,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z491 u90 90),Z5031,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1564,(R (R Z5495 u114 114) u117 117),Z1564,Z1564⟩,⟨Z2431,(R (R Z6305 u16 16) u80 80),Z2431,Z2431⟩,⟨Z3517,Z7126,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z847 65),(R Z5122 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5625,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2681,Z6502,Z2681,Z2681⟩,⟨Z3776,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4316,(R Z7761 u28 28),(R u1 Z40 1)⟩,⟨Z1112,(R Z5271 u114 114),Z1112,Z1112⟩,⟨(R u7 Z1981 7),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6793,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4938 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,(R (R Z5391 u90 90) u114 114),Z1352,Z1352⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z6130 u28 28),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3326,Z6978,Z3326,Z3326⟩⟩,⟨⟨Z621,(R Z5059 u84 84),Z621,Z621⟩,⟨(R Z1604 u127 127),Z5522,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z6348 u16 16) u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3570,(R (R Z7197 u16 16) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5146 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1844,(R Z5648 u117 117),Z1844,Z1844⟩,⟨Z2735,(R Z6552 u28 28),Z2735,Z2735⟩,⟨Z3829,(R (R Z7479 u16 16) u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4476,Z7846,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5308 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5959,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4967,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,Z5418,Z1392,Z1392⟩,⟨(R u12 Z2261 12),(R (R Z6176 u16 16) u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3384,Z7055,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5080 u84 84) u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1655 u80 80),Z5559,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2582,Z6398,Z2582,Z2582⟩,⟨Z3618,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5173 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1860,(R (R Z5692 u63 63) u127 127),Z1860,Z1860⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6660,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩,⟨Z3873,Z7520,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,(R (R Z5336 u90 90) u117 117),Z1177,Z1177⟩,⟨(R Z2082 u120 120),Z6008,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3121,Z6870,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z427 65),Z4992,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R Z5460 u117 117),Z1487,Z1487⟩,⟨Z2313,Z6245,Z2313,Z2313⟩,⟨Z3451,(R Z7085 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R Z5102 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R (R Z5586 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u99 Z2658 99),Z6450,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3710,(R (R Z7407 u16 16) u80 80),Z3710,Z3710⟩⟩,⟨⟨(R Z994 u28 28),(R Z5196 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1898,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1898,Z1898⟩,⟨(R u56 Z2885 56),Z6719,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z4092,Z7583,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4216,Z7708,(R u65 Z28 65)⟩,⟨Z1083,(R (R Z5234 u63 63) u127 127),Z1083,Z1083⟩,⟨Z1957,(R Z5817 u114 114),Z1957,Z1957⟩,⟨(R u57 Z2948 57),Z6771,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z293,(R Z4914 u84 84),Z293,Z293⟩,⟨(R u57 Z1254 57),(R (R Z5367 u90 90) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2162 u46 46),Z6092,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3302 126),(R (R Z6932 u16 16) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z5036 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1579 u63 63),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u107 Z2440 107),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,(R Z7135 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),(R Z5127 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5631 u63 63) u127 127),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u56 Z2685 56),Z6516,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3783,(R (R (R Z7452 u16 16) u28 28) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4344,Z7782,(R u1 Z45 1)⟩,⟨Z1121,(R Z5288 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z5855 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6801,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4942 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R (R Z5397 u90 90) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6148,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3337,Z6990,Z3337,Z3337⟩⟩,⟨⟨Z629,(R Z5065 u84 84),Z629,Z629⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5530,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6358,Z2507,Z2507⟩,⟨Z3591,Z7204,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5151 u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u99 Z1848 99),Z5661,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2772,(R Z6564 u28 28),Z2772,Z2772⟩,⟨Z3835,(R (R Z7486 u16 16) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4516,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1148 7),(R Z5315 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2044 56),(R (R Z5970 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3092 u64 64),(R Z6839 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4972,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5424,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2271 107),Z6192,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3422,(R (R Z7071 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z695,(R (R (R Z5084 u84 84) u90 90) u117 117),Z695,Z695⟩,⟨Z1659,Z5564,Z1659,Z1659⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3635,(R Z7322 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5178 u84 84) u114 114),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1864,(R Z5703 u117 117),Z1864,Z1864⟩,⟨(R u56 Z2829 56),Z6675,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3877,(R Z7527 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1197 56),(R Z5342 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2102 57),Z6020,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6876,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z436,Z5000,Z436,Z436⟩,⟨Z1497,Z5468,Z1497,Z1497⟩,⟨Z2336,(R Z6256 u28 28),Z2336,Z2336⟩,⟨Z3458,Z7090,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),(R Z5108 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z5596,Z1735,Z1735⟩,⟨(R u56 Z2667 56),Z6460,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3733,(R (R Z7417 u16 16) u80 80),Z3733,Z3733⟩⟩,⟨⟨Z1044,(R (R Z5202 u90 90) u114 114),Z1044,Z1044⟩,⟨(R Z1920 u117 117),(R Z5748 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2894 56),Z6726,(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨(R Z4123 u84 84),(R Z7593 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4151 u84 84),Z7628,(R u1 Z6 1)⟩,⟨Z1054,Z5208,Z1054,Z1054⟩,⟨Z1928,(R (R Z5767 u63 63) u127 127),Z1928,Z1928⟩,⟨(R (R u56 Z2904 56) u64 64),Z6735,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z264,(R (R (R Z4720 u63 63) u117 117) u127 127),Z264,Z264⟩,⟨Z1222,(R (R Z5348 u90 90) u117 117),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6036,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6886 u16 16) u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z459,(R (R Z5011 u63 63) u127 127),Z459,Z459⟩,⟨(R u126 Z1536 126),Z5486,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2347,Z6284,Z2347,Z2347⟩,⟨Z3500,Z7099,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R (R Z5607 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u56 Z2672 56),Z6484,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3756,(R (R (R Z7434 u16 16) u28 28) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4256 u90 90),(R Z7733 u28 28),(R u65 Z33 65)⟩,⟨(R Z1100 u30 30),Z5251,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1969,(R Z5828 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2954 121),(R (R Z6782 u16 16) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4921 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R Z5375 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R (R Z6112 u16 16) u80 80),Z2186,Z2186⟩,⟨Z3319,(R (R Z6941 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1585,Z5513,Z1585,Z1585⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6327 u16 16) u80 80),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3547,Z7168,Z3547,Z3547⟩⟩,⟨⟨Z877,(R Z5136 u84 84),Z877,Z877⟩,⟨Z1831,(R (R Z5637 u63 63) u127 127),Z1831,Z1831⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6528,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3805,(R (R Z7465 u16 16) u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4392,Z7808,(R u65 Z66 65)⟩,⟨Z1127,Z5296,Z1127,Z1127⟩,⟨(R u71 Z2013 71),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z6813,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R (R Z5406 u90 90) u114 114),Z1376,Z1376⟩,⟨Z2254,Z6162,Z2254,Z2254⟩,⟨Z3357,Z7003,Z3357,Z3357⟩⟩,⟨⟨Z646,(R Z5071 u84 84),Z646,Z646⟩,⟨Z1637,Z5540,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6370,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z7243,Z3610,Z3610⟩⟩,⟨⟨Z938,(R Z5165 u84 84),Z938,Z938⟩,⟨(R u99 Z1853 99),(R (R Z5671 u63 63) u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6592,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3860,Z7499,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4564,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1165 71),(R Z5327 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z5980,Z2071,Z2071⟩,⟨Z3114,(R Z6846 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z398 1),Z4981,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z5430 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2280,Z6216,Z2280,Z2280⟩,⟨Z3433,(R (R Z7077 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5092 u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5571 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,Z6430,Z2643,Z2643⟩,⟨Z3665,Z7390,Z3665,Z3665⟩⟩,⟨⟨Z977,(R Z5185 u84 84),Z977,Z977⟩,⟨Z1879,(R (R Z5716 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6692,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4052 u84 84),Z7553,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4168 u84 84) u114 114),Z7641,(R u1 Z16 1)⟩,⟨(R Z1073 u117 117),(R Z5216 u114 114),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1940,(R (R Z5775 u114 114) u117 117),Z1940,Z1940⟩,⟨(R u57 Z2941 57),Z6739,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,(R Z4906 u84 84),Z270,Z270⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5355 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z6048,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),Z6895,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z488 u76 76),Z5019,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,(R Z5490 u117 117),Z1553,Z1553⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z6298 u16 16) u80 80),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3509,Z7120,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z840 65),(R Z5119 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u114 114),(R Z5613 u117 117),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2678 56),(R Z6495 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3763,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4288 u90 90),(R Z7744 u28 28),(R u1 Z37 1)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R Z1975 u110 110),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2959 121),(R (R Z6788 u16 16) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),(R Z5380 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2219 107),Z6124,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3323,Z6955,Z3323,Z3323⟩⟩,⟨⟨Z599,(R (R Z5056 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1601 u127 127),(R Z5517 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2485,(R (R Z6340 u16 16) u80 80),Z2485,Z2485⟩,⟨Z3566,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z885,(R Z5141 u84 84),Z885,Z885⟩,⟨Z1837,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1837,Z1837⟩,⟨Z2723,(R Z6536 u28 28),Z2723,Z2723⟩,⟨Z3823,(R (R Z7476 u16 16) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u117 117),Z7835,(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5301 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5930,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3046 121),(R Z6819 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4964,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,(R (R Z5413 u90 90) u117 117),Z1389,Z1389⟩,⟨(R u12 Z2258 12),Z6168,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3376,Z7041,Z3376,Z3376⟩⟩,⟨⟨Z651,(R (R Z5075 u84 84) u90 90),Z651,Z651⟩,⟨Z1650,(R Z5545 u114 114),Z1650,Z1650⟩,⟨Z2576,Z6386,Z2576,Z2576⟩,⟨Z3615,(R (R Z7293 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨Z954,(R Z5170 u84 84),Z954,Z954⟩,⟨Z1857,Z5685,Z1857,Z1857⟩,⟨(R u62 Z2790 62),Z6622,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3864,(R Z7512 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z194,(R Z4628 u114 114),Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z5333 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R Z5992 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3118,Z6860,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z421 65),Z4986,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R (R Z5453 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R (R Z6236 u16 16) u80 80),Z2295,Z2295⟩,⟨Z3445,Z7082,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z5097 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5577 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2651 99),Z6442,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3677,(R (R Z7403 u16 16) u80 80),Z3677,Z3677⟩⟩,⟨⟨Z986,(R (R (R Z5192 u63 63) u84 84) u127 127),Z986,Z986⟩,⟨Z1894,(R Z5738 u114 114),Z1894,Z1894⟩,⟨(R u56 Z2881 56),Z6712,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z4076,Z7563,Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4200,(R Z7693 u28 28),(R u65 Z21 65)⟩,⟨Z1077,(R Z5229 u114 114),Z1077,Z1077⟩,⟨Z1953,(R Z5784 u117 117),Z1953,Z1953⟩,⟨(R u57 Z2945 57),(R (R Z6749 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,(R Z4910 u84 84),Z290,Z290⟩,⟨(R u57 Z1242 57),(R Z5361 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),Z6068,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3206 126),Z6920,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5032 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1574,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1574,Z1574⟩,⟨(R u107 Z2432 107),(R (R Z6307 u16 16) u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,(R Z7128 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5123 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5626 u114 114),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2682,Z6504,Z2682,Z2682⟩,⟨Z3778,(R (R (R Z7449 u16 16) u28 28) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4328,(R Z7764 u28 28),(R u1 Z41 1)⟩,⟨Z1114,(R Z5273 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6794,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4939 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R (R Z5393 u90 90) u117 117),Z1358,Z1358⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6136,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3331,Z6980,Z3331,Z3331⟩⟩,⟨⟨Z623,(R Z5060 u84 84),Z623,Z623⟩,⟨(R Z1605 u127 127),Z5524,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6350,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3572,(R (R Z7198 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u99 Z1845 99),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2740,(R Z6555 u28 28),Z2740,Z2740⟩,⟨Z3830,(R (R Z7481 u16 16) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4484,Z7848,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2036 56),Z5960,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z3059 121),Z6834,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4968,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,Z5419,Z1393,Z1393⟩,⟨(R u12 Z2262 12),Z6180,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3385,(R (R Z7068 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5081 u84 84) u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1656 u80 80),(R Z5560 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2584,Z6400,Z2584,Z2584⟩,⟨Z3619,(R (R Z7301 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5174 u84 84) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1861,(R Z5696 u114 114),Z1861,Z1861⟩,⟨Z2825,Z6664,Z2825,Z2825⟩,⟨Z3874,Z7521,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4676 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1182,Z1182⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨Z3123,Z6872,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z428 65),Z4994,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,(R (R Z5463 u63 63) u127 127),Z1490,Z1490⟩,⟨(R Z2316 u46 46),Z6248,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3452,Z7086,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),(R Z5103 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,Z5590,Z1726,Z1726⟩,⟨(R u99 Z2659 99),Z6452,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3712,(R (R Z7409 u16 16) u80 80),Z3712,Z3712⟩⟩,⟨⟨(R Z996 u28 28),(R Z5198 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1899,(R Z5743 u117 117),Z1899,Z1899⟩,⟨(R u56 Z2888 56),Z6720,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z4096,Z7584,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4224,Z7723,(R u65 Z29 65)⟩,⟨Z1086,(R Z5241 u114 114),Z1086,Z1086⟩,⟨Z1960,(R Z5819 u117 117),Z1960,Z1960⟩,⟨(R u121 Z2950 121),Z6774,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z294,(R (R Z4915 u84 84) u114 114),Z294,Z294⟩,⟨(R u121 Z1274 121),(R Z5368 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z6094,Z2171,Z2171⟩,⟨(R u126 Z3303 126),(R (R Z6933 u16 16) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 Z538 107),Z5040,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1580,(R (R Z5508 u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2451 u127 127),(R (R Z6316 u16 16) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3531,(R Z7136 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z856 65),(R Z5128 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5632 u114 114),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2686,Z6518,Z2686,Z2686⟩,⟨Z3784,(R (R Z7455 u16 16) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4348 u114 114),Z7784,(R u65 Z62 65)⟩,⟨Z1123,Z5290,Z1123,Z1123⟩,⟨(R u7 Z1997 7),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6802,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4944 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R (R Z5399 u90 90) u117 117),Z1369,Z1369⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6150,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3341,(R Z6993 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z631,(R Z5066 u84 84),Z631,Z631⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5531 u63 63) u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z6359,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,Z7210,Z3595,Z3595⟩⟩,⟨⟨Z917,(R Z5152 u84 84),Z917,Z917⟩,⟨(R u99 Z1849 99),(R (R Z5662 u63 63) u127 127),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6572,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3840,Z7490,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z160,Z4524,Z160,Z160⟩,⟨(R u7 Z1149 7),(R Z5319 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2047 56),(R (R Z5972 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6840 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4973 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5425 u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2273 107),(R Z6195 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3424,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5086 u84 84) u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5565 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6408,Z2620,Z2620⟩,⟨Z3653,(R Z7333 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z971,(R (R (R Z5179 u84 84) u114 114) u117 117),Z971,Z971⟩,⟨Z1870,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1870,Z1870⟩,⟨(R u56 Z2831 56),Z6680,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3878,(R Z7529 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1198 56),(R Z5344 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6022,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6877,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z440,(R (R Z5001 u63 63) u127 127),Z440,Z440⟩,⟨Z1498,(R Z5469 u117 117),Z1498,Z1498⟩,⟨(R Z2342 u110 110),Z6260,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3488,Z7091,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5109 u84 84) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5601,Z1740,Z1740⟩,⟨Z2668,Z6464,Z2668,Z2668⟩,⟨Z3737,(R (R Z7418 u16 16) u80 80),Z3737,Z3737⟩⟩,⟨⟨Z1046,(R Z5203 u90 90),Z1046,Z1046⟩,⟨(R Z1921 u117 117),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2897 56),Z6727,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z4124 u84 84),(R Z7595 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4152 u84 84),(R Z7633 u28 28),(R u1 Z7 1)⟩,⟨Z1060,Z5211,Z1060,Z1060⟩,⟨Z1930,(R Z5768 u114 114),Z1930,Z1930⟩,⟨(R u57 Z2938 57),Z6736,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z267,(R (R Z4732 u63 63) u127 127),Z267,Z267⟩,⟨(R Z1229 u84 84),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6040,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3195 126),Z6887,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z473,Z5013,Z473,Z473⟩,⟨(R u126 Z1541 126),(R (R Z5487 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3501,Z7102,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R Z5115 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u114 114),Z5609,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2673 56),Z6486,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3759,(R (R Z7438 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4260 u90 90),(R Z7736 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1101 u30 30),(R Z5254 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1971 u110 110),Z5830,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2955 121),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4927,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1282 u90 90),(R (R Z5376 u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2187 u110 110),Z6114,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3320,(R (R Z6942 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5050 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1590,Z5514,Z1590,Z1590⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z6328 u16 16) u80 80),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3550,Z7176,Z3550,Z3550⟩⟩,⟨⟨Z879,(R (R (R Z5137 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨Z1833,(R Z5638 u114 114),Z1833,Z1833⟩,⟨(R (R Z2716 u84 84) u114 114),Z6530,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3806,(R (R Z7466 u16 16) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4396,Z7809,(R u65 Z67 65)⟩,⟨Z1128,(R (R Z5297 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5868 u63 63) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3020 57),Z6814,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4953,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),Z1378,Z1378⟩,⟨(R u12 Z2255 12),Z6163,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3372,Z7012,Z3372,Z3372⟩⟩,⟨⟨Z647,(R (R (R Z5072 u63 63) u84 84) u127 127),Z647,Z647⟩,⟨Z1639,(R (R Z5541 u63 63) u127 127),Z1639,Z1639⟩,⟨(R (R Z2556 u114 114) u117 117),Z6380,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3611,(R Z7255 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z940,(R (R Z5166 u84 84) u114 114),Z940,Z940⟩,⟨(R u99 Z1854 99),Z5680,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6596,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3861,(R Z7502 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4568 u114 114),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1167 71),(R Z5328 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z5984,Z2074,Z2074⟩,⟨Z3115,Z6857,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z405 1),Z4983,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,(R (R Z5442 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2282,Z6224,Z2282,Z2282⟩,⟨Z3437,(R (R Z7078 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z705,(R Z5094 u84 84),Z705,Z705⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5573 u114 114) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2645 99),Z6432,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3666,(R (R Z7398 u16 16) u80 80),Z3666,Z3666⟩⟩,⟨⟨Z980,(R (R (R Z5186 u63 63) u84 84) u127 127),Z980,Z980⟩,⟨Z1885,(R (R Z5731 u63 63) u127 127),Z1885,Z1885⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6698,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4056,Z7557,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4184 u84 84),(R Z7648 u28 28),(R u1 Z17 1)⟩,⟨(R Z1074 u117 117),(R Z5218 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1945 u46 46),(R Z5777 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2942 57),Z6743,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z287,(R Z4907 u84 84),Z287,Z287⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5356 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨(R u126 Z3201 126),Z6903,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5020 u63 63) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1554,(R (R Z5493 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u107 Z2428 107),(R (R Z6300 u16 16) u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,Z7123,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z843 65),(R Z5120 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u114 114),Z5615,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2679 56),(R Z6496 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3764,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7746 u28 28),(R u1 Z38 1)⟩,⟨Z1106,(R (R Z5267 u63 63) u127 127),Z1106,Z1106⟩,⟨(R Z1976 u110 110),(R (R Z5837 u63 63) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2960 121),(R (R Z6789 u16 16) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4936 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6126,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3324,Z6957,Z3324,Z3324⟩⟩,⟨⟨Z609,(R (R Z5057 u84 84) u90 90),Z609,Z609⟩,⟨(R Z1602 u127 127),Z5519,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2488,(R (R Z6342 u16 16) u80 80),Z2488,Z2488⟩,⟨Z3568,(R (R Z7194 u16 16) u80 80),Z3568,Z3568⟩⟩,⟨⟨Z887,(R (R Z5142 u84 84) u114 114),Z887,Z887⟩,⟨(R Z1839 u35 35),(R Z5643 u117 117),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2729,(R Z6548 u28 28),Z2729,Z2729⟩,⟨Z3827,(R (R Z7477 u16 16) u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4416,Z7844,(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5947,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6824,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4965 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1390,Z1390⟩,⟨Z2259,Z6172,Z2259,Z2259⟩,⟨Z3378,Z7044,Z3378,Z3378⟩⟩,⟨⟨Z652,(R (R Z5076 u84 84) u90 90),Z652,Z652⟩,⟨(R Z1653 u80 80),Z5549,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2579,Z6392,Z2579,Z2579⟩,⟨Z3616,(R (R Z7294 u16 16) u80 80),Z3616,Z3616⟩⟩,⟨⟨Z958,(R (R (R Z5171 u63 63) u84 84) u127 127),Z958,Z958⟩,⟨Z1858,(R (R Z5686 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u62 Z2792 62),Z6626,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3866,Z7517,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5334 u90 90) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z5996,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3119,Z6861,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z422 65),Z4989,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1484,(R Z5458 u114 114),Z1484,Z1484⟩,⟨Z2308,Z6240,Z2308,Z2308⟩,⟨Z3446,Z7083,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5098 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5580 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u99 Z2655 99),Z6446,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3707,(R (R Z7405 u16 16) u80 80),Z3707,Z3707⟩⟩,⟨⟨Z989,(R Z5193 u90 90),Z989,Z989⟩,⟨Z1895,(R (R Z5739 u114 114) u117 117),Z1895,Z1895⟩,⟨(R u56 Z2882 56),(R (R Z6716 u16 16) u80 80),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z4080,(R Z7578 u28 28),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4208,(R Z7695 u28 28),(R u65 Z22 65)⟩,⟨Z1079,(R Z5231 u117 117),Z1079,Z1079⟩,⟨Z1954,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R Z6754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,(R Z4911 u84 84),Z291,Z291⟩,⟨(R u57 Z1248 57),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,Z6082,Z2160,Z2160⟩,⟨(R u126 Z3208 126),(R Z6922 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,Z5034,Z493,Z493⟩,⟨(R Z1577 u63 63),(R Z5499 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u107 Z2434 107),(R (R Z6308 u16 16) u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3521,(R Z7129 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),(R Z5125 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5627,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u56 Z2683 56),Z6512,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3780,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4332,(R Z7765 u28 28),(R u1 Z42 1)⟩,⟨Z1118,Z5275,Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),Z6795,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4940 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1359,(R Z5395 u90 90),Z1359,Z1359⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6139,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3333,(R Z6982 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z625,(R Z5061 u84 84),Z625,Z625⟩,⟨Z1606,Z5525,Z1606,Z1606⟩,⟨(R (R Z2504 u80 80) u110 110),Z6352,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3574,(R (R Z7200 u16 16) u80 80),Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5149 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u99 Z1846 99),(R (R Z5652 u63 63) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2741,(R Z6560 u28 28),Z2741,Z2741⟩,⟨Z3832,(R (R Z7484 u16 16) u80 80),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4488,Z7851,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5964,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6835,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4969,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,Z5420,Z1427,Z1427⟩,⟨(R u107 Z2269 107),Z6184,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3386,(R (R Z7069 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1657 u80 80),Z5561,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2585,Z6402,Z2585,Z2585⟩,⟨Z3620,(R (R Z7302 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5176 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1862,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1862,Z1862⟩,⟨(R u56 Z2826 56),Z6668,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3875,(R Z7522 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4680 u114 114) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R Z5340 u90 90),Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6012,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3124,Z6874,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z430 65),Z4995,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,Z5466,Z1495,Z1495⟩,⟨(R Z2318 u46 46),Z6252,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3454,Z7087,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),(R Z5105 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z5592 u114 114),Z1729,Z1729⟩,⟨Z2661,(R Z6455 u28 28),Z2661,Z2661⟩,⟨Z3713,(R (R Z7412 u16 16) u80 80),Z3713,Z3713⟩⟩,⟨⟨Z1023,(R Z5200 u90 90),Z1023,Z1023⟩,⟨Z1902,Z5745,Z1902,Z1902⟩,⟨(R u56 Z2890 56),Z6723,(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨(R Z4100 u114 114),Z7586,(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4228,Z7725,(R u65 Z30 65)⟩,⟨Z1088,Z5245,Z1088,Z1088⟩,⟨Z1962,Z5821,Z1962,Z1962⟩,⟨(R u121 Z2951 121),Z6777,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z295,(R Z4916 u84 84),Z295,Z295⟩,⟨(R u121 Z1276 121),(R Z5371 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z6098,Z2177,Z2177⟩,⟨(R u126 Z3306 126),(R (R Z6934 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5041 u63 63) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1581,Z5509,Z1581,Z1581⟩,⟨Z2454,(R (R Z6320 u16 16) u80 80),Z2454,Z2454⟩,⟨Z3534,Z7141,Z3534,Z3534⟩⟩,⟨⟨Z859,(R Z5130 u84 84),Z859,Z859⟩,⟨Z1818,Z5633,Z1818,Z1818⟩,⟨Z2700,Z6520,Z2700,Z2700⟩,⟨Z3789,(R (R Z7462 u16 16) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4356 u117 117),Z7796,(R u65 Z63 65)⟩,⟨Z1124,(R (R Z5291 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u71 Z2007 71),(R (R Z5858 u114 114) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6804,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4945 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨(R u107 Z2238 107),Z6152,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3351,(R Z6995 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z632,(R (R Z5067 u84 84) u114 114),Z632,Z632⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5535,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6360,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z7227,Z3596,Z3596⟩⟩,⟨⟨Z921,(R (R Z5153 u84 84) u117 117),Z921,Z921⟩,⟨(R u99 Z1850 99),Z5664,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u62 Z2777 62),Z6580,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3854,(R Z7491 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4528,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1158 71),(R Z5320 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z5974,Z2058,Z2058⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6843 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4975 u117 117),Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5426,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2274 107),(R Z6196 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3425,(R (R Z7073 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5566 u114 114),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2635,(R Z6412 u28 28),Z2635,Z2635⟩,⟨Z3656,Z7347,Z3656,Z3656⟩⟩,⟨⟨Z973,(R (R Z5181 u84 84) u114 114),Z973,Z973⟩,⟨Z1871,(R (R Z5707 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2837,Z6682,Z2837,Z2837⟩,⟨Z3879,Z7533,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4708 u63 63) u127 127),Z247,Z247⟩,⟨(R u56 Z1200 56),(R Z5345 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2115 121),Z6024,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6879,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z452 12),Z5005,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1499,Z5471,Z1499,Z1499⟩,⟨(R Z2344 u110 110),Z6272,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3489,Z7096,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z751 71),(R Z5110 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R Z5602 u114 114),Z1743,Z1743⟩,⟨Z2669,Z6472,Z2669,Z2669⟩,⟨Z3738,(R (R Z7421 u16 16) u80 80),Z3738,Z3738⟩⟩,⟨⟨Z1047,(R (R Z5204 u90 90) u117 117),Z1047,Z1047⟩,⟨(R Z1923 u117 117),(R (R Z5752 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6732,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7607,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4160 u84 84),Z7637,(R u1 Z11 1)⟩,⟨Z1070,Z5212,Z1070,Z1070⟩,⟨Z1931,(R (R Z5773 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6737,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,(R Z4904 u84 84),Z268,Z268⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5352 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6044 u16 16) u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3197 126),Z6889,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z484,Z5014,Z484,Z484⟩,⟨(R u126 Z1542 126),(R Z5488 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2403,(R (R Z6294 u16 16) u80 80),Z2403,Z2403⟩,⟨Z3503,Z7103,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z825 1),(R Z5116 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1760,Z5610,Z1760,Z1760⟩,⟨Z2676,Z6488,Z2676,Z2676⟩,⟨Z3760,(R (R Z7439 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R Z4276 u90 90),(R Z7737 u28 28),Z35⟩,⟨(R Z1102 u30 30),(R (R Z5257 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1972 u110 110),(R (R Z5831 u63 63) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2957 121),(R (R Z6785 u16 16) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4931 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5377 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2188 u110 110),Z6118,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3321,(R Z6949 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z5052 u117 117),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1591,(R Z5515 u114 114),Z1591,Z1591⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6332 u16 16) u80 80),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3563,(R Z7178 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z882,(R Z5138 u84 84),Z882,Z882⟩,⟨Z1834,(R (R Z5639 u114 114) u117 117),Z1834,Z1834⟩,⟨(R (R Z2717 u84 84) u120 120),Z6532,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3809,(R (R Z7474 u16 16) u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4400 u114 114),Z7810,(R u65 Z68 65)⟩,⟨Z1129,(R Z5298 u114 114),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6816,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4955,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,(R (R Z5408 u90 90) u117 117),Z1384,Z1384⟩,⟨Z2256,Z6164,Z2256,Z2256⟩,⟨Z3373,Z7037,Z3373,Z3373⟩⟩,⟨⟨Z649,(R (R Z5073 u84 84) u90 90),Z649,Z649⟩,⟨Z1641,Z5543,Z1641,Z1641⟩,⟨Z2561,Z6382,Z2561,Z2561⟩,⟨Z3613,Z7278,Z3613,Z3613⟩⟩,⟨⟨Z942,(R Z5167 u84 84),Z942,Z942⟩,⟨Z1855,(R Z5681 u114 114),Z1855,Z1855⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6600,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3862,Z7508,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4588 u63 63) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z5330 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),Z5986,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3116,Z6858,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z415 65),Z4984,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),Z5447,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2285,Z6228,Z2285,Z2285⟩,⟨Z3439,(R (R Z7079 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),(R Z5095 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5575 u114 114),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2647 99),Z6436,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3670,(R (R Z7400 u16 16) u80 80),Z3670,Z3670⟩⟩,⟨⟨Z982,(R (R Z5188 u84 84) u117 117),Z982,Z982⟩,⟨Z1888,(R Z5732 u114 114),Z1888,Z1888⟩,⟨(R (R Z2876 u120 120) u127 127),Z6708,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4060 u90 90),Z7559,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4192 u90 90),(R Z7650 u28 28),(R u1 Z18 1)⟩,⟨(R Z1075 u117 117),(R (R Z5221 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1949 u46 46),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2943 57),Z6744,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z288,(R Z4908 u84 84),Z288,Z288⟩,⟨Z1235,(R (R Z5357 u90 90) u114 114),Z1235,Z1235⟩,⟨Z2151,Z6056,Z2151,Z2151⟩,⟨(R u126 Z3203 126),Z6905,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5029,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1558,(R Z5494 u114 114),Z1558,Z1558⟩,⟨Z2429,(R (R Z6304 u16 16) u80 80),Z2429,Z2429⟩,⟨Z3515,Z7124,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5121 u84 84) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u114 114),(R (R Z5616 u63 63) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2680,Z6500,Z2680,Z2680⟩,⟨Z3775,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4313,(R Z7757 u28 28),(R u1 Z39 1)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z1977,(R Z5838 u114 114),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z6791 u16 16) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4937 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R Z5390 u90 90),Z1341,Z1341⟩,⟨(R u107 Z2222 107),Z6128,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3325,(R Z6972 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z620,(R Z5058 u84 84),Z620,Z620⟩,⟨(R Z1603 u127 127),(R (R Z5520 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2501 u110 110),(R (R Z6344 u16 16) u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3569,(R (R Z7196 u16 16) u80 80),Z3569,Z3569⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5143 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1841 u35 35),Z5645,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨Z2732,(R Z6549 u28 28),Z2732,Z2732⟩,⟨Z3828,(R (R Z7478 u16 16) u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4420 u63 63) u127 127),Z7845,Z87⟩,⟨(R u7 Z1139 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5956,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6825,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4966,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1391,Z1391⟩,⟨(R u12 Z2260 12),(R (R Z6174 u16 16) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3382,(R (R Z7053 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z657,(R (R Z5078 u84 84) u90 90),Z657,Z657⟩,⟨Z1654,(R (R Z5550 u63 63) u127 127),Z1654,Z1654⟩,⟨Z2581,Z6394,Z2581,Z2581⟩,⟨Z3617,(R (R Z7295 u16 16) u80 80),Z3617,Z3617⟩⟩,⟨⟨Z961,(R (R Z5172 u84 84) u114 114),Z961,Z961⟩,⟨Z1859,Z5691,Z1859,Z1859⟩,⟨(R u126 Z2818 126),Z6656,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3868,Z7518,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4648 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5335 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),Z6000,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3120,Z6869,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4990 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,Z5459,Z1485,Z1485⟩,⟨Z2310,Z6244,Z2310,Z2310⟩,⟨Z3449,Z7084,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1723,Z1723⟩,⟨(R u99 Z2656 99),Z6448,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3708,(R (R Z7406 u16 16) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R Z992 u28 28),(R Z5195 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1897,(R Z5741 u114 114),Z1897,Z1897⟩,⟨(R u56 Z2884 56),Z6717,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z4084,Z7582,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4212,Z7699,(R u65 Z23 65)⟩,⟨Z1082,Z5233,Z1082,Z1082⟩,⟨Z1956,(R (R Z5788 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u57 Z2947 57),(R (R Z6764 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,(R Z4913 u84 84),Z292,Z292⟩,⟨(R u57 Z1253 57),(R Z5363 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2161 u46 46),Z6084,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6926,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5035 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1578 u63 63),(R (R Z5502 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u107 Z2438 107),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3522,(R Z7132 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5630,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u56 Z2684 56),Z6514,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3782,(R (R (R Z7451 u16 16) u28 28) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,(R Z7768 u28 28),(R u1 Z44 1)⟩,⟨Z1119,(R (R Z5276 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R (R Z5853 u114 114) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4941 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6140,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3335,Z6988,Z3335,Z3335⟩⟩,⟨⟨Z628,(R Z5063 u84 84),Z628,Z628⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5526 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6356,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3589,Z7203,Z3589,Z3589⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5150 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u99 Z1847 99),Z5653,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2744,(R Z6562 u28 28),Z2744,Z2744⟩,⟨Z3833,(R (R Z7485 u16 16) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,(R Z4492 u114 114),Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5313 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2042 56),Z5968,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3071,Z6837,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),Z4971,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5423,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2270 107),Z6188,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3388,(R (R Z7070 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z683,(R (R Z5083 u84 84) u90 90),Z683,Z683⟩,⟨(R Z1658 u80 80),(R Z5562 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2586,Z6404,Z2586,Z2586⟩,⟨Z3632,(R (R Z7303 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1863,Z5700,Z1863,Z1863⟩,⟨(R u56 Z2828 56),Z6672,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3876,(R Z7525 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4688 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1195 56),(R Z5341 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2100 57),Z6016,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6875,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4996 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,(R Z5467 u114 114),Z1496,Z1496⟩,⟨(R Z2320 u46 46),(R Z6255 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3456,Z7089,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R Z5107 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R Z5594 u117 117),Z1734,Z1734⟩,⟨Z2666,(R Z6456 u28 28),Z2666,Z2666⟩,⟨Z3715,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3715,Z3715⟩⟩,⟨⟨Z1032,(R Z5201 u90 90),Z1032,Z1032⟩,⟨Z1919,(R (R Z5746 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u56 Z2891 56),Z6725,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨(R (R Z4120 u63 63) u127 127),Z7587,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4240 u117 117),Z7728,(R u65 Z31 65)⟩,⟨Z1095,(R (R Z5246 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1963,(R (R Z5824 u114 114) u117 117),Z1963,Z1963⟩,⟨(R u121 Z2952 121),(R (R Z6779 u16 16) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z296,(R Z4919 u84 84),Z296,Z296⟩,⟨(R u121 Z1277 121),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u110 110),Z6100,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R (R Z6936 u16 16) u28 28) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5043 u114 114) u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1582,Z5510,Z1582,Z1582⟩,⟨Z2459,(R (R Z6325 u16 16) u80 80),Z2459,Z2459⟩,⟨Z3545,Z7148,Z3545,Z3545⟩⟩,⟨⟨Z864,(R (R Z5132 u84 84) u114 114),Z864,Z864⟩,⟨Z1829,(R Z5634 u117 117),Z1829,Z1829⟩,⟨(R (R Z2713 u114 114) u120 120),Z6524,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3801,(R (R Z7463 u16 16) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4376,Z7803,(R u65 Z64 65)⟩,⟨Z1125,(R Z5292 u114 114),Z1125,Z1125⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6807,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4946 u90 90) u114 114),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1373,(R (R Z5403 u90 90) u114 114),Z1373,Z1373⟩,⟨Z2242,Z6154,Z2242,Z2242⟩,⟨Z3352,(R Z6997 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z635,(R Z5068 u84 84),Z635,Z635⟩,⟨Z1633,(R Z5536 u114 114),Z1633,Z1633⟩,⟨(R u57 Z2518 57),(R Z6364 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,(R Z7238 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z926,(R Z5155 u84 84),Z926,Z926⟩,⟨(R u99 Z1851 99),(R Z5668 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u62 Z2780 62),Z6584,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3858,Z7496,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z164,(R Z4532 u114 114),Z164,Z164⟩,⟨(R u71 Z1161 71),(R (R Z5321 u90 90) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,Z5976,Z2061,Z2061⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6844 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4977,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5427 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2276 107),Z6200,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3427,(R (R Z7074 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5088 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u35 35),Z6416,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3658,Z7372,Z3658,Z3658⟩⟩,⟨⟨Z974,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z974,Z974⟩,⟨Z1873,(R Z5711 u114 114),Z1873,Z1873⟩,⟨(R Z2851 u63 63),Z6686,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3881,Z7541,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z259,(R Z4716 u117 117),Z259,Z259⟩,⟨Z1203,(R (R Z5346 u90 90) u114 114),Z1203,Z1203⟩,⟨(R u121 Z2117 121),Z6026,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6880,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5008 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 Z1530 126),(R (R Z5472 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u110 110),Z6276,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3491,(R Z7097 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z811,(R (R Z5111 u84 84) u117 117),Z811,Z811⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨Z2670,Z6476,Z2670,Z2670⟩,⟨Z3739,(R (R Z7422 u16 16) u80 80),Z3739,Z3739⟩⟩,⟨⟨Z1049,(R Z5206 u90 90),Z1049,Z1049⟩,⟨Z1924,Z5761,Z1924,Z1924⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6733 u16 16) u80 80),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨(R Z4136 u84 84),Z7623,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31523 ok31523)
