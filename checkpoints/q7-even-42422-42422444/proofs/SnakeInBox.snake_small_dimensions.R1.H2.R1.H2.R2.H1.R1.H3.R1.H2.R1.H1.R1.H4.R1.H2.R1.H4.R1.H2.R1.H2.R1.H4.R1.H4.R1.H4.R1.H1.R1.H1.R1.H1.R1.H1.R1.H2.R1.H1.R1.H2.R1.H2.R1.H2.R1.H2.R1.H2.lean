import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s31613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348502523958) (lf 8560226109981379395658) (lf 57349)) (node (lf 12013854883) (lf 8486367067296275890234) (lf 12013854883) (lf 12013854883)) (node (lf 1486230763019452426) (lf 1103500667102363686) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 206716307046488) (lf 101166882127892) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 9887580933094851559428) (lf 1117015861950873696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468967) (lf 1035947774753685594) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1103500669518282826) (lf 5704933395) (lf 5704933395)) (node (lf 3326223) (lf 6125039693076896153626) (lf 3326223) (lf 3326223))) (node (node (lf 7748434236364146507923) (lf 11543429174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864795044787617948) (lf 134700912082952) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709890961617) (lf 96768163627016) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293511) (lf 936849888569327652) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 704564) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878649893058) (lf 134702523662358) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835916005) (lf 8559955859918876213260) (lf 136904835916005) (lf 136904835916005)) (node (lf 94568469200907) (lf 891820490170613828) (lf 94568469200907) (lf 94568469200907)))) (node (node (node (lf 1204359) (lf 12885426187) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8486403099391829803072) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 138001461411902) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056411) (lf 8560181044298291658772) (lf 2056411) (lf 2056411))) (node (node (lf 647185) (lf 1008900885000749084) (lf 647185) (lf 647185)) (node (lf 97318457409680) (lf 125358956036180) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106603593) (lf 765688905285599240) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391773) (lf 936849887898239002) (lf 3391773) (lf 3391773))) (node (node (lf 10671546515) (lf 1117002670294368328) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 134703730999304) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 111062486171656) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 855780697364217894) (lf 3473749) (lf 3473749))) (node (node (lf 1302559) (lf 1008908577555300406) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 138000521707546) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407076245678) (lf 7305631306099873546252) (lf 131407076245678) (lf 131407076245678)) (node (lf 11543150603) (lf 936853188446388286) (lf 11543150603) (lf 11543150603)))) (node (node (node (lf 2483134469) (lf 136353133035531) (lf 2483134469) (lf 2483134469)) (node (lf 7046733833) (lf 136352327729216) (lf 7046733833) (lf 7046733833)) (node (lf 647239) (lf 138001461477438) (lf 647239) (lf 647239)) (node (lf 17248821441) (lf 792723704437309462) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695879) (lf 8265006121918684200988) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 125359358738518) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711885001) (lf 909808493555515400) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 7305676353091263610912) (lf 3195179) (lf 3195179))) (node (node (lf 118759605141654) (lf 15033794656) (lf 118759605141654) (lf 118759605141654)) (node (lf 7121298999747529801888) (lf 134701986709516) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 891820483057057800) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 7674701309857208188966) (lf 3490145) (lf 3490145))) (node (node (lf 12819095703) (lf 13422362678) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 1103489671583268896) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056437) (lf 891813890684928012) (lf 2056437) (lf 2056437)) (node (lf 123156846174304) (lf 1044946176573243466) (lf 123156846174304) (lf 123156846174304)))) (node (node (node (lf 1237127) (lf 1106006) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 8486511190180933402696) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 1103500668712976446) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178761) (lf 891813891356016662) (lf 3178761) (lf 3178761))) (node (node (lf 11879587985) (lf 119857237147676) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559979) (lf 1035953273654001760) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853149) (lf 882790193923571720) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 7674737335355692335136) (lf 3277119) (lf 3277119))) (node (node (lf 120409073868947) (lf 125357210992692) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 138000521658388) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 1044953867785797640) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424633) (lf 1044936280029069354) (lf 3424633) (lf 3424633))) (node (node (lf 15100813457) (lf 1035947767908483126) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147973) (lf 1130514568150859812) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007269) (lf 7010456383720266088468) (lf 2007269) (lf 2007269)) (node (lf 136348502523956) (lf 8781695118660283990078) (lf 136348502523956) (lf 136348502523956))))) (node (node (node (node (lf 155659) (lf 102263910219834) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 13691732026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 138000521838634) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905775456473) (lf 972874286468104212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1206980094170578948) (lf 136354743771256) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12819243183) (lf 1035951073288568928) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1130522267685158992) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 7305649328194964455450) (lf 3227925) (lf 3227925))) (node (node (lf 46732801187861) (lf 1409078) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592311) (lf 137999849668616) (lf 4362592311) (lf 4362592311)) (node (lf 141302345375905) (lf 936839987327189000) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162443) (lf 7305766427282834440228) (lf 3162443) (lf 3162443))) (node (node (lf 121506572230797) (lf 14630469684) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 1103490770423824406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 792716007184711692) (lf 136355080093924) (lf 136355080093924)) (node (lf 112160656121884) (lf 936857585956028486) (lf 112160656121884) (lf 112160656121884)))) (node (node (node (lf 1335435) (lf 1008916276754251848) (lf 1335435) (lf 1335435)) (node (lf 6912663591) (lf 13691781184) (lf 6912663591) (lf 6912663591)) (node (lf 936861435992506508) (lf 138001998282822) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056381) (lf 8781587009179482718228) (lf 2056381) (lf 2056381))) (node (node (lf 647215) (lf 837755296490635292) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 125359358738516) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 891789696731021320) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 7674737332057157451802) (lf 3178785) (lf 3178785))) (node (node (lf 14563860629) (lf 119858310889556) (lf 14563860629) (lf 14563860629)) (node (lf 106115691421881) (lf 134704670638088) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474425541) (lf 104465953177608) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178841) (lf 1044931881714122790) (lf 3178841) (lf 3178841))) (node (node (lf 270367) (lf 1116994970222805046) (lf 270367) (lf 270367)) (node (lf 1035941177416278150) (lf 1103490770692259866) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 909417) (lf 7674584201973245181964) (lf 909417) (lf 909417)) (node (lf 102266124582923) (lf 891820490707484740) (lf 102266124582923) (lf 102266124582923)))) (node (node (node (lf 10000375941) (lf 126452897726548) (lf 10000375941) (lf 10000375941)) (node (lf 1342097980609806346) (lf 1008916274136907848) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14027448519) (lf 138002266783818) (lf 14027448519) (lf 14027448519)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139))) (node (node (lf 7600842271574581133446) (lf 109961632350236) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 1867862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107521051) (lf 1071938082556772360) (lf 6107521051) (lf 6107521051)) (node (lf 3424565) (lf 936845490254381088) (lf 3424565) (lf 3424565))) (node (node (lf 50029725442067) (lf 136354744074360) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602264933327044768) (lf 1130507969470382092) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777123) (lf 1044942872669356040) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408231) (lf 7674728331454972461094) (lf 3408231) (lf 3408231))) (node (node (lf 10625612834976808796176) (lf 15302492214) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745221) (lf 1103496268653133856) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056439) (lf 7305793435686459179020) (lf 2056439) (lf 2056439)) (node (lf 136350985551883) (lf 1044953873154637912) (lf 136350985551883) (lf 136350985551883)))) (node (node (node (lf 4899086345) (lf 136347495612427) (lf 4899086345) (lf 4899086345)) (node (lf 103915728511117) (lf 1117018065336205384) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724066449) (lf 1103490773510832196) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326217) (lf 7305766419586253045782) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 136354475212896) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510305367) (lf 1044919782924828680) (lf 6510305367) (lf 6510305367)) (node (lf 3408193) (lf 792724804888477732) (lf 3408193) (lf 3408193))) (node (node (lf 8043618171440365453450) (lf 13422362676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 1103490770289606676) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 5903624713299868942348) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539321) (lf 7969930282029413957674) (lf 3539321) (lf 3539321))) (node (node (lf 2617548835) (lf 15033172022) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 1130496976098770982) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121147479) (lf 6272613642368306118676) (lf 8121147479) (lf 8121147479)) (node (lf 105557411676171) (lf 7674755369545411149892) (lf 105557411676171) (lf 105557411676171))))) (node (node (node (node (lf 548899) (lf 125356808953914) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 125356808519738) (lf 125905692565667) (lf 125905692565667)) (node (lf 981896882577490058) (lf 1130512369530224682) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 141303956185273) (lf 1044936278552674324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112710479093893) (lf 1117019160485757030) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 136354744336504) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 1103512765085892696) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277079) (lf 7305658335394219212826) (lf 3277079) (lf 3277079))) (node (node (lf 10537312403) (lf 112163072344128) (lf 10537312403) (lf 10537312403)) (node (lf 4228309023) (lf 16443179016) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214430625952) (lf 101166478606344) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3293515) (lf 7969930278730879074340) (lf 3293515) (lf 3293515))) (node (node (lf 103914386137229) (lf 1867828) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 1130517865746268182) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080077512) (lf 8559964867118130970636) (lf 136355080077512) (lf 136355080077512)) (node (lf 85767678558219) (lf 972891880533196880) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 1597603) (lf 13422911560) (lf 1597603) (lf 1597603)) (node (lf 95668720124038) (lf 1026940574693539904) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 138002669371472) (lf 1695823) (lf 1695823)) (node (lf 2007261) (lf 7010456384819777716246) (lf 2007261) (lf 2007261))) (node (node (lf 1302673) (lf 1008892084880850972) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 1867860) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 720657306387382280) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326241) (lf 792723705108398112) (lf 3326241) (lf 3326241))) (node (node (lf 12416458901) (lf 1409108) (lf 12416458901) (lf 12416458901)) (node (lf 106115691323553) (lf 138004682096648) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004484) (lf 114361557975048) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3440987) (lf 891813892429758502) (lf 3440987) (lf 3440987))) (node (node (lf 4228112407) (lf 105558888153142) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 1130493677161185312) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317522337872) (lf 7453232280287582666764) (lf 202317522337872) (lf 202317522337872)) (node (lf 11543863380) (lf 1044942878038360132) (lf 11543863380) (lf 11543863380)))) (node (node (node (lf 13221666949) (lf 119855827861590) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 1117002666804412488) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 138004682702958) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 101166882144278) (lf 3260675) (lf 3260675))) (node (node (lf 5435957261) (lf 1117004868243882012) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 1026943874973302874) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 101165136265224) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408183) (lf 936849888300892192) (lf 3408183) (lf 3408183))) (node (node (lf 85231410240267290920763402) (lf 105557411676212) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 1103500665357533196) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 1044943972181000200) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408241) (lf 7969885243834116915238) (lf 3408241) (lf 3408241))) (node (node (lf 123705863954589) (lf 15301509174) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933703852041) (lf 1130534359092019232) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056419) (lf 5682272796012252938260) (lf 2056419) (lf 2056419)) (node (lf 109960223064116) (lf 7674728344649111994430) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 221195) (lf 14630469643) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 1671252) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8265082710607389065360) (lf 1130534361507938372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260685) (lf 7969876227838769135638) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 11543429172) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 136354877866086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 745559) (lf 882793492458504200) (lf 745559) (lf 745559)) (node (lf 3522881) (lf 855780697230000164) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236557) (lf 5772050484) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868501719538221060) (lf 1130534358286712852) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 792714907673067532) (lf 1908841) (lf 1908841)) (node (lf 3359103) (lf 114361558761552) (lf 3359103) (lf 3359103))) (node (node (lf 2886000675) (lf 16643981366) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443769540) (lf 138001058676774) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974903) (lf 8560009907512451268628) (lf 974903) (lf 974903)) (node (lf 119856096297014) (lf 8781587035567761784900) (lf 119856096297014) (lf 119856096297014))))) (node (node (node (node (lf 1204357) (lf 105562176651328) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 123157785346106) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 1130534359763107882) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445854497302812360888) (lf 7969876226739257507860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7526974222789667537028) (lf 94568469413916) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 15301525588) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839052823) (lf 675616911396012040) (lf 5839052823) (lf 5839052823)) (node (lf 3195163) (lf 855780696558911514) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856606773254) (lf 12886310976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935583390) (lf 134703328296968) (lf 105565935583390) (lf 105565935583390)) (node (lf 6913024067) (lf 12349472776) (lf 6913024067) (lf 6913024067)) (node (lf 3244369) (lf 7453250308979743342630) (lf 3244369) (lf 3244369))) (node (node (lf 8117414157133615939732) (lf 112162668757046) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768226848774) (lf 1130491477735243802) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909359) (lf 7305604284502109274124) (lf 909359) (lf 909359)) (node (lf 10469212171) (lf 1071975470382039128) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1409359877) (lf 15302492295) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 123158187999296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 138004279984232) (lf 7449747535) (lf 7449747535)) (node (lf 909375) (lf 7231844335302459260950) (lf 909375) (lf 909375))) (node (node (lf 1433739) (lf 7084387479601361141788) (lf 1433739) (lf 1433739)) (node (lf 29140480991253) (lf 125358956036182) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987481672) (lf 101165002031112) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260711) (lf 828753601639006240) (lf 3260711) (lf 3260711))) (node (node (lf 101165808402580) (lf 1035947772606201946) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115288670369) (lf 1130491476795719692) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 882809985133166600) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 1044936279760633894) (lf 3277151) (lf 3277151))) (node (node (lf 10805829783) (lf 1035933474257109046) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874311) (lf 138000521756704) (lf 57729796874311) (lf 57729796874311)) (node (lf 811059) (lf 891809492638416908) (lf 811059) (lf 811059)) (node (lf 119858310889483) (lf 972886383511928902) (lf 119858310889483) (lf 119858310889483)))) (node (node (node (lf 73735) (lf 123151745466379) (lf 73735) (lf 73735)) (node (lf 837764100167843978) (lf 13422477384) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223439) (lf 1130512370872401982) (lf 6510223439) (lf 6510223439)) (node (lf 3416479) (lf 972874286602321942) (lf 3416479) (lf 3416479))) (node (node (lf 10035389081661512712200) (lf 1035913683047989276) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1414164371814629418) (lf 15302606938) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224362949183415074970) (lf 936831191234035720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440955) (lf 8560145022098342395936) (lf 3440955) (lf 3440955))) (node (node (lf 120407194837147) (lf 126450682740788) (lf 120407194837147) (lf 120407194837147)) (node (lf 6644359235) (lf 1130491477332590612) (lf 6644359235) (lf 6644359235)) (node (lf 128108608413863) (lf 1044946171204288520) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391859) (lf 8781587019075087368230) (lf 3391859) (lf 3391859))) (node (node (lf 15100813469) (lf 123151745466422) (lf 15100813469) (lf 15100813469)) (node (lf 99135754527527676485877768) (lf 138001058660388) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1859763) (lf 7305586274501646270484) (lf 1859763) (lf 1859763)) (node (lf 126452897726516) (lf 8560181067388035842110) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 1269899) (lf 1035951068658057312) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 15302492246) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229187940496) (lf 1103500669249847366) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211535) (lf 7674755344256643710998) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 102266124582966) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 137998641561608) (lf 12685107357) (lf 12685107357)) (node (lf 6510288929) (lf 96768029392904) (lf 6510288929) (lf 6510288929)) (node (lf 3162439) (lf 972874287541846052) (lf 3162439) (lf 3162439))) (node (node (lf 1279038238836817932) (lf 119852807929908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840344261) (lf 1130494776001740822) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032777) (lf 7305577262904345001996) (lf 8121032777) (lf 8121032777)) (node (lf 85770966892555) (lf 891817191635730494) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 11476967587) (lf 864793388808405050) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874766045382) (lf 1130512369261789222) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929)) (node (lf 126452897726518) (lf 8560226107782356140102) (lf 126452897726518) (lf 126452897726518)))))) (node (node (node (node (node (lf 90117) (lf 864793392365174842) (lf 8781587038866296668234) (lf 90117)) (node (lf 15235080355) (lf 105565599039546) (lf 15235080355) (lf 15235080355)) (node (lf 1486237360290619402) (lf 1130522264866586662) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 141303956300009) (lf 882802293920530452) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 9887580933094851559428) (lf 126459139121254) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449600047) (lf 14631403610) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1103509465611436106) (lf 14698569923) (lf 14698569923)) (node (lf 3457297) (lf 6272613645666841002010) (lf 3457297) (lf 3457297))) (node (node (lf 1220629) (lf 119858310889526) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 137999446966280) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 101166210138120) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342663) (lf 972878685588357156) (lf 3342663) (lf 3342663))) (node (node (lf 103914386186389) (lf 1008926169741606964) (lf 103914386186389) (lf 103914386186389)) (node (lf 918844288368394372) (lf 138001058545686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659657) (lf 8781316788803793485836) (lf 128108608659657) (lf 128108608659657)) (node (lf 94568470110236) (lf 936856486444400708) (lf 94568470110236) (lf 94568470110236)))) (node (node (node (lf 1335431) (lf 1116998269764829248) (lf 1335431) (lf 1335431)) (node (lf 3154436131) (lf 109964048269376) (lf 3154436131) (lf 3154436131)) (node (lf 121510062301325) (lf 134703329181764) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056379) (lf 8560199058696801173524) (lf 2056379) (lf 2056379))) (node (node (lf 385035) (lf 125355869569052) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 1035947767908483156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 96766418583560) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440925) (lf 7305793443383040573466) (lf 3440925) (lf 3440925))) (node (node (lf 86871553228934) (lf 126457528811622) (lf 86871553228934) (lf 86871553228934)) (node (lf 21475369022) (lf 138002265882632) (lf 21475369022) (lf 21475369022)) (node (lf 15369789603) (lf 114361021104136) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 891809494383247398) (lf 3490133) (lf 3490133))) (node (node (lf 2214846491) (lf 125356808290358) (lf 2214846491) (lf 2214846491)) (node (lf 927851487757353094) (lf 134702523695130) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040706222) (lf 6125057699778824273932) (lf 16040706222) (lf 16040706222)) (node (lf 11543863348) (lf 972881985465417790) (lf 11543863348) (lf 11543863348)))) (node (node (node (lf 4630618117) (lf 9060401236) (lf 4630618117) (lf 4630618117)) (node (lf 162734700544036) (lf 1035940077903855688) (lf 162734700544036) (lf 162734700544036)) (node (lf 7449731143) (lf 134703329247300) (lf 7449731143) (lf 7449731143)) (node (lf 141303889002688) (lf 828752501456273430) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1433759) (lf 8486367050803601473564) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 1035951066443415638) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007624) (lf 936830091722391560) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309867) (lf 101166882226208) (lf 3309867) (lf 3309867))) (node (node (lf 118759605141652) (lf 1117015864433901664) (lf 118759605141652) (lf 118759605141652)) (node (lf 9445602264933595545776) (lf 138000521592844) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798918) (lf 909834881834975240) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 7969849215037097885734) (lf 3514795) (lf 3514795))) (node (node (lf 855771900802187414) (lf 13690912822) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 48933703852101) (lf 1103490771094913056) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267)) (node (lf 15302230023) (lf 972891881070067792) (lf 15302230023) (lf 15302230023)))) (node (node (node (lf 1368199) (lf 704523) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 123158724870216) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1130522266477199422) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211529) (lf 936849887629803542) (lf 3211529) (lf 3211529))) (node (node (lf 14027071633) (lf 9150566931048665137180) (lf 14027071633) (lf 14027071633)) (node (lf 105016045559963) (lf 15302656096) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305037) (lf 891797393312530440) (lf 15101305037) (lf 15101305037)) (node (lf 3309887) (lf 7969885240535582031904) (lf 3309887) (lf 3309887))) (node (node (lf 6862900449933387776138) (lf 1035933474257109044) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 134702523645972) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 1071975465952673800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3449251) (lf 7674728333653995716650) (lf 3449251) (lf 3449251))) (node (node (lf 15101075617) (lf 14630469686) (lf 15101075617) (lf 15101075617)) (node (lf 119311039013063) (lf 1103500666968145956) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023543) (lf 7305604288900155785236) (lf 2023543) (lf 2023543)) (node (lf 136347495333899) (lf 7674737355146901635140) (lf 136347495333899) (lf 136347495333899))))) (node (node (node (node (lf 286731) (lf 981886982408585274) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 125356808503354) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 138001058709546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905775456441) (lf 1044931880506163220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 95118293082253) (lf 136354743804024) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 15034056800) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 1103509466014089296) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162391) (lf 6272640667264605274138) (lf 3162391) (lf 3162391))) (node (node (lf 46732801122309) (lf 864793394579767354) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576148527) (lf 138000118136840) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214430691536) (lf 972868784883023880) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195211) (lf 7674728330355460833316) (lf 3195211) (lf 3195211))) (node (node (lf 88521223348365) (lf 1117012562409111604) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878649892996) (lf 1130512368188047382) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108541542600) (lf 828744804203675660) (lf 128108541542600) (lf 128108541542600)) (node (lf 112160655245323) (lf 972886382975057990) (lf 112160655245323) (lf 112160655245323)))) (node (node (node (lf 1597579) (lf 125357748445256) (lf 1597579) (lf 1597579)) (node (lf 30239724199971) (lf 12885590080) (lf 30239724199971) (lf 30239724199971)) (node (lf 990906280989769868) (lf 134703731834954) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105589) (lf 5903651740395191353366) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 864776894657511452) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 15033172052) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 909804095508938760) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 7969885237237047148570) (lf 3211553) (lf 3211553))) (node (node (lf 12416458903) (lf 123156845822036) (lf 12416458903) (lf 12416458903)) (node (lf 106115691421873) (lf 138003205521416) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425509) (lf 107764488110088) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227993) (lf 1071953479478394918) (lf 3227993) (lf 3227993))) (node (node (lf 2080595991) (lf 900825483422728246) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 1130512368456482842) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909393) (lf 828753600296828940) (lf 909393) (lf 909393)) (node (lf 102266125246522) (lf 909834889216999492) (lf 102266125246522) (lf 102266125246522)))) (node (node (node (lf 11074117765) (lf 688139) (lf 11074117765) (lf 11074117765)) (node (lf 1342104577880973322) (lf 125357748027464) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16040730831) (lf 134704134553680) (lf 16040730831) (lf 16040730831)) (node (lf 3219847) (lf 7010510428015306260502) (lf 3219847) (lf 3219847))) (node (node (lf 1187857) (lf 125358017052700) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 136354743648342) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 693636807732150280) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 1044931881311469600) (lf 3506485) (lf 3506485))) (node (node (lf 50031738724379) (lf 15436447846) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602263833815416992) (lf 1103490769752735756) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608643271) (lf 909835981346619400) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424615) (lf 7969876236634862157862) (lf 3424615) (lf 3424615))) (node (node (lf 10625756950164884652048) (lf 126457528238134) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 1130517866417356832) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 7674728317161321299980) (lf 2023651) (lf 2023651)) (node (lf 9328574516) (lf 1071975470918910040) (lf 9328574516) (lf 9328574516)))) (node (node (node (lf 9740205138888510980100) (lf 136348770959446) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 126457259802696) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 1103496271069052996) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178765) (lf 7969849206241004863510) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 15302098972) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 15436906598) (lf 102816351084699) (lf 102816351084699)) (node (lf 794715) (lf 747685501624123400) (lf 794715) (lf 794715)) (node (lf 3440961) (lf 828753601907441700) (lf 3440961) (lf 3440961))) (node (node (lf 8043618172539877081226) (lf 119860458373172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 1103496267847827476) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 6051198665889813790732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3187075) (lf 104465954111550) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 126459138850870) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035269) (lf 134701986922534) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121147447) (lf 7010483405318030360596) (lf 8121147447) (lf 8121147447)) (node (lf 109960223064118) (lf 8560199085085080240196) (lf 109960223064118) (lf 109960223064118))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 12482953274) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 1130514568553513002) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303956054201) (lf 8560145015501272629268) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 112711552835717) (lf 1117019160754192486) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 15436709990) (lf 12819226791) (lf 12819226791)) (node (lf 5973401671) (lf 1130534362850115672) (lf 5973401671) (lf 5973401671)) (node (lf 3293463) (lf 7453232287984164061210) (lf 3293463) (lf 3293463))) (node (node (lf 10537312389) (lf 981890283426496576) (lf 10537312389) (lf 10537312389)) (node (lf 96111964126363120197550110) (lf 16845832200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214162190496) (lf 882798990016725000) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3342667) (lf 8560226089090658467876) (lf 3342667) (lf 3342667))) (node (node (lf 121506572181645) (lf 15435874356) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 1103500666028621846) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 6125012663782550487052) (lf 1957999) (lf 1957999)) (node (lf 1008892087498440732) (lf 1044949474571255888) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 7158066364012550996100) (lf 1117002667811340360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8486484164185122619456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 134704671359064) (lf 5436465227) (lf 5436465227)) (node (lf 2007229) (lf 7674539171474529533974) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 125354794991644) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 136354743648340) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438565960) (lf 738671705165299720) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162407) (lf 7305649331493499338784) (lf 3162407) (lf 3162407))) (node (node (lf 14563942549) (lf 136350985551956) (lf 14563942549) (lf 14563942549)) (node (lf 141300197744817) (lf 1103463281961631756) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099005867797004452) (lf 118759604551688) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3539291) (lf 909828290939273254) (lf 3539291) (lf 3539291))) (node (node (lf 253975) (lf 981890277923356726) (lf 253975) (lf 253975)) (node (lf 57729259987013) (lf 1130494776672829472) (lf 57729259987013) (lf 57729259987013)) (node (lf 974931) (lf 7674593209172499939340) (lf 974931) (lf 974931)) (node (lf 11543830614) (lf 1071964475802632260) (lf 11543830614) (lf 11543830614)))) (node (node (node (lf 13221798021) (lf 119852807929867) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 981894675970048072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 1103489673596534846) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 882802294054748182) (lf 3293443) (lf 3293443))) (node (node (lf 2214731785) (lf 10469670940) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 8486511200076538052698) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 882787994900283400) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3424567) (lf 1044936279357980704) (lf 3424567) (lf 3424567))) (node (node (lf 85232590831888008332066826) (lf 5637586996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644342851) (lf 1103509461450686476) (lf 6644342851) (lf 6644342851)) (node (lf 131407277777063) (lf 1071965570347876360) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457393) (lf 8560181054193896308774) (lf 3457393) (lf 3457393))) (node (node (lf 12953329823) (lf 126450682986550) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 134701986906148) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056403) (lf 5903633724897170210836) (lf 2056403) (lf 2056403)) (node (lf 9060384820) (lf 7969876249829001691198) (lf 9060384820) (lf 9060384820)))) (node (node (node (lf 352267) (lf 14630871130) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 136353133035604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 941365585509941392) (lf 1130514570432561222) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293453) (lf 8560172038198548529174) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 15302230068) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 134699569741832) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913153246644708950046) (lf 891800691847462920) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3547567) (lf 882802294994272292) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 15301509172) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459205866317692932) (lf 1130488178931875862) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121032807) (lf 828743704692031500) (lf 8121032807) (lf 8121032807)) (node (lf 3383707) (lf 118759605272664) (lf 3383707) (lf 3383707))) (node (node (lf 3422871587) (lf 7379562422871689527354) (lf 3422871587) (lf 3422871587)) (node (lf 972891882211819716) (lf 1130507971215212582) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7986798647) (lf 792723704303091732) (lf 7986798647) (lf 7986798647)) (node (lf 123154362794038) (lf 8560262135479863541828) (lf 123154362794038) (lf 123154362794038))))) (node (node (node (node (lf 1335429) (lf 105562176667712) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 15302344762) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849541) (lf 16443179184) (lf 121509793849541) (lf 121509793849541)) (node (lf 9445854497302812229816) (lf 7453376399873705295892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7527046280383705464964) (lf 864785696924631068) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 126450683002964) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 693631310173929480) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244315) (lf 891809493577941018) (lf 3244315) (lf 3244315))) (node (node (lf 10256777031044682629126) (lf 109962706190408) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144299262110) (lf 138001863180296) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024035) (lf 104465416306696) (lf 6913024035) (lf 6913024035)) (node (lf 3342673) (lf 7674611237864660615206) (lf 3342673) (lf 3342673))) (node (node (lf 8117414157133615939724) (lf 102260219002934) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 1130493676758532122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927759) (lf 6272613637970259607564) (lf 7449927759) (lf 7449927759)) (node (lf 10470121500) (lf 1071984266475061352) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 2483101701) (lf 1671179) (lf 2483101701) (lf 2483101701)) (node (lf 2617548809) (lf 1035953271506518080) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 134706147754094) (lf 5302214727) (lf 5302214727)) (node (lf 210014640652350) (lf 7305631311597431685142) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1695883) (lf 8043618171436002656284) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 1035947767908483158) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930377) (lf 855765297221763080) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309863) (lf 7231871362397781671968) (lf 3309863) (lf 3309863))) (node (node (lf 118757994446996) (lf 14631141466) (lf 118757994446996) (lf 118757994446996)) (node (lf 141300197695665) (lf 1130493675819008012) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616135) (lf 891817184522125320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 1071957877524906022) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 12885426230) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 134702523744288) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 972874285931233292) (lf 679987) (lf 679987)) (node (lf 119858311290970) (lf 1044943977549987910) (lf 119858311290970) (lf 119858311290970)))) (node (node (node (lf 188423) (lf 15301926998) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 1117002666804428872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223433) (lf 1130514569895690302) (lf 6510223433) (lf 6510223433)) (node (lf 3449251) (lf 1071953478404653078) (lf 3449251) (lf 3449251))) (node (node (lf 10805715085) (lf 1116978477548617756) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629402) (lf 1117018066544164954) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126020317460381850) (lf 972859988789870600) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3506491) (lf 7305793446681575456800) (lf 3506491) (lf 3506491))) (node (node (lf 102814874558611) (lf 442420) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 1130494775867523092) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 972891874627551240) (lf 131407143526599) (lf 131407143526599)) (node (lf 3252619) (lf 8781623047872106397734) (lf 3252619) (lf 3252619))) (node (node (lf 106113677893777) (lf 15301525558) (lf 106113677893777) (lf 106113677893777)) (node (lf 99135754527527676485861384) (lf 1130507971080994852) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1728691) (lf 7674521155976508391444) (lf 1728691) (lf 1728691)) (node (lf 126453166161972) (lf 7969930293024530235454) (lf 126453166161972) (lf 126453166161972)))) (node (node (node (lf 1400971) (lf 1035951068926492768) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 126457528238166) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1103509465343000646) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 7969930271034297679894) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 105564659515446) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 134700240912392) (lf 12953559213) (lf 12953559213)) (node (lf 6510223393) (lf 101166075904008) (lf 6510223393) (lf 6510223393)) (node (lf 3211591) (lf 1044931881579905060) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 123151745466420) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713432342661) (lf 1130496975025029142) (lf 112713432342661) (lf 112713432342661)) (node (lf 991337) (lf 7453151215494289850380) (lf 991337) (lf 991337)) (node (lf 13691314187) (lf 909831590145245246) (lf 13691314187) (lf 13691314187))) (node (node (lf 12013838499) (lf 8043645209526441345082) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874766045380) (lf 1130514568285077542) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1693419988264484952) (lf 7305658332095684329492) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 126453166161974) (lf 8560262136579375169606) (lf 126453166161974) (lf 126453166161974)))))) (node (node (node (node (node (lf 155653) (lf 112162668757003) (lf 8560262142076933308496) (lf 155653)) (node (lf 12013887651) (lf 9150449853951027707962) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 1130534359494672422) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303956299993) (lf 891809493175287828) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1206973497100812292) (lf 126459139154022) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702699) (lf 1117012568046501978) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1130534361910591562) (lf 14698569875) (lf 14698569875)) (node (lf 3178773) (lf 7010483408616565243930) (lf 3178773) (lf 3178773))) (node (node (lf 29139004465171) (lf 123156845822006) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356244535) (lf 137999715434504) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345441489) (lf 882796790993436680) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424585) (lf 1044936279626416164) (lf 3424585) (lf 3424585))) (node (node (lf 121506572230805) (lf 125358956036148) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412634141899923931268) (lf 1130507970141470742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 5682272791614206427148) (lf 136904835915977) (lf 136904835915977)) (node (lf 837755301926486044) (lf 972885283463430212) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1597575) (lf 109960223162440) (lf 1597575) (lf 1597575)) (node (lf 3691307043) (lf 1008918479602712640) (lf 3691307043) (lf 3691307043)) (node (lf 121509793800333) (lf 138001864065092) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105595) (lf 7969930269934786052116) (lf 2105595) (lf 2105595))) (node (node (lf 385031) (lf 11544002588) (lf 385031) (lf 385031)) (node (lf 105564995960976) (lf 14630469716) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287348809) (lf 101164465094664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490077) (lf 7674728324857902694426) (lf 3490077) (lf 3490077))) (node (node (lf 10805764245) (lf 1671340) (lf 10805764245) (lf 10805764245)) (node (lf 175926223028256) (lf 134704133701640) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 118759067680776) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 936845490657034278) (lf 3539285) (lf 3539285))) (node (node (lf 2214846487) (lf 1035930175722176566) (lf 2214846487) (lf 2214846487)) (node (lf 8486430125394151096454) (lf 138001058578458) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 792723703766220812) (lf 131407076245678) (lf 131407076245678)) (node (lf 11543166987) (lf 1044939579503476798) (lf 11543166987) (lf 11543166987)))) (node (node (node (lf 2483200005) (lf 5772050443) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 13691846728) (lf 1400875) (lf 1400875)) (node (lf 909391) (lf 134703463465030) (lf 909391) (lf 909391)) (node (lf 3162371) (lf 7674584207470803320854) (lf 3162371) (lf 3162371))) (node (node (lf 1695903) (lf 105563585773596) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 15033172054) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 972858889278226440) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 882802294725836832) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 126459139424358) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 134702523580428) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214782563847118798886) (lf 936856480001851400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309923) (lf 8560145025396877279270) (lf 3309923) (lf 3309923))) (node (node (lf 1318945) (lf 119860458373174) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 1130512368859136032) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007251) (lf 972878683977744396) (lf 2007251) (lf 2007251)) (node (lf 15302230027) (lf 1044949475108126800) (lf 15302230027) (lf 15302230027)))) (node (node (node (lf 1630343) (lf 1138774) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 9150593976835685220424) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573321) (lf 1130531062570352702) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227913) (lf 1044936278686892054) (lf 3227913) (lf 3227913))) (node (node (lf 14027202705) (lf 1026943870812553244) (lf 14027202705) (lf 14027202705)) (node (lf 103916399583387) (lf 1117018066946818144) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 909811792090447880) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 8560181050895361425440) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 12885426228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 138001058529300) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 5534689831825006821388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473785) (lf 7969876238833885413418) (lf 3473785) (lf 3473785))) (node (node (lf 8265006124671624773776) (lf 1117012562409111606) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107132035271) (lf 1103509463061299236) (lf 128107132035271) (lf 128107132035271)) (node (lf 991351) (lf 7674539170375017906196) (lf 991351) (lf 991351)) (node (lf 102263909990454) (lf 7969885260326791331908) (lf 102263909990454) (lf 102263909990454))))) (node (node (node (node (lf 286739) (lf 981886982677020730) (lf 286739) (lf 286739)) (node (lf 3557072931) (lf 12482936890) (lf 3557072931) (lf 3557072931)) (node (lf 927853687049044106) (lf 1130507971483648042) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905775325369) (lf 891813891221798932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112710479126669) (lf 15435874315) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 126459139686502) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 1130534362313244752) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211543) (lf 828753601236353050) (lf 3211543) (lf 3211543))) (node (node (lf 10182836931262867980292) (lf 12483657786) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576148511) (lf 16443113480) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013430876934635680) (lf 1071947978161569800) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244363) (lf 7674737337554715590692) (lf 3244363) (lf 3244363))) (node (node (lf 103914654638221) (lf 15033172020) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 1130514567211335702) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 7305586270103599759372) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 85770967351324) (lf 1044943977013116998) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 1335443) (lf 1035937874518523976) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 981890277923536960) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 138002266718282) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105565) (lf 6125012669280108625942) (lf 2105565) (lf 2105565))) (node (node (lf 1187979) (lf 85767678771228) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1117015860944044116) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 936825693675814920) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 7969930273233320935450) (lf 3244321) (lf 3244321))) (node (node (lf 14563942551) (lf 15302230100) (lf 14563942551) (lf 14563942551)) (node (lf 106115691389105) (lf 134705744510984) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 108863999754248) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277145) (lf 855785095410728998) (lf 3277145) (lf 3277145))) (node (node (lf 4228112411) (lf 112163071459382) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1130514567479771162) (lf 1646665) (lf 1646665)) (node (lf 7449944145) (lf 7231871351402665394188) (lf 7449944145) (lf 7449944145)) (node (lf 11543830612) (lf 936856486981271620) (lf 11543830612) (lf 11543830612)))) (node (node (node (lf 13221601413) (lf 136348502523988) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 1035937872303784008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 134704671424600) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 7305658333195195957270) (lf 3227907) (lf 3227907))) (node (node (lf 1140957193) (lf 1035940074951065628) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 15435874390) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733439131) (lf 720658405899026440) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522869) (lf 882806692772347936) (lf 3522869) (lf 3522869))) (node (node (lf 50031738740763) (lf 16644407416) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 1130512367516958732) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 936857579513495560) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457383) (lf 8560172046994641551398) (lf 3457383) (lf 3457383))) (node (node (lf 10625756967207516225552) (lf 1671222) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259970569) (lf 1103500666699710496) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 7674737324360576057356) (lf 2023635) (lf 2023635)) (node (lf 102263909990452) (lf 1071984267011932264) (lf 102263909990452) (lf 102263909990452)))) (node (node (node (lf 1138699) (lf 1008926172358901850) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 136352864600136) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085524113) (lf 1103500669115629636) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195149) (lf 7305793441184017317910) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 1117019166726881382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794711) (lf 96767760924680) (lf 794711) (lf 794711)) (node (lf 3473729) (lf 7674593222366639472676) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 15302492212) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1103509461987557396) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 6124985642184786214924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 107764488994884) (lf 3219847) (lf 3219847))) (node (node (lf 3422855203) (lf 1867830) (lf 3422855203) (lf 3422855203)) (node (lf 128107668906181) (lf 138000521805862) (lf 128107668906181) (lf 128107668906181)) (node (lf 974951) (lf 7305631310497920057364) (lf 974951) (lf 974951)) (node (lf 9060384822) (lf 7969930296323065118788) (lf 9060384822) (lf 9060384822))))) (node (node (node (node (lf 1106053) (lf 12483387450) (lf 1106053) (lf 1106053)) (node (lf 94569074278532) (lf 8265123232001670463546) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 1130517867088445482) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835801273) (lf 7305793440084505690132) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112711552966797) (lf 16643981323) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 16644669560) (lf 16040452263) (lf 16040452263)) (node (lf 5973401623) (lf 1103512766159634536) (lf 5973401623) (lf 5973401623)) (node (lf 3326231) (lf 7674593216869081333786) (lf 3326231) (lf 3326231))) (node (node (lf 85771907383428) (lf 1008911881190768704) (lf 85771907383428) (lf 85771907383428)) (node (lf 864796144299262110) (lf 134702925594632) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9445746396616225063072) (lf 891806189405683720) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3178833) (lf 828755801064947750) (lf 3178833) (lf 3178833))) (node (node (lf 6936696433977169445004) (lf 16643981364) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98530627489893313900199942) (lf 1103509462121775126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909415) (lf 6272586616372495335436) (lf 909415) (lf 909415)) (node (lf 125354795687964) (lf 1071971072335528016) (lf 125354795687964) (lf 125354795687964)))) (node (node (node (lf 1089541) (lf 13690912779) (lf 1089541) (lf 1089541)) (node (lf 126455045701766) (lf 9150566950839874437184) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465223) (lf 138003206242392) (lf 5436465223) (lf 5436465223)) (node (lf 1810621) (lf 792721505414021142) (lf 1810621) (lf 1810621))) (node (node (lf 1695889) (lf 1035913683047727132) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 15435874388) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601495457864) (lf 747678904554258440) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3211559) (lf 7674584212968361459744) (lf 3211559) (lf 3211559))) (node (node (lf 14564139157) (lf 15302230102) (lf 14564139157) (lf 14564139157)) (node (lf 106115557171377) (lf 1130484879725854732) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099004218327990436) (lf 127555697704968) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162463) (lf 936849888703545382) (lf 3162463) (lf 3162463))) (node (node (lf 516127) (lf 1008911876090232886) (lf 516127) (lf 516127)) (node (lf 40136939708425) (lf 1130496975696117792) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 8560036924712169029644) (lf 974899) (lf 974899)) (node (lf 11543429131) (lf 909835988728627270) (lf 11543429131) (lf 11543429131)))) (node (node (node (lf 882795696851353733) (lf 119856096297046) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 783720904639398026) (lf 1008916274136924232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750412361) (lf 1130511271360757822) (lf 53331750412361) (lf 53331750412361)) (node (lf 3318163) (lf 891809493309505558) (lf 3318163) (lf 3318163))) (node (node (lf 5435957257) (lf 1008892084881113116) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 123159932829786) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020867820241050) (lf 891795194289242120) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3359035) (lf 7305766425083811184672) (lf 3359035) (lf 3359035))) (node (node (lf 85232590957989897410068490) (lf 119852807667764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1130534357749841932) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 936859778536783880) (lf 135805324288199) (lf 135805324288199)) (node (lf 3482023) (lf 7969930279830390702118) (lf 3482023) (lf 3482023))) (node (node (lf 10805813393) (lf 688182) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745161) (lf 138000521789476) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056371) (lf 792716007721582612) (lf 2056371) (lf 2056371)) (node (lf 9060401204) (lf 7674737351848366751806) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 614411) (lf 1117012562409111563) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 119860458373206) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1008921229322190992) (lf 1103496271203270726) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326221) (lf 7674737329858134196246) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 1409076) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 137998104625160) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 936836688792256520) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 891809494249029668) (lf 3195205) (lf 3195205))) (node (node (lf 18143888187405) (lf 126450682986548) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 1130491477466808342) (lf 125907571876035) (lf 125907571876035)) (node (lf 860263) (lf 7010429357724455305228) (lf 860263) (lf 860263)) (node (lf 3441023) (lf 127555698294888) (lf 3441023) (lf 3441023))) (node (node (lf 6644097059) (lf 918839889582620730) (lf 6644097059) (lf 6644097059)) (node (lf 1044949476249747652) (lf 1103489671985922086) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16712130791) (lf 7305649324896429572116) (lf 16712130791) (lf 16712130791)) (node (lf 15301926966) (lf 8781623064364780814404) (lf 15301926966) (lf 15301926966))))) (node (node (node (node (lf 1597573) (lf 981890281211904064) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 126456320278586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 16845832368) (lf 112713566560397) (lf 112713566560397)) (node (lf 9187586568371679461560) (lf 7674737328758622568468) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 253969) (lf 94568469676060) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 704596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 720652908340805640) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 882806692369694746) (lf 3277083) (lf 3277083))) (node (node (lf 10256777044239291965446) (lf 1008916279237279816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565935485086) (lf 134703462531080) (lf 105565935485086) (lf 105565935485086)) (node (lf 1594330349826490402) (lf 107763951239176) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3391829) (lf 8560054953404329705510) (lf 3391829) (lf 3391829))) (node (node (lf 8117414155484147122316) (lf 102260353220662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 113812943986883) (lf 1130494776270176282) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040902862) (lf 828750301761896460) (lf 16040902862) (lf 16040902862)) (node (lf 1116978478555529244) (lf 882809992917844030) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 4630585349) (lf 1671307) (lf 4630585349) (lf 4630585349)) (node (lf 7046750245) (lf 15302393920) (lf 7046750245) (lf 7046750245)) (node (lf 647243) (lf 138004682637422) (lf 647243) (lf 647243)) (node (lf 17249018081) (lf 7674566193072293806102) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302663) (lf 1026922980091314204) (lf 1302663) (lf 1302663)) (node (lf 169328347856916) (lf 14630469718) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101272265) (lf 882786895388639240) (lf 15101272265) (lf 15101272265)) (node (lf 3457321) (lf 7305658338692754096160) (lf 3457321) (lf 3457321))) (node (node (lf 972878685320429716) (lf 1117012565899018330) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 141300197695649) (lf 1130494775330652172) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616103) (lf 936853181466918920) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342687) (lf 7305766428382346068006) (lf 3342687) (lf 3342687))) (node (node (lf 10671579287) (lf 1116998268757737526) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745223) (lf 138001058627616) (lf 57730333745223) (lf 57730333745223)) (node (lf 1666396739890462770) (lf 1044931879969292300) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123156846141536) (lf 1071965575314260038) (lf 123156846141536) (lf 123156846141536)))) (node (node (node (lf 319495) (lf 126452897726550) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 8265123239698251857992) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416017) (lf 1103496270666399806) (lf 5436416017) (lf 5436416017)) (node (lf 3482023) (lf 855785094336987158) (lf 3482023) (lf 3482023))) (node (node (lf 11879456909) (lf 1026940572277620764) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814563866) (lf 126458467762266) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305051) (lf 720660604922314760) (lf 15101305051) (lf 15101305051)) (node (lf 3522875) (lf 7674728328156437577760) (lf 3522875) (lf 3522875))) (node (node (lf 120407060603027) (lf 981886979388424244) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1130496974890811412) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 1044949469739221000) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375481) (lf 8781695105466144456742) (lf 3375481) (lf 3375481))) (node (node (lf 123705863938193) (lf 704566) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912455614661) (lf 1103489671851704356) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224480056518695862450) (lf 6125012668180596998164) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1105972) (lf 8560226103384309628990) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1663115) (lf 15033491552) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1671254) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1130534361642156102) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 8560226081394077073430) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 109962706092086) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 137998775795720) (lf 12953559197) (lf 12953559197)) (node (lf 53332287299617) (lf 891802890870751240) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 855785095276511268) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 15301525556) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571875973) (lf 134701986791446) (lf 125907571875973) (lf 125907571875973)) (node (lf 860233) (lf 7674512144379207122956) (lf 860233) (lf 860233)) (node (lf 9060401163) (lf 972881984928546878) (lf 9060401163) (lf 9060401163))) (node (node (lf 15235063971) (lf 8265006138411358617658) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1103496269055787046) (lf 1663051) (lf 1663051)) (node (lf 206716307161192) (lf 7674593213570546450452) (lf 206716307161192) (lf 206716307161192)) (node (lf 442379) (lf 8781623065464292442182) (lf 442379) (lf 442379)))))) (node (node (node (node (node (lf 548869) (lf 102260353220619) (lf 8781623070961850581072) (lf 548869)) (node (lf 15235113123) (lf 8043681238323460374586) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 134701986955306) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303956299961) (lf 936845489449074708) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1206980094371930122) (lf 1867787) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11879702695) (lf 125359359623264) (lf 11879702695) (lf 11879702695)) (node (lf 119860928987282) (lf 1103500669920936016) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195157) (lf 7305631313796454940698) (lf 3195157) (lf 3195157))) (node (node (lf 46732801122323) (lf 15302230070) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362592315) (lf 134701314785288) (lf 4362592315) (lf 4362592315)) (node (lf 123709622460577) (lf 891803990382395400) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457353) (lf 1071957877390688292) (lf 3457353) (lf 3457353))) (node (node (lf 103914386186381) (lf 1035947767908483124) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 1103489670912180246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 5903633720499123699724) (lf 136904835899593) (lf 136904835899593)) (node (lf 900805696441352220) (lf 909835988191756358) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1204363) (lf 109960223178824) (lf 1204363) (lf 1204363)) (node (lf 3691372583) (lf 125358017347648) (lf 3691372583) (lf 3691372583)) (node (lf 990906280989769924) (lf 134703463399494) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056413) (lf 8560226080294565445652) (lf 2056413) (lf 2056413))) (node (node (lf 647199) (lf 1116987276057837596) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 1117012562409111636) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769431) (lf 882782497342062600) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 8560172040397571784730) (lf 3522845) (lf 3522845))) (node (node (lf 12416376981) (lf 11543429204) (lf 12416376981) (lf 12416376981)) (node (lf 21475368992) (lf 138002668584968) (lf 21475368992) (lf 21475368992)) (node (lf 15504007331) (lf 127555160834056) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 972874287676063782) (lf 3359063) (lf 3359063))) (node (node (lf 4228128799) (lf 12482723894) (lf 4228128799) (lf 4228128799)) (node (lf 1035937878814244998) (lf 1130507970409906202) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407076245678) (lf 7305649320498383061004) (lf 131407076245678) (lf 131407076245678)) (node (lf 11543863350) (lf 1071961177267748926) (lf 11543863350) (lf 11543863350)))) (node (node (node (lf 4630683653) (lf 123154362794068) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 109956934828104) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448523) (lf 138001998348358) (lf 14027448523) (lf 14027448523)) (node (lf 3187075) (lf 792724803948953622) (lf 3187075) (lf 3187075))) (node (node (lf 1695919) (lf 8486403079600620503068) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 1117015860944044118) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107586635) (lf 1044916484389896200) (lf 6107586635) (lf 6107586635)) (node (lf 3391797) (lf 891809493980594208) (lf 3391797) (lf 3391797))) (node (node (lf 32437539397651) (lf 1867948) (lf 32437539397651) (lf 32437539397651)) (node (lf 9445602264933595480224) (lf 138001058463756) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118569510) (lf 972885277557686280) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359079) (lf 7305793449980110340134) (lf 3359079) (lf 3359079))) (node (node (lf 53330676293661) (lf 123158993305654) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 1130514567882424352) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007219) (lf 1071957875780075532) (lf 2007219) (lf 2007219)) (node (lf 1409163) (lf 1071971072872398928) (lf 1409163) (lf 1409163)))) (node (node (node (lf 4899020805) (lf 136348502523990) (lf 4899020805) (lf 4899020805)) (node (lf 97318390243469) (lf 15302459464) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 1130534361105285182) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260681) (lf 1071957876451164182) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 8486511165991677591580) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 126458870415456) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 936833390257324040) (lf 14832738461) (lf 14832738461)) (node (lf 3375425) (lf 8560226086891635212320) (lf 3375425) (lf 3375425))) (node (node (lf 8043618172539944263818) (lf 1035937872303685684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235342531) (lf 1103489670777962516) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 5682263784414951669772) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506553) (lf 7674737340853250474026) (lf 3506553) (lf 3506553))) (node (node (lf 1335331) (lf 125359358738486) (lf 1335331) (lf 1335331)) (node (lf 128107668906183) (lf 1130534359360454692) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121147495) (lf 8559982885914686996500) (lf 8121147495) (lf 8121147495)) (node (lf 105562176487478) (lf 8560181070686570725444) (lf 105562176487478) (lf 105562176487478))))) (node (node (node (node (lf 548883) (lf 1008908580441292858) (lf 548883) (lf 548883)) (node (lf 3557072901) (lf 981886979388653626) (lf 3557072901) (lf 3557072901)) (node (lf 981897982156300426) (lf 1130511270018580522) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 141303956185305) (lf 936849887495585812) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 95118293049477) (lf 15436177510) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 1867980) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 1103509466550960216) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227927) (lf 7010510430214329516058) (lf 3227927) (lf 3227927))) (node (node (lf 10182981046450943836164) (lf 900825490133680192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228341815) (lf 16845766664) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214430691488) (lf 96768432095240) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3260747) (lf 7969885242734605287460) (lf 3260747) (lf 3260747))) (node (node (lf 121506840682637) (lf 126459138850868) (lf 121506840682637) (lf 121506840682637)) (node (lf 47833655337027) (lf 1103496267982045206) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355080093896) (lf 7674521151578461880332) (lf 136355080093896) (lf 136355080093896)) (node (lf 85770967367708) (lf 1071965574777389126) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1597587) (lf 1035937874786959432) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 12885606464) (lf 127005338427555) (lf 127005338427555)) (node (lf 990906280989720716) (lf 134704134488144) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105533) (lf 828747003898052630) (lf 2105533) (lf 2105533))) (node (node (lf 1187975) (lf 981870486713974812) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 126459138850900) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865737) (lf 675621309442588680) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 8560226083593100328986) (lf 3277089) (lf 3277089))) (node (node (lf 14564139159) (lf 126455380754516) (lf 14564139159) (lf 14564139159)) (node (lf 106115691389089) (lf 138004279394312) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474179749) (lf 111063023042568) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 882806693175001126) (lf 3391835) (lf 3391835))) (node (node (lf 253979) (lf 105558753935414) (lf 253979) (lf 253979)) (node (lf 44535120453701) (lf 1130534358689366042) (lf 44535120453701) (lf 44535120453701)) (node (lf 860241) (lf 7305658327697637818380) (lf 860241) (lf 860241)) (node (lf 11543412747) (lf 972885284000301124) (lf 11543412747) (lf 11543412747)))) (node (node (node (lf 11074183301) (lf 136347495596043) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 13422461000) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 134705745166440) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 7674593214670058078230) (lf 3252619) (lf 3252619))) (node (node (lf 2214731789) (lf 13691486236) (lf 2214731789) (lf 2214731789)) (node (lf 16711688377) (lf 16643981398) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 96767089754120) (lf 121510733373595) (lf 121510733373595)) (node (lf 3359031) (lf 891813892027105312) (lf 3359031) (lf 3359031))) (node (node (lf 50031738707987) (lf 102258474139700) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 1130517865075179532) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 972886377069330440) (lf 135805726957799) (lf 135805726957799)) (node (lf 3285391) (lf 7674737338654227218470) (lf 3285391) (lf 3285391))) (node (node (lf 10805829789) (lf 5772050486) (lf 10805829789) (lf 10805829789)) (node (lf 57730333810761) (lf 1103509462792863776) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023603) (lf 8560226075896518934540) (lf 2023603) (lf 2023603)) (node (lf 105562176487476) (lf 7305793463174249873470) (lf 105562176487476) (lf 105562176487476)))) (node (node (node (lf 106507) (lf 1008926169741606923) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 126457528238164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322191048) (lf 1103509465208782916) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3244301) (lf 7674728322658879438870) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 16644866168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794703) (lf 101165807435784) (lf 794703) (lf 794703)) (node (lf 3506497) (lf 101166882258980) (lf 3506497) (lf 3506497))) (node (node (lf 18143888236565) (lf 1671220) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734143692867) (lf 1130531059751780372) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870067985174806694) (lf 6272559594774731063308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3416479) (lf 108864000622662) (lf 3416479) (lf 3416479))) (node (node (lf 6644080675) (lf 15435874358) (lf 6644080675) (lf 6644080675)) (node (lf 128107668971721) (lf 134702523793446) (lf 128107668971721) (lf 128107668971721)) (node (lf 974935) (lf 7674566191972782178324) (lf 974935) (lf 974935)) (node (lf 9060401206) (lf 8560226106682844512324) (lf 9060401206) (lf 9060401206))))) (node (node (node (node (lf 1138821) (lf 900825487650652224) (lf 1138821) (lf 1138821)) (node (lf 125355869642914) (lf 119859250413626) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510062301387) (lf 1103509463463952426) (lf 121510062301387) (lf 121510062301387)) (node (lf 9445854497302812360920) (lf 7674728321559367811092) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6346382602072256233604) (lf 16644137080) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 123151745466452) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 666609712007053320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 8560036932408750424090) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 125357211877440) (lf 1237015) (lf 1237015)) (node (lf 105565935583406) (lf 138001460477960) (lf 105565935583406) (lf 105565935583406)) (node (lf 1859683) (lf 972870983906312200) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 7010528451209908797478) (lf 3211601) (lf 3211601))) (node (node (lf 8117288054694580748428) (lf 900822184887795766) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 1130534358420930582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927727) (lf 7010456379322219577356) (lf 7449927727) (lf 7449927727)) (node (lf 1035913685262712860) (lf 1044953872617767000) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 872488965) (lf 123158993305611) (lf 872488965) (lf 872488965)) (node (lf 126455515504774) (lf 1026943873228472384) (lf 126455515504774) (lf 126455515504774)) (node (lf 663631) (lf 134705745100904) (lf 663631) (lf 663631)) (node (lf 1153058959936684220) (lf 7010483406417541988374) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1302667) (lf 10469425180) (lf 1302667) (lf 1302667)) (node (lf 102266595197074) (lf 16643981396) (lf 102266595197074) (lf 102266595197074)) (node (lf 12691900407449987498056) (lf 96766955520008) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227943) (lf 792724804620042272) (lf 3227943) (lf 3227943))) (node (node (lf 14564139169) (lf 125358956707930) (lf 14564139169) (lf 14564139169)) (node (lf 106115557105825) (lf 1130488178260787212) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867796758692) (lf 130854232637448) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211615) (lf 972878685722574886) (lf 3211615) (lf 3211615))) (node (node (lf 10805829787) (lf 125357210992694) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 134701986873376) (lf 48933703852103) (lf 48933703852103)) (node (lf 811091) (lf 882802293383659532) (lf 811091) (lf 811091)) (node (lf 11543863382) (lf 936857586492899398) (lf 11543863382) (lf 11543863382)))) (node (node (node (lf 1105927) (lf 123154362794070) (lf 1105927) (lf 1105927)) (node (lf 837765199746654346) (lf 125357748043848) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465225) (lf 1103490773108179006) (lf 5436465225) (lf 5436465225)) (node (lf 3350935) (lf 936845489583292438) (lf 3350935) (lf 3350935))) (node (node (lf 5436088337) (lf 125354795253788) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 9150593986731289870426) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820175514) (lf 909809593067159560) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3391803) (lf 7674701306558673305632) (lf 3391803) (lf 3391803))) (node (node (lf 102815008792731) (lf 15301263412) (lf 102815008792731) (lf 102815008792731)) (node (lf 5570617411) (lf 1130488178797658132) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288167) (lf 972888576092618760) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359091) (lf 8560226090190170095654) (lf 3359091) (lf 3359091))) (node (node (lf 12953329821) (lf 119852807929910) (lf 12953329821) (lf 12953329821)) (node (lf 99135754527527676485877828) (lf 134702523777060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1859795) (lf 7231799298206673846292) (lf 1859795) (lf 1859795)) (node (lf 5771788299) (lf 7969885257028256448574) (lf 5771788299) (lf 5771788299)))) (node (node (node (lf 1155211) (lf 1117012563684425818) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 123158993305686) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 1130517868967493702) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162383) (lf 8781541974282720559126) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 136350985551924) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 134700106678280) (lf 12685107373) (lf 12685107373)) (node (lf 6510288977) (lf 972865486348091400) (lf 6510288977) (lf 6510288977)) (node (lf 3227973) (lf 936845490522816548) (lf 3227973) (lf 3227973))) (node (node (lf 1279039888305635340) (lf 688180) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311491) (lf 1130493676490096662) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274569) (lf 7231790286609372577804) (lf 7047274569) (lf 7047274569)) (node (lf 3539327) (lf 130854233178222) (lf 3539327) (lf 3539327))) (node (node (lf 11208532131) (lf 864793388674187322) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874296258756) (lf 1103490771497566246) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16645021926) (lf 792724803814735892) (lf 16645021926) (lf 16645021926)) (node (lf 15301959734) (lf 7969930297422576746566) (lf 15301959734) (lf 15301959734))))) (node (node (node (node (lf 1138823) (lf 1035933476472012864) (lf 1138823) (lf 1138823)) (node (lf 125355869642884) (lf 8265042170506912530496) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301381) (lf 134702926528574) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445854496202495295672) (lf 7969885233938512265236) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 385041) (lf 981879287236476956) (lf 385041) (lf 385041)) (node (lf 105564995961004) (lf 136347495612500) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348821) (lf 747674506507681800) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326235) (lf 891813891624452122) (lf 3326235) (lf 3326235))) (node (node (lf 84023517546408279781031942) (lf 13423181896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015844126878) (lf 138001997414408) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504023779) (lf 108863462883336) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 101166882275366) (lf 3424597) (lf 3424597))) (node (node (lf 8117414157133615890572) (lf 981886979388424246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007083520195) (lf 1130496975293464602) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040902830) (lf 7010483400919983849484) (lf 16040902830) (lf 16040902830)) (node (lf 1116978477548142603) (lf 891817192172601406) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1409392645) (lf 136353133158520) (lf 1409392645) (lf 1409392645)) (node (lf 7046750217) (lf 126456722931776) (lf 7046750217) (lf 7046750217)) (node (lf 7449731147) (lf 134702926594110) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 8560009908611962896406) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433735) (lf 102265050841116) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 1117012562409111638) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950553) (lf 891794094777597960) (lf 16711950553) (lf 16711950553)) (node (lf 3162411) (lf 7674593220167616217120) (lf 3162411) (lf 3162411))) (node (node (lf 118759605059732) (lf 125359359361120) (lf 118759605059732) (lf 118759605059732)) (node (lf 141300197630113) (lf 1130496974353940492) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273252903) (lf 972881979022753800) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 7453340380972290916390) (lf 3408225) (lf 3408225))) (node (node (lf 12819095707) (lf 1035937872303685686) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 1130507970812559392) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 882806691430170636) (lf 2023669) (lf 2023669)) (node (lf 123156845821963) (lf 936859785516154954) (lf 123156845821963) (lf 123156845821963)))) (node (node (node (lf 581639) (lf 126453166162006) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 119860189937736) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 1130517868430622782) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3383707) (lf 882806692101259286) (lf 3383707) (lf 3383707))) (node (node (lf 14026940557) (lf 8486484144393913319452) (lf 14026940557) (lf 14026940557)) (node (lf 1414162721943142426) (lf 136354072559706) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 101165404733448) (lf 14832853197) (lf 14832853197)) (node (lf 3244351) (lf 7969876233336327274528) (lf 3244351) (lf 3244351))) (node (node (lf 120409073885339) (lf 12482723892) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 134701986775060) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 1071971067906097160) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408249) (lf 891809494651682858) (lf 3408249) (lf 3408249))) (node (node (lf 123708011454621) (lf 125358956036150) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502125765) (lf 1103490771363348516) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040053) (lf 6272586620770541846548) (lf 2040053) (lf 2040053)) (node (lf 1138740) (lf 8560262132181328658494) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1155085) (lf 15033171979) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1008926176989413466) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 1130517869235929162) (lf 5704933443) (lf 5704933443)) (node (lf 3293455) (lf 8781623039076013375510) (lf 3293455) (lf 3293455))) (node (node (lf 14161240211) (lf 11543412790) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 137999044263944) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401054597152) (lf 936838887815544840) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260743) (lf 891813892295540772) (lf 3260743) (lf 3260743))) (node (node (lf 103914654638235) (lf 126450683002932) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907840311429) (lf 138000521674774) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032777) (lf 7969660049559096819724) (lf 8121032777) (lf 8121032777)) (node (lf 94568470077468) (lf 1044939578966605886) (lf 94568470077468) (lf 94568470077468))) (node (node (lf 11476983971) (lf 1026926280639512634) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 1130517866820010022) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 206716307161176) (lf 8560036929110215540756) (lf 206716307161176) (lf 206716307161176)) (node (lf 1138742) (lf 7969930299621600002122) (lf 1138742) (lf 1138742)))))))
set_option maxRecDepth 524288 in
private def p31613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1baa887c1ff051a096a86ec639172d283613382a08db30a1c11846bd8eaa1af232cc659141a0c3c36c509d851643fa848c5a3172d423e14387528cb31964506c6210c46423c50b48bf917e0424506508f89e2284a32cc6590db3188488889e28dab17942fe46598daa0ac436c820b0cb243744b246598db21964620908f174a06ec84a9083212200b400c909d0429423e84781bf174919662f88621059e444c32c91168e5f1dbc39746d98be20ac488782db0db21d8c36982c90452444c2e085d1223644643108add09e22b3288dc62115b213c456451198b0214ca88bc98909e22602887c5f10cb2443c2fe875f0ede1b5c880511587ca11ca887c5c10ba215c429989908cb30ac432c46d5a21e0ac436a51138c422b7c2788acea22313c44ee510f92b60ab436ac2db0daa1dcc37383228ec31d8c3b0510d8cfe02aa38ec76f0e39442e15682bca213096c6064a0394060c3c18389baa0cb419436a5107855a0aea882cc5b087e319a10fc1bd043d440e03c86210c4603c40c08168a2030ac418782daa1ff112c2d15021a0422bfa87ec44b019143ee0df831ea1f30a5c2d150f781e2420a5acc1f704292d5e5ac8b57166a05bc59b4b5782ea05c45ab4b5996b22e640b98b38a1eb188c1678316a1e70c7c14b80c50b4543c615690dc8b37017433e86b90156166c11650ef849202ac84b86c08d7f1dac35f50ed818a031c18f50eb8c42304c8288c10a1d3436c01b8082a1cf07c42a0822ca1cb1d6c35b50e38d5a19963ad8664a1c318845919051163d437e02d80ab2176047a86ec2bb20c20b6a86dc62100fa41442078b4d083231da86cd0690bf9435e24a8abca1ab2fec2a08c728cdb1db433650d38096025a35ac6b521a31db436050cf834605c40558083219b19dc3b5866a943b188c50e507b888e41ea32bc7030156195c340464f8c9e432e33d80aa8e031d6c37e46bb8d761cec38050c980ba017c5fc507b80ee188483d50c786aa12641cd50b18c4210fc2218c2d20a230a2856c3550992101210fc079043d422685690892161431631181bb063d430e03e90c1888e0322844d09d0526018c31486270c461884844831f046202dc06281bf0062066c2098bb917422d0c61681710992227a856c29300c61d4c85650b18c52189431190b103760d2c18b50bfa17602aa85cd0b9015542f63ad868ea1771a3c3ad867aa17319f48218118a16f01c40398b9e8d171dac34550b5841e23ca843c05b210d41e605590790cc142b685690b3852642be0318230a15b18a41498077215a09b46288621003600c485880b1018a068404b841302da3024016908300e642bc5d08c2d01da111426484030e1e054a34ec74f0d3942c61499084a15f0a4c311831f03822dfa856c62303fe096a855c6f90d5142a6311832d062d429e1449084a14b0c8418b50a385260c7a850c1ab023142460be90908d671dac359509f8eda1a6284ec6290c4609c413a807b051e426e0fc825aa1331884828841d083231f46388c8d069e0ebc32346f98ed61be2323c43500be06bc05586770cf6191c32787150dfa117c2748394a12f1db433c50958376188c144833106351c3e34e874f0e1d424e35481ca8c9703b402d864aa123188c310816780f2059a847c6290c4a188c18b908d863e0a241a5508b81620a72844c62303760cbc18d508781da02ac325c6770cf219ec323864b0c9e1aa434c868f0396054c274811aa10b188c18f5083837e1b42840c6910e9e1ae283fc68b0ed61982343c76d0d0d41ee20c840e8cab195435d421f8c46188483d4217842e006c10f507d80f241ee07b816aa0f31dac33b50778c42110421e907598fa414464250738c4602f405f831e98a3188c18b8c51065a30f2838c0b3063d41be03182930ea707dc118465d8cba1d4a808c5e50c7640442fd506d80ca0d6c1d35013803a00c410a46d18c46188432fc07902d50c662f29012862f0c6406183168cb30b6c36a86d70cbe1964362875d0da20aec2fe823d0591418683086d4a0d7080410185dc83b70bf427381daa0d31d7c363c76f0d8d196e3b0865b0dd60c8a833c47b0919419632f86e6a0c71b9c367c7730d9d1b2636483250cb61baa3b8c77120c31dcc362505f855608a4164471f8ec61c7a393c7730e4d41763b186c883b7076c046819aa0b70bf431b5059851e094a23cc28d04a911be23780b508f1415e2f883090591415600c802f0705414e177904d00f607e41478254a0a301f422683630825413e8278d5b0772353a30fc63d0c3d413e8248d5d077a3532179c62305ee0bca826c62305e5412e17d8636a0930f3c1db8d50a08f01941d14001800e00140008435076e125c1ca811b208b1bfc821c74f0d214106032844d207f0e9481ec54b0aaa177281dc0bb018200ca0fec1fb03fa177281cc065089a0e8a81bc0650c2e17d41d550358c7e187a819c5f50c3940c601781148e6b1dac39a502f815e02f40f2502d8976187a815c5df0c3d40a6152902781860792812c0e120470ce4152450985161692281c5090a0618da810c4c91645407603e835d2039407e224806507ba0d6c1d2501d882a111c205501b89ce0bfc31b501989ce18da80bc5d30b8a40562718636a02717f431d90118eba403e3b98770a01b175c2e6856b0aca0a54118500b8bd617fa11cc1ff051a08e2804c2290485) (ReplayFast.packedGroup 6 0x2cee0b68bd5088246345b091650102451c85b81a100b230346338bbf04fa05c40558b490cf2434c3b68bdb0d822cea858d0b72122055407690dca12318e48ae424ba2ca02048a390b704952d765da816f16b941de02c811a97b303bc08a4bd58102451c8c69167231a19648b28081228e42dc22081a100b22e9405586790eda1b0416a82470102030c05e81e704612ec605880c305412e9613d9174974319ec3ad86fd069a00c402c83b522e20e5a5cdc41318252e668548b8296eb199438c4b61810245940d080c5018601645d08b61184207048448b7f0b4e45b48be80ed0a7230e461483c10882126408d904507312d8606280c316c242c489b4b618102451c604827b22ca2e8416a90b70342016405586790eda1b04125424d84f60b54008824c968f18e461e4b3b8102451c6069165216e07ac1244b37818602f41184a0d8cee02aa4ced07b18b5020606280c30b46020236fcc390aa230a235cc2d51429192e8288c588103192c0e080810d6f1adc140828317e51ade602827f18cd020635b864b0382030c05b86230102301463386b91832096c0fc823b17cd1ae68b28baf00e2068402c9077015619e43b686c105aa07c412340818c96070404086df0d72030c11d8bd48dbf02048b286df1741020632c864b03721b7c0408bb304762ec23f4c23b1675020635b86df0c96070435c84450342016403880ab0cee1dac33580c30fd2454c12c823b01022cea3f4c63918191b7e22286b70342016403880ab0cf21db4360864b03821b7a370c54122e51b7e038863917e64424124467f8c42188c33f8bbe8d6f192c0dc81c122ca030c310862301a6033406a8b99177e2ee459c8bcb22a641ec5da867f978e0b542648a168c97192c06180b70c462de433f8b7b04b607e411d8b768cff192c06280c32122192c5bc827922c619fc8b28b7300e2068406180590c722e148628b7501a643ba33fc0c3016e188c0f381f104b62dea325c64b168e436c8a182c504fe45940d080c500b208ec35b8b99174a2e845cd833904b22cdc3f4867f173d1ade11d82c504fe068406280c300b201c44ce8bb9141a2ec40f882d506261b7c370875b0e9e1adc2cd822d230a2f424cec23b058a030c4ce82d517aa2f6419c8b61029613ac45581d113692f66605825917b126763108623133a267a8a1c64b22862efc6208c210672456a8a1c0c30c96431405880c3177a45545dc50dba1b60c8432580b10186456c8629142a2b702c406182a518411d663b787590b79436e86d8b46a2870a945dc50db858a436a874c50707c611da86dd169060e267631184f1133930d6184899c968f030c0628b4722f52d86310862313660c3c4fd4b478c962ecc06190c50d7318e45f9464ba316462432586b921522fc235cd18923162fb4325c0d322ca068406280b700b2188435c864b168e1ab4357875b0e9e1934347867d16c2089c1128ba100e203b40558013087a0d348ad4b6181a6068406280590006001401b811b044e02ac24c8437087a436c6164b478342034c0e481cd0c4a188c18b8629038a192c1a59165174205bc27c8b61026a30d2325d0a90c9608ec5ec464ba2ca2e9403880d30342031402c82592286302c0e4864b04f21abc055874f086e10f4220867121d2312235cd1650d722e845d2832d230d1ae60d080d300b201c4076913d225a1a440b681710e9e461c33e86b9047646041968b4721a62f628c6c0c50186168a8c5c62306420c5c8c45109818602dc31181e703e244228c4c1c5022e45940e14081806e02028c3d1650162030c8c382a51741461e0d080d300b201c489e86910e9e19f435c9135047646028c2c5390b4d02060b88080a307306412c8be6a303068406280c317aa07c413c80ab045a42c429c85a7187945fe13d8c20a2fb15842d3517b8b4630128bcc059007a0f340355177888a168c83b5175850630628b9c3b5072d45c629c8232a2df0c84152516d818a030c2a985a6a2d7111483b51698c42188c183899ea2cf18e460c4bb1976a09645d84a0d8162030c06980cd1762283459c5165828a19628b1c621087a11045c6905117152cde06580d3019a2e6459b833904ce0a9a8b0c0ed035601cc16a82c502a244f484dd0bd0d35425e00980ab212e1922361c73b0d852f563118bd5181201ec84d467f83e219fc18982d50c7245445d7467f8dbe1b8c3ad873b0d6e19fc11680ab0a7211142849076a2bb45745d7425983f209628afc0c708ed457616a8c18a2b7104c61646f78eb61bda8acc1f904e1455e3728702a2ab0cb4152515380ee188c1308256a2a30a2c2d150cda19a02aa8a7c04b04c645360fc8214a29719e4055514998120b54610514780f6443a8a2d111064d450e0b6817121a62d1a12cc62300f6097412c4b59809e2d628a0c059019a0204035913f8cca19ba89ec0ed023144ee16a8246a11f018c847513985120c6a89bc5a3187944d60619128a26701cc12351318da203c40cf416b80f218a431386210c460064027804b02d205ac0db819ea25f0c1c191510f8c46443a36bc76f0dad44b602c80d3034a072408c912ba17a1ab2894c0b10549449e06e8a0ca24b038415251238e3644863728674a23f0194224835b07454476361873b0ce5446e06e82670539446614382a4a22f042451550d380ee037413390d2a227078c28a51118ec2)) (q (ReplayFast.packedGroup 6 0x95e310807d0c46096c018841103f2095c2e490510ba215bc8b581af00e2016405586770ed619ac83a87e9012a165450e814b11d9319e6288c668cff2f9c606867f17ce30341448c0897cf2f9c8438285213142965a1907b186142660a38b46a10f051c8b34be7848e051c59c8be7228e459a11bc063046d2ce603e80810c46032c06680d51672096c01180c9088e30c48a98b4e97cf051c18186b7048e45ac0d7807100b202ac33b876b0cd618e45f35075806e02123f4c7e916792f9e03e80710c42188c60c825b006207e42088be7213200ec0428b54973302d41524247828e13241238b9918b60a2461642478992051c64280810c4618e41234c25886601641aa8c2498930164612c3bb072d19fe04090848c8f14e42cf41478c8e051c1458277018e02e426481af00e2188433f9051081e41ec20a8413069a2d0c2ce85391852193e02c84410c9e2f525a1c0cd16852f5602c86fd072e0ed4612467f851630b2323c147051609dc06380b909921884616905108260d3461886471851051e2d1814709920204311844f048f0c7c62d4147a1fe051a0a6c62300f6096c0118bd4828f05240a6827b099206bc0a3807100b231fc06a8437015619e433d876d0eb61b0437e85a318fe10dc0608246829b1324310814d0cfe01f4227802508252f56314862300f6095c12d80c903f23122123c45118e60eec5ea824697f700140354bd580b2079c00881f1072e45c45fd467f899205345e28bd521d505363118c1300f6443c33f4147828e0534145829718412e6e01280c8829b05240a384c90102188c62d8297063d051e26486210c460b540a38023003e009405f80c104b62e6a0a4c44f0b45051e264862305aa05340a4807b221e0a4412d81f9178a051a624c0df04e92f16311807b0522096c0188621089e104a0a3c14717f5053616a84c902960534038808100b211046248bc508a6038c2258c0f18262ce403e80cd006e0324041827721992f1626480810c4e18845d0807d089e103c2098031069a0d742178bc501b6191c064829118293126220807100b22f54229844b181e2ed459c80d3006e433c13b85a2981f112c5f0c2910b452f5626480810c4e18843118ba100fa113c207841300620d341ae842f00fe2f143238b390522096a323c07101aa0eec3234bc58c4609dc064825b01ba30225d0c623182601ec88782910cff096c5fd81f9028f08ec5f040818cb22e843108623142e02045d0867f037606e431082d5170a051c86b8c62828f19fc0dd80c5028e03545e2808105aa317c5ea8c588103030c06280810b4619fc0dd91470d212f5605890e8978f141c23b4bc58cfe06ec0dc8081228e1884311918d17421a445c18ba585aa285a5c1c62117052e868c6867f0376051c06a80cd133a2e5c5ccc4c9167d2e5e31c8b8b96aa41ec6464b3f8c7232124cecc5f169213244ce4b39967e3054264907b182519fe0a380d3177219fc8548bbc8cff051c06980cd167203545e5907b0102451c33f8bb4828f051c32c4b61972e319c07682d502a90e8e003806a8387093420241478102451c0e1918d018603140a38b7b18a209f45b090a91815070e8c6808116c2051c5cc81c322ca451c85b81a100b202ac5c590a91742188482891650102451c85b81a100b202ac33c876d0e1619dc3b5866103860e8c2028c488747031405e8059069a001c1d183ad00d52e860a38c46971719e43b6870b0d821a6485b81a10c421a445c58639171b3164828840318b52e2e63382d502aa00341234691a2ce3032340c6810155070e0a381c303761a425bdcb7b04f609f462c917d18cd2dee8a38c0d182245f45d2424b974a303a0e1c24b0102451c0a3814922ca2dec0e18ba118a209f45cc90b7034218842648b8b20a22f1c8438b8c9717051c8b28081228e42dc0d08bc5210e2e2a125c14b22ca02048a390b7028e2e640d0805902922dec0e18ba118a209f405586790eda1b041254ba196c202048b281c32152051c06280c322fa311a5ccc0c5018645da5bdc14703821a468c6814f099218e4347c62120e9053e3108c5920a2132462d4149899243aa0a3c6590c42053c0a38623142e053c8568441231a45940409147216e068402c81c318a20524055827d0d2203b45bd41498292053c8524149829e42b4220918d02921a44347414fa15a2f5431081bb17422e1424c8c5b09922af20a3c147215a11048c691650102451c85b81a100b2053c5cc80ab0c42070c8628c50973342b45ea8b6122ca02048a390b7034219e43b6869902a603b45cc8b84829f051c8568441231a45940409147216e068402c814f214a1a440554c0f981a09f463346918102451c8b281a1018a02dc02c86210386314413e8b7b0932132483b8c130d22104c3a7834d06ba1bfc1ca83b5181d429633b876b0d5242b45b091650342188c0e190a9177a42940e450ad97aa11048c691650102451c85b81a100b207046068c6704fa02ac33c876d0e162e848568c5a974345940409147216e11040d0805917aa46346338c0d04fa02ac06280c3017a02dc3108b3b88262e841ae8c54828f2f54310814b028e2cec0dc81bb17072e0c5c24b3ba31a2cec62881c10102451c310868f218b09f45bd8b8389322af2347cb3b03822d8404090a9088245948a390b703420164055867b0eb61a3c5c1849920ed) (ReplayFast.packedGroup 6 0x460a38621038600442189151220a2cfc32540118022070c62f80e517e6051c038808100b206bc34791510d6e02ac33c876d0d822cfc62c806510e603241428c0d03e20922439c62110e52cfe6338bf30e0718842e885c9071a2d72347c0110386317c5f981470c4217442e4844908962dc462c41c3838645ac218915083871c0c8a88b5b0e06454435b8b3f071a18e40e1467f81ca0ffa0e1c1ad00e2016405586790eda1c2c36081470cfe070c3474b3f828e18842e885c90ade2cfc56e8b608e071c0c5bb4b798c7232325bbc63916c3051c3108623174a19fa381c0c7035a00440a3807101020164227844b08a231fc5ff8c7706aa09fc05586790cf61db43ad86990dfa191c863839717220efc644812d2145104e37d840f8eda1c2a1ffc07b050a03221c2c07d081d0046229814700e201643108413002210dc3818bf318b206bc8288c5b22a21adc05586790eda1a64385838507fd1c0e00891510d6e01c40d6805901562ddc1e887030c7206b403881470cf21db434c86b916c204b46494b778cf21db434c86770ed619840d6814700e201645a6c70305aa2d265fd81548e0718e433f40118826051c03880590c4210c43818c59035e41442288c5b0d6e02ac33b86790ed61db433586c10e160ffc0038011169209246064b49829e02145a443858c42414462d814700e2189c1a6800f06a2054c62a823f047605b46328bdb07c214bc02990d308560e12381c4310826051c0388059035a1c0c35b80ab049b18e433c876d0d8201c433f824d16992d6e31c8c04969b19e43b6870b0862051c03883ff0d1d2cfe31c8c7c8e0706b42188071089e11446398bf904fe02ac33b86790ed61db433586c10e160ffc003824d1822053c0428b4c8827051c31085d10b920e3438191510ade104c5f98add18cd104e38191510d6e10d40a38071028a020402c8621035a02ac33c876d0d322ddc0708b3f00fa104c012802f01920a1409190b0967f19ec3ad86fd0cf21db4385838d086a051c0388b3f18922d6c21a8147167e19e43b6870b00e20ffc6424b3f86aa2cfa5bbc43522a219ec3ad86fd0cf21db438586770ed6198431086b916ee01f4209834d0b2a31225bbc3bb086a0e340a38071074631245adc40521a91ae622986250c4e14440a386210c462f4433f84fb0d710e8e02c83a28e070e340a386210ba217243818bf316b62dc66338b5d8ade2b762a08adc96b7031c21a814700e2113c62d835516b6191c6124b5b8df61db438583fe967b2d240a78c0c8e070eec21a807100b206b438186b7015619dc33c867b0ed61db43ad86610d321bf459e8b7716ba04940358007007231245b8854116b52d76060814701022d725bbc071035a016405586790eda1a640a381452162096424c8b7704762de259ec67b0eb61bf433b876b0cc20eec21a8a7f80b231c2381c1ad086a01c402c8a7f0e064294055827f0932124c5bc812d18051c0e22781ad077610d40388059176602ac13d827f17422fa41aa814f072a2cf4381912120e92ece02c86790cf61db43ad86990dfa42641ca4a7f889e06b421a8453028e01c402c86270c42189428890a5015609ec13f8be91766053c27d842b14fd429622780c7086a19e433d876d0eb61a6437e90990c8e3122851c0c116bb048c0d680c7017601c4311802d01ce03bc12d815502a60b545ae5099835a051c038800f06aa055416a8ba0a10f43e46335073815642ec08d4c7180d6001c1ca4c4781ba2f5260cc621182701f42094c0fa0e603225f3c28117d92f56031828701912d3e5a7814f18292d5660c814f16a92f2e1e3845e97370a548be4b97850e168a36fc23f0dbd091e0d68071048d2e2e05a899d818e0a82370c2950b4519fe60c807b221e301411d91828c9f193c6398c110866303c63b464f887610d46098c0f18fd095e13f8bec848f03b416290de829f0a148a94147828e02041238257029e193c33f80d3019a03544ce82931796422233fc257028e091c0a7864f0cfe4224610467f828e45ac03881af04ae091c0a7864f18ce09f402c80ab0cee1dac38a8081050e311a327c1af00e22e2c1438b46829f091c0a3867f172e053c06680d5133a0a24852414f828e091c33f8b9718ce01f431080c708260d741a6827720a245ac0d7807100b202ac33d875b0dfa053c1448c290c9e15045f6414f828e319c02c814f17e61b8462a4b9780fa1884063841306ba0d3413b905122d606bc0388059173602ac06680d5172d2e6e31c867b0eb61bf48b5805918fa31c41da84f1072919fe1238081173619fc06980cd01aa26748528bcb967242545e5467f84ae051c5cd8c6704fa1884123905122d606bc0388059015619dc33d876b0eb61c548438c2900fa188433f8be7203a111c209834d0b2a2f52843c14722d601c40d782571736319c13e8059015619dc3b58715048e0204623cb3917ce188482880810c4619fc62c831b065a311a59cc07d0c422ce25f3c0810c460c7c62f4b9b828e091c12b81af00e22e2e31c8b9b019a03545c54b9b84f645ac02c80ab0cee1dac38a8c3d0c42414463e807d22d6020433f8c8d1673111c07287e99736104a33fc3bb09d6117a12bc0810c462f9c12b91472146303212bcbe70cfe095c14782851841095e33f814717ce319c12380810c462ce412b86b705020c6c5f6832d17e1))) (q (q (ReplayFast.packedGroup 6 0x11ca371c73b0dc50d26316863506850d061a4862f068122e60a790a90e051c4e372871290e719ac34bc76b0d2d08c6031802d0461202e07481188ea709cc385c0dd0549053e8b2814e8e07004458946fd80c61d4a0a7c6c1029e1b7a12cc1f704b11b86008902084b30a54857414f84b2053c0708287054a004419c8b1284b3096436f469983ee086a12cc011162e09640a79147213a004434c8b0a8cfb004459140ab8cfa02aa0a7c14f0dbf0044587469985aa1a62360c01115fd053e008814f162d1ae602e91608d6f12f428a46998c4a189c28880110c42188c8108b27160613ec50a467b80222c5a327c011058a2bf2323c0111661053e0a780c522a209620a7c011029e2c5a16bc0e5089203220a7c14f04b3004431c8b30829f188c16b807b050a096c0a78627213a10ac323845104b22eac5d38b9d0d222dcc16284991385096616b864708a2189c0a7909d0856188c03d828504b6188412c8c5b18b21a442648b85093229d2323c2850b4509660388647213a0b5c0a78259048a4324327867a8d2300b401181228cf700445848b27160a2bd413f804101a219de86680848c8f06bc0da8ba688cb22a418488b885af092c32c80110c42188c58b82d52042285a126c0111606035c593424b80222c2a0e1c28b05490536144831e8023004432c41478df21982040c05900ea195c6124011810218840a38011019603540a681c3168630c403b824b2112191c5f68c2900d208fc16b8a5e84970a5c2258c0e8387053400880d3038505360a6869100e2051c00880a1029a093406a80810cee0a1c0318873167e092c59c8c5b0d821c343ad86fd01a62e0c1aa8bbf00b201a41ca812d0926318a126c24d05aa02040a3801101aa053412580cb0cee188c310880d17aa00440a386210c4601a450384650cf519de0a3814d0cee2fcc34c814d028e004406a824b0c4201a411f8a5f07ca319234ccbf318ce18842e885c90ade2b7462c4677849a0b5431081470c46285a126c14d0d2200440668b3d002203340a6863916a9092e5bc8c5e829b004406a80cb028e020431086230496112c8a8814d1686308403b82d51016032414a8bed049a30a400881470c42188c034823f140e0b5e1f28c38849b092c22591510022020406a814d18420b541264257a13e1bea126c01101a62ee40a386210c46307409586b7141d092e00880d5019a30c462f8b4f05aa00440a386270c4218943118069140e19ec25e850a829b30c46048291029900461258011028e020431086231862093412b908917da191c61484490cee302450b82d7047e08ec60e90f513122b7c15d86798bca436233bc28f0299191e8448bed0e0630f212bc24d0606092c0088c310b26112c843424d80221a4412580111862112c0a386210c462f8435c424b886e092c008824d04ae4224614864700e2016433b81af015519de33c876d0e1618848288c2d028e01c4201425780221a44126c24b002230a42288b9b17da1b7c2ce424b8022051c31085d10b920e34125824d211231442b78add17d9093600886910497093487c824d0dc206bc1dd824b00e20164008917f015619e43b686990cee1dac3308245028e45245a4424b802230846048bc50522092a126c011028e095c8a3824d2112188431186b9a292285a126c1af018e0204311831f04991ade24c8b7e849b113c063801100e201641268257228e00446044257818e0204311831f04ae0044348cb471841191e35b8be718a1095e0d780c70102188c18f844f018e0044610824b802201c402c8257049509368bf824b8c8e02aa008c011050e092c2189176849706bc00882870102188c18f824b049a0044143914700c6051c04086b90b4621cc59d869090e7317c072887301912cee310862316751ae635c8639167f317c2248c588d731ae4646844918f91ae6225845118ed092e00882870102188c18f824d00220a1c8a3814700e2020402c86b90b46092a59dc2d5101a18e406480e519191ae61268011050e451c0a380710102016435c824b849602ac33c876d0e162ddc62f8b390d82316a35cc6210c46112c62f8ba5182909360d7824d002202041439084849b01c402c824d00220a1c59d8b7b015619e43b6870b028e188459f86b917192cee1268011050e451c031814700e201643108b3f049602ac33c876d0e161ae43608c5b00fa2cea35cc24d00220a1c8a38063028e051404086210c461ae407080c92122203235cc6390d712cfe1268b970021093600882870102188c18f824c8d830d54202468f95aa13b455e467b8c42188c50a864b89da283a126c1af0cf600448a3864b0496051c03880590c4202ac33c876d0e162e3400891470c96092c03880590156093433dc01101021a3c0d681ab0cf62e12347c011228e192c125864b0022051c040868f0cf62e0a347c07100b202ac33c876d0d3219dc3b586610776051c5a6467b80c61b6401681228c9700448a381470c42188c22881af0c9631645d28c108c9701c402c864b015619ec347827b18811a3e00891470cf6302a325c44f0c9519ee22780b500220a1c8a3807100b219ec32580ab20462efc13d8bb48cf7114c0a386270c4a071428884fb0c422b52325c011050e191e323867b0eb61bf433c876d0d323094624909918b5070e04082890c460c6c1969095177900460088081214d) (ReplayFast.packedGroup 6 0x3b46b350e981fa197a839c05b20e5426e0d581512136046a873c52f043543860298032a1bb07ac89950db816a02cc2d150d7837a03dc091438b889a0e2a85fc1a5217e047286ac1bf05d24182153c0dd01350a7e15380b3053d417682e86eaa19f139c04a819ea19b143c28884bd08e5432625f861ea18f11ec24f848ca18b12fc272850ea17718fc31b50b7851e0c72858c0df08e942b6167861a87170d8c1d24381870200741c550a781be026a852c04d083a0d741c150a38c2e172c29950a1838a143a84cc47b212b1c7424542dd860e0b72849c15f03394246155830905950d7e2eb85330a62014c1af8382a113128c83a848ca10f13840af84d4a0ef148c01950758e461d9c2ff5061851e0c6a82cc75f0bfd414e29185210065413e256848d0916040c1b6819f085e071422984fea0930bdc31b5041a2220c920eec1dd03a2032281fc10902f10b7e15682de82ef01c403781c702ed132e23e84caa0730a3c17490faa06f01d421f8708a06b006410a41db89ce076c17e80c900ee066a819c35b07be411a818cbfb039140b60268098a053013c10d4e31835e06d40d98e30a047016c24c876d208a047a810c68b0cd5324e2f0821a991b13940cf4c89807a0ed41cb8c85828e01aa63fcc7d1f160f2c7c04c7d876a0efc7c24c77851631ce22585a098e306f407b81628a27144c316850c98cf06c4162811898cb03c40db817b02c5318e06880430109317e0b1816701fe134a62dc0b105412cfe1f78b3e8abf0394150455b805e03cc07a83ab0ab6157c2ee436786ce0d942ee433f85120cb4628418f86c20e0a0c6c18f031a0cde19f83370c6d06360c68503054a0a9c063809508e9316622483a498ab13a40e54c5181ca0a92606c0e1181931261f083a4988301840e080c896c314bc2c84745809e2d843a24c3d866a18da61cc037078e30c60358c2da27e020a614d063064530863459092983b0a2c1504c1581ca11ca608c2892249303e13e90ca981b0cc41524b3d84d22cf2605c32d18130a241524c05869e0e52601c0ef0245297e0e0806114bd2ffe0e58bfb810619b43554bf986c20e1a5f9cb7508bd2d363328689217a2d3403542d9a20e418416c4bed8062086a5f4c449208d1a1634286a9021a07245f3c2bb17b71b1c5e8c6e9064513f627e81ca97970f848234bbf8a5e2dda328d0430ca12cf606d8b3c977b14bc30a8590977309ac31b4bb58a72163a5d9c35b208d2e9e24c811e974b1c248494ba1852e1692087c489021d2e6e08d909b02a52e5e1ad83aa9723008c10a4b8d85a60c525c2c53907552e0e1ad83a496ff0d3c1cb4b7b88920eaa5bcc45101912dde1ad83e1070d2dce38a845e96e314bc1c34b61805a04525aec0ed034619ac33886970d0605440e482d306420c525adc0df0842026a5aac35b070d2d3e3618248969b043c250811a96931bc4192436186c20d7c2ee4b47835e1c225a1c0e308e12cfe30a858e967b140c23b4b3b803a40c233bc06f0ced166e140859a9673033c8674b3180ca40fa040c43b010128361b19040901701cc89d477381aa2f2a123c27f048d1dbe02f90e68edb10f4863476b80de45023b1c5df206d1d6e2b8904e8eaf188c829475581c240a23a7c1a510150b5e03282d68e9b069483b474b886a31223a3c06f20e91d1602782148e870f4482447418bbe40b2035c05900d505460388150810b01bc042408980de0222124c0730491054e038815282ab01c40aa439780be0e5a200c07508010e5602f83948737017c1cd439980be0e62116c05d0459047e02d811e8237016c08d411d80b6047208cc05b0231100e03a8402810701bc041408780de021a202c07508091cf63b1874a8e0b1d8c38246d38ec61b4a350c76f0d4119363ad864c8e571d6c39546898eb61a22384c76b141919163b586448de71dac38446f18de61bc236ec6f30db91b3637986cc8d4f1bcc353473b8e861d02391c7430e451a963a186a481b31d5406c47398eaa1d32383c7550e0d16f63b985bc8e5b1dcc3a346e58dca1cf238dc6e50e35147639d851c8deb1d3c39c46af8e9e1cb2341c74f0d5d19263b686488ca71db437a45bd8eae16f228ec7450a39036634180d88027194c00946518ca2004a326c64d0025192632480128c8b19140094b2f81da016c8504a158346285236cc0630db111e603d8478965701ec82c461f8bbe187a593c5df20652c8e2ef9034881701f4205409b80ee026a299c5e10a65103603e840c882301f4208423580c608d2119c0630465096e03d825a84a701ec129425580f60952177c62305dd185e2ef861689ab188426a44d78c42135a26cc62109b1134e31084d2874b01941d2412380c2048a04cc0770131025e03b80968a63178429845378bc214da29ac5e10a6918662ef86188c3b177c30e461b8bbe186a178c62305e10bb631182ec82cb01e40b2416380f2058a0b4c07902d1136e31084da874f01941d343a980ca0ea258fc3fd11712c6e00890e0962f0d8c81c423980c608e2589c01116552c3e0088b269617004458f4b0980222c6a582c01116112c0e0088b0495ff00445814afd80222bf257cc01115f12bd60088af495bb00445974a5f852e43f250ac07101d605bc0a84197884211ca0cac1970c6a0652507c1ad141e44ac0e44a0f835a0174162913c875701941d54a0781c6)) (q (ReplayFast.packedGroup 6 0x8400a8183022945fe297917ea39f14bc13382189d0f01bc01b80830cde19ac85e8709044e04626cccd991d0e05cc6d04d9982ea05bc6cc51cd84d20a7285fc2c504fe42fa8e5c095085d47261aa8404a2c306ac8b051c7817a00840b28dd10cbd47163af8cdd8d8e0aea64ed1c5193a05cc66e51c582ea05bc64d51c380de01d43bd8ca5083a34ba8e0c615017e02bc03282a51a320eec7b74879a37234b23f9c0651a5a0ee469a457790f21fcc2bb51bf838a04e28dec03d00d60dcc3298662a35346a441251bb80ca46ec1dd83c71c2946ee0328cbf075e32f28dcc3bb078e3ea28dbc57d1aa146c623d848a97cf0aac5f351af854a347a644c34f1911463e03280631e4539060328063076e0f44683488380c63c92414c8831052128442b4883893e12ac41347f5910639042c087f49c831fcc25291ae9107220c3fac0150046086c05f80af00ca018415287f504763bd47208ef7092e46c2441c5810b0e463a3fac0af017e0a9469191b70fea08a444151b7818202bc2c28476a36b194c1b847f38fe608a443c51b38fde1f5411d82c505862f9a8d8d1770b0a46be42e82290fdd047e1169081023d46b606080bf00ca018c2fa91ab8b4615b28d4c78702121f428d3c3212339469619191a38de21dda867c2ff219d46862738382a33f019403183c1047e3d3a8cec0bf015e0a928cdc4e10c6d46667058cb7047e37da8cbc2411a1146567ab823b1e25464e0318f1ea32308ec777518f8fd608a4416457780ca018c2bb83931ea5462e11d8d5ca313019403191878a3e15aa8c1c0651a5a08ec77f518180ca3dba8bfc0150046086a8bbc0c1015e11da267c0c1004a105c267840a9bbf18cc6ef4a7f8cce1bfc1dd8a7e8413175c2ed82089e3b0bdc177487381a206bc0b984c9010621cc78e517389c2067a87cc34f07620e52835c6f70e19412e81d83a4a01311441d24f458ab245a278ec0eb02e6054a74bd06b215d3a1604b809b1ba30be480c4d95899205526c3c1ab01da047a1b5c36b0bb9361613c822c973703ec0914b7b835603b40b78b9a83bb07743ff489380c221ee0f1813a907b018c1198029019120c631182f50c6d20be320904a902b0fdc5bd83fa901f16e415f45b38b6616d48bb47ff89ca14423fdc1bb21f11ec628f87b08fb70bfc04a82708f970dd41be80328f8f0c2419246bd8ffe1af444747c189da21ea35ec1db0f8e1af405c8029215e0bec05d8077005601ec11487cb0f8209cc3db852f0b0e0e9441887cd9a063cbc1da8f308f9708a40ed86bd0f961f0605d80b9102a1f0435e8029215e3a0405b802b07560c7c3e68609061e392c79e8f43092e21923e6c07b00f23c7474b82d51e891f2e31f87b70c3613042c546bd8f8220543e382fb00ee01ec139820b112e1fec2fe875f0eca1b1c35e91070f9640243ed47c18af61f042b881db0afa15d4449882f09822c8a3e0c7c10bea15ec44b47c18af6076c2b887b7112d1eee2fa87b78c7e18623d8c5830a611eae03e807909c2135a3d3c2790e111e8e05c879b805242ba3c1c07d00f2173426d424389ce10aa0edce81059e225c12181db0f4e1e6c15885eb0f621e0c3d184a30f6d1e8e3d18109057a1b343b485fe8f371e9c2f582fd22f61f043d884ad0bfe1d7c38e81d700ee01e40cd819509c2040c6e987ba83b71ffc3d580b9005242bc19c832d00ee01e40ed81950a3a1e6a0edd173017602e405b801f00f2076c41e451d9b2a147416a8d848f570bec3c2c07700f609c2121c7ab101e3a0416788970fca1f343c282fb0bd602e403b807b005201e4857857b22fa1d9435e8e85041609c41968339048614746c282c51ba205bc0b98d869d0b0bec6ee480f859e225c3f287ab0f9a45ca404c2ab05791f368bd8e85101e082c8bf81030f9a0aac15f86cd0ed220228bfc2fb00ee01ec03c8195067209c28bdc2fd00ee01e48bd4809a016129c4044de9861e0c626c2c07700f2361428e47fb8bd6179c3fd4d9b8ebe1b1c8834d9580f636546cd817102e637a26cdcd9500ee01ec6b7816f1b3545f62bd85fca2f713940ef819a9ba711f42464dd19ba235940b88dd2a2ef123415e916d8d9a1c92742c2fd1bb93a0e00b80290429377603b807b04e536166ee82c51ba238ac0ba8d849d0302dc01381228a9315242ee4ddd80ee01e47408ddd02ea364a6efcc9304e5365603b807b00f2365474181751bbd37ae1388d9f817202b41524d97802e00a410d451d80ee01e46cf8d96802714740094d9fa2da37ac0b98d9e9b2f365c742517588ee10aa8b9c027002e045289fc03700d644fc3a3517183ae0d126f0c0b9015a0a826cbcde102ea365a8b6c16f02e235d28b5d17920fe0462102c205040e17728b4c1f70465429e85382ff0131459e07284748c8b01740f4864498930d6c6245165887e0d542a0839aa2c715041cc516181da41ca8aec075087a1c228adc27f036a432a8a9c0dd04c2026a8a8c1bf05d2058a8a4c5ed0c75450e07091418376032289ec339053d44ee22883a8a26f0a14150512b889211ca890c28522413d967b282851f093da67b482851f21448612e81f904a5197632e8764990b32141ca511d806e020a887c4c9080944260f88083223a44ca882c561046505460d580ed02a143ee06a843320e5043e023810ea1f301ec14780c8a1eb122425950eb81d2) (ReplayFast.packedGroup 6 0xeb40328cbf00c637d46fd4de3865a46726ecc50d18fb04d419a45438b2a150a436c595061245223d9c50d066a0eb41ac81350a02019458592010a0a18dc2838025002a37b43d98382905302f4010865f05f205923d9c065197e01846ec80d30366018c6fd84f5017a015c20a84211c3635e421e8037058e378c3d98c5f02da2ffa3d9c065017e02bc17a82f705463812163c0d3058d14361d69201066a0304057806500c2009400a850d0f660e0c20a8421105238347308fb51b8206cc21e847700ca34b406680631e620184730870300ae141c2828ecf0c6e47441638e9e90531ecc1d68025002a0e0c20a850d0e06480419a8061105232e46688d2f093245dc282863723a2337c26b84c910a120a63d983ad066a03040578061078221b47328499105211da436c3c10f660eb419a806300c22dc48bb88290932392411d8e4290530db424e84bf1086219c74386008f670eb403187b3105247d469848298f661104286833500c601841dd83b90fe632e46818cd1238604cc0d9849919de035c27d88290a22183c24e8057217e4044433482980c2489c66847b380ca3edc03291eb1a59143638183ad24020cd40328025002a18b41c184e3083e137c20d91c70f6614347068fb71f6a3a7c264813310da13ec76747b38e06009400a83830c5a480426f91c70836107c2718d31197234bc66f84c9026621b427d8cee8a1b0eb401280150706139c20f8021077604547074335875a009400a83350a1a1ecc41491fd00ca31f469683cb1f5131f61df83b11a5520a63d9850d066a0eb40328d331f7247fc1da8fae8f670cd41d68025004200543d984e309ca0e0c414811518f933162f485fe9053008400a811500ca20a465f83cb1c2920a61df83b119791ece2868335075a0304057806108e2107c273882918fa1ecc09d82cf205d31f60328cc51c3e0ed470c4829866a0eb428680c1015e477423847b3875a20a490c8842858f03b4163450d80ca008c90891e50a1a04c43d992251c82455463e8ff7078e3c3c7f24c7d875a0194030882907a239d424a88428f67143409883ad0f6620a424988428f67488c031802324520ed41dd91d88a1b04c42894335866a1ecc90891e518fa34948c083b70926143442b8131245d460603280611a9a353c66a84f7092a215c286c1310a1931f6032921d18fa0f447c44c7d80ca3e2a3d9c33500c2475c90283bf1cb20cd48eb920507820efc7cb9205066a475c8c08359077e382424c83ad018202bc8fd84730f6631f2902c33500ca018472a833523ae46041ac83ad018202bc0328e0518fe3e2c8fd83d5092a3e343d98472a0d317f483482bca303475c19a8f73077e46028ebc3351a320d6419a91d71a4940461619010a3af482419a91d72409487e1de83c91a81475e0328d1f015e0eb4060847323f6124c1d88d1d0f67008c8eb842104ea1eca8fdc62f23f5482665b8335875a030405f80af23ee0cd48f2920915ee314490f8476a4130cd48f291f7075a02fc0579209076a2d9c8bb8c51243f20bc1505209a3ca02fc03280611c1a04ec19c8c50a3cb01948f292091c3e0f4470e5209877e0eec71251e580ca479465f4335a412487c19a9210a45f13e467a4335866a467290fc6330c5e47dc1d680c1017e02bc23b850f066e3142904d1f7075a030405780612412484490f8b11245e11da90fd21123ee0eb406080af00ca018423b921f188a48ba90fd211075a01841da83bf243e48be2818140a4230194908922f077e0eec7e1522f9f720f447db522380ca48843ad9223076e3572904d20906764672915d22b1fca0f547f3522b87960f347fd5209875a030405780652456480409892090a1e11dc9175231876a0f041df8ff2a45f48b41dd83b5077e3fb2916cc75078e31a2915d1f70c6d48861df9220a453018467b8d5b19b613ec913c49910ad4896032806119e6353c27c8cd5092a215a911c0650eb63582910c3bb078240121abc3ad06ad487e9008c6ca43b0efc1dd8f90a43708ec78652198952128442652178042005408a521584763bd2909c025002a138c1c1521180ca34b469983b71a61483e671920d85ee058a905cd5107623522904c06516522c741d88b18a40f0cd4628520580ca349c68f83bd1a49480e86c8808a403009400a85e1070d47fe012801523fb107c1c151fb8262143a8fcc0bf015e0a828fbc0c1004a306445c51f59e6a0f047e28b7123dd47ae1d6806500c60eec8f551f39db60eec76e51f1875a130a8f7c23b1e0147b61d68590a3d73cc41e98fbb16e2460a8f4c75f0d8e20228f3c2c51fa93c3e8eb823b1e1d390603280631ea239047a74f0f9e1e0f447865155a2aa0f441e98ffaa2ab3fdc1ea8ff89beb2dc411d8df49d0f1d7c38e84908b7b009400a838286b30eb48bb4357818202bc23942c782e23a1a0fac063196a02fc057827f1976455465b41f383ea07cc2de42c38a820a0486587010736003c1ac835721be0b1c16185fb0b7a1d728f2ccc5076e330a8f1c477198547861d98d44a3bf147c29951dd804200542738114a3b716442c7851f0a692ce60388b38a3b33d547f691d71e2308ec78851d78a5e40a22b6c6c7058115a62b685cb0ad12d9e01280150bc20e1c5b34fc99f920f541df8fba9f933ee41e08fc8a3ab3edc8e9c3b51f592dc6012801516e1464e8c89192a3a3)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0b68015012e05bc05e806500c6008413582f702c63a2411d8e908113019458581f5017e02bc58e8d2d058602246a7817f19e611542bb8d4d0a021b940678ca91a3e32d461e91cc8dcb140427a8065163a2c2c50a8cb48aef13d4032806119aa0694074811b217a1ab434a86e5017a008406b81cb02da05bc6718165098a10dc279445580ca018466a81f51a5a0b0c0bf8cf3034a03a408d90bd0d5a0eb48bb8d4d01ae116c0e5816d02ea32a403280af002a025c22a8d1504c2347a22ac0d700ca018466a81a501d2046c85e86ad0d1a43440318d07017a0084039827903e241cc899845505a6072c0b1816f19c50cd60ba833484c702bc00a8263012d0cf603981f10c910cd6067808282ff019404481371a9d022603283ad017a02bc0128015108612ac24484af1a820e0c19a817f0112138c0f282cf110105fe030849d020604ea044c065163a2c2c0448637067a40bc31e8866811301940308cd501d2018c68380bd004215dc08d868d21a20224671816302fe0b4c1728d3b1a2a09fc0f89132811301940308cd501d2046c346866d002a02bc0448ca9012e09a468f4089807e05cc0444335908601942448d41075a009400a838309ce019458e8b0b196e347a161c06500c23354161833490e71a2434d417f817a00840bf457780ca018466a80bd004206c40d58d3b19c605fe0bf82e302c50b0e03285771a9a0b0c69681f5075a030405e80af004a008400a8137195e329c26e84e309ca05941c1840b0132338c6a08d4b1952011c4394caf8586190403280bf015e46ba653c2c30aee144250ac06500c233540d280e900c6341c05f80bd194e072c35686ab217a427c6338d3b06520c5416982e3142a338a653c06502ea32a405e80af00ca008400a816d02de483c04b4c7d82ea2ffa57bc01500462ee410a45778aee01948db457783ea01841618577020604ec2b8806508a634b424e83d90e0e1d9430080650c2a018466a80631a0e20041628d3b067e347a2bbc06500c233542838335892a353a161c3ad018202bc23b80651a5a018466a84951a9e04dc67983ad004a00546a684fb058618543068af9070e46242bb42c380ca018466a849523e2353a0fac3ad018202bc19a8477058607d40328af71a5a34ac1d78d3095ef07d41618af698bf01946788cf5075e33ca57cc06515f235046a683c51aa12be657c8d49075e357257bcc7d18bd19d665683af194d117668e83af1a450cd616181f5066a117433a8caf0a0e04d4658467588ba0b0c0fa833500ca34b46958cef075e141c698445d88ba0b0c0fa833500ca06a457b8703162232e46968d2b08820ebc1a78d310a0232ec33a8ca5196a064490b46758cea015c010806f019e010c340827f04f234a4688808302da05c48a88cde99770194696806119a2126422080c1017e455c1cd85390a82169469b4af785860cd40328af7026a32fa65ac5050c6d2bde19a81f505862bdc2808cae9967018466983af19b12be61dc91e095ef07d4161833515ee214457c86370a0a32be09a8c5fa376330a428c0c1017a018401280210c422bf460c86d109321b844284af7826a2bda57ccaf9076604d465e4af995f2317c31a86330c5200540118615042a20bc1684af9875a2be462fc135198d2d9e61e8c5088bb0b0c19a80631a0604d465a42c3866a019403182c308ba3cc409a8dfa88bb0b0c008833500ca11745b385010a0a317c7068c450c6e485c00a802305fe08548c14c5f8a0202fc032813518be2da40088c3d1c09317e6288e0496cf0d6422ec45d078e0b0c19a80651f6e04d470e4af98c2a476a3d9c50722ed143628f853088bb07d41618065066a3ea409a8e1485870f041dd83b503ea0cd41d680c1015e0194286845d23aa11dc0318f2f093206cc220849d00ae141c76684bf01a61df443382c30c02197632e85b088bb0eb419a81f5076a0eec22e813516ce1ecc2718cbb1c051ece8bb8e168a1b018472f81351bad11761d6833503ea0ed41dd845d026a0eec0fa83ad018202bc032847323a9117606080af08e6385a0fac3ad004a00541c1850d066a04d40fa42c780c206a40d98ccc83eb1ecc220850d075a480419a80bf017a02bc031805715f207d422e84e3196606cc24c8dd5195e0f047138dff082a108428385051c4636046f8863700ea033416390bf1bce382c70982e3187a0a8c8678c5e995f06cc22080c1017e018c02b8cc3196a32bc66384150842141c29f8cc1192e32c43b680cf0e02432c14085a3199137563d983350a1a07d422e8cb309320db424e85710c2a37541ed87070eca18044334dd5866a143422e83ad2402138c30a8cbb075a164429780631bee08ec6f94cbb95f232da659c4e315f20eb490080bf00c2376c2828637240e375222ec1f515f21ecc220850d075a480419a806108ba45dc6ed81b3196635f42128cb71c0d32ce57c83ad240245dc7038cb3196f467461ec33b187932ce0318dfd00c2376c05e80570042139c26f813702ca37bc1638de488bb030405791e283eb1ecc220850d07760ee46638dd9195e14bc659845d03e932be0378075192e107466041f580c632d40f481f500c232bc0d98057219643946f6822d058a32dc6f18cba9bdb030405f85390b2a16946644dd98f660eec28683b9198e0cd430a91ec8f6701943d98dd91c3a019465f83d31c42) (ReplayFast.packedGroup 6 0x69422a8227219507ce0308e6500c63ce405f80af00ae192419e822504463d8485c825d034a06c414e8ed306623e920bfc1b30932046a044c3ad018202bc032808902fe07cc18983d72372115a1ebc313011201940f9817f075a030405783d71f760f4c22bcbc71f6d0f5e03281f30112018c7988015004608ec8738efe862707d403081f3020604fa0f9c17f0112019418983d708ae3e2c1ea81f31f19126e0128015082a0e0a22bc3ad07ae02240bf83130f66115c0f9d17f03e5115e18980651f1a0f4c8cf43d7811205fc1898065026e31fa189c3392339098e1e68c6882ff02240fa806500c605fc7678ebd1d8e098c8fc826707ad098e03280391b42033413183130cde020a1ebc23b1d650c4e03280611c7603a40318ebd075a42f411d8c67047e3acc76a8ee516e20cfc76d83c71dc1098e0328da100c238ec07480631d7a02fc05e80af004205b46cc816305a60f5c76a81b104fe0b14633869304761b8c759831306420a7412e826287af008405e816305a601948a882639d82018c0328ebd03e209e406691330d8619cc3a3417f82fe098c0328f8901120eb41e383d303e601947c08b711f19098e3bf845701120f4c1e883c707ae07d408183ad017e02bc0328025002a098c196829d219e0e0c1688fe523823f9a131c3ad03ea02241318457078e0f4c1eb86850d1203a48d3849a8d0b019458583ad00c6009400a8bf70d0a3d1a344c065161601840128015171239b4342d1a1196d126e032912d058a08ec7e78fd916e23c2222bc26302fe02240fa806500c601847db8f4f1cea03a48ce8321065a479c89643d784c605fc04481f501a6040c032806300c2015c09c813b07ae115c7a78e751d52126c0a882d30d0a0c841968a0f1fa91a1601c806100ca39d40318f4f01a602fc05e80af04763c3414e8267224237347b380830d722d747ea449b834a03a406980390d361a5c34490bd04760434633874f05561a1222bc49d01120f1c1e98793097e1e343c7879d08f617a42fd90950ebd0f5e3bc808903ea034c1d680bd00ae00840b283d7078e115c24d879309ea06a421b8ba488af0194585806317ee115c7a3449b817a00840b2827f1bc601945858c571f9e115e2bf8cb687af008405e816305a601940318f4f07ae09fc13c8fd522a23d9a1ebc06500c63d3c0698039002a008c11d8f0d042a099c12e8dcd22123d9a131c17f011207d4032806302da05d41318f4f1b9a0f5c869921a87af01947c4426383ea05d40b6808900ca2c2c0578061002a0f1c1318b891cc236347368099084a32dc72a4263804205b405e81f501120f1c1e9849b02ca05d41eb817f00ca2c2c1d680af00c6005422b8e4117ee3cc46d78f471ea615fc04b8cb70dca098c0f946e580ca018c585857f17ee185465b8b6104d9115e0fa80bd02da008404483c7093605940ba806516160eb422b8dc11b922d2c2bf8cb71b7115fe012801509be0e0a22bc0bd004205940bf808903ea040c0578061002a026422b813909be019458583ad0afe480465b457f80ca2c2c9168cb688af115c057801501320f1c032841d1f01115e37280bd0042058c16980650f7a115c2bf47bd80ea3e1a372c065004209fc13c8f7922a23d7a2bfc1a501d2034c0328057229642e486881f3044a098c8998f5e893705bc0b68065161602bc00a8ba91b323a7c7518099084a32dc74d43d782fe18bc31a851102fe02240fa803907ae01fc0ba849b0afe116c03287bd172209947c443d782fe1dfc37281f5020601941eb81951b3237343c9c45b0f250f5e31a86330c5e02240328b0b15ee07cc61e83d68f7b0194031921b1e9d1b9604480650aee1b946dc806300ca36bc31a8633161602fc0578c3d053a08ec1328da68eff07d4081872780c204e2372c1f502ea15dc24d8089007202f4010857f08b61b940b182f70efd1b9603280bf015e0bfc17e829d1f1115fe0d280d317fd126e0fa806500c239d46c6845b093515de05e80af004200540c3920d012d126e0ba879305fe1ef20bfc1a9075a0304057817f08ed115685e80e90e9e089432643d7817e02bc8e641f380ca329a0bfc08903ea040c1d680af00ca00542bb86ad03e605fc853842105860f5c04b84bf04d209ac2be91db1f190f5e05f80af00ca005401190cf0542085465342c380c204ea0bfc17f01a600e40328b0b00c601841618e4d17ee03a45a6836f1ea10b0e0328b0b0206018411d82c302760dbe2808cb48587019400a802319262f7a0f9c08903ea00e4355866d08a6040c032806300c2015c22a8c8d05861de409d849d097e1e343c7879d08f617a42bf85fb0eca1d74383872707ae126c1b780e9066a19240f98dae88ab02240fa80d300721aac336845501061b92653d215231d2e4600a8b90942b02fc0578c3d05391b9631a863300ca2c2c05f8dc116ce36e222ac0bf017a02bc032802102da05d46cc816305ea11522bbc4f5011207d406980bf017a02bc0328021039607340b68175064205fc6cc81630586115617b829d1b710b0e05e816d004201940fa808902fe36640b284dd02ea040c030806516962c2c22a417f82de05b405e80af0042005404c84e3084205fc1618165015e005404c841909c6019458585770b8a134a2bbc0af002a0264271810300c2115665a813a858701945858ba91d4632d41e58eaa82ff)) (q (ReplayFast.packedGroup 6 0x33b4172841d075a126c0f68ca3034a07b40fa803f019e31f422d8d2285cb07b4161804503ea022422a845d05ca04dc6768d1d069e0d5c20c844100c6015c680822b19450b9604482c303da11741728455008a04dc0fa85bd1a4210ec1aa8d1d19da011c074806300ae069468d8d0118ce0b1413f868d2172192419e80cf03d2343c651914f19f116f602284c7058607b40fa80bf017a16f41948673062a18cc31780af002a0bdc7424673826e18d421680bd0042005401188390ce620a417184d302c6175c17f82150a6919ce0818c9d032a1e222dec4c7058607b422e845506b22c341b744c7817e02f4842814e85cb0304012807505ca306433e42e5898e0b9403a83ad018202bc3bd84191642133e1b78476898f0b94038807500de0eb406080af15e62bd464d8cab099e32d423b42e580e201bc03980bf017a008401184c719363284172825305fe058a263c07100ea02bc00a8577214e106467243918d1a0e448a5445d811207b422a845c87230e4408d445583da0b0c0228137011207d41d6845518be2be40d2861523f246748ed832104ce19d401f8175019e40c222ac3ad044a1154113c3ad026e030405784770a0214141134455965a0ecc58c4227a3ee02fc05e80af004230f431b82a305fe09a417b8163193a12643c74225a3ee030405f80af0c2a314423b8591054214040f7c5e1105d07b60f6822501120ed400882c3008a04dc1d6806303de3aec1898eb683df07b41128089076a00441618045026e0eb406080bf015e07bc1138bc118a211dc2808c3c844f00441d692010b7a107c65b41ef83da0b0c022808903de04dc1e08ecb047645fc75841ef83da02241da82c3008a04dc76241ed844a0b0c1d680c1015e07b4280847683db089404483c1076a07d416183ad018202bc0f68477034a034c01c80e9017e13d428281ef044e31f40bf80d3017e02bc85e86ad039a08ec19082a51b7a2dc46d24227834a03a40bf90bd0d5a072c0e68175064231446db41ef89ea06940698011017e02bc00a819702fe42f435681cb039a08ec0b68321012e0a946118bb91de507b60d280d3044a02241e083b503ea00e416180e9075a45dc28284bf03da05fc27a80d3002202bc0318015217a1ab40e5816d0132025c2108f4d17ea2ee48ed41ed89ea06940fa80e90112018c0f68dad02ea30840bf41ed858613d40d2849d03ea03a404483ad00c6015c012801507061054113845516e231f46d88da308760d5424c817f10ce1a3434a8601081e19248ab875f080a07bc0f6876d098e179c3ac445581d236d4205c335204205fa113c06f00ea36c2112c08907760ed40fa80110586011409b83ad08aa102c3428689044a089c65b8882844f0eb41da83bb08aa089c008823b0d71089e1d683b5077611541e08011044e3e4c1338a14844f0eb41da83bb08aa00448bf8cb71f0508961da83bb078219cc1128dcb22fe373a112c3c107760ed403182251eae45fc7a4422582ea01bc069803900ae0894346866d010508960d280d3007203a43a7874d044e08941c78391212d19ce1e083bb00c619cc8ca46b9996e3bda344c3b507760f04032806323e63afc773917f0d111a160fa8089008a0b0c20583c107760ed409b83ad00ca018c34291f31d7e3b9c5b8868984763ad2342c08907820eec0fa80e9075a1a141eb817f0072018c346866d066a36cc6e7823b16e236a2342c2c3008a02241da83bb07823fbc339c61523e1102e1dd83b5026e0eb406080bd004a008433984dd09c6484c272816508163b747528fe9093213245bd4673875a0ed41dd83c10d0a467403186728d0b11540088063187a19ce7c98f831e4a2dc411d8ef688ab480463542c383ea040c22a889301120b0c1df80bf017a018c24c881b0fde0c2418e91b31e8511561d680c1015e11dc04482c307760efc1da8fed00c63d5491183ad16e23c42161c08900c611541db84970586488c684867310ae12c404483b7008a219c16787f48ce7022422a83b1076e0b0c6a28497008a0eb405f92130ce6219c31e8515204a348a339c08908aa125c34242c383ea1154044849705860d640ec86730f1d1a1625788428ce7125c3ea810910850b0e08182c288ab07d4081806108aa04ea22bc49920e5115602280bf204a34920f9c32709fe1cec3774045811207d400a802303e6115469883af0fe634ac68c8457007e011465291cf19f5115e342867303e60eb40fa806119a203a422a8d3101120ebc69584570d1a19b43f980631a06015c5b88cfb03d219241aa8d2f083a329406880848d0b07cc1d684551a6202241d785bd1a5519ce0f9808908aa34c41d791c31a55115e0f9808903ea018466880e902fd11561d680c1015e115423b422b807e01bc07481a5066a033c337866b217a1934384822b023111563bf81f502060184283813e832f0304057819683e701a40f943d7804a0054212838283e702241e083bb00ca018c0f991d51e6a3f1411d917f1e0107ce04483b5077e1c0c1d680c1017e02bc0f98faf18863db41508c5108ee140441741f38e060eb40f9831322fe464a189d201018202fc0578c5108e611dc150841f105d07ce1d680890782030405781f31f82088e20a847283e702241e081f500c63ce47ba823b1e0a018473280e900ca3f2401c83ad00ae01d421d835503e61a343d98ed30e9e) (ReplayFast.packedGroup 6 0x19e633c910a98ff113c1488c7c840f081c0fc853298fb096c0188c1298d7128c5624c698af217ea62fc3790f6130e61b68530984306f407b816498070c244ad4bff8bfe1e363af86c70e3a1e325efd16d09192f160718476975f119c2854bad8b02147c5d5450d8b0214325d5c5f50ac92ea62ca8a3e973f165455a4a47894e12c4523435982122e1a1abc35706b12e762788ac2970f071c5c34b9182122e1e404905d064d2bee23d8afa96f7007410d4b71836e0d1a53fc47b14fd117622e814096bb177c85d4b4d8ade159c2c290469643119c25d850a95f7042453f4af98b0a159a57bc3790a6929fe2f4908894d712ac24f8a5886f70dec2174a69a3d2402a52dc7250d9a202250ac37f042614d23d9c5f106121eca507c5952291220e0db80c890af0dfc21747d1804a1f42428c2850549211e27689808f0f00943c34839892245b41604829804a2092405c4a515391ffe0ff828d04b51fd61f2856f0b111fce07881148f7b12ac256849f14b51ece11480568f2706dc0f2478f979e13ec645478d891a1e262dd82bc8eff0b4462645ed819e2ffa2a1c5ed0a851df606a8a7e8ef701748ad477981a6072a3bac1b32045156e228855a81030354040433d80ba0cf23b7d23124551db60d78d948eb70764862474f8886458a3a3c0e522551d0e14491428e8303b484d473f81a230e239ec27b10151c3e13e876e8dcb017c3b646e3806e1daa324c4e10c911ae610082348433014c10c42c788660b1a19ac03f06691a2627391ca8d0b0a2c812467d80b61d3a33bc63d0e8116f6038862100ea2eb48288bab00e62e7c8a38b9d178a2ebc2e885c90b7919d6310862302d200bc0b380c5182606fc0a7467380ca2144585464982be135a322c15f09aa176c82642df80e201cc16f45bd8a8215bc446417982f20424425459f8ae617f22cec1df0ffd15fe14382368aef00b400c821a898f07dc11a449b8cc201aa23cd07f00d51176601814288ab07c46c2441b809e0452205c0e501c2144a1ebc59514d50d5e1ab875a871f413412e875686b30d5c6ae87431ac10d5e9109154865315f42bd8a688433097429781f904310c4e06884390ced0b962938032858f0d4420242c3863e0c7417a904c84571544804422583fe11e20fac0ff09a2197a0cbc1c1063902262ce80c70b3d015e2ca863b0eea1b4c39e82c90b721512022c045108e129c4214045895a128c42b402580c2009402b8089008a0efc1d68afd077639ec1da8e7106263962022c06115fa0eb466d83b7076233646698313199d00960308057008a02240cb81f5004a04dc6664025875a03040578025002a0b1c1d683b507760d5c0308225026e38f2112c0610f66107c71c41f5832e018402b8afd008a02240fa83ad045600e41da83bb078208941728359058645dc19442c3875a08940308afd0c5a137c8e382c3083e1152161c3ad00c601841618e4f1cfa363c719841b16e201bc19a80eb1cf20e3c722435985ca0eb41ab83d708460b0a1abc3ad018202bc23b83ad076a08941dd806115fa0ca665b8e5685cb0eb406080af004a0054163422b832e015c04483ad018202bc012801504560b1e2388383058508ae0fa805700c20b1c64c8175038a08ac0cb8103075a030405782e30f2611dc66c42e389ce067a163c05700c22bec0cb8afd008a02241d6835905860f5c1ab422b832e015c044822b00ae01840228ccf0c6a18cc0308afd196d08ae030806307760f041ac82c3065239f20cbc057008a02240fa83ad05ca0b1c1da8197044a1404282806115fa18da112c06124022e1a0cbc507032e06a403080bf017a06bc0da8e2b1c6e0b8c11541978782141c03083ad032e38fc1128e34832f0f041da83ad00c2102c0cb84559ce60894729419780c2065c6c882251b11102e069803909ea31f2163c2e50a0e018402b8afd011207d41d68afb199a0b1c1b784550816326222ac44100c202bc00a8197214e15dc669841919960d3c66b80eb02de1324202870f02a5102e030805705ca141c1638ccd09ea07d41c8c03f019e31f2172c05705ca011404482c3075a484c900806115fa0d5e65b8cce85cb0eb404480570586018403183bb078239f47278b7105c90ca6727917f05cb08ec72242c380c232cc1da83bb1cdd089e23e848a83db1c7439f84fe80af0b0c0fa804501120eb40128015026e07b4172920106ae131c113805700fe0ca431692130afe0e0c8e384e7193a1e4a1c7c66b06aa1912194c1f501120b0c02281ed06ae0b94113805700fe114c1d68025002a10ac1c14057808a07b41728357098e0eb4900806300ae327c1eb8cb71a0108ae194831a80af011416181ed05ca0d5c26383ad240204dc115921300ae32dc676405785ca0b0c11581f5011201140f68357044e12fc1dc8435093a03a424c80d7034a13d402b877d10ce046c85e90bf0d5a073432d8600845707d40448045058607b41728357044e116c9134227826e018c02b838f044e34241158cf4844f0e3c1d69201026e089c01f80e900c60e442058cea8723015c676822b807e01bc07481a5019e08ac19a438f875a0e3c0cb8ca3075a4804113438f898e0eb49008cad07ae32dc691435785ca0eb4012801507060eb41728025018230649008045083632dc1ab422b8cde19b485e8391023602a41c7822a86af0b0c0f68045026e))) (q (q (ReplayFast.packedGroup 6 0x3912817c4192161408e7028f74a04301846e480f70065400e21e8437088a400a808c4c91d1940262a0853d1f753f660db807901c643027eac1b702c51c4636187109f9306040b24eb3807203ac0b780d302a63acc0354fc1875600c411a4f89836612547204f87888243e27bcc43b06aa0e527b3c0eb0346054a618c3cb18613d8627c81a90ef13c4604c801d08192e9e0d98ba686e30d3c1d8848906e13c2678886e88cfb034c33e803908f1218678488609ebf396424c8f8a9ea7161c10d82a513ed3d46030902f242e04ea7a6cfa70a823e7a7a3c2f905dd3d0e01288269e231b5c7864f0f82122022786c2ad05b53c26276887c9e07034c0e490e300d53b9e0a291009dcb340c2a08d2c9cef165473b4ee189321df276ec2b1060a0b2276dd0990ebd327628f806500c63272440c34f23790116022884d093e2202590c4e31641380e04a8e028b3b19042ce474787ca1d1a3a8c4e10ea138fe3118e3e9dab016c85c418d81be0632767c1a51c8132161e3803d00d51df63be83bb20861d34007800519093b2e14d829901913b1e02883829d8b038c87e4ec1a08217f26e6cdcd1c6d3af613a82730532096a75dc07700fa10b226cc07900fa136271ac76f1a8e38d46b04eb7871631642134eb5887a13248e44eb3a13e198a755c2fd03be3232754c47d091d1046208814e9d47148c1088532840f081c12d4e9b82ba04440ce4e899e5a08ec6944e87818a0e140a74e858066056c6e44aad83762ab273ed0a1064939c61568e709cf318e477e4cab8c5e067a129ccab04a539d632f819a9c8b01f47224e7386120c1c47c4e71860e0b6a3a8c15d0ea139be31b9131033539b602985309b97030c84541fb8bb207ec6e54e55837e197a729c02d20693936339819b033e01e471f80f121ee01440a78e4586ba00ca721c4110a420d7429a4e4181d2046a71fc031005a188432f9083018a38f660c814e9b1f363c55f84ed15ad1b2636482ba9c7717c48484e398932458271bc307064938d61d98d4e9c673e8c31c8fca937b056426a49a9935226f2715c307132d2d6e18389a6940b00e4035491b923a12b448d4943809a2d6a490c921128612ac49949bd940a0c3c4de4e239e6e3c0c11d8d329c433f1c31c8fa09c3f067c0ce81cf0cbd386e04a8242986b0c1c61a4e1983b2144a4fbcf1f232234624d7c9f7061e26ba4d4c309060e26a270ac4e5194d384e07980f50bb9382e2608616993b16042fa856a83ab075464e4e059e3e08fc68c4e0389ce10b26cdcd9b0da91dc63b88c9e9bff08a482b4dfb860e283a3a8c48509a915b62b687509beb139432081df0a1d37ce05980b106391fa622787e89be30a2418e4ded86120c8a6f3d1a30c7537962fa8de48eb718f43ad4de58c7a12ec6f1c5850c2d1ade31e84bf2159149623386b688d711ac23180c885cb14941724ddb8bd217ac4eb4dd995ca13b45654dd78de619aa690c5eb1a4137568b6848e8deb02ac37a84f285c7024417147e980fa1fa26e8c1450331373e2f785f112011dc63b88644811b02344a34dcda0ba0af2234c2290a891186230846896f301945bc4dcb8a62014c10a4db58d0e1bea4bcc4ed12f12c8e26082cf164533c6026819c958f1f2c2984aada09a42dc177408d924a02344a084eb12752a5e0fc8db494a317ac83a822690af006c01883828c93139c048885686ff139c00e809106fe32fa02bc5f100ad02360468648949301dc03e80ad017645d2523c061027d25ee6e5897a8f7b29243de8a4714a1299615a82ec949329246788a6494932a5c55684a914912a7e823856894cb29942508ac694a32a7c2528a509b9713b42758978930715e44b4497b930613c44bd4dc985de0bc403d82b49b8301e403d82f0856b0acc15a80329b7b01e403b819c9b7301d487d4db783aa04ea65fccbf085936d614282549b630d742064daf8b021872516c4ed145936b68d2863a9b53148c28f904a9b4f15ac2b38da588a2411a6d1cc9f061246926d0c4c1164d3666084880913d136561ae84109b23012404b4cb789d632da6c7c4f109d62b1a1dec3cf07920ef47f14d8d838e1f1a6c4c4a71539196e32d85fc97cf0c245f34d85831209ca6a5c6231ba13486155875920b134562788ac09a23036c04b4d0f8b7e170c2b24cf589e225f2396c72d0eb933ce2578bfe994714dc299837f20ed1d5e6518aa8880f469464f408d85f2137c203815f06d613542eb85db0eae0bbc29a828f083a09540cd808d00461fea52dca5b218d2f7e23d8bdf101133c625184af14a9332e665900a811b02340ea819a99db0714193464585560aea1b5c4e105f219121b4c36906d52d7617a8b5c99d7128c2568ac099cb12b4671c10917fd336e01287ea99af12b45ffc5b317fd333e2618f3683db07b4248478982121e242474ca199422b92666c363089a10325a4cb490eed332e15591c499930da407f903b1825331e31190489983111c23b4cbf9826111c2174cbd818a0c7265dc02f182532de2768ab8996b0bec5ae4cb3804a20ca40bc025102d32c68ed8536995f0a1412d4cad805a00bc12d80c7182531f606180c518f932ae016865e857f0aac15f4ca986f21a22234c4690191329e2ef863d0c6d328e2538a989943127c5654c9f8be20c2431d4c9d839e032264dc103028a067264cc4e70ebe1d9c38e873b209d) (ReplayFast.packedGroup 6 0x35cc6b5801b0062080c1008d6f0a7215642ab85530bba35e46c18d71088609ec64486651aee429c1d683bb1afa314490383830676405c23b4b37966e325a794c25d05412cde59b824103ee35aa78cc2891ae13c5e24c8d649e0b07040914ee9a11e35aa749c43306a21002748c2951d1f18e46c1411f8362016c162800b2196437c872800d0459002e004800b023d361e11690811b0d3a2e2d68d809d0335ec82b8d789ce712646c94e4b84ba0a7a0b1c16d02c509ee039827b219519fe13c8d710cfe35ba718c36121c138b68b781cc9c5706cc67dc1af19f537361968d729b27048c6b24d53867235ca686cd6f21aa359a67dccfb1ac933f60958d69034633ee86b8d66928715041a784430735153e13389428a93153c2a44c5587c208aa5a6c2ff0116067a500ca011a8e0eec7f64a01875e0ed46ad49ff940226dc18789fe94030c2418389a2921728041848307134923ee73988fb061e242a4fec9b5061e27f24dec4e113792b9627384268d33178434c42c380e60b0a554c18b112d295e1d1874a9493014c1c449a1819a44fa44bc049022921ae02685e110d5223e38b8885881e100243bc051022921ae1ae914690bf06ac821869d0d06046c62a81528eff177c3bf48558bc2177c42a8aa909462b9242ac5e10bbe127c2538ab2903b11441d548118946295a406c5df05a2313a28ac04d0a29003e00783948fe31f947828f39047634d23f2c7e5047e08f467d47e59dd6090468147c1897e185a0fdc1fb042d1e8e18383091341195e7948657102233e23cac3091c55195e7948241047a340228ec3c51fed08761c380310439136600d8031070d01b623d84a30919007e2bd889700da02ec015801f07550c6e03b807b0c5e09ca161c27b1da9007e05d802b00da411c2b88b2309b217d416180bb017202dc00f80ad00fa01dc01380790ae2130430b861d22ee0c6c316862f1d02135c3cd85670a3e195c70f81e50a39195e03b8027002e01e408a8131033513668bb806d0ae2136405d802b0c5e13043b144d98bea02ec05c802b00f600a403c904d0bb242bc5a642c380da02ec01582c3208e37941d542c3858615c443584d909e221da26cc0bb017200a426e84d90b4617342eb85a7a15e159a161c06d017600ac1d5429d855a3732036c7a3112e007c05b80bb015a02e43cd82c3002e00a418e806d1a0e0a74442406d847e007c05b80bb015a02e43cd82c300fa00a403c857100da136c26b900d09ba169c32b8d9f1e5614ec79146578f82217a036c2c3003e02dc05d80ad01721e6c11f831d00fa01ec03c806d1d163c6478b84c9101a207418287f080db0b0c00f80b7017602b405c879b047e3a0403c831d1c62016403e807700da1e547498e911b2638b4747843d0782033424c827b0cae3de23cace81058602e405b831d047e007c05d80ad0f3601f43f28f3f1c963cf4264849910a90b0e2b882c303b61eec35e42c3803e02dc05d80ad017215c43cd801700f600a403c86e50586173c3db832d0f2a221610a8811847e09047744803854a408a3fbca4906f23aea3cac07700f61e523d1c8970f46200c44780b90176169c01482330fee354a401c0bb0172168c5d647f78a7e200a3cac2f704e1147603b8079032a1fdc3ca851d10211e8e3d18cfd100614fc4424803817202ec2d28d0c8fcb0b5440183090fc9343605c80290466343429d888e911705c40e547a3911615c42fa80bb01721e8c8d546e580f601e43724d0780f601e417b82f08dcb0bd417842578dca095c3b64cfd817200a48578d07002e33f26a9cd530a7a341a67ec23d043633f28bbc0bb0172168a8b1c38b18b210aa8adc031005e0ada6e4c2f71b9209445324dc9806605846e44de7860e379c71b42af855e041415e51318bc2458a5bbc5e118462ddc613446da2b617842ef8acb08da12b4898517581aa30ba85dcbd50acd11b685d81d908d943662f590d90c892fb60298bed070d42ee24e8103027611b486b90ba88db11b48ad516384ce085a8b0c5e10bbe16428adc5e11531455637c8728955317845544147828e3de21c8c1a90721452627a8474a28f10741c45143884240b2898c5e1158144b606a8c8488db1784236897c9d8317ac76045158bc22d52236c10911ad0786318862b08da078428a4371808e0dc2234c5f308d1448679c8e65058a3e92884c30506450b6615682d8a1f709441794f299a4e3ca411d8efa99ab016402d805f19a943e621a84391f1d3b2606a80d31d9143de01880290046006c17c8a64a1cf07dc814506b86a210048358372a18b38f41ae814e94a312b452850c18bd645f285fc07b05223b1285dc6330c62066285ccf9f0a7e3cb2500ca01061e26e285bc1a701ae1a02858c29104b53b762f982291db942b622483a895db15ec2ba8aec8f371e6c06450a7807601aa850c0ed023507f60fe9028a13703b40a9509985fa066a84ac4c502c9424633a86c0a11709fc384508987ba447a842c03700d5420e05880c508e50b6e15882daa0ef18f428a44fd81ae13f283ac8b10452239a82cc51f0b0214ca146c1ff051a42ba82bc44d06c60eaa827d1a5141d41061458b990a111946166904100b61942825c295046d0876029821ca093175c26a504185920b340d8811a8e6f13cc0a9909f0e6d37a62ca85731bd140d617d83429c3312f470c503180a6)) (q (ReplayFast.packedGroup 6 0x199c18f8d710142000a18fc23f1b020f941f084791af908ae11580a7000635c2115c1ad1aca039c08c4003835a359402d80a301ce00bc001828b050e0a241428d831ada35d46b781b100e608ac865874f1afa411c1f28d810a7a115432a869318cd09568408454800706b46b280a301ce00bc010802704062cd459980c905ae032c0708d7d192e35a40d281191daa410c03880030cce359c03580fd01fe0eb41e98b311b0108c660891051b0508ae8728b8508a906b611881ad1b060a2c6b841ad835a08c407b8d6700e203ec07c80a3166a2ccc6b882871ada095418f8c97047e3604115903d1af108ae6b6805d0886452c3a780d31afa35a4115812d1afd0c7e12a82311ae20a1c6b6805d01ee359c0d6807101460c7c8a58d73192e034c19e425581ee359c1188d71051235d41428d6f05aa0a1c6b681f10146434489941ad8462031c07b8d670042009c0d181ad1ad235d43a18d708463009c010820304aa03241188d751ae635c41968df28a9305542628c12867f0cfc6b94255816a08c46ba8d711b9a0a92118c0f71ace03e4073802d06063a3c34d869d0462113c12a42319d1e08c46b680fb01f22cd459985a10a9236043b6c23f192d16862d08e8e84ab35ec3b682d504a91a6e74780f71ace06b403880a3046235b402e85630156009c01082030862032421b8d7d01ca35c22b1c021004e080c065874f0192112c6be425584aa35ba18fc443087e3a0212ac25b1e3a0952170c55d0ac61772051c277005a42bc05141e98776325a051c02f003200840138d6d04fe09e46ba8d711ade325c05182b505d20b841c780a5847635aa051cd6d1ae2080c0138277014609fc6ba8021019209e46b7802d16560a6c18a40a39ada09fc6ba827704060c7c1408d83089e35ec2288d7906aa008413c8d6f1ae209fc6ba80a50146039c0178019004e0b4c15a82e905c2359c3b6869b071e35ac0f4864d0076325a33fc2811b06080c225867e911f016421b874f2019207601883ab20ae20741d38d7b1b0610c474583e707c235fc64b8d7709ee0d4444787729e570f945f44d87850212642a08d86982310e4221843f1afa35e46bd807d05ad0d863a78b35166632146bb836100d60eb41dd83d31af236042ac83a6966f10e414190ca928701746b780730cc21c246b986bb9aea06c46b281a7067b04ac6b441638cc21be433183ad067e0f941f58d751af235dc13f834f0d7635bc0f8833d01ce058c1458d83088615041cb41638d7635bc19f8d750cce1a0c33086bf0406314481283211ad244cc39e81a705a6359c0b181c88d770a1479e459b851643f22afc0d300d508ae29c838d0b26325c0728b35166635b42b48281047635cc6b5833f204a44f412e82651aea031c6b7850303e211dc09583eb1aca35dc1628497045a1aec4a141b5845606d40d48d751ad23734608422b888609f4039855f0b361504115459b80e609f4221805f0e9e1a048ab87090cc20eec52b455f80be1d3c34091570e1219841dd853914ad091e13e8248845715fc6b64203992e080c1158d7d048e35e406283d1078e2cdc6bf4203845635f421b820288f332146bb4203992e08ac6be874f040635b42af8071000600246b381bd037e35946ba847918cd157e1018d6d0b36157c6b4822b1afa1d3c1238d79018a3cac6c18551189235dc64284fb17e5405e38d845ea01b432c79fc66519093cae1158d7d0e9e091c6bc82031ada01740d080c50502432c3328c851aee2f2e1ad8bca8abf08ac6be874f040635b40d081b9036e06ec2af8d648e9f035464b459b847e3602123c22b1afa080c6b6805d034203140618435048e35940e081bd037235d46b38d6904fe01c406b90cb0e02325c1dd859b0e9e124c6bf8f2b1b0646141cb823f069e36041f68d769e5708ac6be8c970776080c6b6805d048e35940dc8d6901ae10d40de8d6700e206840e08d7504fe432c33287010a822ef60358007072d1d3e1018d6d048e35940e08d7504fe06840de8d6700e208ac6be81b91ad2035c02e8c97077610d486587010e9e2ef42a08f2b1b052ef61cb823b047e0d3c6b58d731b022ef46bb4f2b818a030c8c2459b840635b41238d65038235d413f81a1037a359c038822b1afa06e46b480d700ba325c1dd843521961c0406280c30b351d3e1158d7d048e35940dc8d6909f635fc28983b7092629522cdc3990e9e14e42d28d82848f1264123455f9aea359c875827f058a01c476a4247845635f41238d69086a035c3be8c96848f08ac6be8435040635b40db81bb192e359c6ba80d50932091a115cc97045635d46b9833f1ae108ae7958d81040635b40d080c50162030c13f855f1aca06f40dc8d671ad201c40698d711e7e08ac354859a8457080c6b6805d034245743848d7b088a11046c18d7907ca0d8c1154f3f864231422cdc1cd09ea13e423b83ef1afd157e1018d6d058a068406280b101862cd4599855f023a35c424a84991ae6481c6bf8d7907c6133a2afc2031ada0b140d080c501861a4c8218655047635ac6b88d730abe409412e8d691ade034c03981f108aa166c29c85091b053cf612e855e9e57080c11f8d6c966f40cc6bb4205840a096a101c0b1018635c41528d731ae20ce419682031ad10cee1f18b1684072cdc6c08c9701a635d40d080c50162030c02c8b3516661bf4857828d046e) (q (ReplayFast.packedGroup 6 0x296039910d0d86091a051cc97047607a2040cd71040608c46c080550892028c6b6808107ca11dc08f829f192e2cd411d8d6b04ca35cc65382d081470a1c2ac883c810308c46c0805508920f940d6405580aa08c46c08d79036a02040528d83023a028c0d6c11f05ad028e1f58d77069e325c1f58d77007a0eb4221839722ae19a40514161823e20bc23b411d8ac608c46c08081036a35e464b81ad1af608ac6bb83b51af208c46c081b5010206b46bd822b1aee0d3c0528d830886015464b8059072e1c0419f811d054a35d46b4828501a60582115c3eb044504766bc8231010202946c184431b0206d402a8c97166a2ccc11d833f053e35ac6b98d7504ca140c23b83ef07d604ac6bf8d771aca125c1a782c503620e6c822811c835b35e41188081014a360c22181b500aa325c1aa81ad01a635a411583970df6434415282851ade07c4123422b992e0eb41df84770a0e35fa0d6c075046202040528d83050235e42218c9700b20cfc1528d73050a1aec6b7910d03e22d3a040c1b51af201541018d7d035a35ec18f8d6f00f60ffc5ea8d6d067a01846b28c970456020413f859a845706940d8822a863f35e402a8c971afa06b46bd84790b4235b413c831f19f602022d0c1b50406018c143879a88f306b46bd8d791afa11e42b1d1191ad911e602a8c97184a1bec86881f10386091c6c141ad9af235f421a8c970e9e06d402c8003040601f45ea8d6d035a0cf46b782a5038635cc1448d831aea1aec13d90e50e1e0b146c9433d840646741ff41ad836a080c03e8bd51ada35e402a81ad1b060a2c06480611aca0c7c5f08d6e863f10d464b874f00b235cc1968d750d760b1413d90e508a906b621a8c9707761d3c02a8059050208ec6b58d7306720cb46b48d75034e06b46b7894304f61c045de41b59af2031c18f82a5133a10c402a8231192e11e46b68d531ad2034c2b18d7d036a360c227833d1af61c0403a877b0b3737346ba41b5992e08ec6b5825d036a35ba2b1cc971aa635a40698431018201640018203014a111c33f8d831af606a403a90cb0e0239cc8b2433d992e0294227833d1af911e64ce863508af0a348478272863f031c15282d7966a2ccc61e8d72845708ac6ba405584ae35b429c82311b0201540e18d830a8235e416b838b063e35f43a3901f0892115a18fc0550386360c12b8d6d0a8235e429c82d7071635ec64b831f20da35da18fc43f007a0f1c83542d78462360402a81c31b060f941f08d770a72415c6be84390e9e325c6bd835108023cfc386405584ae35b429c82311b02325c02a8c1d0542360c063827705120a142a08d79189235dc01e82d707160c7c6be874708af047c216431f992e0f1c1eb42d78462360464b83ad07ca35f43a784391286028e2af80a280ab095c6b685390462360414c82d71afa0c7c22b8d7900aa35bc039827907c235dc64b8e2b111d01561188d8107c20194001820304ba0ffc02a839d103a40ea22bc2571ada14e422b431f84ae35b414c8539063e35e422bc5410112360a18fc53904060c7c22b84511b05115e6e686391ae90c7e032831f01910b5e29c8d81040602946c185411af2112416b83e5063f00ac1d242578a7215fa12ac28b16f108c664b823f04823ba46b6422b866235a20f4cd711ad606b61428f2882c710d41d78b7e82c335bc0d3827a814b02946b8415586b63152052cd8108962cd459980e5051631dc052811f16ce35ca052c5531ada325c1d683eb1aee00f46b986851ad2034c2af81630149047e23984e308ed028e6a98d68804f06a48ae400b81ca166a001c0031af21104016800b1ada42cc6ba800b1ada00b474890ae801706b46b2800b058a009c6ba400b9ae2000c6bc81551b0615040b081ad1aca06cc24c80a301ce0c7c00590de804f047c6b48d71000635e40138d67035a359405180e71ae60cb486a8d6f00e607a40698c9683d306cc22b411f9ae2000c6bc81551b06150408f8161800635e40d68d6501ce0a141448d6f1aea0b1412a8ba6823f06b46b2811f0e9e0c7c6be82c5067e35d208fc0031af205546c185411ae206b46b284990146047c6ba8d73065a44920aacd71035a35940d980031af2126405180e70516158c83980271ace00bc016807300ea35bc6bd844f04b6058460940279ae205546c181ad1aca01c40018d790146008401382030516158c0f480c901ca35f421a8e3883d305546c181ad1aca06ac03880031af2016c0518431089e112c3408d7b1afa455c1aa849903d20e520aacd7102aa000c6bc822b1ada06b46b28285051235bc6ba81f1058a361a0aac0031af208ac6b68541035a35940738021004e080c0aa80cb0e9e0c7c0648d7d1ae20b142238d751ae635ec1968b8d04ad05566b881ad1aca08ac6b682311ae60b146ba80031af2110c0d580a300e2016c34091572296427c2a080e7005e080c196831505a605542628c97054a314405a8d7d18260cf66128d7a8463000c6bc844304610c7e0018d79035a35940738021004e080c065874f019235f422387751af508c60d68d6500e206ac07380a31da9000e0d68d65000608ac6b68d73058a35d41018f191ae20cb418e422b805a1b646b84003800606b46b28431036611246be874f01ce028c2268d7b00ea3b52001c02f208e08ac6b68d71005a080c0018287046108ae64b822b2086) (ReplayFast.packedGroup 6 0xecc28e4c779fe63fec1d7900498d306940d88ed696e713ec5b9439988860e62161c0e90585315617b82ec988f10cc22f9123010930a624c84951fad30762498e60890712142414c1183b2139416b4483890600ca080c5d70201302e7b784971ca10b0e0d882c2980731440638b4e97f3106c43b8534979710948164bbf8096086a124c1f104f209225a3c071168d2ebe24a877c96e710cc06b802716e52e9e05880c508ed2e3617a82ec970b12bc256891c96ff3f348048f3896f306548b988f4969f039423b44139302104c7bc4b499692283a5a1c493092a39a259ac5cf0bb2159a599c095197d2b1e0a28ac6864b0b241924b2ba2da374a182c30518523b72590c5eb20d1167e2f3859e95a7160c8ef4ac79e120c9255dc6350c5e11242854a9f864a444436a4a5d846608e4143826e9363005401089b094a7376c8344a0b8256143a500cea3158d253e2fc82d09153253c4548109133526560298bbe88cb265423249b1822a04fa4cac3071329267682a8876932b0c3c455410182020b9216dc30505b522fe45f811c917b282c78788bc932705bc71b498d8b9e171c2ea85db0409262607c8f048fbb068c3ee498383463aca2b1c03d0ac5211e3118846930310ec8e4497781ca1db218fc4e3063d25be03b8c4692d3033484241e1897a07824b2c447205d257e2278be092b7124c7c3494382de3d9a493c63d16410cfe0c5833e86c305ec1b048f5837a41f2447c0df22851fd63fa859091170be4742487985f63af2423c6291c9914962718524907b14846d4483189a2332240eca5309da29723efcb17223e10aa3eec0cf11151df60d590a086672a7c1d24223888e088a129c2e9016202cc72a825301e22d32195c32b066618da10cc21914020efc1db83b11a89086610c877d07960f0c6a6477d9fc60f446a0421984323f9232ec8791f6d16be149823688c711ec64c41f3838e07ca08ec11d108e263212cc5f5175a461c12c91de880f0fec5cb83f8863316143dd42b183b2139425f90768407040c6e8411d92de080c2d785ab023a18f44ca864112ca300c18c42039322047431e89950bca0ac462f89930406165432e917c8563047431e89950bca25a44bb84af18d21da4378811d0c8225946f6895a823b260408e84bf1062265208ec77d056237cc4b28c0312b620744b7883d080e1f743ef850b0a1e118c0e28743023a23d44478ec1132923d64b48993215a16541c98f8e911f17d430b8581132120f625e8bae880f25bc20389951306080c62f8990880f25bc590857d12d10ac63be89651806256c15885a9080d0ac64ad881d11ea26442f08cc712be0ac43be8965180617bc4188995097e143c0e287c71bce1bac2ca86d3132607a42c08fde90631df44b2895b10621da43788dec8efb207427889890c421df2418c5ef12de2074418850b08ce25a42548c689063127425e8c6912d12076271896e8f37178431b477d932207bc47a411d8896047210cc2191fed1dee2c28da08eeb1654578440989be10241bb842c8edb112c23b474f80e643ba3a3c50716851cae02883868e1f456c1b342c9a0c60b22361c309209d1aee27689268d37129c6624693886a1df2342c1a5039519fe2a9904a8cab0de429b416989a605a22d0c367208d166e016803110ae328c1c344b380a22fe2053c6411061028625987290e561be43568395014e02840e545738df6198c1ca80a100d5158e1e585579ec2438c2af4503887a443a05bc0ad016e079223cc0f102c90d8607881b702c90cfe06d80998092026219ecc3513610c7e2df85c9105d0b5e17f81988597013c09f4231888e10641c2422d957613b4569422b8c6a0d1210cca01078e353a101c57313250036031800c83d3125416541db8222433a0e1d0d7032906d621681ad81be025a08ec2972281046620e8d94815303c47e440a585fa0d1a051c62d195501560698ee08013037413091368007002464b80031ada09fc13c823b1ae235d46b78d6b1ae60cb47254003801202a405180090152000a004cd710012015407284371af9002600480a51ada000e0018d6500aa032c0598c97046e41bc6b582411ae2360407280e10ab235f46b48d791e2e1df2052c0090006359402a80cb016a325c02c876d1ae236046b980e501c20cb46be8d69034a046438490cb0cc21c0464280a51aee001c0028ed504521d2c5e58d78823301cc0388d0c814b015406580b5192e32140358d7707a20eec6bf90331af100260018d6500aa032c05a8c9700b235d40d88d7101ca35f40518d6d058a08fc11d8d81001235aa051cd711aea325c8478d6b007601542bf80031aca03946be81b10196016412086d9051a36041008d6f0aae09ec3328360801b07dc718400980121c248658ed50cc24394002800d190a01ac1168d77077614e46248d78801301540728d7d000635940658c9700e600246b781190432410c6bb86671909000e001820302450206223822a80ab35c41188d8100aa02046b685590afd02060408d7d1ae201540328203023a028c21c84331b0635ec145807d0191028e08e8d731ae2015403282030146360c14581c30192076c19686e48147028c6b78279010235f43a78c9700b206b40f880a4835b35cc6b88c0b0d7504760518d6f03e209e464b8d73010235f43a78d7100aa016421884511b06029467e81b31ac9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe223abcceb0ead08b611684eb1739222e25484af153122261728566910704cc09a834490fb0bfc3cd486786ee14c2430c04b009e067a42ec51f230e0d6c6d3485b89ca190482d48518906134a421c031005e0074421484d8166031c23a476da1b61db2424c3370a21210e00f85710d0e1f3c298483f816a03140f2483389ba18da416cd1515a120ae45c86de9053134c31885dc904f0a0c7be482586b6369240fc26d177e09c240ecc4102812066883905d225d205e0818809023920464088a4a9007207427584f114a9200617f87fb812a139c0cd40a58c82077c05247958f2a26ac3ca830f13e51fe605990268fdf197c84c47ed9012040c67690ce872b0bfc1ca47538ea609b23f5d15b0b41005600a8882890700542414101802a04023f0c0151401166e00a859a85cb005417247d9802a430a3eac0151c611f4e00a90308017005400547d1802a37223e7c01520a51f2e00a90be8f5b0054532479d802a3b2a3cbc0151d891e1e00a8fd88ee3005444541d5802a07523a1c0151c8911ae00a846a88c3005423042b5802a0ad2393c01519451a1e00a87ca8ce700543fd43ff802a0ffa32dc0150e85032600a80c880670054019459f838e0c9a0eec015018a420c0ee44ff8bd6196a1cac09504e50dae7f584c91d4d0c7617c9092821b00541b5908704a2120a030c2e902cd008e0708850804303945ea401580460054167801500422182022c2ab020641a2012cfb91e6e15047e54015802a32cc0228015100620a401280230c8219cc3e88ce30f0e0bf4272879b1055011600a802300c221f418e80450986009434d88290ebe11ec38e848d0206043409d431d802a3d0a086c1d72351030621a8c88817f33bc27d8d30815f08a42ba8056802b0054430409d9652300411d8be2802b12f40118df50029008625f8816802b008c0108015022a224a032c4350729018e2da8cdc80470274012831d10661fac05f80af00c6019401182a50cad008e01287eb0fa20aac2cf80150046082c10d8645193a1b1441686cf1bfd01960128827021a185401280bf015e01940318061054a20ac64e8727105902f61558b20813b04344a784ff0ee202740308021002a21342608686813b1dc427f80c10b3e02f405781e509ea043409b81c5064e1bac3b090c1109a1e5c04e88488ee313fc3d6831d09fe1dc442647978b0a46b23b8c6730b0621823b3c2ff012a09d22c1c2ff1c2913fe2c184ff021a02fc05782a505a213043ad806500c221f424f8f5e8b070c74060859f017e02bc0318867054a1f542c18657235a082c42e85950ee1160e2c3885a89ff0c7406080bd015e0184010801509fe160c26081150276079427a809d802a008408a80bf015e0a940128063013a08a46fb409d8ece018c03082291c8e340479380e9007212dc39486af0d16199c08d809d00d51d9e032806300c21c9a2c1c10d0b0604dc43380bf015e01940318061054a1c9e1148e471e46125c79345838b3e1e743f08061004200541ac811510fa12f409d44ff8182160c24e872709fd1cee83f877c8e4f167c05e80af00c2008400a8115027607140f28de50f2e2e443ec4583817e02bc01080150b061e5c44884c1054a04543ec81091c11160e39385850b062222393c0650e4e0fe47a884671bca20fa393c4c11112317c41f4687822a04ea060c0c109ff0b4408640c190c237943fc87ef097a02fc05782a5018202fc03280610b2a16943e7431d929e0436086859f063a13fc43e88430d361d7c36380610d0e04e408187d310121fb2343c1c510fa210c8a2869a863b2064086c31d10021f84086887d09ff1c9c25e8816821b043440087d4821b12b40308cc508f61d7c38e848d020646fc23d84ad198a1d7c38e848d2362011c08187670e7613d440080bd015e018427f881f225a198c343813903ca05b439f810d01d203ac6c5817d1c5d2006393880110c2040c25e8a46904706a40e5481f80ca018466884991a592006393831d1002207c66b887d102f018440b481f863a1c9c40083ad00c200844338141027e26c4554816d03b2011469986e31b89205e40b8140900312745ff8867097a21f486387250d9a20244004819863a2132393c8190e4e040c18e8cb300c21f444148141093a2ffa40cc1c5063a32cc012859f0fd6200c8a2900a902f07644d84803900612bc25488429007209c25188248cef332477f431d863a19dc66d47e78bea186a33bc6770b0a02fc06085a5015e0a9418e87f90b2a3dda18ec59f017e02f418e80af054a0c247b547cf9cb63e3c24b8f988cef19dc05f80bd063a167c012806500c61fac4158309193a30a485c882c8b3f205c40c80bf015e018c00a80230b3e208c7a986778cee21822cfc803103e206405f80af00c60a942cf89f70ebe082c36387e70c8a1f3a401ccf1103202fc0578063100533c605f80af002a008c2c182a50436206403189f6999315047834c2980c6018489048199032218240dcc291cd5206640c881b129e208a40dc817018202fc03280611bca12ec40f85a50b2a206c7fe84991cfd206640b80c1017e0194030881b1032208c6f2881f0b4a124c24a8e769033206c251881899570144678498d851e263229bc5870a6d326629181f70a6501567dd84411f763b4c7e28e6500aa34d264bc8eb19c62ac2441c079110532168ef83868a3b) (ReplayFast.packedGroup 6 0x418489c82709a03160430c4cfd98a21f6a0dac1b508dd33ee181814e99e709cc011827483b714840ed8cf19d4600cc10987268a47148c108853499d7188426f8cb499bb04244c84cdba0260e9a664c4e71cdd30d614f83290b223bea499c8ef02122ada453c9330212229a171cc3508dd06b617e81d705c5012e02581ac99832c5c3ef842c845718b41154cbf8aee106a1bdc6c70dae080a048c4e701220dea635c137026a433a448c89118d532ee2b783e70acd32ae65d865e994342341a24c478842211c42d4b7b97d21672561cbb1068129f60d781b31c5d29d61f683ef0d110b8e08982e2949700c45bd4203a216080c7864a098c8a0472452c2170fa5214645285b3126121260848a9883d31b3c0f448298452263a3f7c6411091094e310882880c3094c03047d3821a2a3a3c6c5af0cad147617e851c8bf70bfc3e945178e862142253ca7d094629c2241c0d1188d11f67098bf88637390c0a742cd83be139452587ee821b273408e82ab0bd632fc2f0810d094e390c18d917d0ebe20ac42d82cd0a6a145c53885eb095a328456a42cd94e2043465f84a70bc20474721882b10b60c6c24e82ab0bf212b425182cd15a61ef2166c4a706da17ac8be875d0d9e1d7c38e8ad508fa075c24781030276045c166822915850c6e538857b0bd617ec3af811d05560c6c29a85170eb2043423e8a82863729c41b6810d0af617ac2fd875f0e3a46c41138a7485af1c0c85486de821b04742bd8cbf124a138425385f9021a075c2f585fd0ebe1b5c901810305ae05148808a08821b138417f87d30636057c0868cb110ae32ac24184d4821b13840af90490a6a0df408645b3821216cc3c685fa997f2734538857b0bd617f43af86c7023a3c3c4674cbd821237547874cb7867a1e541c9890a99670a041894143828604fc0dc8122995f0fb426148338c8220ca654ce891df9328e11f8f2689a331442688e1a8d6b213462842498d6a0922153c04b054d328623e8758820317640804ab399422aca635cc6b15552cce11b865693fb139c59947a38f4627f2119c0c70465327655d83a898b7328c64e8c5a99473f3c69c83bf1fa532761e583b11a7527d664e830f061227d264ec999060e26b263bc83f178930d6660842c93f3048c09c49af818e32f228ec62123350cf619e830f186a27e21dec51d077a26bc7f783b71fcd147663b851d1fda0ee47f249af87860ec47fc499b935e0c1c184899a906718844194c5b9a7e0ed47eb4b358c4e18840a790c5166930c62c88c30969f2e2c5a74afd83460694360821f15f930c61948adc9853139c2108ba71ce92f562648d58951730a45ea83d507920f3c6a2476f9c6a1dbc90f8a8a98532f5461483cb07863572614cd4907a23fba1c3c02f070d3046224847697ab2f5460883c5078e3582608cd5b079a40125f1cbe31a051f9e31f87e697ff2ffc29e853f1f792ffe798853b1e752f8e79883bb1e692f567f98fed07a6351a349c4990d252e7606680d31b390876297821c972343b41d44b85929e0d1259ac42f07092c868768ba720e211da54bc25d152d2b462248b4e958b0d9c81d85a0957b0a5c8794003807200dc0014aa981a60732545c76f2415264e5878b09075e2c2a445c88b13260f4c1e28d2a932734d41e38fb08cbb19744c991d31a6129460b082a0942716043dd4993a3720ebc69548c581c611d2405c80b14b2293c24f8a629017202c53584a11589202e4058aaa91173f1469883cd1f59205e1a58345029a0a2462d47d38c4213843cd472d8e5a17f23b8c15d00651d463b387db0d12386c0fc807b00a60d743e987710ea232b2022c045094e22dc08e89d515f627723f6ce711326442a253c045094e205c4ea87ed03b2047448484ff219e27040818cf28fdb01144e644a7808a277402289e9094e15ec2f485fb139a242417f80950fd9205e02289ec8fdb118c4ea44ff88ce32a216dc8a5021224c2022c04505b6246218ec07b00ee37aa022c04505b715ec18484fe808b011446285eb023a0aac2bd911720d101162f5857b008a17f43af87690d8e1bc416d87ed02390b6e18e80450bd615ec2fe875f0d8e205c60886d7028a0b6c504815f150621962788a7c863b01145388a8f151617ac2bd85fd0ebe1b1c40b87690de21c74256811d21b2082c8848a511116284c55e88650639222e23d888b236101162f5857b145e2aa451c81d9145201148674aa985fe17ac2bd84a70bf628a404a846314552946256847d14a2222e690836d0a2e14d2408c88b10210116022811c94cb14bc344498d8ece008c1ca492b84e632bc13a48678d121d0c70d485f8b2a3f2a0eec0c303b91eae066892a821b1eac086459b8052166a349c0d30d251c9e290872680c306fc03048478c4e211a290c52110cd0b9e173898c83d317bc0f447c18c7a1f02076c0ed10bd24ae0218c308e6f06bc39b42598b0209622cdc01b0b3524866e090209237246c49047d19a0e1f423d6cdc10f59246e48d8b85096224aa049c01d0126014465f4a5589ba138c5414a4b83be139475580f121310c76270831d011e0432523c62f04d90a9e13382a6929f05044a78f04940312f4320911293e719040f185249363078c0a1406d821201b24d5c97d00da25ca4a7c14301de0502449c5db0b9e3a5c59a482d996e20b2448c4ad1b110e7e1fc83fb073e)) (q (ReplayFast.packedGroup 6 0x215a043c5670ad611445f040418bea185a010c5d10042148429883790c4217442e48add10560ff4828841518262c6c587844f077215941eb864680430084020825d0dbd010631180210ffe018431486210ba214d48488b03160a0174043827515ea22e4020841518fe2c3c32381af1965021e13086de804317443148621004209cc29a826d023222e2010c6290c4e18842e885c900c214bc75d808701fe09c4216842f213a414422380e50c8e2c2c06480212122092c1448b050ade19ec2a082d5143903fe03080ac81fb2bf457f408780c2021c056d0d30dbd021e061852f0c52189c0308271085a10bc84e83fd0c8e2bd458d8b092122092c02f8443008609f459c8aff204a1c0a030c5e105fe02540308087219e1fec07880ad1a96406c2fd8cc91caa38fc06180c5166a096c67e40ad810e433c17f87fb01e201e4030809502da02b407e83950fb6084c1088d730f9e219c89a8b99069a14841bb84090042002c70190510ade011407f8c03075a161c1688af103b63b945ce91bd0dc636fa07fc0610c4a03f43ed839517320bfc04387fb00f244d410990cf01e208444338021015a1f3c6b983771c060254204800b20a215bc29084ff0b06163a07ec0ad0c4a021c86782ff0ff603c403c80950bc203f46b983770812380c1b482eb18fa43a207ec087219e0bfc3fd80f100f201843b380fd06fe1f3c29a83770066094407f40fd8ece0a1417f80870ff602b431280610bc2057c2688204815b021c86782ff0ff603c403c80610b96285405680fd0e4e14d43018377006609440ff9039008a26a41688ca881ff44d432f40fd815a021c86782ff0ff603c403c80951ae60ddc2048e0301fa31f432f40fd810e433c17f87fb01e201e46b985210c06025420480ad00c2055c6bf8642815b172c50a85cf010e433c17f87fb01e201e40308095072a1f6c1088d73226a219c2048c511aa6197a043c061012a139c17f81cf01fa1924344824308560ddc056819d131a08446b9815b02ba021c65680c7224a1f6a056c0fd0d120ddc273842b022202b207ec1d901fe01840ac81ad02b2076407f8ea301fa33c207fc4e70fed03f60ac8207039e018404a84e705fe1784088819d01ee056c07f815d01fa24ac68389fd203a053c29690190bba0584302813e840f05642fb816183b2139c3fb8061012a0bfc098819d131a35cc0b0815d02b627f41bc8bc51806031c10387da8bef05642fb81d909ce1fdc04a82ff19e204440ce815d01ee27f409f8379098517de03081d909ce1fdc0ac81ad931a058604a84e705fe14bc6b98e9b13f905660ec8061012a139c17f85e1005e14841bb84091c06111c0b0901902b206b20edcd370dc6371a0d6c1d90c8505863118e1f02621c0a0acc0610b0e2f14532898c815b01846b9898c80c3075c0304087995610243b8406182b202b486782ff0ff603c46b981db0a5e1a24701844709ce17840308587196a06b436f4061812a056405690cf05fe1fec0788d730812084c10881db0a5e380c41881450d12111c29584e70bc2018462f8a75010e0a643ce81bd028219645b34087a19e0bfc3fd80f10fb6211c2fb85dd05d6456a030ce0306c60bfc3fd90cf01e21a2422384e7012a05b40d687db12be211c42d8161174e032c0308341024631ac3de8cd51b763e640378087104e19ac401844518b633dc0d38708908f188c63e86d0835b0a6c327816082b302b427385e1012a0bfc1ca876703ae433c3fd80f1035a1f3c29a837906ee211c019885b196a30f412881590cbe30a463e824282b30564261845c83b7076c056c07d015a02ec8bd8e1b1c060de423b41db83ae076a563cac702062f6c8854ac789ce025417f90cf033a07145634461860e025489786e90d8e1b5c8858c9b1e190246230809110cd2c7e20a8380957b034c5d248fd861223f240dcb431035265e24983b112b61bfc35784b6914f00dc06688a691ef0d44453c5031bae020a430c073181d1fa645388f68f2b218410a474397622dc2327c7030c42188c3278abd231a436c0a787e905161b7a327c7950c9e007431085d10b9200bc01886df11722c7c8288743163615bc4c98b0907660ec456e8b3f16251e560188d828c9f00c46c187030c5218843128623005e00c45828d87157a42c48c690db0cf6053c12586d10fd21e54360828b068e0b54095864f132d361e2e885c90c8e0f5c2b783631055360e36c86de9b0317d46d74d7f849e09441bf846b10cd35f61058cb09af713b452c4d018bea34026bcc51f0b0217d46d386fd018e0a548238bac9aef082c3e94d758af64362604cdf318111fb637886cd0dba1fb26b9c213042200ca001c00300d5346e7bf8d1b047e3c82697c05f00ea10ec86546f7875e19bc37b8373869e0dca66fc62f053e44d41ff8272885701dc03e842a98b334bc2648cde8edf2a2c62c876e9ae30c5c0a74d6f8c8235b23f5c7eb208d35b62f0901494a3154489d40b1818a02c40618c5107de29426b5c4330ee535a637982c68f4f01cc3d3400f8d161be424c8441001e05fa6b3c9c90612289a6b2d139051244a26b0cf7f1a3609047784b99818e2e626acc623062e053c1fe867b196e2c6a67bcedf1dc60ed467b426f851a15fc1374aad955a3c721c3c019070d354e1448c549a9f2ecc7dc4d2189c2135268ac4411e613436836888a9a0f) (ReplayFast.packedGroup 6 0x1a2c34b8709165e054413b830b05a60c54796411b806e0f4c3b54005800a02a60668d02800b00040028f3701523924021816d09ea340c39f8f350a0e3ae45fd868481db112488a40a9896e00160028e490152340c746800109ea0f2c4b486670d061f740928eb88153076c002c495008605b40028671010500160b6800109ea410c341877d0d0a3a340bd8eb8800303b41d68001000a3cbc054811b02da155c20c8dab00861dac68145578002190c054411b81520004121811b0832026208dcd0301da0eb44d08daa815302a408d84b782523cda08dc4b7023636aa279c0ef112d12de0768d0308570eb44d0411b800a3cbc681811b02da062c2b18eb8882709dc064411b80922f64054cf33000a3cbc00080ed075a392408d83ef07ca3cdc7988d03092e00f42cb8f791b561bfc8ab90430cd21df42af84131d1a3ae426281b70151046e7248f3308563cdc08d804f0fe110ae00080ed075a0f8c6818f31096e165c7bc8dab0dfe408c3f890430856434a25bc00101da0f8c24c8f308237392424a8e4901da0eb4681811b09361984345877d0f9d126e681896920461fc48698daa82370014797803d01da0eb40b687ab1b56062c0c08eb91d1a1cec2af4005800203b41d683e907ba3cdc6818f31000a392424b811b1e66165c7bc8dab0dfe223c821842b830217da08dcd031e623cdc72484970ee2190a002c0010486001420a8604800b3ccc076800107ba3cc468183e91e6e0eb4002888f1b56124c2cb400581da00040928eb907ba3cc47998d0307d23cdc1d6816d092619ec7b0400188563cdc79a80ed075a13dc21b849b02da340c06a80011d723d8480b86b080030ddc24d816d1e6a10dc2158f3709ee19bc79780ed075a06cc24a8d0300021a2c25b811b1d7200142ab449b9e6a10dc2158f3709ee19bc79780ed0fee3ae40928e49096e340c000c495075a000424d8f3107c23ce225bc49503661a2c39a8baf09e63a342628360893713dc25b400181aa06cc000800f093512de394857b096d1fde79a80d7086e10ac79b84f701da0eb43decd0308be035c38c866512d2429c6d58eeb0e97434c78f466f88563cdc79a84f7086e340c2cdd12d0cd21c6c3b944599a061994896442b9e6a03b40998eb91a0610ac79883df1e5e44b4334871b09f610dc3b9442b82663ae40948e490fee340a1b9cf39071a340c380866512d201ac6d5800720461fc43a58bff0516449a175d1270fe103b621580ed02663ae2076c459085603b459d81291c920bac5f48f310f9a126452c42eb9a0603b4797803d1e6a0bac89686610cc6194c2cd8f33162e0dcc798459b8de63a4a22ccd0301da3cbc0b6859b1e6a116439f8daa88b30bac0b681811d1a01c40d180d70486340c02c803d225a3c0c330866706421a0c0e584590e1209dc1528f1e8b37090c68180d30f7a3a34337859b0cc21bcc23b896508923ccc75a8f308b3703b47978d03007a166c035466f81da3cbc681803d02da19ba3dec0ed1e5e340c01e816d030219be6d580830cde19944b4859b81da3cbc12182eb0f9a304479a442b9e6e1ef42fc8f3701da3cbc2cd842b1d71166e0928d031c920f2c24a8a58885703b479784f9132e3cc458b8f3306a210f4681803d0796034c03588030cc21314379840481db03b4798842b1e6e124c2cd442b81da3cc43ff8827082a3ccc1aa84211b56107c0948e491a06130c215805117de2fc424c8a5907823ce43078637022a05b40c188a71d19209e0998eb90252392468180ed0fee3cc23ffcd0302663ae40948e4901da3cc423787f78d263cd23f9cd03084236ac20a8f330b2e0f0479c843b06aa1fcc5da839a8fe7340c066803700a21bec336808302da05c43e7c7f31d191dc621084151b56180c799467ba1563de2215c387085603bc72480ed1e622fbc5f8867b1e6e130c68187711c2614a429687f08ee3182479c83c107ae022479d467b892e166e52c83bf1a0510ae5f78bf1085503b60288bef17e22d54076887720da10ae28f8e130bea1ef4667433381ea03cc1ad8bef17e210aa076c05106b60e0c5aa84e70fee04440288b5506b60e0c01980ed00c20ccc4fb859b1e6e090c15080c71892360448d433386b6090c4ca90230542031c145833281db01445aa835b070601840b6867b1d1a04a40998a7d1a06392475c80d301da1c9c4ca906d098617d442e472781a6016403882430b36055478f8f3b0542111413b80aa8cf701445aa807901e21f3c5fc805106b60e0c27381810fbd197e89686690e3635ac32ccb171e6519268968351236a198a321c2430c0b111c23a44b5a2aa12d2301c3bf0b2d17de3be8e8c8b2f051c4b44565a1123cc2148c2911e29148e2cb8f3a89ff16b479d44d18a5e27da215d03d074d10260968e4886ff260c746437981f2048a16ac4331e65090e1218f3505aa13ec75c80e11e3d0dde0928e4885ab090c79a843705aa0ddc38c86651e3e0374108c2111b550dde16a82431e6a032c22f436980b2340a16ac2431e6a02d41d682d51e6e0f0c1db8f2f17663cc216ac2d5016a0da48198f2e86d3090c79a82eb878e340a16ac24317c5096e2978bec8487039478f421192d2340a103c2e91e29076e86b8e48835b10d406a845f0e321c043328bbc82c32dbc5b6863682bb178480c415981123f3208cc6151f1503fe2918ea30b0e))) (q (q (ReplayFast.packedGroup 6 0x110402f80011bf2090c0d480cf02ea2e940e582770d5a1f6485e81bd1c921264720404f800237e401f84f5035e05cc0248f370a0e17b475c4049800237e4075844109261cdc262901d1e5e256c6da810e800b00141ad8f350092411c0628099009e3ce204cc005132a0d6c024906d208e031c1218bef17e23c7c04c81d1070204342c08a9481330d6c026838309c61fbc15240499e6a340c06a80011bf200e41d683e107be01ac79c86610d160124027c01f048616b478f82551e75012679b80011bf2144c7c481b91c9100160028f2f09ea3cd46818007035a3cca003d12d16ea35aa002cf2f1e6a13d4681912d0cbe19a41fd871b1ad63ccc82b85511e7610e43b94001800a012472480ef00023cd46818269009d000600080491c9203bc0038f2f01623cdc68183cb052100061088f310892000482380051675000612180050002119c04c8dab0cce1a0c0248e4909ea049475c87dd21ae3a32024c2111e6202c479b800517de2fc4024802f01e603d40788e8d0302046c79a82d50306126a16ac44907ca2cc208dcd030092084479880071e5e2fbc5f8811b0872156c79d418181ea03cc01782111e62001c79780b11e6e2fbc5f883ad07860f240c04049800e3cbc0588f3700920f2c681404980923a340588f37175e410c3338d03052300144b4804f912e36aa024c05b000e3cbc0588f37092a06cc16a8d0300923cd421b811a8093001463283611a060b4c26282111e62090c2248015022a09dc00084f50092013c6d58eeb00de25a406686610dea1afc22290dd05223cea16ac0b1022e0502108c005042236ac16a84f31c910b5616a800101623cdc0038f2f07620e3424b8a5908ce0fca16ac243000a02646d5821181623cdc0038f2f0762340c4b486610df2256a003c0071e6202c479b8d03077e02c41088f351a0600144478dab000e3cc40288f3712d21984345811501de03c47248e8d092e1df2108c0071e6202c479b800504860edc17587190cca0b547998211083a0262175c0071e6202c479b83b7086a340c00084f501aa117a16ac0b11e6e0edc38084931ef1001e681800704d7422479a4007800e36ac134c0b11e6e0f444b486690e36033400084f5086e117a003c0b11e6e00141218099111e107479a8f330866340c06a83d104d21c6438b8665081e01ac003840084d300144478f35048602640588f37000213d406a83d102a1062e20e8f3308660eb41f08d031e7203540a887150e1209dc1758e04830719843458bae83033cd479c8449166102c60008183031606040588f2f06b63b1c0e8c4e3198102c60e882430002340c0c58dab006e03340378059030613d45f78bf104d23cd428384491d7206a41358f33087a0d4416a8e8d00f20c5455483330e1a1c4c33280b10d010cce1908f33000a101426284791b963c7a18ac0cd006e0b547468079035201641218bef17e21ab4354866522ba02c68bc82771e7203240588f1e85ab05c447b426b8306060458b42698302060c681811b086619620e8c18b1b56340c21581d11e662c5c0c141d183a23cd400080051a06062c6d58037030613d4219848302360eb41e98f2f1e720ccc43b41d180020014681818b1b5600dc0c184f517de141c280850507c63ae40d485ed198e05c47468b1717d203c41b281688317090c000800517de2fc46c8818b1e6a0dbc1348f1e8317114c0008243000a026427181830316109c0d6c4bd162d062e0c580050092060c1ad83df10ee41b41998c84831700143a54183848600040028d0309ea2fc4798818103063cd45f1843501aa046c797818b035a117c29c87190cca0dcc4b490a71b563bac6c884e30a5e09ac653858c8317046c79780d5000a000427a8243205a36ac5f98968830706047988001000a141c75c81831e5e04a425f8e4909321fcc4ce41838002141c75c8d0301a63cc41da803d00d6198400781291c91060625e80008237000427a859a800b000427a816d000a36ac0c581811d723a340d1811b1e5e060c79a80d7039606ae22c86ac8307046c79780051b56062c75c81811d1a068c0c8800102da13d45f78bf11a0600f406981cb0d5a199403583cb03a1046e0028dab03163ae40c08e8d034606440b68001023642246818f3109ea2fbc5f880d303961ab433281831dd6429c1df81d08307153c78f411b800a36ac0c58eb903023a340d1816d000213d479a80d703961ab435886650e36046c6818be3214e054477582a71e3d046e68180051b56062c75c81811d1a068c00084f502da3cd406b81cb0d621c6c3568665032213945f8811b214e3bac6538151054e408c1f08b6082a3107416a845e82370d6c0028dab03163ae40c08e8d0346000427a816d1e6a035c0e586830322012403b83ad07a63ce4763899506661fec3938032800b0004272816d09ea01fc0028f2f1a06046c75c815103060eb45f1835b0fbe3b1a0c1c0cd12d2199c341882282a30544746818302363ae468180051e5e00045f78bf1035607461b78f36835705b48448f31077e25a433386831ec1054608d8eb91a0600dc066800102da13d45fd87dc82370014797816d000205ec0e881df1d1a0ddc0d5811b0a0e3cdc5d7868d213e426c26284c9203a3cca08dcd03019a01640378f3502363ce418a8151086a10cc7988f3307c22c5a18acd03019a19ac88e41518356) (ReplayFast.packedGroup 6 0x3cdc79c8f89003e392404c80c8805702ac7978bef17e200ac1e687cd1e7211241d485510aaa3cec2d0828304fa3cb41738f14805702ac13b80011e5e071412180f11e6211245f4802b0192026409c40f1813e09dc0018f33087a322429c8c730a4502660018f33037a404404c40d1813e00046fc80ab1e5e011c0018f3301a2392468180f101e63cc43e6803e81e709dc121844917d20ea452c802b079a310479c8f2d0aa20a0c79d40f1800237e40558f2f008e000c799843d075a01ac33086670df21abc6028f3107c63cdc27c90f481a300046fc8ecf1a0603368218667217a1ab404f8277000237e40558f2f008e06a4121806b0f9a0eb4224847709ea03c40e640ab835200046fc80d1015639240668ecf217a1ab408d8277013e03ca08dc0ab1c9203340008df901d2000c799843d035201d40279072819b12642b240ab819a0eb406880031e6610f40d4807517de340c02c80d301563a3403c81bd027a3ce408d8f372112051c79884c506aa308447a8151157a34bc27a84e90e020e6c29c858f0c1e352c237415180f2090c13b80c908963cec141827d040e3cb208dc0d300b2000c799843d035201d412184f90236104c55e4147a1123cc40558e8d038a051c0018f331a06034c02c843d035201d48a5840f1301051e07b81bd00f2000412182770192112c79d828304fa3c7c7968f1518a20ba48a882fd00122de209ec3c10ac902ae68180d3000237e402c80d100063ccc21e81a900ea13244a1869d0d2e02ac354827701e70724078c32118a23c7a066c0d1019a3a3403c80f1037a340c0018f33087a06a40008df90486016401c80d300d6198433386f90de6009c3418277039603242248f3106aa3de4274840481e300046fc8e491a0600e4069806b0cc2003c2b240cd80063ccc0008df909920332077c0390abe438c3bc40d1800237e40b68175111e36aa058c001038a04f2054c16d02a240b203ec1eb048d00160008df902ea0012027c0d31a0501260038d02800700046fc8049009e3ae403e8dab02ea001419d807d1b56013c75c80011bf205d40018f2f008e340c3e6876a80fb013c75c81a900fa106479a80b102da01f420c8f35009e3ae427d843701ae02a43de40b1809e3ae406b80b109f6072a066c9831a0501f60278eb900fa3cd421b84fb1a063cd4001859b1e5d02c600181ab1e5d02a60018f2f075a0ebc58b8f3080fb013c75c8049067602c2027c0490486013c6d5807d088e1064077407d80063cbc024807d04863cd4681805901aa44b43308697014202a4798844d06c62c5c1f38f39025a392406680c9002a06840dd8e8d22d63cb421b8b4706161522066c0491e6a02a4798844d162e0f9c0968e4900063cbc681912d0cca030c79a8d0301aa016412180cd1e5a06c478f843707fe09ec78a40cd9e723cd414b84fe8153012420480490142000c7978d03225a1984345817e814300046fc80e90811013e001804f075a2c5c3e6404f8002000c6fc804f1d1a05cc6818f2f008e1daa027c06f009200046fc812d1c9203a40d9804f0f0e09dc0508f311a2a1264054907281430cec024404f809204b472481b3000237e4074805b00de000c79782431e6a0014068816d009e10dc798844d162e00541d683e704ee41e424d404f875e10d40bf84990d2a455c6024003809200046fc804f1b5603cc79880a11e6a001406881751d72340c5f180030cc204b40078e4881430124079844707d203c2027c04f009242941f683e91e6a3ce422784fe809f10746d8404981423a340668dab1e6e0ff41218d03009e3cd478f84470832051c1538f31077e054c0b691490091054e24980011bf2223c3e98f2f091212d44ad40a187fa028479a804f9a06035402740a1819a36ac1218447083202840b68f108143090c0668dab0832111c78880cd1b5610642238f3702fa3ae420684f9000237e41a6835d06c63cbc79884890762124c05040cd87fa340c066804e828f106458b83e51e723c7c15387e4809f3cdc79980011bf2340c01c804f1e6a0f4427b8437024b2fcc0354099800237e40dc81bd06fe3ae2027cf371a06090c223804f08ea00046fc803904862fbc5f88419082e10546d58f2f07961dac0b6817502e63ae47468793066e3c7a027cf371a06013c20c84151b563cbc1e589a0809f340c12181250102088c81187f107ba0a9c7988dab0132013c746412589ea3cdc0008df900723cbc1e5848900d6198433386f90d5e256c25c8f3106c63cac2bd8f38823700046fc8039088e11247998f31077e124c01fc14700d500160028f371e6a00046fc803f1a060f443b5400582363cd40008df9007e340c3b583ad17c60f4c1ad8f39000a26541d39047098627dc2c08b8b173220b4675838082373cd4797873f1a0503ce1ef8b1681e3105405887471d7103be28384748163340c0588f31000237e406980ef0cc2199c34180f102da05d46d5888f0f9a003c0ed40f1888e090c23a84f5104503be06980011bf200e4223824300d60eb423940b1800237e474680eb02de068c681803901a603bc35686ab0cca427c035815301621f32077cf311a06034c0008df900723a340d1816f088e090c0e584f508e20eb41f4806b13063cbc33084e90df2345460240b1898a407204cc4f501323ae40db844700fa3c7c005865b1e7618e4796409980de)) (q (ReplayFast.packedGroup 6 0x3ce31f917081e32e6460a40ef9c1e185471240eb9a32185469340d182122aaa067cb2d019b31ec1da8c6e8083160402040b189c6331a055c28d20de09b2054c029002e1e1410a40a191520b0204fce6d0a6502662508fb8812f0994010879a81232ffc5bf4065847619da027c24f0121013631085e100c2023442d8044809308a40004047808e251c4ab89d113b62bec2518a7f1166331408182ff012a118c86781d913cd011e02285eb128e0bec024804709ce02540eb819f0bfe040c3af8a690e3a26aa023c047009320444f98756808f325c08e403f8212239201cc5e70e5a1512015cee51a6d004e0a59100801f0f84836400b9292003c005801305a20a7c7618917064e1ba437586c70ec217f42da85e90056040c15e897c80573804015893f095a24b2015c1d9114624b4084897c8027004c2c883ad0b12002c4a4829f05a214e410b8eef1a3200ec2af823b0cc2000437c85530ab23ddc7b7802b0731004e007829f002500ae251892c8017003c14f800b0b12004e1688f74801714e4015800f12920a7c1688f751ee61644300875f097a24fc49690b511e61f0c3e289350016335c10685e908f60ae4083875906a6004a015c00f042e0a7c7778c351df63be41d6813707da0f9c1f78eb119f23bcc77a8ef701ae2202007c57b1291002e4a48935095a001676d869a800702cc14590ba8003340c00783ad000237e401c800b000a3cbc1ee8f3501aa01ac334871b00063ccc219802b1e6e13dc22f400580563cdc00783ad000237e468180390016001475c80031e662fbc5f884890c923cd41f2803f0cc625a424d8dab031a408a01fc0011bf200ac79b84891a06000c7998351001e00e41d691b48057003c1d68d030016000c79983e307be3cd479780d506a246f2007c047007e3cd4015800f1e5e340c0028eb904860f2c5e38f36808f00fc79a800b0056411c00e8d03000a3ae45f78bf1008e25a46d58f1f031a2cf4688404780063ccc21e800b0056411c017800f1e5e0d440028eb90cc21bcc2028503098a3a340db816503b2200a01fc0031e66003c7978d03225a001c33086f309d60b1a015c00f1e5e340c00580031e66112479a83c7225a001c52c866109d235a2007cd0300160d6c84490471e6a10c40078f3707a213dc023400f80160d6c00790471b4a001475c812d0016422479a84311c9200fc0158f1e807f06cc68180d51e7601640018f3300ea3c5413e914b081e13c4201402b9e7639240d98d03000237e401c8059000a3ae40158f2d050600241898daa8057031c606400f80563cd4005800f02aa3cec1ad8d03000a3ae40018f33208e29641e88f37014204b472481b31b723c7c1418b9906623cb2015d0890015003e005826b1e72340c1e98a588017001475c800f1e62340c00583bf025a3cda005c00b007e00ac0018f331e62001475c8bef17e2165c6d5818d1e3d002e5f18f350016000c799802b1e623de48ab8669013100fe0158f3100063ccc0008df900923cd46818be30072035401f40498056001475c800f00063ccc7988355000237e4681812d00723cdc30183bf1b5615cc447865306e23cba015cf310056124c79b4047800237e401c80d5024900ae0028eb9025a003e0008df91c9203a40018f331e620d5421d817f110a1a32005c0d51a0500161b4800b1e6a13ec06b80031e6610f40d48075000237e40078b732196452c5d290bd21a205b40b78e8d17c6002c0238f2f1e6a0d6c0028e49005616ac79d40058486002c0028dab008e3cbc026809700ee03dc6108c7100661f4416982e903ce44cc78a400f808e3cbc007804f1c92019404f88251e76012478f409f80162f8c332800b1e6a035c04cc0011bf228146814065801600146d580471e5e013403b8f3509f6035c0d48003000237e412186ad039605b40b7809717963a3478f826104ce03dc61085170412134a027c27700163cd427d80d70352090c78f80491e7600ac85e86ad1c5900ae0008df901d2011c797800f0055012613b800b000a36ac0238f2f009a090c5f78bf1050609f47968f1522a60984212832b054500ae0bf88251e61003e0058f3509f6000c799800f00923cba007c02b1e620eb400580051b563cd427d81a900063ccc03a80011bf2090c681805901de062c007402b875a002c0028dab1e6a13ec06b81a900063ccc1218355008e3cbc0158f370926019437f87010d061c6405484fc808f000c799800b1e6a13ec024402b875a002c0028dab1e6a13ec06b81a904860fb41b986ad0e3202a40e5400f82da40b2005c1a900063ccc0008df901563cbc023800b001e00ac1d683e31a063cc4069806b0cca34ba015c00b00063ccc0008df9005636ac06783350cd60da4013402b815600ac79887cd009d00ae04c802b001d013e00580011bf202ac79780470352000c799804f1a5e19940358d028057000c1218bef17e22fa41b2801d005e11248958423099e18bc0c3802a8133000c79980ab1e5e0d440008df91d1a13244a1869f0e26140a015c169198e025a007cf3701563cbc0018f33000237e40078e8d21ae02c2007c0eb02de132408788731285002e68180d1013e09dc0008df901563cbc02380031e6610f4066802b075a01ac33080f11e623224249800f1e6e39241f780991e723c7c00f800b17fd03c61d680011bf2090c1f1844907ca) (q (ReplayFast.packedGroup 6 0x1345d242d5809a2cda166c04d216d0b1e02686508573013484b42a3809a41ca14bc04d0e110a46026864c851f3eb42978f008507047416c8a188377131c0dd426f85260a1c1a041559b2e0552135c589029a162a134c021063509561748b78845b32fc13a411982323e32111caa111ba042452941dd95aa23846728aa482b3240c44f80bd021224a20a6c4c100ad03ae0758d2480e7328c7cb405b8186048a02ac05505f618fc3dd810f00020224591805b0afa0f5a02dc23f1a6d01563db85cf00ae1eec31f82fb00aa04b486b834b068a15fc0e08ca1071e1fc202acb2321921edc2e687bb0c7e0bec02d834b068a04e402a8073045a0564675908707ae11bc4ce888a80e70bec31f805b06961eec2bf8b23219201ca02ac14d17222e9c02a40738112056404883d715a2343202dc04d1cca016c8648b2300ae1eec31f82fb03a604cc7088d3501d2043c00081dd20460cc47d2807304fe319c0d8879d217a10c486580d51f8a2b444bb809083bb015c73281331c2203a469a81d321922c8c3db87bb045a33ac3c1846f03ba03547e241dd809a39943dd863f05f6043c0ee800106621e747d29121086209fc0d88ed483bb0bec31f87bb021e408a0bcc28f00f619cc40e417789be18da03acaf7021901ce37286bc80e319040ee82cc80df0254755404d80e60134134917c809b221c026811d0ebe1a84038806f00ea05e43cc407580c220ea026c07100e61d7c39786d70d4201d403787c50f4a05dc08687a10f5e0b7c81f84cb0f521e0402687b882ef1d7c363820b0c8a1e82039c26b044601cc12a87bf02ee1a94377859e84ab225431e8073097e1e9403988950d86223402087c484574194897422380e609543c0407380e621c4278886280e7088c115825500e201bc03987991026208416e86db0d4a05e408e422b845620ea135c223104109a62f887fc8457137c44a825504560bdc653887f09da218a12ac8950eb609543df84ed0f6909962fa8af884ab20ec03088868447088c44a8243897e015a115c6750b79088e038807500de088c115824310ea213c26587310e661c7c35387e3207e1e7c3e482550206431c4344255844608ac12181d7219e2102121c24309da214a121c63f0bbe01c403782430e661a9c36e826505be09542788845207e20d46a5879084cb13a43eb425589d2201a121c07100ea132c27488448457088c43784f110b1088e44a82230456059426f88368457088c31f85df0456147427687908457059426f822b048613b4422424380e201bc084903f0d461c7c86388348447088c3d48ceb1009088e31f85df1096147408e807100de0b7c36d86a5207e088a115c4ed0fad088e3c58ceb0f0108763118d708423025417186888413456413a4207858204720f6c033056a43ea032c0650055076e5778a9500c225320e8cb6316ca18da0e6c6f718c5015e1678056839307dc5df41bd846e031c7e041bb851a15fc13641b7962e2fa421440b38166457a08dc05d211503ce11c86b90b5e3152068c30f015d02661ab906d1515015e08e81b706da03cc02b863f0fce40ac0dd80d1037a161c4e0906d0236071404c89d9139e116c25581ec81330e4c04c81ae837b06f40ddc0f30b2a1f9c31f902b0452000433f857f1eed046e31f894f08ba046c56141b7836e18fc81581c90b0e27040dd863f036e186c4e18901063e33ac4ec84eb13ad06f631f81bc839318fc0db81bd93b6186c48389c9063e13b44f341bb8c7e186c02b81b701e613b40de8393205615c42e58535041607240dd89d483970bec1a1825d1719072639087250e721b344078542837b279c4e4831f120d06de079863f20561f9c0db85870452000408782fb128d06ee2509066836f18fc30d85cb20561f9c07982290b160004263853481e71f9c0798ae70fce051e2768acc81e7047402b87e70c7e40ac30d85df028e03cc54689cb14f6248c2c382fb148620cc250817f1501051e537831f125d03ce0f184e3028d03460f1863f0a1e18d45c24057823a06ec0db80570fce03cc27680d08377040c4d840d181a2239a0dbc0570fce2a6c3f3805712fe042407988d880af015c31f861b0b9e06dc3f3816d009208e42d7857f171a22fc1878f6a80af015c46981b70c7e1f9c17e81b98092043e2d7857f0685015e02b81b70fce078c0a3822b0452043a02bc11d0212015c0dc8a59037612ac07988d4837706dc31f902b0452000433f885e8373042402b863f2056161c07988d680af04740db863f20561f9c08480f30ae218fc276822900ae000445083030afe40d20dbc11d01e606dc08488ad037213b445841b981e604740db8109115a078c0a384dd09e222ba0dbc103139e26c40d740f385fa03cc0eb894e835f13b455541ad8c9e38f20d5c4a7112212740d584a30bd212a4527846713e628ac8be87690de233b428941ab953a22442578a5913e601120d1d1ef1a61063611489c683170bfc6c241878a42292a0c1c5f51bc50606272887c814733cc051417f965620220bac05d0f4d05ae263826e82d3210c52541658c462d720aac2ff1bb9054e1b1844d1832283204bc5c10cea18a431386251c7e1e541338e6f037e18840b5821b012e3a1a0a8c0530439051e31e84bf0a1d04f625f8df481e70b3c07941258c42193c208411b85f62e12087c5af000103de11480891eb9) (ReplayFast.packedGroup 6 0x1e00b8005000e03942248473000a005c0039161089242b4072800b0b8616fc00482a11762000a004c5e1002e00140038be9149645842ef8b1702ee422406e80d709860ca45f286311982002460b81eb0a0e2f3c06981a9190610f4067834d003a00bc22480590c6618ac701811502c2305c627812f172a03a414882b910c209dc2d18c94800f001400b8b170c62001c0268cc0800f00a40028017162e05dc2f085df07022a2c26184f50652320c645800718dd005e00281770bc2177c00b807b18ea0f4c2c88c7a80f7005c00281770bc2177c1dd83c10b22322a00bc00502ee18c42f086330c56177c8b0809d0702108403d801718f6313c1df8c8f0986141c27a8135179e0e440b0409d813a033206ec3d5079631ba06bcc6d079a323a067c03d00762f72064c0cf013b02741318b1c813b0ecc1e08b1880f72d4c5a583c115e5013628a8426805300148b04017800a17842ef8328800b0014005c01700f600a403b8ddf1bc100162f085df15de001484781ca800b013400580050bc209aa026c04d000a002c0aa86310bc218cc31585df02e6027406480dd05362e14657842f114a0d8a064c09d02aa01340f081730c66002c3158345000a14e40648c4108620e845c285df195e2eec5888c431896311406b8c88819305041f38bbb1622312c6228693170102760aa8633001618ac0268345000a17842e185bf0bbe03941f787f514be0502026c1550c6218ac1c7800b065a00140aa85e10bbe01341f283e10aa20f9c1138b2918da321c630805901aa44b433281d0809b001404e81a100160cb429c8155075a032412b804d07de2ca46368bcd18f226840698c8916a210ec4b28c80809b0eb4319862b07e6220c097804d17922c945fe8c5d16d6058c5c7404d809a2c045e08bc301aa0302026ccd5009a2c745b48b8917ee315c0b1c2c50cf9013606b843502c601345fa8c89160d058e58a8c8918a5013621a80d704fe0134166866122ae058c1cb83a31631095e1d685df195e0fac5948bcd190e30046308c7900b2035413f8435059a0a5c8ab866114ad027600585e10192027412b82690f3a011c45242698b8616fc2b785c70b8a113c129c25306dd095e2f085df1bb10276005800507ce0e843ce809c844f1d5c55941e18016178414c894682e718c4315838e801705cc14385df0bc218cc005870b08ad07465e68c871922069c16a41cb8bc2011c3e9417382e60a940f085df000a17842c48b990b8616fc064877f0b4632ea0b9c28b0b7e170c89a8155000a17842ef858919760b4422e415582aa449414485c70c66177c1688c3f00460bb402289a882ab0ce458881d706620ce41d686310bc2171c319862b02aa2f5c89882170aee072c20d8b451faa07443718173174505560f18339000a177c0648c4d195e0f9c1f78c43188a312c21a80d50476322412b8000819317842ef88550eae2b2a002c321000a032406e837f0bc2170c2df86330bbe20341b484570ad62bb2064c0c9000a0c840aa83630532089c1b985a31a1d089e002836305320c8431885df0b8a09a411b82271a1d09a600283210b8616fc2b5826882ab032400283210c6217842ef85c515da343c0aa82278896113c50084d31b1d055619085df0bc22bb468780c9000a0d8c14c85a281930324002c321000a01142f089f3151d00162f08ae3000a0db42f087570b8616fc2e385c507260fd41b78253088e13b44be8ce311ae24d44de8155008900162f285e10eae17fc3af871d06ee0e4c2f087570bca17fc3af871d06ee1b5c2e28005044e12444be89db1572042446b90871a423b9c50843938bc213b454c43778bc22aac8d88ac086430ddc0d5857b189e323c09b83e307be04bc5e78b2d191631bc5ca912d034a199c341880d06421e3c554438f897a143a1b9c5e10bbe0dca1bfc29b06c50dde2ef85e115dd03265cc91350bc2170c2df85df0192000c1b9caed04d10dbe2f0882c86d344d42ef82d10bc2245c4838df1061230fa1b1c5e10bbe2522134c5df01121dd464a409d8bc2085c04e417784d20d8c121836902ee26fc0bb8a21149a0dbc1b988c702120dc452c437386c61d6c134437186120aac23d82bd0d8a1b2c0f4872309190dbe0bb896706d309a41b1863d097e0104533436384d20d8c1b482cf1426299a1b4c3691af6287a1b4c9c106c60c2413483230dd21b1c5339059041628221b1c1771af629820bbca4504d2299c1b4836305f618fc2ef802105be05dc4014369938202bc1848a22837314e40dc436386c623f48274363921e09a402b84bf14b213b448e43619bf61fb43bb435d9cf23c1a134ca6d04d2247c5338a4505be0112134c91f14ce29b45318a4500c223241a18a4e83030b7c32085fb03020294153826886af0bfc23043558be60c8c831905e86a722ac084895086a33664474434399ca047219dc8bd1151046e257811a866f0a8c08e433599962732199c52b05b90cae4a084ad12610c7e428811c8637099c3e943158896281a0aac1550f390c4e4b68ccb13d90c2e08e8ccb12110a8e3229107133106ce0d982a2802b0bdc3fc883f002a2ab2124c24908a90bae2c085f50f810ba627c8ed880e701cc69242e38b662a72101c6c72216040c27386d705fa35bc75581df083a33ec10142df89c600840f742dd8bc211f208dc4b115550136026811a85b3))))) (q (q (q (ReplayFast.packedGroup 6 0x1c40c0808b011e193c876838308e62dec4c941c7897a37d20d9c4a102ed06a61158e708183138c06041a1887e0b14161418f81e2015c2c841759f56132474e41738a52024a0b1cce10992350a0b0c21907e605da0accde515990016002870e82a700140a94155800a1faa0a0c0050a3904be002903c823700145624117800a224a08ac00510b50416002820481d300142d040a7800a029a072c0050965037600282e0801b001400640d9800a1f5206bc00503f90346002901a819f00140c740cd800a384a065c0051a9503260028cc68183001441740bd800a3a5a058c00506cd0296002855a813b001431b4093800a177203fc7a3050501f6009810d00fa139c030857b02ee01fc046811b0c021d7c02282fd023a24340eb837b061e242203fc005008a043442d81df0ba214d4623859c80fb004c2fc817719620db4022810d0af6047403e88d312620b7c08d8aab09da0b8a03ec57b0bca17f43ae86cf0eca1c1c3af871d008a043425785b3116e0aac42882df11d246c4245849108b635d4240847f02160f6c106823b058d01ee4ea8ab5173e11a2023c4df0039004e0228947023a05dc00980470fa6082c03e84b113ce01ec86c407d8fa6082c1894013802601bc2bd811d0daa1d7c363807f0126040c03e89ec81270014272862300de077c32082fb191a2ee43e9407f802601bc27281df0c820bec03f8103191a2d3418d80a521da11cc288407f802615ec36a875f0d8e01bc08e8679134601f66bb82be80df001427281df0c820bec014806f203602544008833012638fc10d892a802700142bd864105f60474475807d005220cc00e89ed0daa02f43af86c70dae004c19d407d8af61f4c10590d913d901ee2bc8176809b3eec11f8d2c807b19740bb403985560c24364401d95b224ec00e8061150500d618486c70dd239f200ec039126e00d401c803d097e18f400e80411206244c3618938807b00f449e4039807a00d401c863d15bd00e60028035007229546634039807a00d400e8039146a27ec25f89b3146201040688a32807300e456c8035097e010403d804d12ba2554182898680f722bc45d830511bd013601a84bf008201341b086c3133d01364f08aa3159a04241b8403d803a011201acad5009a2b544bc803d15aa23840e3807b0c960c1c14e807d153e00d203ec57b15bd01ee0e38a1709da0ab41838361053a1b24084820b15724164551403d95aa23844f1803912f600f4026c01d145900f615585f1003a071c1848b8709da36345a483250d92041437586ed0dce13bc10586d3201e38ec64f85990b5606cc065823b01b201fc01e82f704e609d412782a4807b24dc82c8938807300740228ade80530014058401d8052007456d801d005224f400e8029150a0074014898b11c600d416f8ad713ca2a9c52d8abe806b04245534029823a00a42bd8038805300d401482df03b900e63e9820b12d643644e240358af6056408e402993be15ec4c282ab0445007602b84bf0d1d005e1fc83fb080e0e741c4400b8a3200e2004c3c302ed001e07481b2800b00a400286330bc2002400e8217103e079c00d8271149615dc00b8539000e177c6178b0d180e2fac60d9175001630dc2c883ad006a308c5bb886b149230ac04a8c25022a455c5af8669140900d629c8005007a00d40608c26806b0eb413c85e10aee14e400285df0aa230ec21c806b0cc21afc3598175226611540d0830d0246307c1688b7d065e06945db4029800e001401481f9229e324c0298c2f161a2d0461183c7134100a6004801d800a00745864017800a17842ef8016801300142f085df0012005e2c48aed186d002600b8007000a18cc61b8c2f0ab2309c0048029000a001c29c8017161a30dc2ac8c270aa630ec6178035168200245e990f9009a308c4358c2b184a089437d8c0721a201f2026c0d5191100d60028c2f07762682004c0050bc2002434c81c9184600d40e68b40802f00145868007185e0f4c0bb85710b5a30ec2b083f5000a0134004c0530d31001e00b800700120014026c24117a500a6146826c803b2f4c002823b17d5005e0028b0c8013005c002800907de30da004d1610011005e003800517a600145868029000a309c0268005002e0fac61b4017803a00a4026807b000a0fdc611803b075a14e4002834f0476306c5f585531876110c1cb91570cd2157c5db8131002e2d7a03dc0051865013601485e10bbe01342c88c8e809b00145868177000a0efc6134029801217842ef83e50b2100760028c370bc2177c2c44009800a30da003c009000a1784319801d000d002e0028028800f001c002800b005308fc586400b800a2faa003c00b000a001c1f28c36800f00140038c36803b07dc146881f042d001e00585e10bbe0fbc2c4801d0bc2085c00380050c6600a402681f7051a207a026c117027600142e185bf0b8e18cc2ef85c50ade0b4443d81d30f9609c44b28252805317842bb8217000a18c42e185bf0c6618ac8739029083604c42b7820903f21f6c22580df219a11d200ec007000a00740938b7c803b00145af800700160fbc00e8b93002e2e2200ec5e10aee04ac00286330c56177c1688f05068d005e249846c801705dc8b080c90bc2112452590468013014c00285e10c66085c5258c93071210841044007983600160148007000a17842ef83291659) (ReplayFast.packedGroup 6 0x88c037846f00be0a3417382510fe21824067811b0079062e0cf8195027209540c5428b8142090c04680a105fa18fc40b40c1807a0e2c06042258142006431f82fd068a044c78281388447028431f82fd04460d2c5d880cb194103f6050863f01f905360a680a08447028431f805f01a107be65c820f1c19079e26382171ca607dc34387b082c7028411b80bd0bae2eaa0a0c1df0282058c7f74141828207840f38d4c83bf077c10281ef044635020efc1df1a9208946a841639ff208646ae41419a8a08fc1208f491e16423c7c141158282058c12581e1022a339a125cfe909923a920b1c20503de058a0a0c24b06d6081c0a041df840e083c7f3417583be05d2126c1811a5a06041268fba82bf057c7a340398be20aac1848039047a0c92141c0a10bea160442e850c84ff08dc11a80c30d2109e605086fd215e416426c426d9cce12547e54025804a125460e426ba0ae025a134cacd015e2762015ccd11a5a00ac131c4971599095e12b82631a7607f47eb426383b6086469f42579fa634e41068fce839734a47d1820d03fa3e7c8368f9c816302842fa80b1039604ba129cba718ee27e2126c2051f6d0136000804d2046300c0c041df98b208640ef4231875605820f9c0a10c2e17d404c41cd839a07ca117cd331f5e08647dc4071973601c20adc15b0039026e084809a844f08dc4fb415b8bae056c3f0835e8183030410ec175040e3162101c615162616042c28b0b043e2c3c58f821c83ff0c7400681ff045e1d4a0f1c81f03ee291a0efce9f09923ed20c0c1810406088c6984181844e34d20b7c14f1a56083c7d4414f844a081c69641499f3a08647cf41419d5e1324800413d9986389c1018e1c822b13246aa410783a634b206fcfad1a6208647db40c184623efa04dc47b091d01c607c8092801701c412180df0136090c0a48243013601c4060800a81bf037c060813d0239037e04d8243001502b612180a080e301c404d86750172172408186b703c62d5c278810680e302b40f1809b0cea1b040388aff02de0602056c09b0c4e172432080ad0d6e078c6188cb1111e1442056c0ad0137040c32084e51d56077c17e917b00de066428880df0282045483d86d1029e006404d846b05121b7a125cbd519d108c62648ea0845715d44f54227841e3f12035c3ad00d505de1ec8176844b0ebc0bb4223877205da10fc3b702ed08661da8176841f0eec0bb420d877e05da103c3c702ed019e033817680d301a40bb420587a605da101c3c102ed07f61e5817683f30f3c0bb41ef878a05da0f3c3b302ed07861e6817683bb116c0bb41db876205da0e9c3d102ed07461ea8176839b12940bb41cb898a121a0b3c4c502cd007626a801c838f135c00e41bf89b600720d5c4cd0039057e0af801c82b7121400e415789c2007205cc621003901e62738356809f01e40274003818602e40014141837e1d0a08bc5d5022d04f60848156821b3dec2648e9882170fc41de8176813302640bb40a7800a0e92036c81500d9005e1cf8016814304f4050814102160474053815b06e20432005c00b0fd1060600588ee82b7002c4994157801629ca0a4c00b11a105060058a40827b002c55b410d80162b3a083c00b11b5028600581070142043457440a180160282086c00b021a0b7c577410d80162a52085c00b13e1041e005894c814f002c0ed40a189da2b3a03ec59515d501ee14682350b5e43da03ac84911ad011632291070141004e322910711f1002e009800b008a01d4105857b0bca04742fe875f0d8e436416089d5139a042403088b680eb2b4c03e40458026002c022807b0a3e01d40d5820b18be0cd408e407b80fa082c09e400b8016252c00580a7008a004c030807b11da0d0c573400b814e041c02280130216018403d811d001628646f489e8821724246f4890c814f041c009857b0daa1d7c36380a6820f004c2bd8149020e0184086820b139a436408e41078af6011436a875f0d8e050408e8351001715ec36a875d0d9e17942568cd719ca042c08388b711da16546658229055613b4106800b058d0526022808d0af60cac18f41419262004c03d806114e101ee4ea857b008a1b543b287390eba1b3c3af86c71556179403d811d11a62ad42dc85190a3613b4322820f055e08a416340a7821a082c19b406d8ede05da022c045014e01b42bd8141121a047416d86788283029c009862305ea35bc49240a780da15ec36a875f0d8e004c02282df021a082c5388207023a0424467406d80da01bc022406d924a01b4009806109ca15ec36a875f0bf20114053890d023a366c1018d7c80db119c70c4013802615ec36a875f11d62ac408e871d00da2b22009c045002605040ef806f0c821494452414195c613b4564413d86560c2a027c15702b6025417f87db0412013a07ec1410039025e269801c811715f40bb405f85fa188c3128621003a022c02f876704da075c1a390ed20720e14370405f8532022c310801d05fa05b40eb8097012a098409e8aff01fa092c36086e109920e141188149163610c4587824d0c8e017c27d827d05b104f617e808b03ae025c04a806f043e440c3108139059e0c6c6c740978c4e188c4958e3f0335022e31382fd03ae1b7c1338097033501c625d805680df04f40e3807100de004c5484071838e05dc320917b09ca07bc03085fb014e)) (q (ReplayFast.packedGroup 6 0x255a060c23b0ada02842b885b10b0a030206fc233075502a605081f721ce2d6429684c70bea0b7406682ff01521a1a05fc0bf1c0d03062c3807c817f028400580c1017e16142c3904100fa38a205fc0a1018202fc25d8de51c0e002c0608b99080d02fe01c811d01be13b470380bf001628dc1b889e681bf028471380c11c0e02fc06f80ef1bde13e42608e2481df002c7039125050e330c11f8dfc81bf2b042ba81590141030605080c11c4e03bc06f8e1d041a330a06fc0fd0142030471380ef1c2e07f466140c18182037c07ece0700162e645d940df8ae204f2060ce1703c2330a05fc00b014202fc28f85f51c4e2e642998003198608fc37e8dfc817f028400580bf004e2e64203860d0c26382a05fc00b1c4e330c09e81e11c2e2e645c140b9801628a2056c14b0351021605088eb20b223b203ac00b145d01be03391971ead019e11e918a80bf02840138d5d0c2a356a02bc00b12c10156271850a8097295428540278142012c02a8fc5004e3c041208d30804f028402580270b0a3f14698823f1ee2423c0004027804e435c050804b098e13047e180011cc61254566822913b9009e7b880a10016012c3bd84c100ae009c26380010c3a173c7e2829f2082097489a8fc705e644e429e890b1f41009e050804b00ae3f143bd8f01047a009c7b840578142012c02ac5870ef6022403e8fc68097002c02b800100ba015402f80c71a6201bc7db8b1708a23efc7e38281135e3e84025806900ce3dc481b911b0cd602146e1406f80aa34c4105838d0302086406f828f17d9017e02b805500be0a0c1d48fb701be14bc0c0405f80aa2fb452590470079012e02581b1034e398c0968ed080af01540fb90af21660a54710405583460004050805520b215fc7b840559ee23c04698824103463f14000858b0ab20a1c13c80de809702840258b271f8634c41068fb70ab200040fe8fad132a068a025cfc300aa012c69840559f6e3f0c1068d30809707f48368fac809302843048529019900fe01882b504a2315201cc03f035e00e44a980a1001628ac184803912e60bac0578974807300fc024804b0016028451584f114aa0aac18485ef0c7a12fc28580350a1e114c32281c50f8e0c9401c86eb0dce08a411d86d30e0a07a45578e3b1bca12640bb404b81420bac0058a2b173e368a024c0a1001628ac01f89d105d6274c827899b11fe028431e80c909e22952021c1dd039900fe0058a2b1532273c4b880a117ce1b0c10590591599002e05082cf0015009e2bf80008017002c4ee80a10016090c27689e88017028401f80270486002c08e8057093a012456684ed17be2aaa01fc0a1004e002c02b857f00aa04cc70040278142009c0058043048600fc17d863f021e000483a81470142010c01f82fb0c7e002c08780270486000483a81b9008f13b44564043814200fc17d8243023a042455584ed0142002c31f8acd0372273a01fc11d0086042401f40438142090c013889d09da228201fc0a104861aec555400b8142284c0138043009613b4005803f0239010e050831900ea010c02f80ad03ba011c03740ad81421eec509802700ae12747808cbf01dd011e050811d00be01d450982c10d961c8c18c804300ae12746e980b9091a11ec05680bf196a011c53c40bf842e24fc0ee8f0080bf028418c80750086284c105805f017e07741218ae2817f02843dd8a130632009c02b849d01de2cec39581a301be156400040758142284c013811d00ea002c058c04b035e042427688e480eb0284058806f0142284c03a824313cd01d6050811d1426188c02b849d0c7e20240bf86cb0e46123423d80bf127e01d454340bf8142295465a89348163028450980a109d605940238a8e80eb011c064406f84862aaa02fc0a11426009c08e800b00be00fe01f8aaa80bf0284509802709da012e03a811c8087012c38180a100ae010c28380e3004e11dc2378ba70892111c65a841f008e059c0ba404b8142015c021850701c6009c02f8a1308ee11bc5a780c70892111c0378e53009645a47ea902302a210b40ba804680df028402b850701c611dc0638a13044d017e05080570086141c10b805f169e27dc050804301c6015c2838477088e031c5a78027164242bc13c8349003606d202fc0a100ae010c10b850701c611dc2c58b4f018e2cca02ac26f046d010e0508243014218fc5d38ca116420bec5a78340804f075c111814d015a11bc050814d05fa18fc1a5805f008634c4033806900b2088c1538dc31da20d14144816d00aa00f458b806f1f7e3d14528808300023f1c3358281004d0156050822300be053402a40438142088c02f814d008601561c0852f00aa0a2a021c0a105fa18fc1a5822300be0a9c0a68345051205b402b803d00de010c09481c280df02843dd805519b5010e01e8b171e8a2944000805d008601a41038ecd1f56397c7d9843f034a0a0427d82d8808733bc6958ca519a202fc02181a50bd9017e050828b05fa18fc1a5805f068a01bc130809d0312064c09c81c113120bcc650406f81420534111828b05fa18fc02f83450316044408d8195196a0614037885710f101be05082fd0c7e0d2c14580fd029a088c037846f00be0d141448057007a015406086090162176c082419585160bf4139411b85fa0a2c13980a10516015c17e863f068a062c0888225029a) (ReplayFast.packedGroup 6 0x5ac0d182a501ce18bc093c45703c5019e033822e8233077401341078346073409e80e70352033a069c497051502660008f770a823dba007c00f0131033e4058050814f083468c40519ee601440e6813d055e0a7c01380a71a9e033a028c0d301123dcc15780510232009c08381e082332b342298119020a101a08cc4ed15c1041e1448e3280a30abc14f8051004d034e044885e801f033c053800f020e3ee2067c0cf0012074c69540cf9f5e081c69940bf9f7a18e47cf40a7843e083c699406780ce34b40fe8fa880cf076c1068d2a80a301446998207041e3ebc5c18fb880a300240e9821f1a562e0c696403b9f4e09b41454037806e00ec0758219023100ee0ed81fd1a3d00de68e8f81041a3e12008c4f109d629da002c027017e04c409a8513004e02fc09a8011004e02fc01d8161006e0144020838b03e6069c587812700ce044408980cf15ca20f405380050a6a02ec6b98924819f05b40b0838b161e0b4c17c809d030a033c06980e50e823ab40fe8ce681cb33640fe8e7a81a70ea41578f9103fa125466c40cf85f202740ab81850495019e59d83a680a300ec008805102e2019c7f68fd1044629ac147406782e209547ed81fd1a79014605f802700222c3c01b81f3034e00ec0b0858b0a9603340288b3b112e06dc0bb8a87139225b45c388ca80a300dc0658a8e8077009c00880bf006e07cc0d38b0f00761cac1c084d9070e039415b80cb167500ee01b8041017e01441b68011004e2c3c0f981a70a520b74836803b013a05740ab80cf055200e475487250d9a0af408e403b85f200e401d81b314d60a2c134403b82e23fdc16a8fda806f004405f8027007606ac0458d5d200a08340fe8ff91fde0d6c395805101320ae464240118022348c12980bf0022019c00882af027a14246af80bf006e01f2033cd09006e019c67f857701a6106a129c0bf002200dc691857f027a068c14390e7051a0894317810f056209ca005c00b04a50136005804c8407002c3a940a18016080c050407f801601fa16cc00b14050b560058cb6802b002c00a42d180160d4a075c0eb01410b3e0058d9e823304640504041808202820c1c1830141028e00580a2859b002c63b42c78f820282078c00b01e10b0e0058df081ff03fc05042bf8016337a15ccd7901410ac6005870a855f002c5cc42ad8016359a153c00b22690a966c080a08543002c6ac429f8016300a14ecd0101410a6e005831c8533002c35a429780162632148c00b135d0a3e00587a28517002c19e427d801627d213dc00b107d09be00587f88047002c011426585620282130c5830141097e29b80a084bb002c232425984b2028205bc00b016d095600589fe84a3002c4854243801623ea119c00b208108c682c80a0844f002c6f942259c160282111c00b133508865d680a08403143405041ff924e02820fac00b1751065e005819683d7002c89241e98eb602820f2d0a3014107860058c5083af187c05041cd964e02820e1c00b0ea9070600583008373130405041b5897e02820d8d02b014106be30b80a08357184405041a98c7a02820d3c60b0141069630480a0834717d4050419f801623020cac00b1479064e00588c28323002c51f418b801626ea0c4c00b135906060058a2a82ff002c51241778016289a0bac00b113505c6005831682d3002c0f24167801628da0b2c00b05490566005896282a3002c51c414d801628ea0a5c581014104f62c280a08267002c4dc411b801626da087c00b053d04162c380a081fb185405040f58c320282077c61d0141039e30d80a081bf002c48b40c180162452052c00b1221020e005891880df002c4da406b8c1e028201dc613014100de0508587006e01ac0fb8b0f1aba05a4847803a80d7002c0508d23050e0a7c3858ea320b2297201bc0a10b0e00dc0378cfe806f028401b858701a6348a01bc0a1004e161c59d841b161e13041fd83f91a4614b406086070199004600580a1017e004401b806b0106037c0698cbf1732106c26083fb07f2101c29680a504c9034e013813501a5037e0378eed047e3c4a069c0270142002c5cc840707f20fec1ad80c10c0e01446cf811105ca222400185a2818302840058b990ec502a60058c08810701ac01b8f93047e3c92035c037017e01ac050800b002215fc36c85f5005a080470584c10c5e0a7c0ff83fa80d700447c9806b0142002c2fa8f93003e009c705862f0c260fec1fc805106b615740668033040207fc64c894680d70884263824101dd00ee05487b101be0fd201bc0bf0182028400585850b0e009c308860b0c2a0044093813101fa3c947aa8e4f1d7e2e6406981a5006e035c077803b00d61984331868b0cda020c01780e70e9a125c1d58f4e8107028406980270c22004404188970322064c04e40838142161401386151b66020c0b68b3b10ee08c201bc00b1e4a0a7c06980f5020a099c6d98037083601ac0b68c2c820b002c792829f01a62e6489a801100b203bc01d806b0cc2198c33286bf0cda043c78d810503d6359416991330a1209f47ac410f84c2097c6d9809d010605b40b88e95212a06aa082cf410bb63c6c62a81eb04f61cf474a81f50a12400a07ec0a10b0a161c02c857f21ce19fc2d782371dee395c7648f9504ee00ec634806b0cc2111414b40ef9dda15fc77b40c1818202842c285871052))) (q (q (ReplayFast.packedGroup 6 0x7e469340199a4a3e441028f96801704f42a883150015005e0da806c801f33d40da81a9001e3c3c36386e9002e138c01a4017855a0c8a007c1a91392138c05689070192268a005c00102c203f40a040018002003c0dc800b00320094013858b004600b42688016805b003c0dc8019004e162c01181a500020a8400581b5174e2e6c09180f9012614ac4fb40278002003c0dc8019004a002c0da804c8033002c00781b503720004141802d003215a48c6876d0246009c1c381de803300040078129034600b407a862d21ae04b431781990c4a002c0dc8283036a00c40198123018a0062016c00f000206d40dc90d7005a048c0628ba7004e00bc00b8b17208e0d9410e81be805f003c0dc8001005a048c153800b04b627da016c703001e002c0dc8283036a000407c80fb070e15dc0978017053e27da00bc00f037200f2005c00100160a4c0cb400b801e06d40dc8001007e068c005854d0ab21c0c00b8b9b01862e9c13c803c802f02f404980c306f1002e01f81a3001e00040968129036a06e486b80f50c5a18bc0cc80170246002c062824d00332c5c8198115038d005e000800f007e068c07a862f0c4a06e40168019005e03e407d892101ba024c28f838704aa005a01fc27f000100ce58b80f901f60e1c0df812f022900c6000800f02522fa4017800a804b0e9c1d4802f018a048a011c00f054206d400082a7055e0a7c0918b9b075203e4126803d034a05ca00ec1090071000600781b90001006e317828d03c60a1c847820280030094000801d0036003c018851f0296008c1418531018e0a548198220806324fc54384e7001e0bfc04a8703013a3304035804d051a049a012c01b004a0074000803f02320a7c05990af04f200c45f480331a3100fe1418119001e11bc14f870313ee085c811806b01a100ae87f8568804708c437e82828003003c0dc801d003600fc2378027004600042d7857f00f600aa01fc01d0036003c01f80cb00f601ac3f8804d2046061c15783a4807f007400d8171007e08e42bf87db04863daa01fc4e70e06003c01f80d1012a018403587f1009a292c8b1403f801e12740878e05204627dc2c590130a5e3adc07580339ede08647b6402b804e07741478f6a804707740c68a88803b006c0118025011600ac019801d16760a841d3803f004e0a7c02180b3046d010e007902313ee0694199403f804a022c019800f093a07740a7816f023a2aac41c8877041600b402482350fe10076011801b004a022c0158033003a009c09c827b075207ba019c1a3053a147c0a5862505ba3842015c01b0046009408180330a3e052c1418531005609e2019c103003600940198001003a009c0ee811d1556042483a401d8036009400e403b92b2042445a4033803608dc015c26f027100960dc800e8047003c0dc811d003600e4058802315c600944ed80430235009652d835900e9008e46b88b314b6239200ec2cd0271006e0da800e802f0524694400f801e006c0eb8105002e251a00dc00f0036007408280230cfe3ddc08380170b2a2512011c017001e00740828217003627da00ec051003a124c08380230b5e06f482580be8047006c811401d8036041c5668f75003a3dbc0de9022803b006c083853f0a7600048258f768037005c087400f802e043c00780a71ee5003e00b800f021e041c8568f6e801f041c013800f0036075c082801d002e24d200ec1a909e2012a00dc027003a006c08283f8803b06f400b810f00360414811401b802e014427b893e802f006c01f8017003a0314157812313ee408c0828576803b008c00b801b020e009401582a70466048c01783ab003a0004654806504a100760838017007e00ac1538123005e0eac00c802d173608cc86b801b0436041400e402b804a008c00b803f0036041c4fb802b20460eac08280330aee016c2d240339ed6026412840258046005c86b8703007e006c17b82ef0bb6173c07c80ef0246050c08282a701ae27da011c01721ae0a44113898902e205e41794017807e041c00d801705222e840548f7300560eac04c8c0b1599005e03b803f020e009400b83ab0046075c1f2813f04ca2cea011c025020e005c5cb9057007e00cc153845d027e008c0e182ff1c0605ec8b382f1080e00ec082807c806700940838017075600fc00d802ba04627dc0828a4a802f009401f80bb016a03141578449073a00ac067845d027e05ec0888113006607b43a880ff022600fc00b803f07c21a24033402b88920abc0d481d703fe2aec289850b020a139409f833f0459009600d8001020e0244012802a819f05a422e402b8c723dda012c01b020e00fc0128001054e0abc06983ff18aa173c07381a900a200ac077823b020a0d7413380ce81a70a9c070845c819f0abc15383ff18aa173c15980e7057e0b2c10d402580020244145802504a1024672e8f4d1f3e098c7d1401d836202443168acd09e2007203bc1070111019e0b8827d1ed500fe083803f001e009c85680670036033c2c581a90a5e01dc15380f1058600a40e58223051606cc7114077820e003c01390ad00ce00fc2c5852f003627da01fc1d7019d003e229800e803704d414681570036068c15280e70392291a00dc13502ae01dc11a85af037a412c13f801b007e3dbc7b980d31ed6165412840d39f4e034c7334157854e0abc4b74135851a) (ReplayFast.packedGroup 6 0x1d1408782c70346131c08e820b233200740ba8be71131005e0298016803f147c020862f03f6027c8a682ec802b0004100825905360d6c00a800280330b1c2e482608007084c100825906b60e0c6b981b90005005662f82b8800300040118015011615d432a8a92802b008c00f80190002005411585f105562f6c15d8323047a0b22011c01f0002022c0dc81830b52368c011401f8056006400f811b015e053200fc0190002022c2ba8655001e04ca00cc00100320094016802f03020c0c00f808b0aea097c1be83750266094403a836d056a11ec65e84f102be064a017c575029900b6012802b83460b1c118801b02cd00961848001011606e401282250306172c299822a804b00042ba830913de008e0d491df13ce13b44ed401980320c242ba895723be256200cc57500ae477c0ac40018046006412a80230606000416385cf034606d40128c5501e6093c32b840b02c900960118019120e0c2406f40238032000416381a300463dfc119807d1fc1008e16381a301521e346b04019800206a40da81e4800300640118025000208c4030800f004f0c2405c400f815e2a4a000c019004a0bfc011819515c62a3c184800109ce02541ca8297001e40e40cd4025821e0064046817104863dfa011c9ed0032008c03089cc804702340c58171021e2d6c7bf4019803204744f480250046067a012caab023a3c3c36286c7201e1ba40128ded02cd0096118815110da2b9a00cc039023a006400d804700470c241aa8084803713b403a40198212006403a8a5b0315006608484ed170e2772001c51f008218940d180cd000604ec0908070802b263c8278056802307740bf400f85d23f7a005c1a90051000663580008013282c000400783560002002c0fd0001000e0008007001e000c09e814b01fa14e41c0800b02c215640028011002a006481282cf055e196c1428277199a002469c8d1304920b140958cd2801301740e98ff11fa23d8c7f481f1087e09240348008803334740e98f82802b3d240e98d0480230004002800301fa04f40a5800707023e140008003027a001c0a583810016001407e8ff5001e05842ac8f4b05023fb46a380d500b210e429c9025059e0abc32d8f651fa607c4124800986221d3a002c001000603f409e800f0296001c1c081610ab2002c0048005040e34946858d63204a0a1468b8ccd03e2355c7498711048d001600080090006052c09e800701fa003c1c081610ab2002c2b880051f22017c7aa9007204a0b3c157865b00d23da47ed8ccd02563ffc0d080e48013000c09e800f001200142448038800f000c09e80110ba61754003815310550046008800f000604f40a58015007223ac57181dd19ba001200ac0010006003c0d580fd00a90046000800303560344008400f8002000c0a5857101fa04f4071800f01da063c1c08036801f00040718003027a06ac0d1800f0892047c00880c902e206b40aa40118006052c4a3400f8006052c4a380010022107c00181ab027a001c04e814b01fa0e1c071808102560bfc06482cd1faa071c0b88255103600e403a800f11d500460008003027a052c0d580fd002a0b342718019019205c400840198002000c09e80fd0ae244f401b40158002000c09e80e3029606ac07e81d908ee032c148801184aa095a003c001027a03f458980a11612076c5854003800204dc0d181af0352001c001827b04de168c00881a3035e06a4003801b0032000c137827b038618bc14d86250b46045c2b38569002a149c06d80e304ea15dc06c83fb01d100660d181af0352000c137827b000e168c00c80118346004200cc019000605c40d181af0352070c003801b1a3500660d181af0352000c137827b000e068c2d1825500233a8c28f85a68007000400381a3035e18bc14d8131025618b400882af015207ac14280030bb2147c62a8019028a05f4051820b04aa31544c881a3035e06a401190f109da2842011c11d051e43c450c4019833a023c0804011834606bc316862f000e0a6c0d4801102fa0254011801b051a02ac12c815b05e2333400c828f0219006600c810c804700040988007025600440be808f012a068c0d7862f053604042b5862d199a21940e3401989d20a2a008c1a3035e18bc0038271051a021c28f81a3035e18bc0038271051a09d410481cf053606a410d80530022042c1fb856901661e5a008c001034606bc317800704ea082410d8053035209c4146862d02620914105819d207200441fd83a1118a013c03f80190046088c68d4023893e01ca00cc28b1a35004600081a3035e18bc00382750412086c0298271051a18b409581311b6e021c2eb81a9042233340088096800f068c0d781a9038a001c08e80c1064e1ba436380190c8a241200cc1a9041608c449f40078002068c0d78131004e006401180070049009e0d4862f0c5a36f405b40078032008c1fd836d038a001c01c84ed00ea0c9c37486c70e3a1e2447840078002006401183f9074204c4095800704ee07542768075115a16646d14007821e13b421b84f71a4a396470480d5000d00960878f931a4608fc1208f2503ce3bda011c019034606bc0d48023109a317c4a340238032008c84487b1128d008e01581a3035e189487f81628033068c0d781a90c4a00645e280b3089611240b185688033043c00c80231f260744691402383a6)) (q (ReplayFast.packedGroup 5 0xc57380110002052c00181468023004408e8195128e2a3c00980791435001e0038182802b001c3cd4013800e032a008c8eb0072065408e89ed1e1e1b1c3748dec8007000c00e400f85ae0492001c015001e004c030818900060014030800d05fe060429c822903762c14130801108de3d54535817e80270074007801b023a00542ca8003000a003411481810a72005c079808900263d6a00bc1810b2a000c2b8800d045217cc057825d00320424787874922da005a00ec0150329006e0c58015801e006c00a801d00c2000c2b887b31399007600185710f6622da00dc11d001e005400680190dd2167c3618007139a27a41b08029134d0066003803902121b1c38e8f0f057a442c2dd848d139a29ac4d3802913d1005e2a285470b6e12340ed848e802b00042b887b313d9003e0078082802706cc03a400f8d862422003c00700010036082800280130014000c009023a0004105800d17ce000c0b3811d0002082c0068be7003500364f680038006188c004811d0002003c0099013002a0034181801f03720ae2006ce831ca6147c0d1820b03f6080404f800d1112164c00b83231b5a018c3744017803601ba00ac00f00260474000820b17ce020a009c00305ee0052007c11d0002082c007801317ce02bc0c8401393de003c827818a801f004c2ca8575001e0c0c001800112120bdc1098089139a3e6c0c38a970f59004e4f7800f8612064400084c70aea165407b4003823a00041058003003a2f9c0ca40038026005c17f829b00320474000820b00c2000c00782a2803b004c00c8017023a272408d8ac71345000e03080028027006408e80010416085c7298e8300261b14007900f0346147c04f821503ee22242c98dcf0c7500661218255002e018413e401780120474000820b008a1b1c3748017051e09742cf82d8802f0004105811d008a003c00486c70dd21b148078171002e18ec2d485ab1efe0c8c7ee829f0532317c0ca40178be20c8c0c5400f8d8a403c507811d0002082c007863b0be2269440c8132801f1b1c374801c8013002427189cd0012003c2718026801f0b1c0d1800909c6003c4e64009802e06a408e80010416006406482c7034617340da8171004606a402286c5201e283c5668009103613c41354023858e172c111828b0032011412e86cb0e46026c61c8254802f00041058017023a07a402286c70dd206a416385c9042e07046b680a504fa0c8a00bc1b50352005c01184e503b2143a011c001058e068c181811d041600e4011864505820b44827803a8047178c0d186c50d8e403c374863b003b0c8c0fa401780020b1c0d19013002e453410a90f70002) (q (ReplayFast.packedGroup 2 0x52c08e8003000a003c00a800b04c22334184801917a1005600280110002052c00189ca80170044000814b0006248c002c011000a00040a580031295001600984e3023a0044000814b000a000c01c80210016018400a825102e20c8c5668c9d0dd21bac0d98fd700321b4c45a84991c75004e00880010296) (ReplayFast.packedGroup 1 0x120004002800700062baa002c00d00030044000814b0006064400980110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31613 : (runProg 6 (evenMask 217) (s31613,get4 s31613 0) p31613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h47 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u111 := (R u47 Z2401 47)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s31613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4362 u91 91),Z7835,(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z5516,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6434,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7118 u24 24) u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),Z4666,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1148 7),(R Z5727 u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z6658,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3390,Z7294,Z3390,Z3390⟩⟩,⟨⟨Z436,(R (R (R Z5213 u22 22) u91 91) u107 107),Z436,Z436⟩,⟨(R Z1547 u90 90),(R Z5970 u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2491,(R (R Z6807 u24 24) u68 68),Z2491,Z2491⟩,⟨Z3649,(R Z7526 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z683,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),Z683,Z683⟩,⟨(R Z1759 u106 106),(R Z6194 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2694,Z6899,Z2694,Z2694⟩,⟨(R Z4055 u22 22),(R Z7705 u24 24),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4455 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5593,Z917,Z917⟩,⟨Z1963,(R Z6500 u24 24),Z1963,Z1963⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7156,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4930 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5762 u50 50) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2244,(R Z6719 u68 68),Z2244,Z2244⟩,⟨Z3452,(R Z7357 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z520 76),(R Z5256 u22 22),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1606,(R Z6006 u68 68),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R (R Z6833 u24 24) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,(R Z7579 u24 24),Z3712,Z3712⟩⟩,⟨⟨Z705,(R Z5424 u91 91),Z705,Z705⟩,⟨Z1797,(R Z6252 u24 24),Z1797,Z1797⟩,⟨(R (R Z2874 u117 117) u120 120),Z6939,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R (R Z4191 u22 22) u90 90),(R Z7736 u28 28),(R (R Z4191 u22 22) u90 90),(R (R Z4191 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4547 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z986 20),(R (R Z5648 u53 53) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z6536 u28 28),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 Z3306 126),(R Z7204 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4984,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5796 u50 50) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),(R Z6742 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3519,Z7427,Z3519,Z3519⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1653,(R Z6058 u24 24),Z1653,Z1653⟩,⟨Z2632,(R Z6856 u68 68),Z2632,Z2632⟩,⟨Z3762,Z7600,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5450 u53 53) u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,Z6318,Z1828,Z1828⟩,⟨(R u121 Z2950 121),(R Z6994 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4228 u22 22),(R Z7757 u28 28),(R Z4228 u22 22),(R Z4228 u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4606 u53 53) u107 107) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5688,Z1105,Z1105⟩,⟨Z2057,Z6586,Z2057,Z2057⟩,⟨Z3351,(R Z7250 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5032 u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1475,(R Z5838 u50 50),Z1475,Z1475⟩,⟨(R u126 Z2384 126),(R Z6771 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,Z7469,Z3610,Z3610⟩⟩,⟨⟨Z644,(R (R Z5346 u50 50) u90 90),Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z6128 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R Z6879 u68 68),Z2658,Z2658⟩,⟨Z3860,(R Z7650 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u76 Z802 76),(R Z5483 u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1847,Z6380,Z1847,Z1847⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7059,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4306 u90 90),Z7796,(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4388 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R (R Z5538 u38 38) u53 53) u117 117),Z859,Z859⟩,⟨Z1902,(R Z6452 u24 24),Z1902,Z1902⟩,⟨Z3105,(R Z7124 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4686 u50 50),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u71 Z1163 71),(R Z5733 u38 38),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6676,Z2151,Z2151⟩,⟨Z3415,Z7313,Z3415,Z3415⟩⟩,⟨⟨Z459,(R (R (R (R Z5218 u22 22) u53 53) u91 91) u117 117),Z459,Z459⟩,⟨(R u63 Z1560 63),(R Z5980 u68 68),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2500,(R Z6813 u68 68),Z2500,Z2500⟩,⟨Z3661,Z7532,Z3661,Z3661⟩⟩,⟨⟨Z687,(R (R (R Z5393 u53 53) u90 90) u117 117),Z687,Z687⟩,⟨(R Z1763 u106 106),Z6206,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6906 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4078 u38 38),(R Z7713 u24 24),(R Z4078 u38 38),(R Z4078 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4486,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1973 u118 118),(R Z6508 u24 24),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3199 126),Z7166,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4952 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R Z5768 u50 50) u106 106),Z1235,Z1235⟩,⟨Z2250,(R Z6724 u68 68),Z2250,Z2250⟩,⟨Z3469,Z7378,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5269 u22 22) u106 106),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1633,(R Z6014 u68 68),Z1633,Z1633⟩,⟨Z2589,(R (R Z6839 u28 28) u68 68),Z2589,Z2589⟩,⟨Z3725,(R Z7586 u24 24),Z3725,Z3725⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5429 u91 91),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R Z1816 u107 107),Z6266,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6954,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨(R Z4199 u22 22),(R Z7741 u28 28),(R Z4199 u22 22),(R Z4199 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4570 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5665 u106 106),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2010 71),(R Z6548 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4998 u53 53) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2310 47),(R Z6747 u68 68),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3566,(R Z7439 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z606,(R (R Z5301 u22 22) u50 50),Z606,Z606⟩,⟨Z1657,Z6068,Z1657,Z1657⟩,⟨Z2640,(R Z6861 u68 68),Z2640,Z2640⟩,⟨Z3786,Z7607,Z3786,Z3786⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5458 u38 38) u50 50) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1832,Z6330,Z1832,Z1832⟩,⟨(R u121 Z2954 121),Z7009,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4247 u22 22),(R Z7764 u28 28),(R Z4247 u22 22),(R Z4247 u22 22)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4615 u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1116,(R Z5696 u50 50),Z1116,Z1116⟩,⟨Z2069,Z6602,Z2069,Z2069⟩,⟨Z3359,Z7258,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5038 u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R (R Z5848 u53 53) u117 117),Z1487,Z1487⟩,⟨(R u47 Z2402 47),(R Z6777 u68 68),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3615,(R Z7490 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z650,(R (R (R Z5359 u53 53) u90 90) u117 117),Z650,Z650⟩,⟨(R u65 Z1703 65),Z6142,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,Z6886,Z2662,Z2662⟩,⟨Z3864,Z7678,Z3864,Z3864⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5490 u53 53) u91 91) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,Z6404,Z1855,Z1855⟩,⟨(R u57 Z3021 57),Z7070,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4319 u91 91),Z7803,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4400 u50 50),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R (R Z5553 u50 50) u107 107),Z897,Z897⟩,⟨(R Z1922 u117 117),Z6468,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3115,(R Z7135 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z291,Z4702,Z291,Z291⟩,⟨(R u71 Z1171 71),(R (R Z5741 u38 38) u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6698,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3427,Z7325,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5236 u22 22) u38 38),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u63 Z1572 63),(R (R Z5990 u28 28) u68 68),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2504 u111 111),(R (R Z6819 u28 28) u68 68),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3668,Z7557,Z3668,Z3668⟩⟩,⟨⟨Z695,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),Z695,Z695⟩,⟨Z1770,Z6216,Z1770,Z1770⟩,⟨(R (R Z2718 u84 84) u120 120),Z6915,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4087 u107 107),(R Z7723 u24 24),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4500 u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5626 u50 50),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1977,(R Z6516 u24 24),Z1977,Z1977⟩,⟨(R u126 Z3205 126),Z7179,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4959 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z6733 u68 68),Z2259,Z2259⟩,⟨Z3475,(R Z7400 u24 24),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1640,(R Z6028 u68 68),Z1640,Z1640⟩,⟨(R Z2607 u118 118),(R (R Z6843 u28 28) u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3737,(R Z7590 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5434 u91 91) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,Z6296,Z1820,Z1820⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z6965,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,⟨(R (R Z4216 u22 22) u106 106),(R Z7746 u28 28),(R (R Z4216 u22 22) u106 106),(R (R Z4216 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4590 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z5670 u106 106),Z1054,Z1054⟩,⟨(R u71 Z2022 71),(R Z6568 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R (R Z7238 u24 24) u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z338 7),(R Z5010 u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5817 u50 50),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2339,(R (R Z6754 u28 28) u68 68),Z2339,Z2339⟩,⟨Z3574,(R Z7448 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z620,(R (R Z5314 u90 90) u91 91),Z620,Z620⟩,⟨(R u1 Z1666 1),Z6086,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,(R Z6867 u68 68),Z2645,Z2645⟩,⟨Z3827,Z7614,Z3827,Z3827⟩⟩,⟨⟨Z788,(R (R (R Z5467 u50 50) u91 91) u106 106),Z788,Z788⟩,⟨Z1836,Z6348,Z1836,Z1836⟩,⟨(R u121 Z2958 121),Z7037,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4266 u90 90),Z7771,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4635 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2078,Z6628,Z2078,Z2078⟩,⟨Z3376,Z7268,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1497,(R (R Z5864 u53 53) u117 117),Z1497,Z1497⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z6785 u68 68),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3619,(R Z7513 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z654,(R (R (R Z5373 u90 90) u106 106) u107 107),Z654,Z654⟩,⟨(R Z1734 u38 38),Z6168,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2666,(R Z6890 u24 24),Z2666,Z2666⟩,⟨Z3880,(R (R Z7692 u24 24) u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5504 u53 53) u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1865,(R Z6412 u28 28),Z1865,Z1865⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7080,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4340 u91 91),Z7811,(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4430 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R Z5568 u53 53) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,Z6492,Z1954,Z1954⟩,⟨Z3119,Z7148,Z3119,Z3119⟩⟩,⟨⟨Z295,(R (R Z4922 u22 22) u91 91),Z295,Z295⟩,⟨Z1210,(R (R (R Z5755 u50 50) u106 106) u107 107),Z1210,Z1210⟩,⟨(R u47 Z2207 47),(R Z6714 u68 68),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3443,(R Z7344 u24 24),Z3443,Z3443⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5243 u22 22) u53 53) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5998 u68 68),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 Z2521 57),(R (R (R Z6829 u24 24) u28 28) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3691,Z7572,Z3691,Z3691⟩⟩,⟨⟨Z701,(R (R Z5420 u38 38) u91 91),Z701,Z701⟩,⟨Z1790,Z6236,Z1790,Z1790⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6925,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨(R (R Z4107 u53 53) u117 117),(R Z7729 u24 24),(R (R Z4107 u53 53) u117 117),(R (R Z4107 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4530 u38 38) u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u91 91),(R (R Z5634 u53 53) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1987 7),(R Z6528 u24 24),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7194,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4966,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1296,(R (R Z5790 u50 50) u107 107),Z1296,Z1296⟩,⟨(R Z2268 u12 12),(R (R Z6738 u28 28) u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3503,(R Z7413 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5287 u22 22),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1649,Z6044,Z1649,Z1649⟩,⟨Z2613,(R Z6848 u68 68),Z2613,Z2613⟩,⟨Z3754,(R Z7595 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z736 71),(R Z5438 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1824,(R Z6308 u24 24),Z1824,Z1824⟩,⟨(R u57 Z2946 57),(R Z6985 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4223 u22 22),(R Z7750 u28 28),(R Z4223 u22 22),(R Z4223 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4595 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R (R (R Z5676 u53 53) u107 107) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 Z2038 56),Z6576,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3331,(R Z7244 u24 24),Z3331,Z3331⟩⟩,⟨⟨(R Z360 u24 24),(R Z5024 u107 107),(R Z360 u24 24),(R Z360 u24 24)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5824 u50 50) u53 53) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2346,(R Z6759 u68 68),Z2346,Z2346⟩,⟨Z3593,Z7459,Z3593,Z3593⟩⟩,⟨⟨Z629,(R (R Z5322 u90 90) u91 91),Z629,Z629⟩,⟨(R u1 Z1675 1),Z6112,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2649,(R Z6872 u68 68),Z2649,Z2649⟩,⟨Z3835,Z7626,Z3835,Z3835⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5474 u91 91) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1843,(R Z6364 u28 28),Z1843,Z1843⟩,⟨(R u121 Z2962 121),Z7046,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4294 u90 90),Z7780,(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4654,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5719 u38 38) u50 50) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u120 120),Z6638,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3384,Z7278,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5208 u22 22) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1536 126),(R Z5960 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u47 Z2461 47),(R (R Z6795 u24 24) u68 68),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3642,(R Z7518 u24 24),Z3642,Z3642⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5382 u90 90) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1750,Z6184,Z1750,Z1750⟩,⟨(R u56 Z2683 56),Z6894,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3899,(R Z7698 u24 24),Z3899,Z3899⟩⟩,⟨⟨(R u65 Z843 65),(R Z5512 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1869 u68 68),Z6424,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩,⟨(R Z4350 u91 91),Z7825,(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4372,Z7836,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z5517 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6436,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3102,(R Z7120 u24 24),Z3102,Z3102⟩⟩,⟨⟨(R Z269 u38 38),(R Z4674 u50 50),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1149 7),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6666,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3395,Z7295,Z3395,Z3395⟩⟩,⟨⟨Z440,(R (R Z5214 u22 22) u91 91),Z440,Z440⟩,⟨Z1553,(R Z5972 u68 68),Z1553,Z1553⟩,⟨Z2495,(R (R Z6808 u28 28) u68 68),Z2495,Z2495⟩,⟨Z3651,(R Z7527 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z684,(R Z5390 u90 90),Z684,Z684⟩,⟨(R Z1760 u106 106),(R Z6196 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2695,Z6900,Z2695,Z2695⟩,⟨(R Z4056 u22 22),(R Z7707 u24 24),(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z918 20),(R (R Z5594 u53 53) u117 117),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1965,(R Z6502 u24 24),Z1965,Z1965⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7161,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4931 u22 22) u50 50),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1232 u120 120),(R Z5763 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2245,(R (R Z6720 u24 24) u68 68),Z2245,Z2245⟩,⟨Z3454,Z7370,Z3454,Z3454⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5263 u22 22) u38 38),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6008 u68 68),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z6834 u24 24) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R Z7581 u24 24),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5425 u50 50) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1813 u107 107),(R Z6254 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6946,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4192 u22 22) u90 90),(R Z7737 u28 28),(R (R Z4192 u22 22) u90 90),(R (R Z4192 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4554 u106 106) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z5658 u38 38),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u7 Z1996 7),(R Z6538 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7205 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4986,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,(R Z5797 u107 107),Z1355,Z1355⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6743 u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3524,(R (R Z7434 u24 24) u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5296 u22 22),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1654,(R Z6060 u24 24),Z1654,Z1654⟩,⟨Z2634,(R Z6857 u68 68),Z2634,Z2634⟩,⟨Z3763,Z7601,Z3763,Z3763⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5455 u38 38) u91 91) u107 107),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1829,Z6322,Z1829,Z1829⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4229 u22 22) u50 50),(R Z7759 u28 28),(R (R Z4229 u22 22) u50 50),(R (R Z4229 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4607 u53 53) u107 107) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5689 u53 53) u117 117),Z1108,Z1108⟩,⟨Z2058,Z6588,Z2058,Z2058⟩,⟨Z3352,(R Z7252 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z369 71),Z5034,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1476,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1476,Z1476⟩,⟨(R u126 Z2388 126),(R Z6772 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3611,Z7470,Z3611,Z3611⟩⟩,⟨⟨Z646,(R Z5347 u90 90),Z646,Z646⟩,⟨(R u65 Z1698 65),(R Z6130 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6880 u68 68),Z2659,Z2659⟩,⟨Z3861,Z7662,Z3861,Z3861⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5484 u53 53) u91 91) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1849,Z6386,Z1849,Z1849⟩,⟨Z3018,Z7061,Z3018,Z3018⟩,⟨(R Z4307 u90 90),Z7798,(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4390,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5545 u50 50) u106 106),Z864,Z864⟩,⟨Z1919,(R Z6456 u28 28),Z1919,Z1919⟩,⟨Z3106,(R Z7126 u24 24),Z3106,Z3106⟩⟩,⟨⟨Z287,(R Z4688 u50 50),Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6682,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3422,Z7320,Z3422,Z3422⟩⟩,⟨⟨Z460,(R Z5222 u22 22),Z460,Z460⟩,⟨Z1564,(R Z5984 u68 68),Z1564,Z1564⟩,⟨(R Z2501 u111 111),(R Z6814 u68 68),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3663,Z7541,Z3663,Z3663⟩⟩,⟨⟨Z689,(R Z5395 u90 90),Z689,Z689⟩,⟨(R Z1764 u106 106),Z6208,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6907 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨(R Z4079 u38 38),(R Z7714 u24 24),(R Z4079 u38 38),(R Z4079 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4490 u50 50),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,(R (R (R Z5613 u53 53) u106 106) u117 117),Z928,Z928⟩,⟨(R Z1974 u118 118),(R Z6510 u24 24),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3200 126),Z7173,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4953 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5770 u53 53) u106 106) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,(R Z6725 u68 68),Z2253,Z2253⟩,⟨Z3470,Z7379,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5270 u22 22) u106 106),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1634,(R Z6016 u68 68),Z1634,Z1634⟩,⟨Z2590,(R (R Z6840 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3727,(R Z7587 u24 24),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z716 7),(R Z5431 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),Z6268,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6961 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨(R Z4200 u22 22),(R Z7742 u28 28),(R Z4200 u22 22),(R Z4200 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4575 u53 53) u106 106) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5666 u50 50) u106 106),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u71 Z2013 71),(R Z6550 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3320,Z7218,Z3320,Z3320⟩⟩,⟨⟨Z334,(R (R Z5006 u38 38) u50 50),Z334,Z334⟩,⟨(R Z1364 u28 28),(R (R Z5805 u50 50) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6748 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,(R Z7442 u24 24),Z3569,Z3569⟩⟩,⟨⟨Z609,(R (R (R Z5303 u22 22) u53 53) u117 117),Z609,Z609⟩,⟨Z1658,Z6074,Z1658,Z1658⟩,⟨Z2642,(R Z6863 u68 68),Z2642,Z2642⟩,⟨Z3787,Z7608,Z3787,Z3787⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5459 u38 38) u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1833,Z6332,Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z7011,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4256 u90 90) u91 91),(R Z7765 u28 28),(R (R Z4256 u90 90) u91 91),(R (R Z4256 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4616 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1119,(R (R Z5698 u53 53) u117 117),Z1119,Z1119⟩,⟨Z2071,Z6610,Z2071,Z2071⟩,⟨Z3372,Z7261,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1490,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1490,Z1490⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z6780 u68 68),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3616,(R Z7491 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z651,(R (R Z5365 u38 38) u90 90),Z651,Z651⟩,⟨(R u65 Z1704 65),Z6150,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,Z6887,Z2663,Z2663⟩,⟨Z3866,(R (R Z7688 u24 24) u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5494 u50 50) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1856,(R Z6406 u24 24),Z1856,Z1856⟩,⟨(R u57 Z3022 57),Z7073,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4322 u91 91),Z7806,(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4407 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R (R (R Z5555 u53 53) u107 107) u117 117),Z909,Z909⟩,⟨(R Z1923 u117 117),Z6472,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3116,Z7143,Z3116,Z3116⟩⟩,⟨⟨Z292,Z4704,Z292,Z292⟩,⟨(R u71 Z1172 71),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u47 Z2194 47),Z6700,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3428,Z7326,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z477 76),(R Z5239 u22 22),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1574,(R (R Z5992 u28 28) u68 68),Z1574,Z1574⟩,⟨(R Z2505 u111 111),(R Z6821 u68 68),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3670,Z7559,Z3670,Z3670⟩⟩,⟨⟨Z696,(R (R (R Z5408 u53 53) u90 90) u117 117),Z696,Z696⟩,⟨Z1773,Z6218,Z1773,Z1773⟩,⟨Z2825,Z6919,Z2825,Z2825⟩,⟨Z4094,(R Z7725 u24 24),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z5627,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R Z6518 u24 24),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3206 126),Z7183,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4960 u50 50) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5777 u50 50) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u12 12),(R Z6734 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3498,Z7404,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5275 u22 22) u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1641,Z6030,Z1641,Z1641⟩,⟨(R Z2608 u118 118),(R (R Z6844 u28 28) u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3741,(R Z7591 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5435 u91 91),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1821,Z6300,Z1821,Z1821⟩,⟨(R u57 Z2940 57),Z6966,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4218 u22 22) u107 107),(R Z7747 u28 28),(R (R Z4218 u22 22) u107 107),(R (R Z4218 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4591 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R Z5672 u107 107),Z1070,Z1070⟩,⟨Z2030,Z6570,Z2030,Z2030⟩,⟨Z3325,(R Z7240 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,Z5818,Z1447,Z1447⟩,⟨(R Z2342 u111 111),(R Z6756 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3575,(R Z7451 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z621,(R (R (R Z5317 u90 90) u91 91) u106 106),Z621,Z621⟩,⟨(R u1 Z1669 1),Z6094,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2646,(R Z6868 u68 68),Z2646,Z2646⟩,⟨Z3829,Z7616,Z3829,Z3829⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5468 u91 91) u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1837,(R Z6358 u24 24),Z1837,Z1837⟩,⟨(R u121 Z2959 121),Z7038,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4274 u90 90) u106 106),Z7772,(R (R Z4274 u90 90) u106 106),(R (R Z4274 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4636 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5715 u38 38) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2079 u120 120),Z6632,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3378,Z7270,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1498,(R Z5954 u68 68),Z1498,Z1498⟩,⟨(R u47 Z2423 47),(R Z6786 u68 68),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3620,(R Z7514 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z657,(R (R (R Z5376 u50 50) u90 90) u106 106),Z657,Z657⟩,⟨(R (R Z1735 u38 38) u50 50),Z6172,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 Z2671 56),(R Z6891 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3881,(R (R Z7693 u24 24) u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u1 Z825 1),Z5509,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1866 u68 68),Z6416,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z3033 57),(R Z7084 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4342 u91 91),Z7813,(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4434 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5573 u50 50) u53 53) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1955,(R (R Z6494 u24 24) u28 28),Z1955,Z1955⟩,⟨Z3120,Z7152,Z3120,Z3120⟩⟩,⟨⟨Z296,(R Z4924 u22 22),Z296,Z296⟩,⟨Z1222,(R (R Z5756 u106 106) u107 107),Z1222,Z1222⟩,⟨Z2213,(R Z6715 u68 68),Z2213,Z2213⟩,⟨Z3445,(R Z7346 u24 24),Z3445,Z3445⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5248 u22 22) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1603 u127 127),(R Z6000 u68 68),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2522 57),(R (R Z6830 u24 24) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3696,Z7573,Z3696,Z3696⟩⟩,⟨⟨Z702,(R (R Z5421 u91 91) u106 106),Z702,Z702⟩,⟨Z1791,Z6240,Z1791,Z1791⟩,⟨(R u63 Z2842 63),Z6934,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R (R Z4108 u53 53) u117 117),(R Z7732 u24 24),(R (R Z4108 u53 53) u117 117),(R (R Z4108 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z5638 u50 50),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),(R Z6530 u24 24),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7195,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4971,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5791 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2285,(R Z6739 u68 68),Z2285,Z2285⟩,⟨Z3505,Z7415,Z3505,Z3505⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1650,Z6048,Z1650,Z1650⟩,⟨Z2619,(R Z6849 u68 68),Z2619,Z2619⟩,⟨Z3756,(R Z7596 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5439 u53 53) u91 91) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R Z6310 u28 28),Z1825,Z1825⟩,⟨(R u57 Z2947 57),(R Z6988 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4224 u22 22),(R Z7752 u28 28),(R Z4224 u22 22),(R Z4224 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4598 u50 50) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5678 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 Z2047 56),Z6580,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3333,(R Z7247 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z362 71),(R Z5027 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5826 u50 50),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2347 u111 111),(R Z6760 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3595,Z7461,Z3595,Z3595⟩⟩,⟨⟨Z631,(R (R (R (R Z5323 u53 53) u90 90) u91 91) u117 117),Z631,Z631⟩,⟨(R u65 Z1689 65),Z6120,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z6874 u68 68),Z2651,Z2651⟩,⟨Z3854,Z7629,Z3854,Z3854⟩⟩,⟨⟨Z798,(R (R (R Z5475 u50 50) u91 91) u107 107),Z798,Z798⟩,⟨Z1844,Z6368,Z1844,Z1844⟩,⟨(R u121 Z2963 121),Z7048,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4296 u90 90),Z7787,(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4656,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5720 u38 38) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z6646,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,Z7283,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5209 u22 22) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R Z5962 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u47 Z2463 47),(R (R Z6796 u28 28) u68 68),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3644,(R Z7520 u24 24),Z3644,Z3644⟩⟩,⟨⟨Z679,(R (R Z5383 u90 90) u107 107),Z679,Z679⟩,⟨Z1751,Z6188,Z1751,Z1751⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6895,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨(R Z3931 u38 38),(R Z7699 u24 24),(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩,⟨⟨(R u65 Z845 65),Z5513,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u68 68),Z6428,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7100,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R Z4352 u91 91),Z7828,(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4379 u38 38),Z7844,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5519,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u53 53),Z6448,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3103,(R Z7121 u24 24),Z3103,Z3103⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4676 u50 50),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u71 Z1158 71),(R Z5730 u38 38),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6672,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3412,Z7298,Z3412,Z3412⟩⟩,⟨⟨Z446,(R (R Z5215 u22 22) u91 91),Z446,Z446⟩,⟨Z1554,(R Z5976 u68 68),Z1554,Z1554⟩,⟨Z2497,(R Z6810 u68 68),Z2497,Z2497⟩,⟨Z3654,(R Z7529 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z685,(R (R Z5391 u50 50) u90 90),Z685,Z685⟩,⟨Z1761,Z6200,Z1761,Z1761⟩,⟨Z2700,Z6901,Z2700,Z2700⟩,⟨Z4068,(R Z7708 u24 24),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4474 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z919 20),(R Z5601 u38 38),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1968,(R Z6504 u24 24),Z1968,Z1968⟩,⟨(R u126 Z3195 126),Z7163,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5764 u53 53) u106 106) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2247,(R (R Z6721 u28 28) u68 68),Z2247,Z2247⟩,⟨Z3456,Z7372,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6010 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z6835 u24 24) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,(R Z7583 u24 24),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z710 7),(R Z5426 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1814,(R Z6256 u28 28),Z1814,Z1814⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6948 u24 24),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R Z4195 u22 22) u91 91),(R Z7739 u28 28),(R (R Z4195 u22 22) u91 91),(R (R Z4195 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4555 u106 106) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1023,Z1023⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6542 u28 28),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3317,Z7210,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4987 u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1358,Z1358⟩,⟨Z2295,(R Z6744 u68 68),Z2295,Z2295⟩,⟨Z3563,(R Z7436 u24 24),Z3563,Z3563⟩⟩,⟨⟨Z599,(R (R Z5298 u22 22) u50 50),Z599,Z599⟩,⟨Z1655,(R Z6062 u28 28),Z1655,Z1655⟩,⟨Z2635,(R Z6858 u68 68),Z2635,Z2635⟩,⟨Z3773,Z7603,Z3773,Z3773⟩⟩,⟨⟨Z758,(R (R Z5456 u38 38) u91 91),Z758,Z758⟩,⟨Z1830,Z6324,Z1830,Z1830⟩,⟨(R u121 Z2952 121),(R Z6997 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4231 u22 22) u50 50),(R Z7761 u28 28),(R (R Z4231 u22 22) u50 50),(R (R Z4231 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4608 u53 53) u107 107) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,Z5691,Z1113,Z1113⟩,⟨Z2061,Z6596,Z2061,Z2061⟩,⟨Z3353,(R Z7255 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z370 71),(R Z5036 u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1481,(R Z5841 u50 50),Z1481,Z1481⟩,⟨(R u126 Z2390 126),(R Z6773 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,Z7472,Z3613,Z3613⟩⟩,⟨⟨Z647,(R (R (R Z5348 u53 53) u90 90) u117 117),Z647,Z647⟩,⟨(R u65 Z1700 65),(R Z6132 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6884,Z2660,Z2660⟩,⟨Z3862,Z7663,Z3862,Z3862⟩⟩,⟨⟨Z808,(R Z5486 u91 91),Z808,Z808⟩,⟨Z1850,Z6394,Z1850,Z1850⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7063,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4316 u91 91),Z7799,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4392,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z866 20),(R (R (R Z5547 u53 53) u106 106) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1920 u117 117),Z6460,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3107,(R Z7130 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z288,(R (R Z4695 u53 53) u117 117),Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R Z5738 u38 38) u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6688,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3424,(R Z7322 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5231 u22 22) u53 53) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1565,(R (R Z5986 u24 24) u68 68),Z1565,Z1565⟩,⟨(R Z2502 u111 111),(R Z6817 u68 68),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3665,Z7547,Z3665,Z3665⟩⟩,⟨⟨Z692,(R (R (R Z5399 u53 53) u90 90) u117 117),Z692,Z692⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨(R Z2716 u84 84),Z6910,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z4082 u106 106),(R Z7716 u24 24),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4494,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5617 u107 107),Z943,Z943⟩,⟨(R Z1975 u118 118),(R Z6512 u24 24),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3202 126),Z7175,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4957 u91 91) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5772 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R Z6726 u68 68),Z2254,Z2254⟩,⟨Z3471,Z7388,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5271 u22 22) u50 50) u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1637,(R Z6022 u68 68),Z1637,Z1637⟩,⟨Z2596,(R (R Z6841 u28 28) u68 68),Z2596,Z2596⟩,⟨Z3729,(R Z7588 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5432 u38 38) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z6272,Z1818,Z1818⟩,⟨(R u56 Z2884 56),Z6963,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R (R Z4214 u22 22) u106 106),(R Z7743 u28 28),(R (R Z4214 u22 22) u106 106),(R (R Z4214 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4582 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),(R Z5667 u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2016 71),(R Z6554 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,Z7220,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z335 7),(R Z5007 u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5807 u53 53) u107 107) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2328,(R Z6749 u68 68),Z2328,Z2328⟩,⟨Z3570,(R Z7445 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z615,(R (R (R Z5308 u22 22) u53 53) u117 117),Z615,Z615⟩,⟨Z1659,Z6076,Z1659,Z1659⟩,⟨Z2643,(R Z6864 u68 68),Z2643,Z2643⟩,⟨Z3789,Z7610,Z3789,Z3789⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z5460 u38 38) u53 53) u91 91) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1834,Z6334,Z1834,Z1834⟩,⟨(R u121 Z2956 121),Z7017,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4260 u90 90),(R Z7768 u28 28),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨Z194,Z4622,Z194,Z194⟩,⟨(R Z1124 u118 118),(R (R Z5703 u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2074,Z6614,Z2074,Z2074⟩,⟨Z3373,Z7265,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5047 u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,(R Z5855 u50 50),Z1495,Z1495⟩,⟨(R u63 (R u47 Z2407 47) 63),(R (R Z6782 u24 24) u68 68),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3617,Z7496,Z3617,Z3617⟩⟩,⟨⟨Z652,(R (R (R Z5367 u38 38) u50 50) u90 90),Z652,Z652⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨Z2664,Z6888,Z2664,Z2664⟩,⟨Z3868,(R (R Z7689 u24 24) u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R (R Z5495 u50 50) u53 53) u91 91) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1858,(R Z6408 u24 24),Z1858,Z1858⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7075,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R Z4330 u91 91) u106 106),Z7808,(R (R Z4330 u91 91) u106 106),(R (R Z4330 u91 91) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4408 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5559,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,Z6476,Z1951,Z1951⟩,⟨Z3117,Z7145,Z3117,Z3117⟩⟩,⟨⟨Z293,(R (R Z4715 u53 53) u117 117),Z293,Z293⟩,⟨(R u71 Z1174 71),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u47 Z2196 47),Z6710,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3430,Z7327,Z3430,Z3430⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5240 u22 22),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1600 u91 91),(R Z5994 u68 68),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2506,(R Z6822 u68 68),Z2506,Z2506⟩,⟨Z3689,(R Z7568 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z699,(R (R (R Z5413 u53 53) u90 90) u117 117),Z699,Z699⟩,⟨Z1787,Z6226,Z1787,Z1787⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6920,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨(R Z4100 u50 50),(R Z7726 u24 24),(R Z4100 u50 50),(R Z4100 u50 50)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4519 u38 38) u107 107),Z35,Z35⟩,⟨(R (R Z967 u84 84) u91 91),Z5630,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),(R Z6520 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3209 126),(R Z7191 u24 24),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4961 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5779 u53 53) u106 106) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u12 12),(R Z6735 u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3500,Z7406,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1643,Z6032,Z1643,Z1643⟩,⟨(R Z2611 u118 118),(R (R Z6846 u28 28) u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3750,(R Z7592 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z5436 u91 91),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1822,Z6304,Z1822,Z1822⟩,⟨(R u57 Z2941 57),Z6969,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4219 u22 22) u107 107),(R Z7748 u28 28),(R (R Z4219 u22 22) u107 107),(R (R Z4219 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4592 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1072 u117 117),(R Z5673 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2035,Z6572,Z2035,Z2035⟩,⟨Z3326,(R Z7241 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z341 7),(R Z5022 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R (R Z5819 u53 53) u117 117),Z1461,Z1461⟩,⟨(R Z2344 u111 111),(R Z6757 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3589,Z7454,Z3589,Z3589⟩⟩,⟨⟨Z625,(R (R Z5319 u90 90) u91 91),Z625,Z625⟩,⟨(R u1 Z1672 1),Z6100,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,(R Z6869 u68 68),Z2647,Z2647⟩,⟨Z3830,Z7623,Z3830,Z3830⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R (R Z5469 u53 53) u91 91) u106 106) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1838,(R Z6360 u24 24),Z1838,Z1838⟩,⟨(R u121 Z2960 121),(R Z7042 u24 24),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4278 u90 90) u107 107),Z7777,(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4643,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5717 u38 38) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2080 u120 120),Z6634,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3380,Z7273,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1530 126),(R Z5956 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,(R Z6788 u68 68),Z2454,Z2454⟩,⟨Z3633,(R Z7515 u24 24),Z3633,Z3633⟩⟩,⟨⟨Z663,(R (R Z5377 u90 90) u106 106),Z663,Z663⟩,⟨Z1741,Z6176,Z1741,Z1741⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6892,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3883,(R (R Z7695 u24 24) u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u1 Z827 1),(R Z5510 u38 38),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1867 u68 68),Z6418,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u121 Z3046 121),Z7088,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4346 u50 50) u91 91),Z7814,(R (R Z4346 u50 50) u91 91),(R (R Z4346 u50 50) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4440,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R (R Z5577 u53 53) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,(R (R Z6496 u24 24) u28 28),Z1957,Z1957⟩,⟨Z3121,Z7153,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4928 u22 22) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,(R Z6716 u68 68),Z2242,Z2242⟩,⟨Z3446,(R Z7354 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z518 u12 12),(R Z5251 u22 22),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6002 u68 68),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2530 u50 50) u53 53),(R (R Z6831 u24 24) u68 68),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3708,Z7576,Z3708,Z3708⟩⟩,⟨⟨Z703,(R (R Z5422 u91 91) u107 107),Z703,Z703⟩,⟨Z1792,Z6244,Z1792,Z1792⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6936 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4114,(R Z7733 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4540 u38 38) u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z974 20),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6532 u24 24),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u126 Z3302 126),Z7197,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4973 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5792 u53 53) u107 107) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),(R Z6740 u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3512,Z7416,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z595 76),(R Z5290 u22 22),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1651,Z6052,Z1651,Z1651⟩,⟨Z2620,(R Z6851 u68 68),Z2620,Z2620⟩,⟨Z3757,Z7598,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z742 71),(R Z5441 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1826,(R Z6312 u28 28),Z1826,Z1826⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6990 u24 24),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4226 u22 22),(R Z7753 u28 28),(R Z4226 u22 22),(R Z4226 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z5680,Z1103,Z1103⟩,⟨(R u56 Z2049 56),Z6582,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3335,(R Z7248 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z363 71),(R Z5030 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5828 u53 53) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z6764 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3596,Z7463,Z3596,Z3596⟩⟩,⟨⟨Z632,(R Z5332 u90 90),Z632,Z632⟩,⟨(R u65 Z1692 65),Z6124,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z6876 u68 68),Z2655,Z2655⟩,⟨Z3858,Z7632,Z3858,Z3858⟩⟩,⟨⟨Z799,(R (R (R (R Z5477 u53 53) u91 91) u107 107) u117 117),Z799,Z799⟩,⟨Z1845,Z6370,Z1845,Z1845⟩,⟨(R u121 Z2964 121),Z7055,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4298 u53 53) u90 90) u117 117),Z7789,(R (R (R Z4298 u53 53) u90 90) u117 117),(R (R (R Z4298 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4658 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6652,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7285,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5210 u22 22) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),(R Z5964 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2472,(R Z6799 u68 68),Z2472,Z2472⟩,⟨Z3645,(R Z7522 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z680,(R (R (R Z5384 u50 50) u90 90) u107 107),Z680,Z680⟩,⟨Z1754,(R Z6190 u24 24),Z1754,Z1754⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6896,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨(R Z3939 u107 107),(R Z7701 u24 24),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u65 Z847 65),Z5514,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6430,Z1871,Z1871⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7102,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R (R (R Z4355 u53 53) u91 91) u117 117),Z7829,(R (R (R Z4355 u53 53) u91 91) u117 117),(R (R (R Z4355 u53 53) u91 91) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4387 u107 107),Z7845,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5524,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z6450 u24 24),Z1899,Z1899⟩,⟨Z3104,(R Z7123 u24 24),Z3104,Z3104⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4679 u50 50) u53 53) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u71 Z1161 71),(R (R Z5732 u38 38) u50 50),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6674,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3413,Z7300,Z3413,Z3413⟩⟩,⟨⟨Z450,(R (R (R Z5216 u22 22) u50 50) u91 91),Z450,Z450⟩,⟨(R u63 Z1557 63),(R Z5978 u68 68),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2498,(R Z6811 u68 68),Z2498,Z2498⟩,⟨Z3656,(R Z7530 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z686,(R Z5392 u90 90),Z686,Z686⟩,⟨(R Z1762 u106 106),Z6202,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2706,Z6902,Z2706,Z2706⟩,⟨Z4074,(R Z7712 u24 24),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4478 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z922 20),(R (R Z5602 u38 38) u50 50),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1971 u118 118),(R Z6506 u24 24),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3198 126),Z7165,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4935 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5766 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2248,(R Z6723 u68 68),Z2248,Z2248⟩,⟨Z3458,Z7375,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z6012 u68 68),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z6837 u24 24) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R Z7584 u24 24),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5427 u53 53) u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1815 u107 107),Z6260,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6952,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4196 u22 22) u91 91),(R Z7740 u28 28),(R (R Z4196 u22 22) u91 91),(R (R Z4196 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4562 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u22 22),(R (R Z5663 u106 106) u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2007 71),(R Z6544 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3318,(R Z7216 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z332 71),Z4997,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,(R Z5800 u107 107),Z1361,Z1361⟩,⟨(R u47 Z2306 47),(R Z6746 u68 68),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3564,(R Z7437 u24 24),Z3564,Z3564⟩⟩,⟨⟨Z605,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z605,Z605⟩,⟨Z1656,(R Z6064 u28 28),Z1656,Z1656⟩,⟨Z2638,(R Z6859 u68 68),Z2638,Z2638⟩,⟨Z3784,Z7605,Z3784,Z3784⟩⟩,⟨⟨Z774,(R (R Z5457 u38 38) u91 91),Z774,Z774⟩,⟨Z1831,Z6328,Z1831,Z1831⟩,⟨(R u121 Z2953 121),(R Z7000 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7762 u28 28),(R (R (R Z4240 u22 22) u53 53) u117 117),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4614 u107 107),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1114,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1114,Z1114⟩,⟨Z2067,Z6600,Z2067,Z2067⟩,⟨Z3355,(R Z7256 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z387,Z5037,Z387,Z387⟩,⟨Z1484,(R (R Z5843 u53 53) u117 117),Z1484,Z1484⟩,⟨(R u126 Z2394 126),(R Z6774 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3614,Z7481,Z3614,Z3614⟩⟩,⟨⟨Z649,(R Z5358 u90 90),Z649,Z649⟩,⟨(R u65 Z1701 65),Z6138,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,Z6885,Z2661,Z2661⟩,⟨Z3863,Z7668,Z3863,Z3863⟩⟩,⟨⟨Z811,(R (R Z5488 u50 50) u91 91),Z811,Z811⟩,⟨Z1852,Z6400,Z1852,Z1852⟩,⟨(R u57 Z3020 57),Z7066,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4318 u91 91),Z7801,(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4396,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z878 20),(R Z5551 u107 107),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1921 u117 117),Z6464,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3114,(R Z7132 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z290,(R (R Z4696 u53 53) u117 117),Z290,Z290⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6694,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3425,Z7323,Z3425,Z3425⟩⟩,⟨⟨(R Z462 u12 12),(R Z5235 u22 22),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u63 Z1566 63),(R (R Z5988 u24 24) u68 68),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2503 u111 111),(R (R Z6818 u24 24) u68 68),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3666,Z7548,Z3666,Z3666⟩⟩,⟨⟨Z693,(R (R Z5403 u50 50) u90 90),Z693,Z693⟩,⟨Z1767,Z6214,Z1767,Z1767⟩,⟨(R (R Z2717 u84 84) u120 120),Z6912,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4086 u107 107),(R Z7717 u24 24),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,(R (R (R Z5621 u53 53) u107 107) u117 117),Z956,Z956⟩,⟨(R Z1976 u118 118),(R Z6514 u24 24),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3203 126),(R Z7178 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4958 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R (R Z5774 u50 50) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2256,(R Z6731 u68 68),Z2256,Z2256⟩,⟨Z3472,Z7390,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5272 u22 22) u106 106),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1638,(R Z6024 u68 68),Z1638,Z1638⟩,⟨Z2602,(R (R Z6842 u28 28) u68 68),Z2602,Z2602⟩,⟨Z3735,(R Z7589 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5433 u91 91) u106 106),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1819,Z6292,Z1819,Z1819⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6964,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨(R (R Z4215 u22 22) u106 106),(R Z7744 u28 28),(R (R Z4215 u22 22) u106 106),(R (R Z4215 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4583 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R (R (R Z5668 u53 53) u106 106) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2019 71),(R Z6562 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z7222,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1439 76),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,(R (R Z6753 u24 24) u68 68),Z2330,Z2330⟩,⟨Z3572,(R Z7446 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z618,(R (R Z5313 u90 90) u91 91),Z618,Z618⟩,⟨(R u1 Z1663 1),Z6084,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R Z6865 u68 68),Z2644,Z2644⟩,⟨Z3823,Z7613,Z3823,Z3823⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1835,Z6342,Z1835,Z1835⟩,⟨(R u121 Z2957 121),Z7029,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4262 u90 90),Z7769,(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4623,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5712 u38 38) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2077 u120 120),Z6622,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3375,Z7267,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5052 u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1496,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1496,Z1496⟩,⟨(R u63 (R u47 Z2409 47) 63),(R (R Z6783 u28 28) u68 68),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3618,(R (R Z7512 u24 24) u28 28),Z3618,Z3618⟩⟩,⟨⟨Z653,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z653,Z653⟩,⟨Z1714,Z6164,Z1714,Z1714⟩,⟨Z2665,Z6889,Z2665,Z2665⟩,⟨Z3875,(R (R Z7690 u24 24) u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5499 u53 53) u91 91) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1861,(R Z6410 u28 28),Z1861,Z1861⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7077,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4334 u91 91) u107 107),Z7810,(R (R Z4334 u91 91) u107 107),(R (R Z4334 u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4422,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5562 u53 53) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1952,Z6486,Z1952,Z1952⟩,⟨Z3118,Z7147,Z3118,Z3118⟩⟩,⟨⟨Z294,(R (R Z4716 u53 53) u117 117),Z294,Z294⟩,⟨(R u71 Z1175 71),(R (R Z5754 u106 106) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,(R Z6713 u68 68),Z2198,Z2198⟩,⟨Z3441,Z7330,Z3441,Z3441⟩⟩,⟨⟨Z493,(R (R Z5241 u22 22) u50 50),Z493,Z493⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5996 u68 68),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2507,(R Z6825 u68 68),Z2507,Z2507⟩,⟨Z3690,Z7569,Z3690,Z3690⟩⟩,⟨⟨Z700,(R Z5419 u91 91),Z700,Z700⟩,⟨Z1788,Z6232,Z1788,Z1788⟩,⟨(R u56 Z2832 56),Z6923,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z4102,(R Z7728 u24 24),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4527 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5632 u50 50),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z6526 u24 24),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7193,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4962 u53 53) u91 91) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5784 u53 53) u106 106) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2267 u12 12),(R (R Z6737 u24 24) u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3501,(R Z7412 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5286 u22 22) u50 50),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1646,Z6040,Z1646,Z1646⟩,⟨(R Z2612 u118 118),(R (R Z6847 u28 28) u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3752,(R Z7593 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5437 u50 50) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,(R Z6306 u24 24),Z1823,Z1823⟩,⟨(R u57 Z2945 57),(R Z6984 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4220 u22 22) u107 107),(R Z7749 u28 28),(R (R Z4220 u22 22) u107 107),(R (R Z4220 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨Z88,(R Z4594 u107 107),Z88,Z88⟩,⟨(R Z1073 u117 117),(R (R Z5674 u50 50) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 Z2036 56),Z6574,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3328,(R Z7243 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5023 u50 50) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,Z5821,Z1464,Z1464⟩,⟨(R Z2345 u111 111),(R Z6758 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3591,Z7456,Z3591,Z3591⟩⟩,⟨⟨Z628,(R (R (R Z5321 u50 50) u90 90) u91 91),Z628,Z628⟩,⟨(R u1 Z1674 1),Z6108,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2648,(R Z6870 u68 68),Z2648,Z2648⟩,⟨Z3833,Z7625,Z3833,Z3833⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5473 u91 91) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1839,(R Z6362 u28 28),Z1839,Z1839⟩,⟨(R u121 Z2961 121),Z7045,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4279 u90 90) u107 107),Z7778,(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4644,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R Z5718 u38 38) u107 107),Z1129,Z1129⟩,⟨(R Z2081 u120 120),Z6636,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3382,Z7277,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5206 u22 22) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1535 126),(R Z5958 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u47 Z2459 47),(R Z6789 u68 68),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3635,(R Z7517 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1744,Z6180,Z1744,Z1744⟩,⟨(R u20 Z2676 20),Z6893,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3886,(R (R Z7696 u24 24) u28 28),Z3886,Z3886⟩⟩,⟨⟨(R u65 Z840 65),(R Z5511 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u68 68),Z6422,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7096 u24 24),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨(R (R Z4348 u50 50) u91 91),Z7823,(R (R Z4348 u50 50) u91 91),(R (R Z4348 u50 50) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4450,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5591,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1961,(R Z6498 u24 24),Z1961,Z1961⟩,⟨Z3123,Z7154,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z305 7),(R Z4929 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5759 u106 106) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2243,(R Z6718 u68 68),Z2243,Z2243⟩,⟨Z3449,(R Z7355 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z519,(R (R (R Z5254 u22 22) u53 53) u117 117),Z519,Z519⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6004 u68 68),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z6832 u24 24) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,(R (R Z7578 u24 24) u28 28),Z3710,Z3710⟩⟩,⟨⟨Z704,(R Z5423 u91 91),Z704,Z704⟩,⟨Z1794,Z6248,Z1794,Z1794⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6937,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4115,(R Z7734 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4546 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z980 20),(R (R Z5643 u53 53) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1993 7),(R Z6534 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),Z7200,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4975 u53 53) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5794 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2287 76),(R Z6741 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3517,Z7418,Z3517,Z3517⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z5292 u22 22) u50 50),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1652,Z6056,Z1652,Z1652⟩,⟨Z2623,(R Z6852 u68 68),Z2623,Z2623⟩,⟨Z3759,Z7599,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z745 71),(R Z5449 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z6316,Z1827,Z1827⟩,⟨(R u121 Z2949 121),(R Z6993 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4227 u22 22),(R Z7754 u28 28),(R Z4227 u22 22),(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4604 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R (R Z5683 u53 53) u117 117),Z1104,Z1104⟩,⟨(R Z2052 u38 38),Z6584,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3341,(R Z7249 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z364 71),Z5031,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5833 u53 53) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R (R Z6769 u28 28) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3609,Z7464,Z3609,Z3609⟩⟩,⟨⟨Z635,(R (R (R Z5336 u53 53) u90 90) u117 117),Z635,Z635⟩,⟨(R u65 Z1694 65),(R Z6126 u24 24),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R Z6877 u68 68),Z2656,Z2656⟩,⟨Z3859,(R Z7636 u24 24),Z3859,Z3859⟩⟩,⟨⟨Z800,(R (R Z5482 u50 50) u91 91),Z800,Z800⟩,⟨Z1846,Z6374,Z1846,Z1846⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7056,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4300 u53 53) u90 90) u117 117),Z7792,(R (R (R Z4300 u53 53) u90 90) u117 117),(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4659 u53 53) u117 117),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5725 u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z6656,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3388,Z7289,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5212 u22 22) u91 91) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),(R Z5968 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6801 u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3647,(R Z7524 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z681,(R (R Z5385 u90 90) u107 107),Z681,Z681⟩,⟨Z1757,(R Z6192 u24 24),Z1757,Z1757⟩,⟨(R u20 Z2686 20),Z6897,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨(R Z4054 u22 22),(R Z7703 u24 24),(R Z4054 u22 22),(R Z4054 u22 22)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5515 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u38 38),Z6432,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7105,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R (R Z4356 u53 53) u91 91) u117 117),Z7833,(R (R (R Z4356 u53 53) u91 91) u117 117),(R (R (R Z4356 u53 53) u91 91) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31613 ok31613)
