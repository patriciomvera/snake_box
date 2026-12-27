import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32344 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 102815948431523) (lf 125354795368476) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 13422641224) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500755017) (lf 12349374500) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7526974222789667537028) (lf 100064886784054) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 8412697176895033917484) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 15033172054) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859795) (lf 118761215164496) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 14227767307) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1026920777712959542) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 792710508083281932) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 8781650055176219508748) (lf 3227907) (lf 3227907))) (node (node (lf 4362346513) (lf 819740901202378780) (lf 4362346513) (lf 4362346513)) (node (lf 8412670172896167501956) (lf 1035944469373550656) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 84671790792716) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7969849213937586257956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 7822257251347178405932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465227) (lf 8265123241897275113548) (lf 5436465227) (lf 5436465227)) (node (lf 61030211084363) (lf 114360350015526) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1187857) (lf 12482723851) (lf 1187857) (lf 1187857)) (node (lf 1507492) (lf 837769590544482358) (lf 1507492) (lf 1507492)) (node (lf 53332287348821) (lf 1026940568922259546) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618171440365453450) (lf 1026940568519524363) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047702576) (lf 1116994970222854202) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 1130491477735243802) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 6493974572352735019030) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 954848888547180572) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852103) (lf 1035951066443415616) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678058756990325784612) (lf 11006148628) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293515) (lf 828759099868315690) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 136348770959367) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 94565114052652) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 981901273039814740) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906676941) (lf 122057602613296) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 7114063883) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 981884780365217846) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 136354743648356) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956054201) (lf 828750301761896460) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120957017759898) (lf 15436144742) (lf 120957017759898) (lf 120957017759898)) (node (lf 15235342531) (lf 1116994970223034426) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 1130496975964553252) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 8191327228716233981974) (lf 3440925) (lf 3440925))) (node (node (lf 15369281699) (lf 109961632350236) (lf 15369281699) (lf 15369281699)) (node (lf 128107668906181) (lf 918844282260521032) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 12349259798) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 7969885249331675054128) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1663115) (lf 819749693805658123) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 112161729380396) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 127556100358206) (lf 958547) (lf 958547))) (node (node (lf 84023517546408279781031942) (lf 13422911560) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834534455804051498) (lf 8265096208204882935862) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909840411) (lf 16845766704) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056413) (lf 828759097855049740) (lf 2056413) (lf 2056413))) (node (node (lf 10805829783) (lf 7822194192156302082076) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 1026930672914726976) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 855780694075883568) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309873) (lf 8191102054232423186464) (lf 3309873) (lf 3309873))) (node (node (lf 1035927981531652230) (lf 1008892084881113116) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112163810721930) (lf 13422477384) (lf 112163810721930) (lf 112163810721930)) (node (lf 128108608413863) (lf 114359544709146) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539297) (lf 7969930293024530235454) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 837765199746654346) (lf 136349911810076) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510062301381) (lf 8043735291414593568844) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121032805) (lf 111061680865316) (lf 8121032805) (lf 8121032805))) (node (node (lf 253963) (lf 1008906381149601846) (lf 253963) (lf 253963)) (node (lf 1532083) (lf 8412724198492798189612) (lf 1532083) (lf 1532083)) (node (lf 120960776315076) (lf 1117018059967332438) (lf 120960776315076) (lf 120960776315076)) (node (lf 991349) (lf 122060286967896) (lf 991349) (lf 991349))) (node (node (lf 87421711769747) (lf 123154362794070) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 12214681654) (lf 4228341815) (lf 4228341815)) (node (lf 6510321741) (lf 137999446966292) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 765696601867108372) (lf 3326211) (lf 3326211))) (node (node (lf 123705863938193) (lf 7379535384781250838556) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 119852807929920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 93467883945996) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 828759099599880230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 8486340038001930223660) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 9150566957436944203852) (lf 6375989323) (lf 6375989323)) (node (lf 58830516477995) (lf 130853024677926) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288604689) (lf 109955995140107) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 837769592020877366) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 14630600794) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 7674521151578461880332) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 14630469643) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 8412634134196832010298) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7969741119849947774998) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 1026906483658850332) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 1117018059967332416) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474425509) (lf 12751192084) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539277) (lf 7969903260431649685546) (lf 3539277) (lf 3539277)))) (node (node (node (lf 581639) (lf 837755301926486044) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 7822320301741961707564) (lf 3154468903) (lf 3154468903)) (node (lf 123159329734800) (lf 116555346788436) (lf 123159329734800) (lf 123159329734800)) (node (lf 1957999) (lf 13154844740) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 1138752) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 100062672191542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 2056309) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153058410315055288) (lf 7969732107153134878732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1302559) (lf 1106026) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 8412724206189379584058) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 1130496976098770982) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 828750302701420570) (lf 3227943) (lf 3227943))) (node (node (lf 15369281669) (lf 8265060165114212745244) (lf 15369281669) (lf 15369281669)) (node (lf 1044953874296258756) (lf 8043735289215570313288) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 56631493189671) (lf 111060741341206) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 8560289146082511536176) (lf 3473755) (lf 3473755)))) (node (node (node (lf 80999653353768227677749252) (lf 954857684640038923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 8265096202707324796972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 126458065109076) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 114362363281476) (lf 974899) (lf 974899))) (node (node (lf 100066162565254) (lf 981896874993221643) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911276699) (lf 1008906378532274230) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287955624935450) (lf 16845946950) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 140754267504860) (lf 7453340366678639755276) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12819095707) (lf 8412490002516081475612) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 954875276826345536) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890896033) (lf 1130525564072607792) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473719) (lf 8191147090228696973344) (lf 3473719) (lf 3473719))) (node (node (lf 7046832167) (lf 1116978477548617756) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921925) (lf 119860189937736) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 12349341728) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 8560262132181328658494) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 8043600165833586163756) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 116561923440716) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108608659657) (lf 130852890460196) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302673) (lf 1116992772475125814) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 136347495776342) (lf 52232641470535) (lf 52232641470535)) (node (lf 991351) (lf 130856782774366) (lf 991351) (lf 991351))) (node (node (lf 120407060603027) (lf 126452897726550) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 954865381221597242) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241755165) (lf 1130493676490096662) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 101165807435796) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821505680) (lf 8043618171436002656284) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035937878814244998) (lf 704576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504007363) (lf 107761535320076) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7969849215037097885734) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 900814488306450476) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 9150593979034708475980) (lf 1712209) (lf 1712209)) (node (lf 13355938164155175485482) (lf 127554758180906) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11879456909) (lf 9060401216) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 8486340043499488362550) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401673) (lf 9150612004428334268512) (lf 5973401673) (lf 5973401673)) (node (lf 1693419988264583256) (lf 6272586616372495335436) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 51129505521677) (lf 15033171979) (lf 51129505521677) (lf 51129505521677)) (node (lf 5570617411) (lf 8043735281518988918842) (lf 5570617411) (lf 5570617411)) (node (lf 6376087639) (lf 1130493677161185312) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 8191147084731138834454) (lf 3522841) (lf 3522841))) (node (node (lf 15235080355) (lf 1116978477548437532) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 136347495776320) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307766132901) (lf 13959299092) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391829) (lf 909828291610361904) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 85771235803164) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8412697198885266473044) (lf 6107603027) (lf 6107603027)) (node (lf 7449927759) (lf 14899675230) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 918844280247222283) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8412616117599299239990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866671304) (lf 958484) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056379) (lf 8191102043237306908684) (lf 2056379) (lf 2056379))) (node (node (lf 6375612447) (lf 16644104312) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 126456320278586) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600452128) (lf 1130525563401519142) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195179) (lf 7453250302382673575962) (lf 3195179) (lf 3195179))) (node (node (lf 6912663591) (lf 9150503880653881835548) (lf 6912663591) (lf 6912663591)) (node (lf 58829979623499) (lf 954873079279550536) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118798886) (lf 127553416003606) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211615) (lf 999906881764573252) (lf 3211615) (lf 3211615)))) (node (node (node (lf 95118293082253) (lf 1008900883591462956) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 116559775957036) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 1008926169741606998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13651122103079349665842) (lf 111063962566726) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5972959255) (lf 13691314252) (lf 5972959255) (lf 5972959255)) (node (lf 1126004372998013082) (lf 1116992771199778870) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245001371) (lf 16846143582) (lf 122610245001371) (lf 122610245001371)) (node (lf 210014640652382) (lf 8191246158425383026700) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14966841503) (lf 6863008536317934354460) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 1026932871938015296) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 999910175803162698) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440955) (lf 8191210140623480274976) (lf 3440955) (lf 3440955))) (node (node (lf 58827831877675) (lf 119857237147676) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 123158724870216) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 111061412429856) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 8560199086184591867974) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 100067101294636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 1026932871938097228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 104464745218086) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302663) (lf 102263910219834) (lf 1302663) (lf 1302663)) (node (lf 12416606373) (lf 126455380754476) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215151174) (lf 1008926170412744794) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974951) (lf 855760899175251980) (lf 974951) (lf 974951))) (node (node (lf 120409073868947) (lf 136348502523990) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015575691422) (lf 1026922976333267002) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853197) (lf 138001058545686) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 101166881308692) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 102265050841116) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 119853881704512) (lf 1646665) (lf 1646665)) (node (lf 59930162520133) (lf 127552744914956) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490121) (lf 7674737338654227218470) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907620) (lf 981879282807078956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396576851988690042896) (lf 126457528238156) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7315742765) (lf 108863462883376) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027202705) (lf 119856096297024) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 900819985864589366) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 136354475212896) (lf 6510288981) (lf 6510288981)) (node (lf 136905775456441) (lf 7453178237092054122508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521223397517) (lf 15301640203) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 954865382698156090) (lf 14161584323) (lf 14161584323)) (node (lf 123160269373598) (lf 1130514567882424352) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277083) (lf 7305766419586253045782) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 8043681221830785957916) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 8043699260418551283784) (lf 128107132035271) (lf 128107132035271)) (node (lf 1062977070778040484) (lf 87970996813846) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3539285) (lf 7674701315354766327856) (lf 3539285) (lf 3539285)))) (node (node (node (lf 614411) (lf 10470088732) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 8043699245025388494892) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 9150566961834990714964) (lf 14698586323) (lf 14698586323)) (node (lf 1958062) (lf 111063425695806) (lf 1958062) (lf 1958062))) (node (node (lf 5704425477) (lf 1008916276754251848) (lf 5704425477) (lf 5704425477)) (node (lf 1531963) (lf 8412634131997808754742) (lf 1531963) (lf 1531963)) (node (lf 1117015867454554312) (lf 16845635616) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 761917) (lf 7453250294686092181516) (lf 761917) (lf 761917))) (node (node (lf 4228112407) (lf 6862963500321660567580) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 954873077803057216) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025179345) (lf 1130514568553513002) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 7674701303260138422298) (lf 3391789) (lf 3391789))) (node (node (lf 127005875364007) (lf 8412670146501176623132) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 1008916274136924232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643239) (lf 104463939911706) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 7969885257028256448574) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479093893) (lf 11543863340) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879694508) (lf 94565114232876) (lf 11879694508) (lf 11879694508)) (node (lf 121510599237843) (lf 14630469718) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023603) (lf 127556637229126) (lf 2023603) (lf 2023603))) (node (node (lf 153937533730836) (lf 116557561380948) (lf 153937533730836) (lf 153937533730836)) (node (lf 4094124061) (lf 8412724203990356328502) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 1130488178260787212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018081) (lf 8560199054298754662412) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830175) (lf 7822239228152575868956) (lf 6509830175) (lf 6509830175)) (node (lf 7822338331541218279556) (lf 116554004594752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005126304) (lf 999917872384557144) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277119) (lf 7969759141945038684196) (lf 3277119) (lf 3277119))) (node (node (lf 90068884478223274941366282) (lf 1008892085552283676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 125357748158536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 127554087092256) (lf 1908841) (lf 1908841)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 102816082649251) (lf 9150611967044938924060) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871749) (lf 1117002666804592712) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032807) (lf 104464611000356) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046280383705464964) (lf 954863182198259723) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 981879283881033772) (lf 3959873587) (lf 3959873587)) (node (lf 120960776315090) (lf 1117015860944044118) (lf 120960776315090) (lf 120960776315090)) (node (lf 1859763) (lf 122059750096976) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 1117009265149542484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 125356540198966) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869901) (lf 1130500272888872972) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 693636807732150292) (lf 3252619) (lf 3252619))) (node (node (lf 6509830161) (lf 100066027552796) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 116555346772032) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 87970325725196) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 8191210142822503530532) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 837764094462738476) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 8412697194487219961932) (lf 5436465223) (lf 5436465223)) (node (lf 59930564976683) (lf 118758396592166) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214731789) (lf 12483387450) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 7379535399074901999670) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 125358956118106) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 7231799293808627335180) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539877081226) (lf 119853881704459) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047702560) (lf 109963645616186) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832804045) (lf 1130493676758532122) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 828750302432985110) (lf 3244303) (lf 3244303))) (node (node (lf 6644097059) (lf 85767678853148) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874311) (lf 123152416636992) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076771388835266596) (lf 11140382740) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342667) (lf 7969786166841337839658) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 819740897712504843) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 11543248940) (lf 3288719399) (lf 3288719399)) (node (lf 123159329734856) (lf 1008922871206690900) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906676909) (lf 127555160834096) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422740499) (lf 9329000512) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669479) (lf 1008906378532094006) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 15435907174) (lf 6510288969) (lf 6510288969)) (node (lf 136904835801273) (lf 7010483400919983849484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 990879889489084556) (lf 15435874315) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161633475) (lf 8265123232001670463546) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051105) (lf 1130500274499485732) (lf 53332690051105) (lf 53332690051105)) (node (lf 3473693) (lf 8560262110191096102934) (lf 3473693) (lf 3473693))) (node (node (lf 11611185285) (lf 7822338307344378200092) (lf 11611185285) (lf 11611185285)) (node (lf 128107668971721) (lf 112163608428616) (lf 128107668971721) (lf 128107668971721)) (node (lf 61029942616135) (lf 104463671476246) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 8191246178216592326704) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155085) (lf 94567328645164) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9150503889449974857772) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 1026937270387376212) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 958515) (lf 130854635290686) (lf 958515) (lf 958515))) (node (node (lf 819742003734659206) (lf 1117002668079775816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584834534455804051482) (lf 8412670160794827784246) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 50033349713947) (lf 2056376) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105581) (lf 7453277316283856453644) (lf 2105581) (lf 2105581))) (node (node (lf 12819112095) (lf 774704903586414620) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 109958276907072) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490593) (lf 1130507971886301232) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359031) (lf 7453250305681208459296) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 1026906483659030556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860459298954) (lf 1117002666804428872) (lf 119860459298954) (lf 119860459298954)) (node (lf 131407143526567) (lf 90170691190816) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 8191291221909447508030) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 837764100167843978) (lf 6863008545114027376684) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323589) (lf 8265096220299510841420) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047258185) (lf 114360215797796) (lf 7047258185) (lf 7047258185))) (node (node (lf 81605370723245044590002182) (lf 12214919222) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 8486511174787770613804) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 15435874390) (lf 52232775721031) (lf 52232775721031)) (node (lf 958565) (lf 127557845188696) (lf 958565) (lf 958565))) (node (node (lf 102815008792731) (lf 123151745466379) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 136351656640566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321693) (lf 137999849668628) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 101165404733460) (lf 3350935) (lf 3350935))) (node (node (lf 88521290514576) (lf 7527109337371195686940) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 123151745466432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023779) (lf 96766418878476) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7305703377987562766374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 837764095804915756) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 8412724216084984234060) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535475786) (lf 96768432144426) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5436088337) (lf 112159514787904) (lf 5436088337) (lf 5436088337)) (node (lf 11437260579116744491030) (lf 8043618185729653817398) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769431) (lf 1117012562409242714) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 8781325796003048243212) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521691) (lf 1117012563684425818) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033730115) (lf 918836585679126586) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 1130512368456482842) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 8191102048734865047574) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 1035913683047809052) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 15435874368) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307497681061) (lf 13153894420) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178833) (lf 8560262121186212380714) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 85766202163211) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 8043681230626878980140) (lf 4228243499) (lf 4228243499)) (node (lf 123159329702032) (lf 14227783764) (lf 123159329702032) (lf 123159329702032)) (node (lf 7449960551) (lf 13289062470) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 136347495432199) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 12214337590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 138000118751274) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531562716496056) (lf 7305658327697637818380) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214846491) (lf 868363) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 123157785346106) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1130500274633703462) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 7010483408616565243930) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284114751620) (lf 8412634117704157593628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874766045382) (lf 8265096218100487585864) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61029808136231) (lf 114359276273686) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 8781695110963702595632) (lf 3490139) (lf 3490139)))) (node (node (node (lf 81000833945388945089052676) (lf 94567060389932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 8412670155297269645356) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 14227947604) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 118760409858116) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 1008918475777507404) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 1026920777310191670) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765561280206010400794) (lf 16845979722) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7986864191) (lf 7453367388276404027404) (lf 7986864191) (lf 7986864191))) (node (node (lf 14966579355) (lf 8486276978811053899804) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 112155958018112) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441489) (lf 1130534360165761072) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522871) (lf 8560081971703559094304) (lf 3522871) (lf 3522871))) (node (node (lf 7046832165) (lf 8265123215508996046876) (lf 7046832165) (lf 7046832165)) (node (lf 44535388921869) (lf 9150566955237920948296) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 104464342564896) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506533) (lf 8781623061066245931070) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 8264961094718503436332) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 9150539935839179931724) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915977) (lf 93469628776486) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433745) (lf 102263910039610) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1026915280154820652) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 16643981398) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 130857453863016) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073885339) (lf 7114244107) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844192430) (lf 102260353269818) (lf 105015844192430) (lf 105015844192430)) (node (lf 105180088500219139439820828) (lf 1130494776001740822) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3383707) (lf 855771894291628052) (lf 3383707) (lf 3383707))) (node (node (lf 123156108132496) (lf 8264979100320919928860) (lf 123156108132496) (lf 123156108132496)) (node (lf 1035937878814244998) (lf 136347495612480) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504007331) (lf 111060070252556) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 8560145025396877279270) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 918828887084367916) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 1026932872340865100) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 12349472816) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 5771886603) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 837769593363054646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901719) (lf 126458870415456) (lf 8120901719) (lf 8120901719)) (node (lf 1693419988130267224) (lf 6493947545257412608012) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85837127663781805736280084) (lf 15033524320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6644359235) (lf 8265096210403906191418) (lf 6644359235) (lf 6644359235)) (node (lf 6376087631) (lf 1130494776672829472) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 855785094336987158) (lf 3162395) (lf 3162395))) (node (node (lf 12013887651) (lf 7527172387765978988572) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 16643981376) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474179749) (lf 14496235540) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 972878686393663536) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 981870486713761803) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 9150485875051465343020) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 8486484175180238897236) (lf 5704933443) (lf 5704933443)) (node (lf 13503516619794991923246) (lf 15570763880) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 954873077803057163) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 109963377180726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007636) (lf 2056212) (lf 136354476007636) (lf 136354476007636)) (node (lf 958557) (lf 828755799320117260) (lf 958557) (lf 958557))) (node (node (lf 2080595991) (lf 16643981323) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 12483117114) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944727638820388896) (lf 1130534359494672422) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244331) (lf 7674611231267590848538) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120685952352403462) (lf 954848888681562140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 116561655005256) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214755541699262988326) (lf 130851950936086) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277151) (lf 936857586492899398) (lf 3277151) (lf 3277151)))) (node (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477585) (lf 981879282807259180) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632852) (lf 1026940568519524438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056439) (lf 114362497499206) (lf 2056439) (lf 2056439))) (node (node (lf 5972959253) (lf 13690830859) (lf 5972959253) (lf 5972959253)) (node (lf 1126002723126591642) (lf 8265123229802647207990) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 120410684874907) (lf 16846225512) (lf 120410684874907) (lf 120410684874907)) (node (lf 210014640652350) (lf 8781541968785162420236) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8191210140627843104918) (lf 819740898383806492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311429) (lf 112157300195392) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191888) (lf 1130525565817438282) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473723) (lf 8560145022098342395936) (lf 3473723) (lf 3473723))) (node (node (lf 58827831894059) (lf 9150566931048665137180) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458639373) (lf 9150593976835685220424) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076843046387410583718) (lf 114359947362336) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359083) (lf 8781560015069509140550) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 9150404810258172526636) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 112157300277324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117020816129425608) (lf 107763280150566) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433735) (lf 981886979388424203) (lf 1433735) (lf 1433735)) (node (lf 12349489316) (lf 11543593004) (lf 12349489316) (lf 12349489316)) (node (lf 103367511432038939215151126) (lf 123159932829786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974935) (lf 909804095509004300) (lf 974935) (lf 974935))) (node (node (lf 6862900449933387776138) (lf 136348770959446) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 1035930175722225722) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853149) (lf 1130514567211335702) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 972886377069330452) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 9150422815860589019164) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 14630469696) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139018789) (lf 10066509844) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 8781541983078813581350) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907596) (lf 1008900880973955116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556937) (lf 13691076684) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693645) (lf 111062486171696) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 123151745286155) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 918834384642506806) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 126459138850916) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775325369) (lf 8191048000041778364428) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506840682651) (lf 15301959780) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 116560715481146) (lf 15235326147) (lf 15235326147)) (node (lf 123160269373598) (lf 999887086058979360) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293467) (lf 7969849206241004863510) (lf 3293467) (lf 3293467))) (node (node (lf 6778363941) (lf 8265042150715703230492) (lf 6778363941) (lf 6778363941)) (node (lf 128107668906183) (lf 8265060189303468556360) (lf 128107668906183) (lf 128107668906183)) (node (lf 1044961022799544484) (lf 90170020102166) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359063) (lf 7969849220534656024624) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155211) (lf 10469212171) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8265060173910305767468) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 8486511196778003169364) (lf 14295916739) (lf 14295916739)) (node (lf 16040902830) (lf 114361960628286) (lf 16040902830) (lf 16040902830))) (node (node (lf 1237015) (lf 13422362631) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 112162400469046) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 16845668388) (lf 1794139) (lf 1794139)) (node (lf 1711431637323710524) (lf 7969759128750899150860) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6375596055) (lf 774704902110019612) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 109956934729792) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345490649) (lf 1130517867088445482) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440941) (lf 8560262112390119358490) (lf 3440941) (lf 3440941))) (node (node (lf 819750800901554310) (lf 954848890023739420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 1026930672914841672) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407277777095) (lf 107762474844186) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440993) (lf 8191246185913173721150) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552835717) (lf 837769595309211702) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318457409680) (lf 11543429164) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530437) (lf 1117012562409111638) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056419) (lf 130855172161606) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 981901276059746388) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 123157516910646) (lf 4362575917) (lf 4362575917)) (node (lf 9224362949183415074970) (lf 1130491476795719692) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249009888) (lf 8781559983183671934988) (lf 17249009888) (lf 17249009888))) (node (node (lf 4362346525) (lf 8043600157037493141532) (lf 4362346525) (lf 4362346525)) (node (lf 8412634141899923931268) (lf 981901273039798336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397715736690848) (lf 1130531064315183192) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3309887) (lf 7305703376888051138596) (lf 3309887) (lf 3309887))) (node (node (lf 90068884532267570048622602) (lf 123155772080156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 9150611991234194735176) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500755045) (lf 91270471270436) (lf 66527500755045) (lf 66527500755045)) (lf 3506539))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 6862972516324592599178) (lf 126454307012636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 136352864600136) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274569) (lf 107763145932836) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046286980976582794) (lf 100064618528822) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959840787) (lf 119858310889516) (lf 3959840787) (lf 3959840787)) (node (lf 118761551708356) (lf 125351439925334) (lf 118761551708356) (lf 118761551708356)) (node (lf 1728691) (lf 127557308317776) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 119855827861590) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592315) (lf 9150611981338590085174) (lf 4362592315) (lf 4362592315)) (node (lf 6241869853) (lf 1130514566540247052) (lf 6241869853) (lf 6241869853)) (node (lf 3285391) (lf 747680004065902612) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 9150404801462079504412) (lf 6510092321) (lf 6510092321)) (node (lf 56630687899719) (lf 14227767360) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778806339) (lf 90169349013516) (lf 6778806339) (lf 6778806339)) (node (lf 3473729) (lf 7305676356389798494246) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 8264979109117012951084) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 981896876067078220) (lf 6376005711) (lf 6376005711)) (node (lf 61030076801099) (lf 122056931524646) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288473613) (lf 1116994971229945914) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 7527109351664846848054) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 9150612001129799385178) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 7305586270103599759372) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 119856096428122) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 8043699252721969889338) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832803997) (lf 1130494776270176282) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 7010483406417541988374) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 981870486714056732) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 15033172032) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076773038304034852) (lf 11811553300) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457357) (lf 8560181056392919564330) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 819740903416971292) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 1116987273641459756) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 1026937269984608340) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906480301) (lf 130853695766576) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570224147) (lf 1105984) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 1026920777310011446) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967257) (lf 136354877866086) (lf 8120967257) (lf 8120967257)) (node (lf 1153058410315186392) (lf 7453205258689818394636) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120956816408716) (lf 15436177510) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235375299) (lf 981886980462428218) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 1130514568150859812) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 6125039693076896153626) (lf 3490077) (lf 3490077))) (node (node (lf 15369347237) (lf 918820091662532636) (lf 15369347237) (lf 15369347237)) (node (lf 972891882211819716) (lf 9150503904843137646664) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 61029942616103) (lf 107762206408726) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391835) (lf 8191327243009885143088) (lf 3391835) (lf 3391835)))) (node (node (node (lf 42333143932933) (lf 900814488306286603) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452263) (lf 954857684774584364) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 125358553464916) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 108864805060676) (lf 974947) (lf 974947))) (node (node (lf 86871553228934) (lf 112159246434380) (lf 86871553228934) (lf 86871553228934)) (node (lf 11584834534455803985946) (lf 116560447045686) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287955625001034) (lf 16845881406) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105565) (lf 7969786150348663422988) (lf 2105565) (lf 2105565))) (node (node (lf 14966595743) (lf 8043555121041219354652) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 13422362688) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 909823889604427824) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408183) (lf 7010555469509138186272) (lf 3408183) (lf 3408183))) (node (node (lf 3288653861) (lf 85769021210652) (lf 3288653861) (lf 3288653861)) (node (lf 119860392116362) (lf 8265123239698251857992) (lf 119860392116362) (lf 119860392116362)) (node (lf 127008828350631) (lf 91270202834976) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 8781587032269226901566) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 837765199679471754) (lf 819749694476828716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724033677) (lf 8412670172889455689804) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032777) (lf 118758262374436) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187979) (lf 12214255627) (lf 1187979) (lf 1187979)) (node (lf 1466515) (lf 1008900881645305900) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 1117019159478976598) (lf 52232775720983) (lf 52232775720983)) (node (lf 958549) (lf 130856380121176) (lf 958549) (lf 958549))) (node (node (lf 120407194837147) (lf 123154631229526) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309487) (lf 900822184887844922) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820749) (lf 1130488178931875862) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 855768595756695572) (lf 3449251) (lf 3449251))) (node (node (lf 1008894837821505680) (lf 7822257242551085383708) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 125351037157440) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789635) (lf 12349177868) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 855785095410728998) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 130303739125901) (lf 102266124582956) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 1008918473831350348) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164705535475754) (lf 104465013653546) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 5436219409) (lf 116553870213127) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 8264979114614571089974) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288983) (lf 136354072559706) (lf 6510288983) (lf 6510288983)) (node (lf 13872496543863466164312) (lf 6051225687487578062860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15944730714125) (lf 123154631311456) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 112162668904506) (lf 5570601027) (lf 5570601027)) (node (lf 6510338139) (lf 1130514567479771162) (lf 6510338139) (lf 6510338139)) (node (lf 3424537) (lf 7305703369191469744150) (lf 3424537) (lf 3424537))) (node (node (lf 11476983971) (lf 85769021030428) (lf 11476983971) (lf 11476983971)) (node (lf 57730333810761) (lf 1117019159478976576) (lf 57730333810761) (lf 57730333810761)) (node (lf 125909316706469) (lf 13288128532) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342675) (lf 855785096081817648) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1368199) (lf 85771235622940) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 8265042159511796252716) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1117009263874195540) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 13960151120) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013723795) (lf 136347495432203) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1116992771199598646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 138000521404464) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153058409375531192) (lf 7453232280287582666764) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 2214846487) (lf 1138794) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 9150593969139103825978) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 1130507971215212582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424553) (lf 7010510430214329516058) (lf 3424553) (lf 3424553))) (node (node (lf 1368103) (lf 918820093004709916) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045380) (lf 8412670170690432434248) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 65427854647335) (lf 118757322850326) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539291) (lf 1044939579503476798) (lf 3539291) (lf 3539291)))) (node (node (node (lf 81000834017446539126980612) (lf 94563771711499) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 8486457131592242069548) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 1117009263874359380) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 122058944790596) (lf 811059) (lf 811059))) (node (node (lf 2214780949) (lf 112159515033676) (lf 2214780949) (lf 2214780949)) (node (lf 1126004372998078634) (lf 100062672371766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765570287405265141786) (lf 16846028880) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986733119) (lf 7453376395475658784780) (lf 7986733119) (lf 7986733119))) (node (node (lf 12819095703) (lf 94568469331996) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 981896874993221696) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709622460577) (lf 1071961172771455038) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359035) (lf 7674701306558673305632) (lf 3359035) (lf 3359035))) (node (node (lf 162734700625956) (lf 8412697168098940895260) (lf 162734700625956) (lf 162734700625956)) (node (lf 51132458688581) (lf 8412724213885960978504) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076870068535266394310) (lf 107762877497376) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539301) (lf 8560289153779092930622) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 8412535047308448284716) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 981896874993303628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899593) (lf 96768163708966) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302667) (lf 918836587893719098) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 125355869110316) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 8412724223781565628506) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 765688905285664780) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776339) (lf 1106006) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844192414) (lf 981886979388473402) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305051) (lf 1130496975025029142) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 909815090625380372) (lf 3178765) (lf 3178765))) (node (node (lf 123156108116112) (lf 8486340029205837201436) (lf 123156108116112) (lf 123156108116112)) (node (lf 126457260597382) (lf 1008926169741606976) (lf 126457260597382) (lf 126457260597382)) (node (lf 1035953273856082082) (lf 114358605185036) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 8781505954281794551846) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 954857684640202796) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 125358016593996) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742821) (lf 104465416306736) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879587985) (lf 9328836672) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091763) (lf 102266795671606) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 15033253984) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956299993) (lf 828747003226963980) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 85837127663781805736280076) (lf 15301640199) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13356277955) (lf 8412670162993851039802) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 1130496975696117792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 972878684648833046) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 7822320292945868685340) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 7822338331533634011208) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497435301) (lf 14898937876) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 1044936280431722544) (lf 3473749) (lf 3473749)))) (node (node (node (lf 221195) (lf 1008892087766876188) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 7822338316140471222316) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 981901274113589332) (lf 6107619411) (lf 6107619411)) (node (lf 1958118) (lf 107764890763326) (lf 1958118) (lf 1958118))) (node (node (lf 945853788618670227) (lf 109960223178824) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622839) (lf 8043699250522946633782) (lf 16711622839) (lf 16711622839)) (node (lf 136354006204616) (lf 16845553686) (lf 136354006204616) (lf 136354006204616)) (node (lf 893021) (lf 7010528436916257636364) (lf 893021) (lf 893021))) (node (node (lf 4228112411) (lf 16644137080) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 136351925076026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 1130500274902138922) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 882806692369694746) (lf 3309867) (lf 3309867))) (node (node (lf 100617059360931) (lf 8043735265026314502172) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979607107) (lf 9150539933640156676168) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407277777123) (lf 87971265249306) (lf 131407277777123) (lf 131407277777123)) (node (lf 3318163) (lf 8191237178713918963774) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552868493) (lf 11543085063) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 1008900880974135340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726246480931749908) (lf 1035947767908483158) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 118760544075846) (lf 2023651) (lf 2023651))) (node (node (lf 153937533648916) (lf 1117004867103031372) (lf 153937533648916) (lf 153937533648916)) (node (lf 4362575931) (lf 8412697182392592056374) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675210) (lf 16846274670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 210014640521278) (lf 7969903243938975268876) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1318945) (lf 7379517370382741323804) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 13690830912) (lf 125908377182341) (lf 125908377182341)) (node (lf 8302034753247350751392) (lf 1130534361910591562) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3506491) (lf 8191327234213792120864) (lf 3506491) (lf 3506491))) (node (node (lf 58827831861283) (lf 8412724189696705167388) (lf 58827831861283) (lf 58827831861283)) (node (lf 100344827939109294114947140) (lf 8486529204579442917448) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 118757993938976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391851) (lf 8781695123058330501190) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 837764092986343468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 13690912844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136355080093896) (lf 108862791794726) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 1026922978950807610) (lf 1433759) (lf 1433759)) (node (lf 1507506) (lf 1116987273641803820) (lf 1507506) (lf 1507506)) (node (lf 103367511405016791359471638) (lf 9150593986731289870426) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974903) (lf 5682272791614206427148) (lf 974903) (lf 974903))) (node (node (lf 8043492070650799079562) (lf 1008926169741606923) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356260897) (lf 102261695447098) (lf 35738356260897) (lf 35738356260897)) (node (lf 15101305045) (lf 1130525562327777302) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 1044953867785797652) (lf 3293453) (lf 3293453))) (node (node (lf 3422855203) (lf 900805692213428252) (lf 3422855203) (lf 3422855203)) (node (lf 48933166964805) (lf 1117012562409111616) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076773038304280644) (lf 10334978068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195211) (lf 8781559997477323096102) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 9060401163) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1026915279751872556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724066449) (lf 1117004865827848268) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315693613) (lf 114361021104176) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 125351036977163) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 954863182198341686) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 15301689444) (lf 5973385289) (lf 5973385289)) (node (lf 141303956185305) (lf 8781343810401557757964) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506840682637) (lf 1117018060974129252) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 1008908577555529786) (lf 13624729795) (lf 13624729795)) (node (lf 15034212510) (lf 1130525562998865952) (lf 15034212510) (lf 15034212510)) (node (lf 3375389) (lf 8191210135125922136086) (lf 3375389) (lf 3375389))) (node (node (lf 11611185315) (lf 8412616103305648078876) (lf 11611185315) (lf 11611185315)) (node (lf 119311039013061) (lf 8412634141893413404744) (lf 119311039013061) (lf 119311039013061)) (node (lf 1062975421309026468) (lf 91269531746326) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408215) (lf 8560145030894435418160) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1269899) (lf 10470121500) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 8412634126500250615852) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1008922871877861460) (lf 14295916691) (lf 14295916691)) (node (lf 16040902830) (lf 118760007204926) (lf 16040902830) (lf 16040902830))) (node (node (lf 5838725143) (lf 13422878792) (lf 5838725143) (lf 5838725143)) (node (lf 34638576115739) (lf 954863182332723254) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278171) (lf 16845684774) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 8191120057635816423436) (lf 2105595) (lf 2105595))) (node (node (lf 6375858207) (lf 7379472334386467536924) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 981894675969933376) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 1130525563669954602) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 6494001599448057430048) (lf 3457325) (lf 3457325))) (node (node (lf 1035923583015338118) (lf 116558702215196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 1035937872303800392) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777063) (lf 108861986488346) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 8560181067388035842110) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112711552966797) (lf 837769595577647158) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879694480) (lf 1116987273641639980) (lf 11879694480) (lf 11879694480)) (node (lf 121510330785989) (lf 1026943867054456918) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056403) (lf 114362765934666) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 1035944471588290644) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575901) (lf 9150593966940080570422) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1130493675819008012) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8560262104693537964044) (lf 3195139) (lf 3195139))) (node (node (lf 6509830173) (lf 8264961085922410414108) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 1008922871206674496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746396616225063072) (lf 1071978764957499486) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3350935) (lf 7969786163542802956324) (lf 3350935) (lf 3350935))) (node (node (lf 90068884532267569981440010) (lf 9150593952646429409308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 126457259802696) (lf 130306155323595) (lf 130306155323595)) (node (lf 57731273498697) (lf 93469494558756) (lf 57731273498697) (lf 57731273498697)) (lf 3539307))))) (node (node (node (node (node (lf 548871) (lf 3359091) (lf 548871) (lf 548871)) (node (lf 783720904639398026) (lf 10469851164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 954875276960628812) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500738633) (lf 108862657576996) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980775231620) (lf 981884780365135883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499315) (lf 9150566939844758159404) (lf 1499315) (lf 1499315)) (node (lf 120960574963908) (lf 15301640278) (lf 120960574963908) (lf 120960574963908)) (node (lf 1126035161941164210) (lf 130855843250256) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 85232590957989897410068490) (lf 119856096297046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592311) (lf 126456051843126) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 137999044263956) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 747682203089190932) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954589) (lf 837755296893321244) (lf 123705863954589) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 1117009263874179136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806307) (lf 91268860657676) (lf 6778806307) (lf 6778806307)) (node (lf 3506497) (lf 8781415882289246978086) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 8412553061706957799468) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 119860458373196) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 127554489745446) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 1116994971498381370) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 7822257256844736544822) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 126458467762266) (lf 5973401685) (lf 5973401685)) (node (lf 16712130743) (lf 7453160222693544607756) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 14630838362) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187618913386528) (lf 8265060181606887161914) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832738461) (lf 1130496975293464602) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 1008892084880932892) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 15301640256) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474425541) (lf 1507348) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490125) (lf 8781541985277836836906) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 837755296490422283) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 7527172396562072010796) (lf 7449485359) (lf 7449485359)) (node (lf 114912656949392) (lf 1035944469373567060) (lf 114912656949392) (lf 114912656949392)) (node (lf 130307430383788) (lf 12752191550) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3422773267) (lf 524299) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 1035927976698970166) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 16643981418) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186360) (lf 7453223273088327909388) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120957017759884) (lf 1117019160754192486) (lf 120957017759884) (lf 120957017759884)) (node (lf 1613893) (lf 119859250413626) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 1130525563267301412) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 6272613645666841002010) (lf 3522845) (lf 3522845))) (node (node (lf 125905692565637) (lf 8043699236229295472668) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249747652) (lf 954873077937373256) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273252903) (lf 108861718052886) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 8560262124484747264048) (lf 3440987) (lf 3440987)))) (node (node (node (lf 42334217805837) (lf 918828891043889196) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 8043735273822407524396) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 9150611997831264501844) (lf 51132995625029) (lf 51132995625029)) (node (lf 974931) (lf 111063828348996) (lf 974931) (lf 974931))) (node (node (lf 100065692762246) (lf 981896878013235276) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911276715) (lf 981884780365398070) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287955625000986) (lf 16845930564) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1941725) (lf 7305766414088694906892) (lf 1941725) (lf 1941725))) (node (node (lf 10671579287) (lf 8264916049926136627228) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 1117002666804314176) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961569) (lf 1130514568956166192) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424567) (lf 7305703374689027883040) (lf 3424567) (lf 3424567))) (node (node (lf 7046750245) (lf 10469687324) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 981894677043822664) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 96767761055776) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 8191327250706466537534) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 954875278302806092) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835916005) (lf 127554355527716) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 123156845821996) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 868438) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 127558247841886) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558611) (lf 125353386082390) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 918836583665762362) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820701) (lf 1130491477466808342) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 765699900402040852) (lf 3514795) (lf 3514795))) (node (node (lf 123156108132508) (lf 837755298369716252) (lf 123156108132508) (lf 123156108132508)) (node (lf 109964519030918) (lf 7114244160) (lf 109964519030918) (lf 109964519030918)) (node (lf 15369789603) (lf 104463000387596) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7305766428382346068006) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 9150422824656682041388) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 123158993305676) (lf 7449862223) (lf 7449862223)) (node (lf 13355929156955920744490) (lf 108863060230186) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10805715085) (lf 116553870213131) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 8412553067204515938358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 125359358771296) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583272) (lf 6125012663782550487052) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888187405) (lf 15033491552) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 9150503897146556252218) (lf 5033746499) (lf 5033746499)) (node (lf 6510338135) (lf 1130534358689366042) (lf 6510338135) (lf 6510338135)) (node (lf 3490073) (lf 7969786155846221561878) (lf 3490073) (lf 3490073))) (node (node (lf 12013854883) (lf 10469507100) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098593321028) (lf 868416) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 130307766132933) (lf 13556596756) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375445) (lf 882806693846089776) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 918820090991050763) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 900814490588217388) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 8265123246295321624660) (lf 5839167571) (lf 5839167571)) (node (lf 7449960495) (lf 14497022040) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161207443) (lf 136348770959424) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 7527172402059630149686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 16845471756) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056411) (lf 7969741114352389636108) (lf 2056411) (lf 2056411))) (node (node (lf 4228128799) (lf 136348770959466) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 125356808634426) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 1130514568285077542) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162411) (lf 7305658335394219212826) (lf 3162411) (lf 3162411))) (node (node (lf 3691307043) (lf 112160655638556) (lf 3691307043) (lf 3691307043)) (node (lf 1663051) (lf 8486457146985404858440) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 122055857782806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178845) (lf 909834889216999492) (lf 3178845) (lf 3178845)))) (node (node (node (lf 81000834017453136398098442) (lf 981879282806915083) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 954857686116761644) (lf 4362477613) (lf 4362477613)) (node (lf 51132995510293) (lf 136353669906516) (lf 51132995510293) (lf 51132995510293)) (node (lf 679987) (lf 127556503011396) (lf 679987) (lf 679987))) (node (node (lf 5972877333) (lf 13690830855) (lf 5972877333) (lf 5972877333)) (node (lf 1126004372998078618) (lf 12214517814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066907) (lf 16846094424) (lf 122610245066907) (lf 122610245066907)) (node (lf 7449862207) (lf 7969885229540465754124) (lf 7449862207) (lf 7449862207))) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 1008918473160097856) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441441) (lf 1130534361105285182) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391803) (lf 7969849211738563002400) (lf 3391803) (lf 3391803))) (node (node (lf 1400875) (lf 981870487788011548) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1008916274808094792) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394278) (lf 108862389141536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424615) (lf 8781695118660283990078) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 819749697295401004) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1008918473160179788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355080093924) (lf 12349390886) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 102260353220619) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 9150611975841031946284) (lf 12550824083) (lf 12550824083)) (node (lf 65426780905495) (lf 8486511200076538052698) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 101164465160204) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073901723) (lf 704523) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015844126878) (lf 1008908577555349562) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832853205) (lf 1130500273559961622) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 909820588183601172) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 837755299711893532) (lf 1335331) (lf 1335331)) (node (lf 126457193447558) (lf 1026940568519524416) (lf 126457193447558) (lf 126457193447558)) (node (lf 1876069) (lf 118756651761676) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 7453376409769309945894) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 792728653582860428) (lf 94563771875372) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 9150611993433217990732) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315742797) (lf 107763951239216) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027071633) (lf 119852807749643) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 9150422830154240180278) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1117015860944126048) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956299961) (lf 7010456379322219577356) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85837127663780156267462668) (lf 15301927012) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624713411) (lf 8486457139288823463994) (lf 13624713411) (lf 13624713411)) (node (lf 15034212570) (lf 1130500274231050272) (lf 15034212570) (lf 15034212570)) (node (lf 3244315) (lf 1044936278686892054) (lf 3244315) (lf 3244315))) (node (node (lf 8338730055520019054755) (lf 900805693153017884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013063) (lf 918844280918343752) (lf 119311039013063) (lf 119311039013063)) (node (lf 1062977070778040516) (lf 15570108436) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490133) (lf 1071957878195994672) (lf 3490133) (lf 3490133)))) (node (node (node (lf 352267) (lf 1035913685262712860) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 918828887755554860) (lf 11879702695) (lf 11879702695)) (node (lf 102157552558725185994768402) (lf 119860995244116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040902830) (lf 108864402407486) (lf 16040902830) (lf 16040902830))) (node (node (lf 5704491029) (lf 109960491614280) (lf 5704491029) (lf 5704491029)) (node (lf 16644513974) (lf 8265060179407863906358) (lf 16644513974) (lf 16644513974)) (node (lf 136354476007624) (lf 16845586458) (lf 136354476007624) (lf 136354476007624)) (node (lf 892989) (lf 7305676342096147333132) (lf 892989) (lf 892989))) (node (node (lf 6375596059) (lf 6715389547731715719196) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 918844280247222336) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212065) (lf 1130512369530224682) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326251) (lf 7305766421785276301338) (lf 3326251) (lf 3326251))) (node (node (lf 127005875298467) (lf 8265096193911231774748) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 981894675970048072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608643271) (lf 93468823470106) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375457) (lf 8781532989073698357310) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95118293049477) (lf 11543830572) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 1026915279752052780) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400518164) (lf 119853881704534) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 122059079008326) (lf 2023635) (lf 2023635))) (node (node (lf 153937533730838) (lf 116557292945492) (lf 153937533730838) (lf 153937533730838)) (node (lf 4094124077) (lf 119858981978166) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 137998104690700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 210014103650366) (lf 8191264172823892541452) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 4362346527) (lf 7527091322972686172188) (lf 4362346527) (lf 4362346527)) (node (lf 8412670172896167502018) (lf 1117004865827602496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191840) (lf 1071971068376105040) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522875) (lf 8560289137286418513952) (lf 3522875) (lf 3522875))) (node (node (lf 90067113590792198824411146) (lf 8486511165991677591580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 1026930673317609544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870067985174806694) (lf 122056528871456) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 8560289168072744091736) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 7527109346167288709164) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 1117004865827684428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355080077512) (lf 111061815083046) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 783713206245867654) (lf 102263910383674) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1458340) (lf 136350985551916) (lf 1458340) (lf 1458340)) (node (lf 1777753) (lf 8486529214475047567450) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 6124994649384040972300) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539944263818) (lf 1008926172627337306) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 12482773050) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 1130534358420930582) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 5903651740395191353366) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 918820090991345692) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 1026943867054456896) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304280612) (lf 10737680404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260747) (lf 8191327237512327004198) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 1105931) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 1035922479140831276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 136353133035596) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 118759067680816) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 125353654517824) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 100061330014262) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901717) (lf 1117018059967381604) (lf 8120901717) (lf 8120901717)) (node (lf 141303956185273) (lf 6272613637970259607564) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87971467575436) (lf 126453166194790) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 1026922976333447226) (lf 14161600707) (lf 14161600707)) (node (lf 14967062686) (lf 1130534359092019232) (lf 14967062686) (lf 14967062686)) (node (lf 3391773) (lf 7674728322658879438870) (lf 3391773) (lf 3391773))) (node (node (lf 125905692565667) (lf 900805694495195164) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035269) (lf 8486421118188385828936) (lf 128107132035269) (lf 128107132035269)) (node (lf 1062977070777794724) (lf 96767089967126) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3424599) (lf 8781505959779352690736) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1400971) (lf 1116978478823964700) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 918828889097732140) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 123159530176596) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 122058542137406) (lf 958563) (lf 958563))) (node (node (lf 5838921751) (lf 13422362635) (lf 5838921751) (lf 5838921751)) (node (lf 34638576050203) (lf 8043735279319965663286) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 16845717546) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056429) (lf 8781415867995595816972) (lf 2056429) (lf 2056429))) (node (node (lf 10805829787) (lf 7527046286976412385308) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 1008916274136809536) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490641) (lf 1130534359763107882) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522861) (lf 7010510433512864399392) (lf 3522861) (lf 3522861))) (node (node (lf 1035927981061849222) (lf 981870486714236956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981896882577490058) (lf 109958277021768) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135805324288199) (lf 111061009776666) (lf 135805324288199) (lf 135805324288199)) (node (lf 3514795) (lf 8781541996272953114686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 6346382602072256233604) (lf 100064618348598) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879678096) (lf 8265123224305089069100) (lf 11879678096) (lf 11879678096)) (node (lf 121510599237829) (lf 123152416637014) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056371) (lf 127556905664586) (lf 2056371) (lf 2056371))) (node (node (lf 50031738740763) (lf 14228185172) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 8486529194683838267446) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 1130496974353940492) (lf 6510321755) (lf 6510321755)) (node (lf 3219847) (lf 8781623033578455236620) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293661) (lf 8412535038512355262492) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 1026937269984591936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 9395404812) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 855785095276511268) (lf 3375425) (lf 3375425))) (node (node (lf 102816082665643) (lf 1026906484061798428) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 9150620998433449492552) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274597) (lf 96768029491236) (lf 7047274597) (lf 7047274597)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p32344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a0a884c0470d9e022c39086ff19ae14fc39a90390205441e02c8047048e441404587210dfe1d4466f8059048e067c31381f90426333a882c0a5199d440e0f28cda9a630794698510182da0af4074c04b01d143fe3678ceb20be33a2685c2c719b91cae0768d0a81c30114045872b01c143f6056808aa1f720c43b650f9816e15b40c950f7814a43746948ccea1eb433c66f50f3829a054c69050f1903e1c5a814c6710db640a440350d18dea20be36d9029105d1c4e3f18713105e1bd2821d04319b1433633890d10fc5430e01e807e9ad3207c3a84d238da2348c6614d45829604a46a1c08b00d61e5638f881d0e291c2e3ca808b0e161ca26a0c723011534f604583890e461e4640687909a53016c36790cc9a4707c45a84d118d9e14fa681c05d21851c1654c864b15350b1e67a82c70e0a351a67ec061013d1c1687390cf04c6013437086d10d9e0aec86b831b03b602540a4817102d200b40cb81a502860f943828cfd1a6e34a46818d431aaa35a46b3812909c208544b24cfd808a344469e8d230422084c67e4d3d808a34f46a24d118dc2050c3678cff1a82349c69a8d591aba085c09484e112c91c160b68095219e344468a42c784c6013416381a50e0a351a3b0cbaf0c962eaa395c72b101a1c8a13ac08b0e4e09d43838760a1df015402b8d26a1bb02b46764d478cfe0a72163c2c704c6013433f90f303b51c1615d81da858f1b7c131805b21de08e467a86cf002e00a401690d321ea02440a4817102c6020c03f83e507ce0494163816d21e10b1e01490d3032e1b7c13190ef0472015c12682c7008a1c1469e8d291ad2359c060842f09c2189c1ed90dd02051ce63ff87389a7b08446758d23849a015c367842b0c4e2a0c0fc87510dfe1c8404580a91a42138469e47059a86348c6988d471a8a03040548704a1eb098c368831b1a330aec67142c78dbe098c87782390da2344418d82bb058e3462688c02921a600b4367817102da0f9468b8d111a1a346c68e82110c4e138454150f1a1e23452879c2bb053543c669a8d551a4e35746ac80a9048e01540608705885e138438250ef8da206b410650ed85460c4a875c13921b543a640f8734a1cf1b7c368823b047e017c12f90e2a16f024485b50e5847e438e0d3820c8f3f207c390470582061cd439c86ff0e0a1c843cf808b000e0f5a870c1630da2437e12c8316a1bb1ce43ff879ea1b71b4436790d980ba047a86bc6d121ab058c18b50d382d242d2868c831100d433e36890c980be4322866c3ff07c51d2e383874aa19720cc3fac8250fe9038e15e80e2a1871b4436790c2a193097c10450c78da20af418950c580ba430e0658122a1831b440488093063542fe0268263217b06940ed50bb85aa1b1a85cc04d04c606940ee50b781260c5a85ac6d10d9e404e02e8122862b1a448094313862a0274189476b86c6148c24047118e221daa0d8c1af03621a1a859c0df03a23ca2858c4cd215f184c36246b188e61edc358870f8e1e2062856c50b02fa153a855c0fd026542a640790a78e2620bc852c6910de9420e841876c8e1b204c38687830641423e143829c8aa31b6c2a8908f1045428e35382d50d9142860c284ad0a9d427e389877ea13b1dfc84dc713105e425a84cc1a7007a072a84bc69d0de9425619182af21271dfc3b1c8310ec542462a687b1211f20943ec508d8d121ac2845c5190dd1422606f82ae9017202c33847418e821ece40a87b2a10f0344343472f81f21c3c39750858f961f7c3ba47af8f5e1f0e41887c2a10720c440750818e1a1d9c15747bb90621eea83fc6d105de0bc414a820680e7149c0398189028541f60da8261040d41ee35184ad20f3037c24d507784ba081a83ac5230c820dbc20a507389961be436250718a9a41be40988150fb541b62db86e7090141ae34e8307055941a634684a3089e11c2833c01500560de2832c1a9034e0bca831c2ef05e6017c0d3825f040d418619e83dea0bf018419e83e4a0b7416c74083a31ce9417637c86cca0b7177c74283a51ce5416637c861e85e71b4417945df875a0e8473c45d78bae177c343505785120a6a82ac68b0b4a414e36d87e7102a209a828c1a903561a1a1c7c04f071d413e03083e4a09b191454a504b8a3e106a824c1650a71411e35286caa08b14b42a8504389b640dc81c41958a3e107a0c7c1950122063a820c4cf0d9940fe32286e8a07b02d413e43df80c20f7a2afc5710ad21ba22aac55f0aaa1ba281dc44b012214ea81ccceb09c233c281ac061066e40d21c8c04f07620cd41c8503782ca158429d503587f60f7a819c6db0642208c4128780a06307240e0802ea05f1a5c26286b0a05b149c374502b8a060f4431b84e50db61f0c814c8311041409e0d68204a04b1a24357859f204720443f2c8250fc9408636d875d100a20a280fc645203b147c374501b8a060f44275501989fe139a80bc0d302811106220809ea02b1a2434885f30bee17e432490138d5e1bcc808c80f201f20c4417500d8d121a5425986b0a017034c08e50098d0219dc2f985ed04ca076a803d00718be12946405007895612dc62550058d121a5c3585003a0060bd417e8998a00726bc17c8b1ea0032e1417d8a709fff0bf417f8a429ffb26bc17d896c9ff7116c22e802e85c30a0c18182f505c13fe627f852b08aa1392356c6890d59) (ReplayFast.packedGroup 6 0x1543688cdd029233c40238429018e207c390808b04e62c52082c6cf0a7e0412083c7250115041601a86cf0da2337c6708cd902920b7c37640a3806a028a05fc42121f9028e88d815500aa33746768cdf19c2011c056842105be067c0458721103e1cd43a881f7041e084c1088ccf19b6016c01e80a3015e334c03f80bf024a0402051c2df0d9e14fc664403599ae339467590291a9a0414370867f0ce61bac1698b4502ca041c4068225028601543678cdd19aa33d466c8cdb199e011c153842b006a04a405189811a8a0f444bd41078cfe19cc37582d3020e40a66ad810499931b7437085790d9e1b440a48cf119da33642a48b42968b096c8794ab385be2aca083c10719bd1bae082825b02de43ca082ccd719ca015466486d1020a017c12a820d003e08241078225101a05548838ceb19ea10ac66e804716890b7616e82db0dd640a2883c0b9013d43ce67a8d1f8dde33c2664c10504aa19625a2ccdd19da336c667824f006a0fac05387958f2a01b21eac971060e261a083c2df0da2337466a912519e9041666f825b19ae1b3c3688ce519d633d416f8627168a34440a440c78f3a1d4439a84e119ba3394664819f05be0f540fe8d1f020e031c0824d5199b202ac6764d1f83ee00240cf81071a9e13846a8471f8e3e347a6aacd671aaa189c6b5471f8c4e345221cc08b0e3e207421c46ed863e2c52314d0f3220d188e3448314818f0f5c31186290dda144406480c7221d1e3e3c7881f0f3944a602f8255013d0f8e03083e2a24f1b3c8275125854e2ace3138ab2a2470b7c3138b52a233055402a9118a2430a9c43e511f90661bc288ec2650cb1446e122824f1a95446606082a701c1089612a8224a22f007c04f47ab8dde35d221cc7ab08714456108808887cb1b4402f8261041a00b436783e4a227098432c47298e52022a888c2dd05b640a2887c2ff20510f5612582df0016003408383d503f944361af85bc9adf1c7c0454d4d9ade09441298d4c9adf354c1278d6ea1df43bc045510b841e0822404c825101219c2884c307155143ce18390f2a20f1b3c3688ac106122c5287bc2df0615356e04e86589aaf1b8436e805700a6016469a8cff1ab2355c69484950af2356c2a4890aa17b027404c90bca1e71b3c3688305155543be39287ff0ef1438e048809d04f9345e6b182a71a2d1cae3958b1c8f3f003c045879f0df91d563ea8754a18f017c871480d834e431a3c6c80d0f19089602d86d1044a082212dc25b0cb11e563ca808aa1db1c8404550e19aaa0b7c6b14d0380be340a86ecd09064d431e368805f0446082a861c2df03ed430627f84550a56139a68ec0b51a39427e368906f82d2437a68ec7010cfe19cc8708d1d05a5410e02b81f692af1a244ab411f80ba1b8436786d104ae09dc04880b1028e047a81cc2fb04de0c9a691c2f5060a0c82681c6d11a053486419876f904a1dba38ec7550faa1c7268ec25704f93436058822f04ed342e02d80b1045e430a684c7b10f05341e0dc829e9a0706b412e820c99f7095c0ed4cf98d5e33de36d8811104a208a409c8130e561d4a358c68908a212fc28086b08e1f1c3c3db4ce3a0de153a4abc6910d5d204e368831319c9200641987c5904a1f123d8c81510251c9e393808a8edb1f043ef88388e9f20943d8472b8da21d3c39547538da22c743a7c309060a2b223a4c321213e1db2395c30715651c8e34d852f0de91c1e02e86d104160824014809d21691c160af90ea8e0717ec812470182ce340a37fc28306120b8a18dc029002a072c14f40898112338a0a4d03919ad022613580891a161bfc133870121ae1b8436786d102821c0c02682bb21820c6c0ed809502e2005c03f814912ca255c4b180df0a623472381cd130e5634ca380c6d102da0af418d46ff84d6342c13386d102d20c5a0a4c1490dfe33dc0938cf88dff04bc0948d0682933424690812d19f5038e025816d01c5022604480bb84ce1962044c271011205241218047219e1b3c36886ff150628ac0f4910301fe337c6798cd7033e42d40fc8029002a00ac05d87530396413c669880d0b6633ac3808ce7065600e400746ff84e233d486787030e0a1c1c391805d0dfd1c8e8798d0d0296343a383c2710e0605246818cd702963362382c1491a6a052c0a68d271a063452381c27119ea433c86390d7012e337c37fc62702921b3c66a8ceb02a60f9466b802b216909c61358270858f20743a7427199ea43dc67a8d0b04e202a40238247058e410c66f805701161c8439187270dfe1c0c38387510e92200486e82470e0a09bc6918ceb0c4e194c3b0c5c10ec1348e367867b0ce60f3c82f90ff0bee172c6914705833e015c367867b0ce607e43138ceb20be17dc38250dd833e015c02382470da2083c0fc862721fe172c87681d2a0871b4402f825f0412439c11491029aaf1b3c6ac905f1aad09c66858cf519b2440412386cf02c6435c049809704be062c09290f704e2439c03e90eb07c633ac87790dd19be335c821862704e62e62877d0ef221143de215842d21fd09c636883130546435c12f8097008e091c3678271079e0f9487b802b21a643bc04587230e061d2466f90ff033e172c0e9427184e233aa87ac80d0e9109c609290d704be058c880824700b2441c87590f50c4e09c4884ccd519ae030488442718d9e437466b904304e2)) (q (ReplayFast.packedGroup 6 0x10c42a94ffd88b213d26a7c5011a9d3c5668483229d8b06240c3809e9d3718cc3744d7599ee1ab23bec77d0f9135ce14482ec9adf069c1034d6b80b2015c6a84d678f621fda6afc05500a60bf40bf81349aaf43046aac7c71aa71ec48464d518b0618ba6a7c45109d5353602c842b0f35352e02d80af013d352628c84fa9a8b0cd41d9838e9a7f00fc0404d3987c6413c19b81949a6b34d471a82531c8934de05b809e9a6b091c1228e629a6714840a3457b8c8a1072277c4ef0c4915d62bd86e50ae934c62d9837b06fe0f0428b84829a3f072c145829c9a3b0cd41c74d1b82c6064a68bc4db0a7d16562ca86869a271494374427b84b209ea1a0c341067e1a1a688c55f031d343e19d83789a1b1f2c3e384e499f711442724ced850e0a6a675c0b904f90ed61da839299bb02c413e4ccd8ac2064a665d0930641332604e818a968b148c3744ab3862e0c64555c28f05e52a8612c827c93031a0c14e483186760df2416c523090520ae14c8686905316cc413c6c30c3d209611a86e8904700b41bd48218d86135a40fd05103952076133865a902b0cd413a481385120bca406c7890db5202e1338316900f414c2d148058b660df2401c16d01d11ffe059840d01051fe629081448fe702dc0c647f18db61fbe3c4832286770cec19c86868fd300f411a841301051f9e133831885a31cd43d6854c85930b2433c82d08f2b014c3ca47df80ae430a3eec5291aad1f562fc905a8fa71b4483145a18d1616822d1c68b0b45040602a810080db014c03641f980ae07e2081c05502050e26024838880d3014c03443d980b20f621c3c049070d0e2e024838a83a7011c0e943d780b20f5a1edc05907b501ae029806a80df014c03744778d1a11da23ac68d08e911ce346847283fb015c0fe46af8d121aba359c6890d6511c6346847083f7015c0fd47cf9ffe3ff22d2c68b0b491676345859c8b3f1a2c2cf47cb902a202a3e0c8150fdd1efe40a87be8ecf20543b3474d902a1d32396c8150e591ede40a87e68e6720943994759904a1d6239fc8250e7d1e6e40e8d6e8f1720743cd47898f161e223bbc78b0eed1d7e3c5875e8e8f1e2c3a347318f161cc23d6c7df0fb91eae3ef87ca8f4f1f7c3e047a58fbe1eda3d1c7df0f4d1e663ef87988e8b1f7c3a2479d900a1fe23cbc8050fe11df640287a48ef720143cb4779900a1fa2338c8310ce11d7641887f288af1df422b47538efa200a3a8c7ff0fa51bf640f86fc8db720b436d473590561b6a399c8230db51cae41086da8e4b20a436d4709904e1b6a338c8070ce1144e3e7851288af1eb422b400f8e12003a37ec6fd001d1c860268cfa8e3f1a94858471780be41f2376c05f20ed1bae320904c810f016c043408380b6020a0edc04d03b50f8603083e083c701340f141df809a077a0eec04d03b9078602681e0841b017c106420580be0812103c05f040d082602f82088c53017c813420b80be082a177c6d105dd13de36784f689f31b3c27c44fb8d9e13ea27ac6cf09e903ae02580ea8103016c040407f80b601fa042c05b0109039602580e485e31b4417842ed8da20bb2312c05d2015047602e811c8237017408d412180ba04821c9c04f07250e5602783948c430cf41c744e38c821ba2073c04b01cd137e37d86e8885320143ae43d387a604a40938e9a87a73b140968f14872f159c16ec56f0dd109d602783968497059429f419b816e111a0acc7d50ef5048e55583051581047e2978a72817f1df43d140a3806a1b4412c8317012209f2045c81d0e6500d60518035023e33ac672805902be436c09290eb0e021b3c6708cd5220a333c6698245008a0564019812300d21c5c40f8721017e022c6768429206e33c2091c20f04261c1c66f411f806a1c0466a8cd901da334a051c0a3009a00d402e86cf0da2047c0af81230052347467d411f99ca028c12b804d006a33ac12d8cf5023e347c02e816b220d047e6818cdf0c4e10ac125870119aa011466c814f00b2095c6768d5101161c8440f87510f3a047c10781f9001a066c1ec8cdb07d6343466740a399ca00d4380867f0ce60b4c409805d0da233ac12d8cf50c4e337c12a820d005242d40b58d1e806b335c67280351a06447467580a319e908960d281ca83ef024429f403599ae00d4672410584c21972063cb1f06122b2a01ac035020a059468840a38da2448c66f4035814600d488d815500aa19fc33986d1044a025404e80c71a9e359c6ba8d39008e0c7c05487ab1ae605bc1698d1b0ea60a9c55082df0c9a35648858274818f089404e8095006a028c368810502de0b7410480c7045207dc6998d311a6d07de107867f0ce60b4c314911b02aa01540fb831f01521d4c1e984df1a26011413a44df808e09d20fbc67f0ce60b4c3688d4b199a35ac68b81f708430c1455a41f78c52137c27186d103ee1d4a16ec67f0ce60b4c88d86d105ba10846998d351a7e343c1538ab2884318a426f84e302aa0154368831f01521d4c1e9871f008a022c39287ff0ef2108431386250c42332c6a482a722322a8434d9110884305546a98d5f054e43da16ec6d11aaa438439542259a2204120fbc6250c420b745504105814643ca063c05f0dbe1b448728208814700d40518ce10da2098402f820d034e440c66e40a39ab633ac01a80a3020a337c67082df0d9e40dc01a911b02aa) (ReplayFast.packedGroup 6 0x4a66c08d9f1afe04a46ce4d819b02360c0968dd49b0304bc0938d80a49f02640478193245948a60278e4b0746394a7cfc04f1b6e0e8c6d649098a0e153a43fc87f0096026429e8dce90ff21fc06f88b1121248a47cf487f8132023c0c9887f0a7a37da43fd20d10fd4936027804b1ba20e8c6e3524b809e37e41d18deea493013c30283851cf1472e31e91caa48f013c6d5cdad073636aa922c4ff21a1490e06f8dc0a48339dc91fc3a31d1d48f632186e8a477113c238520d8d4e0b549065239911607444a0523783ca38fa91ac04f1d1a172c73a523386020b4a918cdbf01de369246cc04d009636f402680ef1b45235646c89090986235246cc4ad096223627cfc099011e06140c98df69e573e7c2478f2aa45f393c0788dc0a45b37a46d3804b245703b46e04857a05a215a914c0990a79488e6e792231bed489e04c9225811e064a911c0ed1b69488604d804f009a1a9490fc6590be94876183909724370c8490cc7891075222628d8113028121fe444818510fd481e903907aa42f36fc0768da4a42b37940f48de6a427026c047827ca423146c374520f8c86071489a829aa41b01340258287059d482e027804d2413162c2f952078f761f5a902c08f089542560a981552129480e8498322a4030a3c17747df82ce039239dc51b028d1c6e00c8021004e00b47fd84848203024c32e40ff880a0cdc1ef40098362076a000c2df04261c6c0808001001203fa38dc73b0e721d5438d87df000601a207fc24101fd47fe1a286868eaf07e43ab87530ca547f60c291fb9e2a1aca8fcc7b30f0547de76291e6a3eb1e743e451f381ca0b4a8f8c6d10dd147be34986aca3db09d41e451eb88b60dea3b5c4cd0ed547a62c1859ca3cf14842bc51e582c645d2234c66b08d2168a8f1c6e70281473e2c591cea3c30a3414f51df89fe14b427251dd8c8a01f411d51db86b60db401751d98c7a0bec0dd826f0441475e183917ca3ab00fc04351d38c961742754c0df1d51474628780d71e3d473e30885b6a39b16e4341829aa39706ec2d24f3f80c2017428d84f89d533cfc75483e91d453cfe1f583ef1e7d247e2978531123d472604b91c7804a076a8e2d1770a9d470e21d857ca3831a1414e51bf8d06072c14d51bd8f4a11c28ddc50d23653c46293841a9e171ccc40886b29d2f3c4478581291d2d468602d805f0c864682786ce951e1a0b7c74e51b9899212028dbc05b00ba14940a251b5894a46ca74ec05b00ba3a7478651b39aa61c228d8c09500c201748d7c53d09f13c3e342829e9e13160c2cf4e9580be3c2474a8129025a3c3a74acf0900b6017c74a81271d7d46b638491ab8f6240a28d4c05b00ba0512844c3d109c93d1e22884729e07018402e85171e053d1635190889e3f113c25384729e0f0f443174f0388b213ea74ecf07054e3c0c78f812f1d393c1e02d805d1e8a3c1c0978eae9e13016c02f805d1d623d1c0978f08a34f0c241828880a34b08ec8d1c097011a09f28d0c1c5047920be41786f29e271a0c14f4f0d80b6017474cce991e193b0e34b91a09d333a64789812d1d8542063b787649e97420441a4f0d9e1a3d2a8d0c2af211a1c4440d519f8896106a8cec52d09cd466e011809501d51f2e3e58834a09b41343845133a26611c26bac6891ae93c36786812f1d6d3a6609381291d31466612e81ad03b9465e01f8082a32b18e432587331066462a0d9c1b3036a1a1a8c9c7c50fb2153a8c8c1a503b9463e2ae853c876b0cd41da518d816a09da8c5c6990de5462605a918782c6027a8c2c51f08061ba2102c2550446069c10251838c0e2ff28c0c6010bf62fe28bfd0230d5d45f617d83229d4b160c2d14d4d808220c267bd175013e0174179471d8d1219a680282fb19ed0ace40084e685570aac33482b281ff084c07f41fd8b963a9207fc0690e3a410a006c15301820402003c42b0c4e093405383eb00d61c54163878b07b20f6c003800d1a9a03fc0fe517b84b20c628bcc7890f9945de3d68734a2eb017c12f809ea2e703448095171808200ba8b7c59122db1aa4343516b812619628b4c167019603aa8b3c62d060207bc176427f862e0ba455940b18162020a13cc27f012609e28b2c235053d14ce299864d0de1458e184900520221bd28b0c52700fa051a8afd00f0de145760e88f8ca2b7263417e8b10a2b316042cf51578a9e45563d68838a2a71ecc41a51518df21474374514f8a3a12028a6c3010e45452e1b18488a29319cc37451478902451634085b6a28711643b5514184be0c6289fc459090144f6265912ca2330bd488c513b8166112289cc33d07250e0689386e886ef0ddc00c8380a26f02cc04151358d0616f2899c7a50e6944c637c86e8a25f14b427f854ea25b145c895c459090535ae31a8d6aa24b044c40951238e9e1f942ce866b08e113b629884eca23711642435119860a0b92888c1c5053d443e144829ea217044c0a251078a5e12ac2a7510586d21222881c7250f3a18ba87ec6810b7216dc020833906f143de29490a4a1e70dbc2de47718f661dc2875c30105dd439628d90b0a1c31d1439a50db8e9e14bc861c7d90a9942c608984f6a0db0da4836507d8b1e00ba83bc52d09d1418e3d2905b90324232826c7b308e540a6348908ca04f097c18b500b8b1e16340174d5f8a16357a7ffc4b708e20d1c0a3841f02ea))) (q (q (ReplayFast.packedGroup 6 0x378c11f8de7042e21c421a88668703008420183e08073037401080392496350c1f0403981ba00dc0c6847f07320e042b78d430042449c01c438181ba038401b818d004211fc1cc801108020dec2d783810ab636b46fb438180420e02200c18d0042449c1cc836f20b246120c6c06307320134010801106f20aa40c69127080223ac6c688051a8637946cecde3242607946f34d438042449c6a14d8d87320aa40108063031a449c0088379080223ac9258d438ade4612475c399248d06361cc82a9004200441bc84310132023c475904b0a4e13640c686c3249523ae010801106f20aa420d48b1a2f2139a386c70d0d6521ae8bb85528a73136c29c443381c221ac47588e5092a10ca435c435125d20f6278811c8fd3067c87645618e9e11c2208ce0b207a367206ec00b01de33bc070800b0132023c0768df501ba39ac1cd8e810326062c2b885690ac21224744849511ee0d2c1a788e5121e093e320902c81bb002c0768df50132023c06e8192848719dc34282d281bb0e6449e80e1001603b46fa824f1d02108c435804d1c46026c04c808f00860084008818b024a104481e85af1c7e0dec12180ad07ce104c48a8d9701ba014c0198d428823038467786e90ac636b4744424f99de125c82d4037801600dc12780ef1c9d093e0258dc0806f012c6e0922d01c20264047824f006e1254728855d0325093e91680e1073239241cd92051c9900e6008870b06f500de1cc922d240a393415080391b1a014c01b804d1c2e127c916817501c20e6404c808f008600840088423074648a405385b3100a0dec1f3924f0316157426581251ca222c448c806b02b61acc38a881b0f361e24121824f064900e69168d47073202640478410806f002c9168d47073202640478033007200dc6c68e491c02104620887e90dd215bc0c9441180420044208883c8acb15ac2b286e8a0b7023c2af844a9c730e5c91346fd8a821bf241ec47f06f1066634a84990f4e416a070c04f0016012c6e3819901c249ca37ec5490865067e02b819f0df90386913804f0096371c05e92491cea026c2b6855d1ce639dc41e8e39009e012c6e3815b084a013470e809b0132090c05680e105460a9c18c8e569c7340f471c5249809e012c0778dc68333002c027804b1b8e06640778e74927b0084008851d1279066602792711ce649ac005804b1b8e392c67483990042004406f80ed01ba37bc2b3856f0aba39dc0cc86e924921914321837b0c3e4992924c425009a013c70e809b011e49dc924824324e9492693d804d009e387404d8043003e350487a924924f149ee04d804f003e015c93cc2071c5d49de04d808f009e02b493ac2771c7149260cf82490732074c2e0861d24910666027856f0ace33a41cc86c3099606649325271a4d6013c0258dc7001649c4939c0ed1bdd49c6027804b1b8e15842b68e77091a39d2937c5b724db1a04243526b8016013c0258dc70132023c07681931bdd49a602792679bda37cc1cd8deea4cb013c931d2571cca39cc1d48e78a4af495c737839b1d0936566ca839b1b210a96374852905494976121925ca4c3012c6e2925f8736372a92bc3a324ad052629480990096008400e86cf19aa449c85a849502922412152c6e30dce0a942bc525d849238aa6d7c399009633546e2839b073e372c6e885650ad61b0c37482a5811e0a92061c58b0b6d002e061800b009636ba92dc1f105c1491e37486c109b148162b69204a2bf1a5484651158e1e11c286bce3f03d23a2a7cfc3a5075639927a3c09b0042449c86b80349b5f36b46cd48d587322352435c04f0faa21ac1d08e849b5b125448a486b809e1f547454497811e125a3cac79501ba21aa6cec1e51c7933468548956927b147c1bc45cd9cf20e7473745c983ca38e2120c04d0486090470944e38426085c6fe44978816111a249d11519bd0e2e73e83ef1b290cce0899200862b14047a342a9804200441be864106f10a9622381a18c82187a0ccc02100220df42718378829b0e6426b40ff8d5a457c40740c58732187a005c00b0187013c6d6400b9b6a0e64005887f11aa135c6d9400b809a368c0258d9b1b4e010c92d8d9f029a03c46d985591b62491c7cf842307460e6c05586c300160e14249849701860664062805300b201546bf8daf1b3a13c407f4199809a368c04d808f048609f46d240c5829a1c9c3a580c4818736cc6d386c3009a368c66881990346030c6d087e3101e16cc2d086ad1279031606f81d28187068c0d08670801701346d1804b1b363344021883d12320a94154824f054e350407087910016030c062838b0b9a172492e42a999a20c52152c5cb04a235043c8838b00160ccc19880e105520a9492ec6ad0ce2203a92dc55d0ac236cc1d08db0a4b30e649025257873e39a241fc5830c6a167a2fac58b0b7117c62fa86750be12016010801110091c2e2d786e888a71a4437844338986013c2198e750732496a21bc64500fa107a219c433086e21fc1d083a3073625443598811101e20643a7900f0f5a495c47f850720d211dc238854f0cce114c076883f009a012c0218dbd0dea1bc40a7824f0b961c2c1c55257a4ae21fc1d0843511e20e6c1cc925b24b239aa92dc87f09ad49661b7861ea4af0e8c04c808f249a36dc07681932495495618290a4a4a714942435251865e0f5a6c0c5170dd1) (ReplayFast.packedGroup 6 0x204440c874f0f5a3ffa92ec7a50fd549661309188a4af06d40d385b8a3130834016904e9aab1a4425b8d55231138c67188834a49f12dc25d8beea49b12ec5f8524b86ca473a924c0b70895491e07d82eea47f183c2c592288187183c06152298d4a17b2905c64b17f948163258cb2a3fb192c63451b98a5a14bc620518f895613045e3518988a2477a8c2c47109320e6c2a647d58a624872208c7d508211ebe22887af1a9d460e80787228f5f1ebc23851818a6233428bcc52d19a145de3e187d6a2c7035c358515b813a064a881d0a9211942c62c4864b0c6142ae297854ea0ef069c2de505b8e464554484504b869e41a2822c5f70bde184c1c750418876133c2b9502f870a3c6a7a3c6130bdd3a961b285bc9cff010420f4e7d86ce107a736cf15200938ee1b98e39838e16f2718c7b112ad383e0af809e9c171ccc40889569c0b12d425b8c029bc3095413e4ddb90221ab26cec68b1b3904ce0bf81329b9706b412e820c9b5f05fc5d94dad896a12dc2508be29b3b18d42c19102848b12ac8d94001848a00026cac4c523f9363634e91629a63010469845558d2a1552152c2f9054917ee2fd91829b0709648c44d4382ca463a276c45509d934be27f90769a5b13fc82248d58a3a46e23f4c51711a906be0d787e8907b05ac41e4d2b8ade489a21bc527086d349e0b080e49a4b18d475247df81961f7a681c307212d1f9e0b887e691cb1be482043e580aa1b3c02c8d2d20be34ac02b8d271a0634941f28d2f0cf619cc4724cf18d9e1b44090802b21b2413c0b48034829302640278ce90d9e052429f8cf097eb1a2481744ef82d613ba314c25d0c5123ae203822d11d6243c041493d87c60f8422c8337090d24461f183e1005a0d0c858820a921f00641f048fd822613dc34282f291d7024c103802d07c123962e585f712851c3e387900c91ab044c1544871834a076a433c4cb0d91215e2648459229d20a63ac821c904317fc0dd863d22b1201612b81e08fd30adc0ef4795834a077a385cd6721191bf614482ee8ddb456c17a82f91341138e28084e28bbf158465e863b1875158631b863518691556252844f0939138e287850d138d125e28e8482886702e405a857488471aa42c585ec88233a142ef8e8a88032fec8c08bf485bb069c0e542a988b213da152c50521550906343833b0343164c01740ff8d2203fa0c6c1ad0dd9038e06580e282b7129c25684b318c1038631d859c818b16043ec87d70fca403c2ce85c30de100de31d9024801703840058037009633541cc8dcd07420e746e58dc5092e235449e80c51b9e122c0ad91311231056e02584c71b9903160258cd50aa900de025800b006e03149138db8829b149c0a340c58016012c01b92591b961bf44974037818a012c0058cd5006e03842b28399092e36ba062c04b001600dc070839924c2372c92686c3018a038401b800b24c2012c6e5924d0d860e6449e8cd50dd2416416b80dd8b66029e143829e8073148c243401d814e1aca005c0e100720374005803701da00740a640bd83ca381200ec0bd04820e6426a851d090e11640ad92690aba00741cd8e6d092a0634482839b011e008400888e507be399c1f584e11b2a376c0cfc139010100762ae8099004200747418e69092a24140c688e507be39f427083ef1bc2365409c811c831b49941cc81a105b9056e05e8241073210c42b6856b0ab237dc6f6839f054a06320a6c14d017b0e643619257086248140c6839f1bd900e605e80dd0072067c1cc803702b6037441492050072026c02684111c410926280845108e1067e1cc808f1be6125c22582410ac9056e01c80dd006e038400580bd0732067c0ad82490552125c6f984d70aba36b47414249811e0924913844b1be50aa61cc819f08fe0904374419f84820084008837d06f20aa4200819f24161aec26a44018d821364124c56b0ade37ca120cf4719b1067e026818d033e171c71092051bc9067e47e80d710ad056e35d8399099621fc24a815b121e182c0c6ce85240a37e20adc08f009a0dbc905844512223a142e38e20817b03b400540a790221404228856080871bc4808908c8073002c076839901ba00dc01c92271042492a01cc03901c20e8c1cc80dd006e24f40218f470ade029c05e8d99082638e205ec6c3017a03162d7861e817b3d1c37440a781ba15bc1cc893d01c20e8c010801106f602f40538d98817b3d1c04780110106190c71c40a787320084008837b1e8e1c2a021c399009a00840088de52496484c6f3804306f616cc0f28de28087360c202839924961b0c218861f20ea135201cc0e108620e6406e800b017a00dc019818d0072031426580432496029c83a861e814f01346f28399004200441bd85b31b39010e23f8399004200447a3856f0aba010c1bd870b074639fc91f83eb092a2392021c55d014e018c02983a3084610c41cc809b009a010c00f83e72096191410382411c4e39fc718923f065e09240cf815b21d90906029809b009a010c414903d048238547208e3b1c5649740ad832f0fd10906021824109c61e52062d22701890e067138e4303ca383a062c3990042004492586c3018a0dec2d78400818b10c483a80c48073037401b818d08fe00848938039070210cc1b786e90d82489c062c0c5249510ce01c8432880300441cc802106f6018c92585b32426)) (q (ReplayFast.packedGroup 6 0x16ea8cac6952369459e8ca864b0b12459a95fd2bf27254e861d4854ca0e341c4846539fa73e18fc31b8a6ea73f303c31c8a54a73b4e1c3e9930b0b7a005c3739398a737114480c5399828205140578082a72f114480d5077a0ee081c9cac017005a0de29c9d3930a1213fc60453939816140c6275391a70e1f4c2dc516d8b1645b29a6d34d0c6e18e452c519d88a246729c7d38f0c6e18e452d538f985a18fc5464fe18b1e16347f0538d98d618e4538538b85f64b329c4c5270c82006403c837326c14e1e341858f26154e16283850119394e0e1378320a6ff141c2808b94a49b0aec9bf5225812a4cf28cfc05b00c202348cf518f889e44ca6d6d24d1b5a463c91247af8a021eba92bd25726e94dfe026818d24d34dac1764203803e06dc101809ea49b4dfc9269268a70313fc62c5375a6ea3f829bfcc4318c212bc5e5537380ba0094985526997e6128c64146bd811e1af2912cc4d09522f5235ed269089610522a5c5250d7a0dbc1b08375051246a414f81c10fa6152c7f0810b2449430e860852b21854dc634491b2a2ef13fc2a6917709d1489e17d8d948d7b149488d852526e61af4144848723520a7c22d845d039240c4047922726e11af629286410d7a4ce29bec3d126094dd604d8206a6e7149424484d7090e117422d86850d0246a49b986d10df61ba49ba85bb20624dee027808f08920f1a9bcd36305de4dde0b18140a6eb16c414f53738c821494244848709ae46a4340845b08ba43cc2db83c3082a49a481853718106051a9b7c2ef05e2017c9b5536d895a29f27f1c05d00be0bc27f0d36b005e3dc6087930a9edf12cc2638bd89edb2a1c8608a7c8a9746a40a38141232e043c047802e8a8b15147f1854b1ee115162a385451ed915267b78fe10a923f9a9b5c295052e00ba9b4c58f036d4d9e34b8695157d4d960c98142a6c705040a280af03254d86827841ca61f4c3c169471785da1c5c343535f866e0f82994d3290c6e18e4530535d886a2fa295ac4c325694d6e21a8c00a6b31624325916723154d5e654863915094d566638639153d4d4e9a986370c72298a9a9ca9d0c7e30f29a8c6e30d894d3e30786caa69b2a0c31f8c24a69714bc5c4534987a24b8a959c67708f61b1290dd21b0de545162db92b30b7d1af624484870d7a45129a3c639151d4d162268480a68714c4229534186024cc299fc38f0be54cf604e817120fd4cee320924aa673190496a5337a4c20c1c90d530589fe1cac3e187250f3a14b469791df01f619ac333862f21a207bc98253358a5e12ac07f533395e6140c56b528388aa4a0a998c6a7051e47ce17682ef031a042c08791f28eb71d6c3c18321064e0c040ba82ed028e07bc031821ca65f1ccc3c08326a65b141c27f8c54a65714bc8565329987618fc54d53278a1614244e653258f8e1efc83d53238f7e1f1a990ccbd0c7a2a6a98fc50909fe30924f7c50b09fe27ba98ecd5325dd4c6e807914c8267142c099527d8a5a49f298cc50909fe308a98bc3070e454c5629692cea6271aa42c986869963329427f8cb0a62314c42968c8293fb4c4464e850513f94c4627f850b13e54c3e0c682eca60f1a0433b9306a61b148c03c8371083d4c2e17982ef04be081a57ccaf909fe2bd2615cc2b0a063252984c9a509fe269a983c1d70bed4c1618082f0a60714c463e530181f60bca671cce321194bfe1a38486a5fb408c35652fb8d1246b297cc20104794aee31a92baa5ef0a3c18682eca13b4274191509b860e401493a880f0a86426a97ad2f50a12142c4e552f5985614444fa52f38a2e1164978c041090d4bbe29687c7106a34bc976d0a521d703ec87552eb84de40ca974c64b1866432c8c552e78da20a3c3538686a0ef41dc1034ae195be13fc57052e594ce13fc534517f8c6a45fc8f452e39866432c96752e18c7a1cca96fc34f25bb47a48ded1bd0fd54b6e280850d184541de2c79076a5b318ec96bc35122654b56368902ca5a71edc3c152d180820df2967c64b0d321bc2966c45122654b2e1a89122a59306ec81252c7896e4b1634892c385f646ca960c2fb0e694afe280850d0a0e308295ec0af00fd4aee31c8a3ca57307bc6a852b78a1a1c92381c5810d261c0a8c1c2ef211a0c048c1880ea0fb16fc2dc837320f94ad60c2886aa30b1eb43d387a50d36113c2979184a5671a0c3e952b18d520b3a957c7892071416e297905aa2671a3489952ad86024342385c70b1aa14a9e3dc873101f129b652a8a6d0c6e4a9a955c03d010d23f628d88fca5530f848ffc34323fd4a9e392879d18654a9625284b718f94a8e31a92a298671624325862a94bf30cc31e863b14bd30ce549863f18654a8e31c863714b9087e810821ea54300f4040529f82fe1fc294ec30706454a6e1358238a53300640405297a0461aca94ac461023213da949c33d07c14a461838adea51f0bb40b4811ca51b160c31a928ba0a6167a944c343209d4a1e2588c02a50b1a942fb52838a6213928c0ccbd1802460464752818d3614c4868527f82fa26a28c0c607230149f62978c72a4f705ec93a52798a460dc42434c7f898212bc63f5277860639b293ac3071cd9091634a8244a4e7095410652718056413a8c4c09d2311430e3e290c2a4d710f404f52698042413a932c1750645437686e908c9aa318d46a852618d3a0c1c3794fff8a4e) (q (ReplayFast.packedGroup 6 0x291e25c82890c2a14b427f8a470fb215342a7843102ea292c07d919d0f8e1ecc5244a4ba3c64e42524c289256a4dcc30a86d104920d1c9ce85bb053a043c0858c0b079a0f1c35d834090d70d2c63545538a5e31ea00ec553003a1bec99c477b9aa61fdc41a93588d7b0b448ce44c181f61bf21bcc2890c824e4408792b526e63f842db85b906be40c21a5c52d0a0e1a4425b8d530f8e20d48ce90a505a303ec18086fc803b152c1688c5f05a24e3c2a592bf0aa60de400e8cb7174630b45f78a8d249e0d2c9c543798d1a2f9453f8b950d7a327200ec68d05a24e3c2a592bf0aa62fc41bc85f9003a30c45b78a5b097621aa00ec5f9069632e425d801c86f3152c2a98289257e0b445f8868d271e0de407d84c118622dbc52d86bd8d2212ec96144c187a20d2c6d687ae85a3152c95f855305120b442fc86bd273e29b43bd8a6f17a22e0c2608c6c8ef717e4524877b07a22da46098a5509831a24260886a8ef717e463784c10d661ec497746bd85a217e42a592bf0aa60a2434686bd1c0a1dec655934d173221ac541477b9c0a14b452388110d66300c8488c3c8d7b0b442fc854b257e154c35e934d0d1a292c25a877b16da30a452c886b85f63c2a3bdc4b5069610d48348c7b0d66205c3bd83ae8d7b0b442a592bf0aa61a342fc82890a5a1af425a9091148e2044359935310d5291e228874f0f8a11c48ce834701f64e72435ca6316ee0bec81546bd8bf21af45e28b57148e1a4425b863905f635d235ec3d10d790b462a592bf0aa60a241bc80fb10d64e7c5368a4d0a5a303c5378bd1170631b421a82fb0d1213041684a6d98b22dec6048a670d120bec9c34a4d949229345b48c1314aa1a2426092c4949b14b41e884351b5a45da524cb59176a29245ea83d105f61a24982486b8a96154c4354a4b8d1a2fac52592c716b921ae144837901f64afc4358ca91c0a14b48ce87c50fb215349ad8c3a90d74afc144837901f621ac61392bf05120de407d886b17d20d2c21a906918f121ae22893290d1a14b48ce87c70f561f143d887b30e6a1f6452684b510d611c42a683a90d6630fa526c6bd07a22d5c17d8a468d7b355460245538aa60a2435e93390d7e0a7235ec54b0d7a317c35e8c9b0d7a30bc35e854b18ba03ec95f8a4c8d7b154c221854b0c1e1af462b93290caa14b45368c6b23fa304421a8d7720024eea536cbd1176a4d245e746bd8a96317407d92bf0512154c307868d0d7a4ca453693ac8d7b152c2a9860f257e317407d86bd17ce2db417d8a5897cf152c2a9860f05124afc62e80fb0d1a1af45f3834b086a41a49e04be797ce292c5ae82fb14d91af614486bd10d646743d58839262935e616a908e8d7b1af48ce4c5d85121bf43e9907720ae0b549d546bda65230043d588390f921e749ac8bfc8aa7154c29393890c82467c35e835f18a7190492b82891ae60bcc0b4810f1816415c83e82d5003e314a605c1c1237240c22a9c5530a964afc62e938f1816296c6108b6f05121a3422882fb06f2305c39580fb0a621f0c2734c5d8a964afc2a98c5d273e29546048bb516d214b426182fb0a6e13440c28d79238931762a592bf0aa61a3462e8b6d269a29645dc82fb096a1cd48c28c1498bb154c2a592bf18ba0a241bc853709a203ec7fb502b830a47127fbc4b50a5a46747fb87c70f8a1ecc3ec93a1049131763468a4716ae2f0431c8c4f85f614b439984b90fb2061448445538a960f9c144837901f614dc26885532186310c5348c5d189e2df45e5853108aa12c417d8d792055430e1f3938f0a964afc5268be514fe32645ca834b097a0bec8b34a4d8d1a0f9c9c78451149a0d2c25e87af22660f445d182fb151929365f78b5f17b229342988c5585f640aa2a9c3e70a960a241bc80fb257e154c62a8bd3086a130c86d90c307a231228dcd20d18a5436e26191b922ed31562a9854b07ce4afc4358c550c6e18fc5274c558a960f9c95f828906f203ec2a9886b0d1a042c08793bd18aa293c17d8b6298ab14b422883e7257e4e5c3e387c50f661f6429b84b909a20394239854f01da3d02629c28926e600bc9ba809b063235ca435c52d2121154e2a5828907ce4afc9a6886b16f631545e48a67030a10d417d84c30aa61f643eb87e10fea403c3c4935918a64ecc948832290d70f9c9a6854b257e436c43552b583920a7a435c68d14962d7425c82fb030a4d7443550db8d1a0f9c9a6854b257e0d2c21a84b521b6459c95a8b98a1b72a1417d8b9aa0d312d486d9068a7832e2417d8a72a2cf1a3414493730da21cac899875d089a113c14f81c900163f8434386a518ea459c5395091869610d425a909104914efe3e387b304914ef639587c323394eee9be8c56a62b30ec613931518714ee69cc93b7807e05129dac4550a5641ea9c3cbc9086a4ad21bcd38726161f4c00b802d06f216ea35ed3890a4e190435e8fe10b6d4ece2c592e70d4a152c87e86e309a21b129d8c18d275f0aec17653ada65a1cd43d58c6b233a32a29d5d14102c6478a536d3290e6a1eac53693ad275d29b69d58a6d14aa0f44533514185e645041774bdd8d322f729d7c507233a2a129d6c5070e561d7439a87ab22ce467465353ab8e561d748b38c68a7530db42dd53a78a1a30ba9d2c26f24394e8e0d285f2a72719547db511f8e66447a83bc2f305de097c83b51b58b16) (ReplayFast.packedGroup 6 0x459c3d38ac9141e03ec14e829f05aa06e45d287d514fe296c5098a7507a214c427688011a051f5617d8ad915e64ccc281826f0faa305a579c2fb0c6a1a2c5e287250f561de46928347090e113480d8af309cd2b6617d86350d16308456c826f0eb640cc19087b70f0234943ac83f323b1295e53f8a5b14ae29a2579c531182d2a4e95f82fb152528465088b7c83db0a243d3852703da2b263d38ae715922a3a573c28922992b263d3916715922e9256cc30715e52b265648ad59936140462f4ac985f618d43458a938e56403c57d8c9b190214c46814a5d81f641fa52bca75094e1eba508cb8b094e28420f6c29f03723fdc5478635174a0bec5f8826f0c1607b250bc2fb25d528465ca87af16dd283e29291448fb703ec0a043af8c160ebc8e547d7a2ae1bd23e3c29726151ef631690cb0ded1e9e00e91770f8e297c3de93190fae14dc5d387db051249f45078a110cc2285c64287a720f60a7416a8b00942f198436883d125c6477c6b887ab07be0d0c1a288390d0e4b9c68186a515fd284600e91770f8e297c3de93190fae2e9c3ed927d14ae283e1448c1908aa1e9c83d914d15b11f6e639927d0512061425691c50a9e19843ed87bf20f60a7416a8af48faf00748bb87bd1aee1f1c5d382fb14ba2b2454947bd803a1f1c52f87bd14221a2c507852d09fe061452b82fb159229e422a87a7095a41ec2a787d7142d2b260c2852d07a229ec52cc4ff095a464c7fc4a57830a14b427f91c5095a4df46474a0f8a5a13fc0c28a4b14ae11543d384ad20f6153c50787d7a40e1f5a523c2fb101a475a508c7bd05121a2c00e87c714be45dc523850914b22b248a68ae7142206142568d5495930c1c34e8d0321a220e49e087ad21412966525811e948f305452c852f05f60a7416a93a515a91ef692582890a5a291c5c784550f4e41ec8a68ac88f4f1a6c29687bd0f4e1f1441c90c105a21bd2523d24b0f8e0a242c18c5d07a247bc523914d1595291e296801d0f8e297c971828926e645dc151869d1702149483f80fb1a5e1f243d5879d107218bc52386f4970331545c080fb0d4a302a62ec28918ba2aec8a6c2d5053931765b584550a5a0a8c83d8c5d0f4e03ec41c914d0df9492e8bb8b9aa3df12e43d747c7803a1f1c8c7d3210c7218d454a47c7a31e03ec8bb801d0f8e49f45d38ca3190e1a6c86087ab1072340c37a9341160541de1a385a28f8f463c07d91770f8e047c5218a7b150a430427f8185095a464a3e3c68b231e03ec8bb87c723de13fc86182891fee0a7416a9076a40f4c6c99851ef85f61ccc39588330f8646e468191ef218240645778667255a4cc28f7cc79030a12b48e251b98a5a14bc63c47c7a3722e445cd845521821f1c3d587bf107241ec391934115952b862838ae0823f14b408f518f8512463a8dcc52d269541fe0a09363013a058c83f518f8a4e4de2316c5830c5946163258a98a2ef044c5e886850a364de28b3c51b02264516144937897a3044c5e890e4a1b7146c08982890dfa4dcc8a0933d02c613e42038142a187141c27f8c56a123141c27f8c50a0ef31e45428be915ee12a406f818520721d3407b5069974e2d945cd834f08a2182c96e4c5598aa2dea3ccc4b90f313fde2938fe1899a452a5e3d32d178d17460e885d09c0b1e043ac82189aef2e5c17d8a809acb47fc8274799a77e4e6a3a6c72d0f0507b60f6874d0eb50ebe3f58799075d355e08993789aab0bec8e247af87a20d4412487af0f6a03ec3ce92b905e5354e2928489053e010419d837a896b12d496f4cb786a2463a52fd2a314bd315655e8b7908aa3152605c6d126160bcc0148c0a98bb2aec5b58c558a564c948604c53868209d2605c02d08c606ca601d25d0b492f1e6318b83178e29ba5f5cc5114ce2dec5e3c68b1495244613280088e2f1b4438b4379898612b45e3401d803a044c14487d320ae244499c930b003e0de435f86fa97cf12f42538bd892230074144811305e624445e8d2250a79244628d891109f12f1631c92c094db1a546ab477b84de1b6c819875f06021dec10c4a55819e039a526d2070a99292605b8448948f0c043bdc1ef1ae5152e3c0903889834c8c7fc401d8982190400e924b1492291c65a854b268e1a441448c5f196612fc3bd44c19492326c5248cb509822926524801d148e152c52a8a6d18ae141c5264a6d8c82492c296834b23fa114c41a87b118d2131430191ee9493291c2a58a4914ab21ac6544a498a964afc5238a49149b315c25b8691211a204440788190e9e1eec3d68c79089e14bc78f849b01da153a524c54b148e0a241a5869118220f44262931c948f292465a8a49003a291c1b293890c8229346634a479492331c6548289256a4dcc00e854b0a5a21fc7f08a4718d529265248c9b1492007452a8365271219045268cac94ab29242a592bf18ae1a349a68a8514962e6a524c01d149229549c48cb90c820d9430a91450b6e01742c68c5294ab2924260c54b18be4e3c2a592bf0d1a30bc5d28a8f05f609bc39590330f860c04260939694930074524836526724e2432086fb149b18548a285b70b7e0174087810b0b1a302a525c2fb030a4abc36d4a498a9629246378a490a5a11443468bb3153e315461f4a498a5a00742a5887f149209e49cf8b85200229c4608826f07a24eec1f18d6494930a249b992b51fc2))))) (q (q (q (ReplayFast.packedGroup 6 0xbec899834f003a1be4345829f03724a342fc86c5099e2fa2525c01d0a421b44898868b14964cc4180830d061e299c535d373003a044c9858073222d292e86d8c56942b285428085031825285662c850d185124f61a7860b239522c66368bb1187a0bec96b48ad98f632dc614466988a211546264533887e027a0f6c5250905060e298853282f312cc63e40ffa3ea406a00ec0ff02f20074657417981fe00740bc81830cc232840f68cbf05120a7c3e980fb14ba3212330c52508b2044c45684fa830700740f680ff02f232fc6318f71069632820bcc2890cc203fc00e81830cd21b5427f88b102f231cc34884ab211a204440787f5201e4d643918c9f06021aa48f948b18a0e03fc00e8bef212231140898691230519a633080ff003a19a40bc88b10c7229dc540811f0d2212ac5e848b18cd205e429293730cc21a2407f801d20fe03ec45884c5235919a633080ff003a2fbc62e86690c7229ac53b8a81089e1a4408f8bc68cd31a248d68a4b1aee0bec1a58a6a8307198407f801d030605e433486d915f213fc5cb893d18e519a60c181790cc203fc00e829f0fa603ec4588669257618e450a8a7715022e8e1838a0e8cd309146398b8d17462baa0c1c66101fe00745f781830db2141c5bf909b15c5060e00e80ff0cc2060c31c8a6b069631745404183803a03fc3308bef0d1231745258ba90d2e42348d98669101e35dc0c18a6a97df4a942558c4497532b8c1a58af494972dfc1a58b96848b1a2412248b19aee29745c682fb14ed198607f81ed003a0a2414f87d3022632c465280fb152e18e45d4852d05f60614525826f064e19844584ba38a5a1a746818307106643443e28661203103fe14480fe927b12ac84d48ad8a4a121c0a2840512791efe2818c2c834316440d0475b8c6a20cc41a87e50f7e3c244568d248a67115439a92810f560c0492384e681ff03fc62786910a663db4546829f0fa6044c64c8ba3053e06e431e852505f61d6c24f848918fe0d1c5f78363185a182428190548eb70bec292908d0f621d6a850d313005d408e3dd900f08aa14c424d86f501b648ca7b6cc4f0c6a160c536c691053e06e4536453381fe14cc65a4a6982260bba299cc4f0d2203fc29986f7097e29a2299c533189d38162988bc49ae30d1c9a24cab86ba121a62ac02d0395313e0f680ff1971305634d80df1a061db63b6849a97d719bc2734bd188aa2f1e8468bc59022203c3e2900f25da139a3edc7db21812eb63048a788c5b07bc3fa862c973318d40dd8c548def160c31a86f695071a448814a79a52e167a466c723235620d2456c39f093105e622c8bd081ff23340bc80ff069631744568ca8919b233414f87d301f62a0c3488a7895c30bec9d24a79837229745708a790c121314580c63516012b8652e84ff0d1618f45708a4b171d2b8631e858314d92a0e466829f0a4a1f4c08984c50d2206e45708a830c6a3152570c691211a1ec431e8ae117320bec3adc26f0eb52b8631e869118a929b6304902494bb12ac53644e99a4a0f443f187c309d1233652e84ff03da0a7c7fb829d0d1623345d88a4b1539233627f81ed1fee1f4c089810b01f606e4345858315c2167c94687e30f8643044664ae18a4a1f5429684ff1fee0b5c5708bad030a3db49b69192975b1a2c17d8bc50e121eac3db84e71a4a113497f4ae18bfe2eb43548a8781ca2e4c5078301261d297614f87d3022607b46564a138082207a466cb9305f629f2465cb9d05f62a1a456c4b70d2218d43048b010e1706e488745338d2218d43048d07160103fe3858c15003a2f1c3858c1502f21a4400e88cb01fe13fc9728b7b030a131484692af103503fe26282a3182a1a4434482d90c121ab47858811101e20643fa900f0f5a35ac5f5852d0a6603fc852854f0a9a193c18e814f01560c2c45690ee9197131434888cb0c1240046ba48cb8db213fc570909b16f51c2e0bc81ed02260bbc180870b0c12284a385c11305e607bc17783010d221c2c3ccc5290c123342385c51b022613e426283cf0e151bde30492c88d7b0c6413382630be105e60bc81ed003a33020bcc1ed02f232e221cce050641060e2968507201e1f0c35e909682f335c4283828926e607b40bc8a9d148a12e40c29177150e14b48f7854f14c61f6429387c514ba46720bcc50703da3fdc345917702f22ec46278caa82f307b47fb868b02f2141c52541798a0e0a240f68ff7119a232c5ce852d097247bc0c186fd1ae603ec0f7919d0f321f243e2834f0f3a1f640bc862c83070a240f68b9d23de12e429688cb119a141c180902301f646743cc87ab0f8a0d3c41c87d90dee05e62a7854d0c9e19340bc81830871408e0f6828923de2ddc293937320fd3fde31e863515393dc61448c5d822631726b8c1ed18dd35560dc8a5698bb1f4c14f4aff95fe1aca533ca67142e2dea62ac6091601305631e863514dd2e060f7821896031ab457fd0231e112bce3f28d071e112b6634587ab0e6a0bec54f4ac985ae0a72549c2fb101a45f23ccc7991739295e16b9056942731b45c1922714dd1e9e1a8834f17851df61a8834f17750fd63be83f483db1e9c00e81ed195d28461808a0e83db1e9c0f68cb48ea3041c3a88534941f1a6c22a853105661bd23eac0291ee107b68b386350d161e9c14481ed0faa14945088a57229a2a4a3eac1ed0512) (ReplayFast.packedGroup 6 0x1d7453b801d14d60a3c8a6928719211d7653b875d003a060c24f852109122eb61a3860915b31a448bf475d803a060c24f8a7714d6463c272828f26e614848a6829d053e125c244895103721f4c33b868108b60d1c1b8861f021647cc9268d25061a4cfc3f185330726403c3ae841126b22ffa53bc18314ee292c56c4a7783062b6453b8ba98d221bda56cc4e515b2060a525c4bf14952e662598b78836b12cc6204073851e007408986fd00e61f4c18781b505352b6624f801d15b22d9e63784a719252be62538b9295b31be48514a87898e12fc5e94a77897e12cc5324a4b89663122257cb59095e2de2272c18314ee139452546a3950e1a8a525ca4b150f12f42538be094972f4c2588c4a8d4731342588bd489cb060c24f801d08760a2400e84e50aea292c8a081130a7d1396144801d0a42061c8a08113027214fc2b986e31a72106a159c6a308aa0f44281853105664c8c2724a6b8a42452a3eac1ef0fa9294e08984fa8fab0f3c31747998126024418c475b866a0e4a2fec5830c5513ae2fe8cc48883140c50742038d36408a0c1c28903060a7c3e9811302164dcc00e85210da2080c275875b092e122433b804123e6072c1808799061a007c3ea84410a7e3b142ba47d5a0b2182474547998dd2191c3cc8a6a8eb70a240c1829d09d6080c8c7829f0372007429084c9104e18243598a79102215fc2c185810fca16941a384870cee116c8f982bb267e330a275ca770305080e144829f0fa6044c085853f040600740c18289053e1f4c0858a77229a044c07d81b926e614843688cc70eb613ac24b8489089a19dc1a3804123e6354c69281cb061a1f8c3f6801f0f861e24220857502ea32b480d8a6320722dda275c289053e1f4c0898a77229a007414e918f021603ec3ea8521099215bc0a3803d039600b40d3837b05da121c18082bf089a32b42758503187d13ae2758a0f07a2307a3adc203003a060c53b8289229a0a7414f87d3021606e49b985210eb6125c24486770d02116c1a3804106c647cc9268d2503964164186933f0fda007c29983930f1215d4208817516ce40e4529475b851200740c18a77229a0a7c3e98113195a080c371829d231e06e429086d10ad613249869059044a072c01681a703560bb418082bf0d0e4cfc23d875b082a0f3c29892e9191913ae54384ea84070a2414f87d30226042c29f82028eb711346628c0519261a7c3ad92ce950f2b6454342038da2007429081830dd2191c5358af90406051a57cc289030629dc8a68cc7030629dc144829f0fa6042c87c8139053a00742648827022645348c78521173249e41b886770d02105c8f983cf20be0c0415d85f315f12e66144801d030629dc8a6829f0fa6042c87c8139053a1324413918f0a421b4411281cb005a069c0d582ed06020afc343933f08f6105c1e78af9a5d2331253bc01d14ee1be454ec289159129de144829f0fa6044c085801d0a421b44374864714ee14fc5354a7785120a7400e84cb05ad29ae244840b0ae50ace29882b294cf114453b4a1581be3cd20c1c2890305249e280850d184922b635485ee8307463c0c18c5d1159232e62b8503182122b645688cb0a0232a43d78a8491971a2c4658927258a2a6a493c583053e06e45d648cb975e1ebc52148b183721fba456cc6b14e21ebe3488b988567115483c41838512060a101c5210dd2103c8f341b5a6e60bbc98582f3057606d410141838566297c4938c6f1ee2285445686690d16060c3d788b11539060e5318c1f16ee0bec0c148ad919622b2493c01d0a421b44323913085670acc4934a4b821648920c1c5010305249e7fb868b18de249c656850117662a7c5d48c92924f044c3e982ef05e6097c535830f0fdf0b5c14d43af8d361a7457842b385660ebc2808c6b0a022e145388c4b0d3614c422a87ef17a6249c0dd875a924f312c34d8d030dea4d0457247ef803a312c22a85310df2133c60a90a315c90ebe00e85210da244c452582b3231e32a436c801d0a421b448988a4b0df24dcc2c18c5714ce2e6c63c892717d21a6c227834f075e4cc4186830f060214cc3f791e70a521bd4683875a8fdf05d46838d250fde1fb21d7c01d18f22a145cd86f915ee0c1c60a852915f2479c21883ae95f305d48be87810fca0a7c0dc85a2950348643794a6f8d4a2a02525c11321b60bbc186830f14d518b62988c8e8567292c8c782b30d1600743168bc715361a2c537834f259a0bec5d74a6f96c62ea45ef462d970629bc5d48c48856700748c78a4b0c5a2be434786a5178e2ec453d918505652ec6228868b17620d3c96692dd05f617f45d54bc789b6299e37c85212082092c5334af9803a463c525862d09b6302c07d810b15f22f1c53d8a43141e0c04183933114312f1e26d868b17620d3c96682fb20d12ec65b28be117530bec0c14af98df2148429f904095031be426790ae8c5b1a2c800818318950ace29882b30de203ec419862d05e50ace34d853108aa0acc3784a678df2133c8e14a4b803a14848c78a4b14ce4cc4180830d061e29ac5cd8a850df21a2c17d8c790d36113c86891330a520d3c8208be894cf1b4400e8521231e44c486d8a670d4a32a45cd8a850d160bec399872510661e749ac8ca694cf007429086d12262436c8c78ca9003a1b44290913121b6292c5cd8a6714ef113c63c4a67950a)) (q (ReplayFast.packedGroup 6 0x4cf60dc9056a667448c6ed533184020bca411c01710454cb601681daa54b0a2c14d51978c8607142fa4f9b8c8616e27ccc52306de12027bcc16b1ef13e2e0e892a49d9704f42098643232d000e7cc8f9b1f16000c765532586fe13241bd44938dbe08e42494d818d9e3602229c52d08a51db634d876d0de94c8e01e9136a63b426c19b80349e9311548444ec1a63a3d2476053218c8216fa98ec12f1d812b1e58d8309158d4c6e130820c8e930b841818748a62b148c2444ff38ae602dc2bb4f9d8d1a143c3994f979fe63e5c2e18f9c9fe7171c2e28ff29d833b040938eb49e9304b47a4530fa61e180c3048cbaa61f33042ff8cc4a61b182c66051c7a38e027a982cdbf01e238fa976ce0d01e236ea975c1e103ba0b0c0d852e5804e0dea274c50309d14b8673b84e11ce14b7e0788d9aa5bb136c08e52d787623472966c091088d4a9e06780eaa53b0f3c27a50ed802a43b2943c28305c544ee0b5811a82df05bc07450f180ae015475850ed80560dea874c6430b6d27de4fb81851355152637c857c8a8b15142a4508b8b16183c2dc425d835a09740ed5043a5920784067809d01d53d2e9b18d6982c2050269bc33d04e90ac60c2817d1345011602280470561233625f850f26e120de28591c48fa312ac46647cb8a1e035c23b46f18d26192c37847a18f961bd23c5d2a708ed1d5617e929c8a6b14d408190e90fa110ae3cb883687b71b3c84543d980823df21ebc3ff22750b1e37c84cf0d8907ee2529287205107e6025936f019600ba05fc69d1e96425a056c1ff003901be0af805d1a6d01b60af811a800f0cbc213804900b2054c39490ed017e35a487883d7208603f403740058c8a09e2001c627048e10ac1f580070426001400183d903f21d543d0400787d6084c3138247015a10ac003806d0e2a0b1c3c581fb01fa0f6a964c1b103bd4b1e213832f070d3c867b48f67092a3c82154c51705514b161b48643239d4b0e34d8f4b0e451d2e3a581d2a583486483452af8a121cca6abc51b1aad4ab604d8656a54b0a0c15648858a5e2212829d05301c1338e28384b719c54a8e0768df8a52f0a043385291809a012c6de528d85060c0c156528790224a063a7923aa3d30da420c513f86d2473a099c2fd0265410628f9040a19f146c867457b80fa15ea2fec6350bf9294e28d8a529c77191471d50f38c6a47a284ac64121e52f1e28d8bc68833145c89f4295852a0bb2062c6990189052e0a59094882f10643738416a4af1a2c970454d8a9a455437a524f8d161cca926c5030e11492e0bd82a4a48f0a3414e52338372169278acf150d5d0a96282845101ae11cc3a082a4a457331c31b8c3ea15342a435952278a5a425a7d1c05d00b63e8a912c05b00c21072811ce6b20463a2a5ffc05d00b6023404a8bfea40f16341b085b68003029400048d78966131c46b45e78bce1a1a8fac5290aed47ce35485f29aa70dd46a942458a1209128f7c45908ba404a8ebd02702c605a40a151c38126456a8ddc15f2025327614990128aa74c442a98c9ca3670f8c01a51ad805e043c9b751ab8a5a2f127b8c1c91ee1461637e81632281460e143916ea30307c488c44bb858a1a1a257c4af094a12ec5ad4a91a6da2a428becde92456369a044cce10112333a8bbc1ef01f60b92593c36108b6121a592cb251686140c5934b2589fe1424592516780ba017c1795109a21231842848c12a213141c2868c309f47023404a93649efb01848844f7982e20bba772c10f0289336e66d8fa31dca08547be4ec986060b8a66dccdb0422085c76d4cdb9d92084c7bc4a0b860e0c14505449399c200d42498cdaa2af023404b8276a29b02d40c950cf822205125e3c111178d09ee85b827a8113433c044821319bd452e0d3820aa28b0a2414e511782d2404a884c337005d440e6d98dcd21df03b46fa50db84be0832249d0c90925432e016802921a6426e893803486870d0c1ef50918c92188a83fc2fb270541e613181dca0d718e46194109821205040b080d49e171a24785506985ea0c1419146ff85ea1bfa82ac3dd0829408e1cf8e749fef146c23081111f930f8427d4f719aee0a7262ec6a91a421a1a566cc5d15992a8e1828aa2969b2d342978b409edf18fc1104f6d830a40e264fcc9f1c013cd62628f6e9e130b3c720c0cf0d0d38c61d18e4a9c4b3c4c2dc4d7785160a340174d5386c23282690c2911a411ffe01f87fe993f327c7194d21852600ba65fce2503d2390265bc4bf098a2f2a021c69100852b365908309159932c62948c0a994b0c1417a86f51a420b92650d1e1053e0a2c0174c9f83ca385a648c30305ea39b257ccb9915f132367e48fed063e3dda63fc5251ff6120a63dc2a1053e0a1c16b4c6d80fa3c42631c30522110de625c8378827b04f43744abd96220c2455e4c5d860e0c1455b4c598ece20d2627c52122610ebe34883ae984b059429e4bb1976238ca2bdc5270af5302e28d84f497ff064c09f4bef85062f7e0e8906a97ab140c9404bd180e2050a5e3c46109ed2ec60f48e16970f1a2425291ba96f338c42294a7796f212f453b4b7996f212c45ac4af995f22e1a5ccc4bf173106d625f81b494ef129c5ad475d80220084027837f079113960c1849f09ca01cc00e8a7714d61d745d88183051e127c00e84970cee47cc654830123012ec60c1849f09ca) (ReplayFast.packedGroup 6 0x38ae7bc853c9c3f0d8c26b4dff85f6495a6fdc01527313776979910e9bb306f497c4da583860a7a1aec02f1ff60d749294d998c8a0072630d38527023182636c6e50dc6105420e879b816601fa212c64518d90576212815d0f35363e1339186976302a45d84d8b8dca051a2fdc3ff121e44da200c4010bf630126a0c1a5156134b61118278996f0a645584bdda42644a25d8c2471a812e1e223851f08952dc606880d30bc917ae82783e10a3213da2f3c2ef041917962f285eb0d0d178e2f185e6966b0a449839312871310b42e5838889770a4c06784ba8e930bd43a44b2983660832563c51d090d2b160ed802901cd2b0e0668e4095630cec8b847578d5631ea126c24d0ead2abe278905e955b01c40a34aab9cd60e6c7404aa3898e32da506c9cb184630345b8924b1651282e5cf84b716fd274e7608e9693132dfc1828b3492bb25745628309163125761838305155d25365638307060a2ac24a2ca0b141a0c2450e493f95860c2458b493b8a4e1052495c04106fd247e179816905d924366cc8d8b03d2361a483cbb11ca5240e90a8df891f3079c70848cf9bc6079c6f248bf860a0c1c55648a78a7646c404f48a39b4a36dc0f48da287030e0445388a3114e37fa45cc8b913a612f44db48b98962129c4da48b5860e2a8a453c38103d6079c70a48a383d237ea44ec2fd05ea2622098c13123b1226634d8bdc912b0bec17e895c91230ec42db4863a2aa34b242ac85510c52206214821c894b1a545c340a5889e129423940038006204c4514003814a0b6400191a110b92146320885090fb114406b847290bb016c02e813f10ba253474a42e1a00a420c1704855909a230c45c88ab112607c4030805b00be01740338ed91d620f4407e889e90a3148c1b7922490831474264910487a7132424b40a5812a02340c980a503150a9636d801b8f1241a2001c93b0c1225540018027003609d210bc6e51f45006e0138003071e000c3528841012e00942fc881311020edc6a2801b0dca1b1c16a81db03e6025c04a831100b602340c9805d054a3a641e9821710f90f4e030805b082e025401180e51d3a3c341e988991d522252152c097012a0c4401180e5011a064c42688511092215442281850606037c792401b9082204c04a808d0d4a025c00d8027054a1964847829d0d06471c82242a5a346025c01282d503b6220404a808d0326016c0a384cd093e018402e853d09f232fc48f89071132214448682b1054a23e2440c6a5012e0254046806100b6004c02f802500ba17e436286cb26e60c5c29e86e30dca0b5413e84f903b608ec2f7858b197e072c48f8e2b116a38b2420c003004e25541c78a6f04e91ce628685031205195e36785150dd10fe6322902c842f085c1848880865f19e434185ec85bf019c1fc4217860a387a10acf570b8e3d32108c659084507ce02d805d027e02540468193014b14848d44007812e025445f4003814a468c003889d0bf2255435380030df242ea001c5f90d4e025c32b800303e61b9485d41f38c8207ca001c025012e07740468449128a000c0f18e2883e7467c1b292248007017c0f980611f2e016c02e85c50b86000c7a741f383e617142e18f8483e73e9c2e38f8683c7171c73d410780be017455540a5800e22742fc93730845001e003915723422272003c0071026025c04a831080cb085c0328d850422362a032c213042a37fa003c06100b6014402f805d03c62104448894f119e3f8c8cd88a705be0c0c6ec8e2d1b1e396471a8dc303e607c40fa80a5084e0cbc0a980c1000e041c3cf83d10e72019408141e3913a24fc4a280970cba00940f1892b26e924fe04b8659247d0b7e02f805d1c5e0b7c6ee492b8b8e24fa492c51509f5240e4958902917f204c18b489d9ce225144098e71124a171c2ff8097012a009444e8317117e0c140ee8e18927f025c32d893e9c3f0c1c43e493f812e00940f180611c3e017c8908e290b8624fa890ce130c4e38a2738c9550bf239c435280972392487a45acc63116939c63528097011a016c009805f004a17e416a86c70dc6196413e9229047646fa409c05f00ba204a715c05b00be08dc4a6c879129a07c445142179b1237f410b8e2a924b4de44928e71129d0b7e16f8e569ce3017c71780611ce2189c9b98e7a924b01746ee805f1c5e01847388097012a17e435291210d8e1b9437c86590a7a39ec97084f91249448616a86a5012e00942fc81db0be61a0c04b802503b6387402e8ddd00be38bc04a802305e603ac1888dc71cae0b7c8905379928a17fc49d492b9e0624aa492c62712494dd673d85c51c394dce04b8658a0fb190483e536f8cf20a6a83bc44d0cd641dc929531f8c8216da936c52306de49b484a53098c6e14443994d498056117c6a4913b09e94bf697e90f293234c245a1850b13214c2628284ff13252e56984850b0a0a2e52934cc99040249a22b5c45906ba453c2b59054993300bc08c936e8f7f4c7c3df8c989c73190c1ba8e38a6db163c0df909493df27bc4fc850519312a061828a8120d14d9617f850b0e654d761ff84578166111a007c457001d4336866859ca6a70f241e593531a7f103469f4f158d2e3c5262dc4c518b54d4e05983caa6971aa416945d18d42174294dc2f506060b8419081ef25354d2617a9032a68b06ec41f534185960b3c0b68f0901c9))) (q (q (ReplayFast.packedGroup 6 0x2c7a194c3290859123e247848d1f8534f669e8495091a3f6269ecfdb091e3f9a216c049085a34f29f1c6cf0d0e4f86230845f005d2dc61c68b71005d4f4634093d09e1319140ca49c58c1232ba4e1c9c313a227142718f08a7bf2e9c3048bb2a79f15f40b28572a40b2d3c92a8ba6a19332bc2978c868c53481465a42cb8c5243241654c2fa79e273c2858c2e99f31a2467c52c788c20352225c09108954046802901124c14386288850d13693e5e189936b22811cee39d813e9daf0d5c7cb473b8e76059a5f9cf35095a2fca3c7c05700a63b5a213c4270f1e4b1a099c1330a1643825f1cf3517c6130c6414f398916123479c4c3782d642d40159126952f19e434185ee94c7298c61b863f152d298e31e863b14c54f7631e863b14c1425697c85f69f333e643409094a7b71a6429686f4a0b7416c19142e583de0b92840c30319962fba80cd3c521022fba171c76f0f8a0b8c3379018a10b421469753d9896e0c52972c01325c94f5e1828d08a7a731ac31b8c10a4a314b49284beb8a5a2faa736c303050639b40768ec29a130c8c58acd0912ad261e4c38505162922462bb81611fe50ee61dc889097d703f42828beaa13b0c1c84e43d5a7a60f529eac12d00014f4e182830912e53fce7f9818b0aed47d60ba91f4a53f142c94f53d181aa06829e7c5090a2227ea9e6c27d046d4f161819286a74b05fc834518ba01e462a41bc17f106d4e469c89028a6372c0c31a8b08a5972e9c31a8bae9b5f32e46d78a08a51326740c289ba856b0ad4189424d885e0932928c3051505467633c867f0d0a2ca28cac6830cf219fc34281b31b964c6c2f750f19cce13ea068c0d10241126622a8531093143be31d92ca90fb140443e50a98d3242a27a4c185278935261ee8d48999b140c7a444938da2124a535c165199913962cb84e48307165c0c14155899229aa000c1550001109e2139250a1cf14749d243db8c8a0f6a84cc229213132ae2918caa8113439c0444fe18a463f82820c6f920813ff628b8ffca18b014c878416782ce431282fc6730cf619542f986cf20be02ec01a4d3f816634fa784c68d23290a4e1498f088f7b18d43de44b58a0e12d2822c6a52089415607790ee9f2f146482a46a3950e1a8a5f2c501233913ce279928897af2f5c2978be4833f02bc0cf4405807e0cdc202837a9ce705a48ba4e6589e2413a555ce6515560e841ce8e689ccb3e5c73283a71ce54f2e28f864108764f261b28414a78f341c2d253338a120d4425b9332a78b41a4684937ca7870c0c9d453c19f1600729dfc76705594b5629792189f17191496a46a18d423e2a3c5c0d70f154ef6297830921a14eb606f93aca777069c98d4ce38d4a48fc90485f504ca21c224dc44f0d2a12dc283908d19c62044407874f0f760294076849aa7670f3440a83caa75b0c2414192c2a43305fc90c53ab8b16482488e85ec9213061425c8908836f075c0db53a985063d129d2c4cb09054a9e9538482a3d313248f453a182f641a2965c50d259531363468c4ca73b0d3c7354e0b8d12382a9cdc64523e128562598a148e1f143c06b870f01494e5e0bd900d2723342483452199a0648643aa538f8d9e1164979881ea7173fcc2238572a3a733143258cc6a15316248e9414f82a2053c854502185fe019c28890210441310e28d811327312f36345868d179908362c9820c97cf071463d437986f22f9c5e584b118854e26089930aa70f09746b982f304c605a418c538586263eb29c1c2d519d94e062d786189e67037c799505d853619e4364462b8996417207fc3d101fe18aa82dd09305591f0614188088ba31f042e845438942416a00dc30525f640a4541881b0a86006a9bec4c52051457e255915ea6f312847175375860a1c8a3d3c7a717a60d3460850a586ca4c825f5d0a510661dbc3e28beb05c54dce9b9895b05ea25629b9c2fb05ee261a989c2ff05fa28ea983c2ff05f228ba733c11b024205ac27a43eb9cd20fac73352f986820e3a664c09319914b86014802d272a41f41be524b815e02128c1c03d028906460468095032142861439183214148ce80581c51e4948be0e28ca0a42b0d041c951c98502341a8dfc1c523271b9c6a99135a26a0a7a415c82b0d8d2afe230845f2061181e6bb909b0d0d18066318abe89d713fc296919309cd100620084eb0c0e180465d44eb89d633026f2c4b71ae9378e6f18de703ca37928d1c029002a072a47cce9311f238a28cdc30302f63c528c3cf130b7545c61a880e0a2ab1a1495a51298b1618449d4512182f60c8c3c485110db542ee0bd91faa107070c8874c4d8a1e3132826c50f1371313606b904c82b7056c62684bf098a310a62dc4bf18b529662958a58989b056c6268c82832b10ec0ca4c4d82b612e46264c978a5a320263acc750a5e325a7d3d1b9193537062968cb2993b0a3c64e4da79c9e37040778da69f2f2aac73a4f878fbe0b327c2c645088d0fd6281863707a20fd47a44d41809a35027abd22f1bd13d3e1469110843f0bfc31f80670a22087a716c28f1c593d361b193149e4b190c2de4e0588aa3812786c2f305da03ec5084e598a4a3962760c49f22593aa6157848d212d3a76184828301be12cc7614e97860e41fa74ac6790cee494c738c29f068e48ca72cc4d7090539062928483077a494a717c44f06a214342384e2da1ca) (ReplayFast.packedGroup 6 0x3df26bbc00b1ee131fe0058c7e9aa7002c6bb4d4b8016354a299c00b0a6532860058ca09a43002c6904d2b801649aa67bc00b26d52fce005907c8483002c1204be38016476a5e0c00b23c92b0e00591749567002c67b4a538016360a527c00b1a9528c60058ec492a3002c818409f8016027a017c00b005d25060058ffa926f002c804492f85fa24560bd832691ff0bf489048fd8c6a300244ac895133a0bfc51848fba736139247bc351136523c617a82f91339144e31d86351781052e287850d1365040e0dc883e8183002c96691f680df002c03e9161086e01bc0a2408b85064f141818ec302960c8c060812b0206022c2894667a266199c9b848e7850e4be2070c50d06a2239c3328667237a038246ed0ef1bb5236631e8635149d21f6280904c8ee303f443e8771250d2316140829a915b160c600488f8c8a01f411e487f8d2e33e243dc07d028921de0c287f090b3431c11d4087810e1c6601e910e87d7223c89643cba1060c52194d17124ba38ba18bcbf317c50c5600588fd21ca08049f04277a376051a05ac0b51bc107f60eb88ac83a72b0c07241a387d636420bbc6c90cf20a720a4c1fd1d3d026e0e286432399026631d924c811f113c3e04069a45a0a7a027c29f0d0a494a026c29f0d0a120a025c64127910046008829e8043035c782401f894e48ea008c685092d002e43d827700221b0c4a8887b04ee0044361801f27ee0c0424f85f900162314359881110361e2483f802123f60bf443b88dd10f609dc00886c3003e4fdc18082d70d52127c2fc804f009a0f0c1e08611126e216421b88f121de405447f868124a50086462887b04ee0044361801f27ee0c042fc849f0d66206c3c4907f10ee23140bd8859003e09dc00881490baa231403483c10786026c047827d02ee06042e0800b009e012c010843707c2026407692171b8a371c6e48dd304da01641944099804209dc00888c500d20f0c1e08437003e17e443d849f0d6605241f08681030a24bc26488110e9e203c36182d70d524fdc143809b0132013418b8a53034623dc10188fa83470c5443f41498022007c13b887b0d864fdc18082d70d52013c026901480d321ec13b80110d860b5c14391110c3d00ce28b911a803f09dc43d80110d86187430b82770bf2231443d80110d86254424f86b310361e2404d808f04fa012c6958be7242e40e443b401184ee4fec46c80110c262504956915c8023236443d827727f624546d9804b22060264047818b002204e46cb8033024a231404d903d1c7e09cc13780690e3243d40268e231a5624dc1368175037217e416b861712a20a8c2e093f703a60c040d191fb0dae29e2008c91510f6007c00893fb04ee236404d81490132012c881903d1c7e34ac14c83cb011e062c0e58521028a459484c8c4f0c2e2acc9fb491591b2383479e92131c7d236643d827727f6236448a89510c260b5491c491589662452695c8c504de09dc30a8be710ed22960f28dbc8797231404c808f125e064c0c291c10132023c0c9804b220509de005809b011e0134008801f079609dc1c08da70396488469588dd10822292910c08f01360f2c13b804d1146012c481921701da4ccc0f492909a574fec1e5804d011e026c13b8381003e00440e58da70292026402790f90ace34ac1e385b50dd1252683984cb0cee125a3aec8cf1bf10f2e005814901360264047804f009a09f43ae88dd129224dc4518da72442254430493331206062c2af8521079634ac3745333809603b46e852218136023c13e8da7001623740a48099009e013462784cf03164d4c42c812f920604bc4864da7918a0264047804d125e064c0c289029293013404d808f04fa07141c0475d8dc61b9c3218645126e21ec026809b011e09f41c081b9001623744a49221107e1de440b875d12a2403448a475d9b4e19dc35d84830eb948862ff8609128248844a84da78042004416386c5099a369a91ac289228148b63428486a41b020c09f4d138c86344a8e0c04b1fbf36e40778d9e89bb3fbc7ca85c71fbd003e26e800ea2bb013491a8e229e7b01349fa4d3d9a7a3cf2829c07d0c8a08fa791c643189d369e1bf937a92330c1c2a14905892a3cba473c63b2665239631d858120a522960a4804f004200441e583c90876157c2da837e911f1574444488b851229a243dc87b245921fe48288e70a1a029243dc09902ea21fc462809b0096369c8a2908f093e0c44445888f272221ea447c8c50132026c18883071c8d222e0258919114a223c1828f32910b4704929487fa41a4fec462887f0c26026c04c8319009a222c4a0830722b921fe462809b0132023c026804b06324fec472892f10fe22140c981851c2e391c1538f22a7f7002c46e53f98a3a15ca579c63515e54fde026804b05ae0a1c9a553f583ca388a79dcd3d1e754fce22c862492230bdc17c896e865f1a0c33c867f0d0a17cc488832ea7e3010468f53ef86ca4c7a9f6c0d32731451e30a8369099a1b1437186e5228d41b629284888ceb19d433b84cd20d94fae28780d70149163e2c781a50b71383e02e8e0e999b14c4666530da61a4fa6304860d17f14c369868c049d73014c02c8eb89f4f27cc29889e8973b14c47d34b93972614c45ce53e784de2a7a633c68b0d1a319a9f2c05700a6016476c4fdb89923f6628e84889f873fec243442d8612)) (q (ReplayFast.packedGroup 6 0xda495f81c50382072434889410c0632cc661915f153218e4846881126ca494c50248e783fa010c62d90dd03fa239c9a983470c0631a40fd8c8aa6a74afc02153418f9e1cca95fc5f9230d43760e2860319662a643488bab04de0bec86e511584f20e020eec1dd04ae08e2473c60318d2141c65945bb998618e454c44d9812611221e6c60d0c062ff20fec04311ce0f3489f86df0bf2162c1b486a903fa17bc95f868509b107f64738043079a0da40fe85f9078e0e342c585bb227e1b7c00181d70392484a1e6c6ab0086239c269900700060f341b6835b1a42162c35485f919de4454999c5ef257f1aa46ad80bb03a64d2a88ac0430bf2465c35480430b16239c1e6836d00060d6c69081d71e7a1aac269933b257e401c6778c5d089a0d1c994869126e2423488a9000879b07f447386ab0bf2134c1e64bf787be2fda970cd45275536b60c7910291cf010c2fc86ab1e6a135c677842289b317e42db86e7090d108e35488e71b590ee62c58375242507f62fc80430b161aac00184d926760ee436f86e7089245ac05b80b3084607f41c683b7076216ec14389510392051c90992e0877313642c586a90bf20ee46d6c4232412137e0ec865889b3162c2fc84430c824c7c204836f09b236b467784dea4df0dd42fc926ea443488401a5303800617e45f18da70b6d4b860ad818f19de45b40679102a58f05ec4fb52c388f61a1a405c16910154abe950823aa55b12cc25f8c44a5230bec17e8968988f12fc2598c46a50f28f417b8b18963728fc17b8b1aa1ef0c0487b526b8c764aba8f2d37323ca0be417f8a1ca4d300b400c81ca992b4c0c64a4c5b8c06316a92ec483077a121a922c50313a948ee00e8276a4730f4c24385170a6d41366d2904ca4671f4c00e93f2a45f1a1c3708482a45b1b3c22c8686a443028c04450dd830a4372909c94118b9481617e93088bcb0e3423185e4a4070c34187809e944b0bec51251fb8fbe1bf268cc287057a0a725fbcd1900692ef629e816b09f5144e5de851317ed47de34084829f0f0a3c7c382eea3cb0bf49b94b438a02141c5a14bbd8a2618dc5de483785fa20da021c6090085126e297849aa2bf13142598c80a04318fc81040438086321c8af86ab261a28045d39397169e0a3c3878c65201a372465185051c093726264912c989b09bc6914a83889e3132101c50f0a0227b2021c6ab261e321c34a86a9000617e4259900d101e403c3dd91e5194614c410184991506010c90281d903ae0e0c18086490da20a3c2f682ef05da1a040878207210637228f2cba7201a206c3c4880f201e12cc00191e506660c04541907f0a520f2c54a51e58d9e2e9c0018b4f240a0c14294907f178e2a5414391e5053d080e807853104060a3c90251eb851e47ac177515fa2be32ba8f5c7df05a5476e0eb91f2a2bf476c64391eb22be2d3c407900f26ea2e9a8fac111258d47ae14791eb05de0c043e851eb81f6044c52e8ca2a3cb070c0de91cca3b732bc500850b174e0bf40bf91db18ca131435586fb25f64df431988191b021eb48978ca2a3b705fc06b84c526fa1cbc40c51cd9e0a372288dc36300d1438629183632235434629784ab008539b617e8f9c8297052c8708bb480df149c037466196ca4c34569866112ae206c3c489c1179305ec3aa466197f22f2440990d10cc239b2868d30d16ca2b4c5f48957101e403c681853117c13df637d93c09cdb363435181829b1b044c144888b079605c48a042e385f20c24913852d01fa0b8c4194beb8fe247d48684bd985f22faa5ebc2ff24ad1d4628f857c8d632f5c296853117b1193e7be849683031a5c25f8e9d1b1a40449c88e6d02a210bc32781810d621d428e3c07d0a4e050a5e4cbc9180946ee06f8283061246ec7a251c181be4b0a8ddc765017e1dbc29491bb250d46fe2969244a37b037c29880bea37703ec15451ad9efa120a8c9c6fb2059405680a807d07152f265698b231d3a2f8243ec87d179226d28bac313261a187c16b8fcc91b323645fc4bc98a1e14145e448b5916a2ae445a8309161906ce0d9820aa2e343b4005515d8082250283dd07b0cde3d12890c94109052bfe99e8afea1eb035493c802ea1cb4394288850b177543964dd8509136501a6243806908ba116c478c1c3037a00ba44ec89d11e22c32850c32f053942568768ab08bab17742ea934087d30584074438b8a4a44b4241845d04ed068e0d1838b07d20fc46c9427784ee051280ac525225a120c244845d08b60dec80a803f04ed41f626b906c8aa314ac2a8435d8a4a01f40a2810f2352420c88781bd06b941360de894097f71494026906d092e01048f54bdb97f612cc5ed50318606061490193a8a02b4edc1bd500b9f2e4d8a66ec23919ba08f27a5c7df1e9540268b48f4a9ff709e47da4fc38d021a1484a4f9782d24dda7bec68515913dc608e91a3221d002e0058fc29c1f002c7074f3d80164f8a5b8c00b16e13c1600593e09d8b002c9e84ec380163e5a739c00b1ce53a7e005922e9c5f002c8df4abf80162afa6f0c00b2465376e00592e08343002c0d04dd38016464a303c00b0c0d372600590a099fb002c67e4ab180162ac265bc00b196d0f6600583d89b1f002c6c7435d80160d726d9c00b24d131760058c5c9933002c64c4da78016402a453c00b114d365e00591c69b23002c8d64d838016) (q (ReplayFast.packedGroup 6 0x270c34883cd0bf2193c16b9403097e423440787bb2812037c2aa83832141285626493df1429270e4e193fe97eb281c17f8a9a938b277417f8a70938718244e28bf5101e1eeca0493b510321eb43b184c50006328c74e8b4f280a270c00e888b07960c04294907aa01b007458f40a5971a02945bf4c1d803a4a1a564c9f505fa2e7a0bcc4c502f1180e2598c068b771404970424580864fdc122449d9902142460e4245a01a16ec24e8525079a000c12285df2236463a122c3cd093a2b24806915f281227149b8824509fe502c1b180330c05403600185bb093a0f341b48c47809e494c0e493e2959312741e680430d56193a49bc1132281193e264864e8ccf00ac07344a5929635ac49c449d894a500ca0484bf27fe401440787bb0d2e1aac98780430bf2113c06f849d07060cbc56446038c12328a058c22f016112960218691079a180c99d85f9094a465c604908d26e2206c3c486670a1a2b945c28e9714e1199e56d8a611d2e2dd2301cc4726e61a5c25f83cd0086000c2fc86ab094a4dc4286860306ca4c7c852858d0ccd233606989510e5f00b419f89368c07180c61c45bb8e5e16ec1e68369257e07040e480031282403402188cd27ee127c2529370a01b13f424348cd86d212122ddc72f094a0f3434885bb13ba500425f933b25864dc22ddc6910e5e12942dd88cd188d16ee39784a5079a4cec60492c325f512961e685f9201a12942dd81c52149403699d919726511cbe4e1872f280e4ddc1e6868928124034408930925b6502e3048c34a81318246435407a7fe27142628bf5103218243d69405a19242b29efc0e708ba125a397c6910d564f7c4e19403097e423440c80d702f61cbaa01c60918c9496e4c18a0712da26bc92d8998a253072489453778c1232f296dc4c91e99308e9bb85111845302625984bf1895270e3048a0089c7138c4e185110a0a3022922c4ff1391303e60789db0a1a2732607c50f0a22303a4e1c6d909c649144e152c3a5864b6aa00c60314094dce0219372a7ff010c3048b02a7fb12cc57753fba7f627742858c5ea7f7141c28789faa7ef1a5434b8aeea6e7180c583408b95f62e940458b4aa5b7304428889dca53b1a1433c8009152d49f66b9891f0631325693e8c94815b1bf46b9810b015a027a08bc11709f52c6e58d82fb05ea28a2606d2db181a140c6285287a53a4a1a6e0cb9f0a0e2dfa63acdc118e942262289088a5234a449b989a8a7eb34dc1e353eba7d625ac17d89aaa7d70bf417f8a3e8f8f04643e34b1785ee2c5a9f4c885053a4f861b583591aa52b5e6a9829c8937126c589497792ee142c2888ad6a747126c4d1530385160a7a957d3a3126d27e600c807e92fb19ac2d1497792ee14244be45f5a64e27e21e6c5f50799183695782388beb010c35585f90c1a17d48cb86608beb18342fa80430d56000c33093030a4a4f845938666a7c707044a053e1800617e46a591b4a6fb1494593804d090611744a853038bf217d430680430d5619849be930327a32f0c28889c0a607183444a93030d2e4ccc9b8860d279312cc5f053038c1a4c0a9d5c64516894e9e9c889cf0a0627c29c8c5110a0a309a9bec58b084538c67188e4ca6f702cc950537793da140c4e5537385fe28f2611c505184517d62fc93e9232e17d43068bd28beb4fa42c5860d0bea12fc5b2933300864dcc5698a511786143438e53738d56010c00185f918b6199e16b8d768beb18349f480430bf246d42fa8641272a0d1c99984bf26e6199c28685011876298456d8b75184e49bc9bb8b2c8ccf199c8878b1ea6ef044c144930aa6e71f3c9618666963f2c7c17a82fb14592c7e52182f7163d4dae50c82f715694d4e00e8cb5174a2bec547926f16954cce600863914a14c0e0218ad2a587143c28689cea1e31454878529d85ea0bec513526f83e20b828aac40b06ed418e0d085ee9c4b16b49614c9d8fbe32741694c5b86be4c7a0eed19903b9311e3018c688b77180c2dd4bf7807a051a5e2c58b24120cd499f45e5a3220b4a252c603198618dc61c43b986c20ee2211c36f263d07f614793588333066462f85091821066628393a68087010c0fe8199084621041e64423808607f40cc858b0a3a000c2fc84230dbe0a1c8b6845b22aa484c0eb8c5a8847010c2c586a9000617e489f920724de16dc99f8d2106de075c9168bf7077106660218199084618cc32086430c0631a46458a991872129417d8baa884706641e682870086000c2fc86910c0631a46458c47211a204440d874f0f124fac50292b51c4a07140e08a99260600ac5d5826f20fe348c1808d9116a107ee6198529253906661438043000617e48cb81fb0c661b7c373864122da11342118c5b03ae0a7c0e48abf14ce0e0c2f28b711bf61f4c8f28691178a312c62b84b30a6206625e2c4bf09c64dc2533c1d90421108e2fc842283f7010c0fd85f90bea07240e0858b0b6e1aa499d828700063cf41a391970d22299c6088c4b14e2315c31f84b30a62403422a850326e20bdc5e28b3a94cf1a4453384bf20c6092423892e18a1a309a0fdc6a9008617e42fa81c1050e000c2c581c91e7a16dc1a3860d17a62fa45f0850103f54376180907e98b7162c354933291cf46d447383bd0bea1b9c37191b525c215f2473c5f50dce1b8c8da857d07624eaa0fec0430d12000c0fe83cd11ce) (ReplayFast.packedGroup 6 0x2a6458e80df03a200b401581df01ce3c9a29ac6ab05ae451483d4465801e1aac16b88c9163a00ac35582d71722039c921444d8d562f9c007432d8116003c1968181201a14d2196c08b001e1a5c0c08b85201a481a0c0c6ab17cd04ae8b080a5a0a602d4447408b801e1aac16b803b910a46dc1b08b1c801f00ec007808b0256026c34b86ad10221d3c4d48b7f01ae143c052408b801e00ec045809b08ca04ae8188a00801f04ac04d803b0d560b5c0c086970d5a20443f2883f0372415c31a900310fe231400741818256026c34b86ad10221f9441f81b90c6a00ec35582d7170a26bc82b850f2006382a095c08b01361a5c35688110fca43cc1a3883f037218d401d881b0f12203c3b1876f0d560b5c0c09057200621fc19681bb0256191494d90a5133104ae0958a2c865b0d1c01993a68303147446481bb00d2290a01dc03b089a1584045854101361a5c35688110fea1aac2528c65126a0cb454e8181169d0cb635582d7221500ee35582d7013642fa007c6970d5a20443f290f30d12160c404832d107e00ec3fa8d6b101e1d8c2338b3b2786003a2b0c44d174d119635582d7171a28546e0444d81361a5c35688110fca20fc0dc86ab05ae0a82047c44d11a9022e355809b05ae023c0c78561011627d46f4408b8d560b5c34b86ad10221f9431a883f0372415c045900327f621fa045c6ab05ae1a5c35688110fca20fc0dc90570c6a119434b86ad10361e24408876f200621fc580808b133115865d386ab01360b5c04786970d5a20443f28635107e06e482b85608dff08f4939823e8ac32e948018d95135d023e355809b23361bfc34b86ad10221f942b0801d144e20fc0dc87ef0502023a2b0c6ab0136466c37f86970d5a23742b0864500fa20643d68c65195e37940c2890908a232442948ca307962d3a2b0c6ab05ae15840cc8f0b22170bd48a28b4e91bb1aac04d86970d5a20443fa87e50c6a20fc88581b914ae066478582f524f22374596519b85ae42fe7fb8dc08dff026c35582d70dfe370630f8e528dff026c35582d70d2e3fdc85f918f2336370437f519b8d2e1bdc52150bf974e1aac16b8ff70d2e1ab440887f522162e1446e8b74a153074485450bb86c2354a761c10f1f2e3b0a60ec2fd21752d2685f825d1ae5289e04d86970d5a206c3c4801d183a466c5138f6d1691360e21b8d830849401615093f111092c06802881b0f12203c3b1869706064a340f283209443467411c408fa00a203c3b18697160218d4047887f08ce06ec5104d958a163c2a546cd95151928de31c8a428a6b007434b809b26a641ec29a8639146e28b2903c09b14864d4c31c85348dff026c60e8cf883eb0bd417d8a1e808b28cc17b8b0e801f4014407876310221dbc34b868905061bfc17081f50f820114064800ea33749bc1818d951511442e31a910aa2873324527510b9602160c97e8d6983720d1c3ea4bd781d245a46b44b6b81d245a40488161241925c617e82f512e128de1818d9493474aec51b89a3171a288c9b28bd726122e2c2828b6b0992450c5c440c1813a03024e3d245138d40c617e927a9d3f26bc0c289fa9aef47846bb8f250d0636922dfd1a10c86481c2df83751d3d27d64fa817b24fe2e7a80cc393067e1202330c6ab0cc13ffe17a90308fd30bd480c43159e7e0c521e5cf3f07950fae1f587e881c312dc07048fb8a4e23ea24cc69b0931376e0128dda8bd71a042f5456b8a2a15aa5f9cc5b17e5287650e8c47a36e311a7fbd1b727d13f8e8db937c9d97146c885404d8a4a013233ac6150ce9352628c8d4894d702dc5354eb980563fda62dc58d18b53aa602a8eb898cf1a246334cab88b632aa717c69b1d5137962838ffe9bc30bd48cd45358a0e37920abc1570a69338e3078ce281ff18dc07f4ddb802e376a2f5c3450bd515ae371856a99333f8c64c40af815e3b2a0fccfe303f112d631a84b49b6746847174d77a34237826a5cfe31b652c766bb82a096234b3407447d5911e1f542bd49f5935206144fa4af3a48e039a554d2bf0966288e51b82ff134528768db8d4a811f2aa4356880f0ec620449b591e50d124bf45808583068e06e40278a23011e0bdc5888af31625023e3448a21146e023c50e4a23a3ca2aa497e8347160206e402785830d5a203c3b1881126d61a2417d82f51442288c579c44f252e2bca520d2e114820bdc58e52e185f60bd451552bf85f60bf42598962a50f4a1c4cf82ff14654a1e17d82fd12bd2aa634a869726ce0bd45545277a4ee2c7417c89aca4f32cec17a8b849f8719dc7e1527785fa0bd44cb515f86ae0652615d3191855446e51881408117142c28285110115119e344858322fe119c33850a5860e42ea850cacb156a0c1485d508d95f6141c572507b970a2b946358a7124de2cea616d1b7009e4f8414f4b3383724bfc2d24b318c4a45024bcc9790a1e14044bd497995be14144bc4a358d0a32ac93c8d52944328d451093c314c9270e59884ff166525de04d834706c6270c4bb92f50d2e45fc2fad3270bea14446164e9d86d60f4e4a083d295d7026c70549c38d121c2467c87b70cca1a5434b859d15d504ae93793c5060649dc09593a912c50e0e53882f71675091637381c10015026e1c180430bf21aac16b809b048a010c2aac6ab05ae451458f43cd8dce1b7c9f6868687071aac021930f27fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c6104e1f8d164a2a301ca9f05fe282225fc4bf0c050f261c6833b0791386e1a88c6e9c2318f46604e098966131460b4b29965208da5e5c2a103862b5a3bec77d1795107e37086cf0dbe00d498e841e9b63187c6d8491192224c1c4cd4dfd8b66186a5f1cbe31c453796924814c9bc318146624dc784b62a5a47ccbf30caa23e26e0d111038a1a0c7cd425784ae00226d9c2ff00ce3dba1d5ce3f03d2388a1d3c3a71b660eac1d68e688b9b408c7cf85cc9b634c346794dab9f8e3d6c7d58fe91e3a4f5477e4b019b562c02097c12f114536ae93380ed1b5636c21d3cdb31cde0e9c7424db780560df2411cd9506ee4b94411804d22ba120a6d9ce6b1d020ea47454d958a4a149c1bb4d7585fe382a6b8c5371ad31ac47444d5586e2110a658c1df070132462b6926298b70c2414191bc98ab498c2b68c499b6e4a8c6e84c03888e498a57fcaff1c9d2c066e2925f1b8d0c5e580831697e7482c6004b019e6a2c02579caf322f92fbe70e839d1c35078e0f18e1d0b8638a25dccbb90a622eda5f1ce21074e386a5e4d10123f52eee71192371c191fce2af87f2973b08a417941e38b8a078a5ccc5b3171f31541be441f883e0f8a5c5c39520452e0640982891e792db67048e110c4e37f25b4c04105412cf63408677255d002e0e081c900152c9e7fa8ff10c4e3e9258bce311ca50e6e725839b1c992c0626184b119052bfe72683a11c952bb61b7844295b70a7c3428484955346e45544ac9a3fa192c2518c8a95532e74640439b87363922122c3690c2244a489f824523691dc617c877094af0d3c601904a9197315c28289dc8b7716ec46540b3816649b24f5c5090a0614444f540b390a20dbc2918641164e4d8401e800b26da01fc059904f20e927662598c18931b26345b68505133d080e1018c510a0a2762513c5050a062722512d16f0342317250ac6d518664b3c1e78cb093c744b470f803289571a542558d7493af017c02d91a4937749b41b7936d038e002a4d1c05f00b608f24c9c1c50c8a0a7c4c986832219264e0e291a1053e32843418e3a849309241a39134931f160c8bf8d69107d2636288850313490b8617082f51449138e36a84e292ef3644761802e92e334dc1e248dd837a3282464c5830b3a35c433848c58b064332458c36f00651a5e6d991a1038a35dc8888b2706ea354a257cc5b12a22fca232cfdb1d3a06f400842e1962e28ea126cbe31e49023e22c8fc8801f003c047824d09662bb2126c00f097e12cc047869701361aac5c78c490d5e206c3c4824d17922792126c49f0499023e00793fd011e0b82157c36f2629073e24f8fe2811f003c25984c717c2003c15784b3098a023c232809b039e210434b849f013629d479a8b3d05f618e41b4801d19f210644f0850518e1119600784b31721023e00784c70966321c33086ab08ca1a5c04d808e88cb1aac007849f049a1a5c04d84650d5e204426284b3055e003c24f8a751e6a05e44f08aa90c7237fc2828977083231c2232c00f098e12cc1578697093e026c35586890d5e204412689a316b50abe15781c51162003c25f84650d2e026c35586af102212bc0e78a570d2e1abc40d878917922632257c00f0d561a244d084af118a4c245b4836505ae483a462c1c511890abe04d800f1192073c34b86af10361e2445884bf08ca2f2404d86ab13b20abc4c648c991622e6400748c594ae1bb2458c8c5001e127c45881c5002122c634b809b11921abc40d878917922372047c6350b06023c81282811161237634b809b1192003c0e784b308ca026c35589e3131e0abe31a82ae9193003c26384b3119222145ad48c9801e131c33088c5001e12cc34b809b171a18d4047828301361aac58982af1719231600784c5097e11944628b7d097e13144eb82fd02f6026c1838f14918b003c26284c70966119434b849f01361a2446281cf0d5e204446481c524da22145dd92051375232634b86af10361e244648bc91375232634b88c90d5e204434489e126123d3460b48c98d561b5c17e8ac9055e264a462c00f098a12cc5c54885838a0da46bb44658d56003c24f824d05c3302400742af8b063554812424d8a4a46b20e7c6970d5e203c3b182f505060c0c15780f11e29023e35788110d12160c8bf8809068e023a007c00f1612026c34b86ad10361e240078465039e0c1c83f8a9a839f003c35582d708ca083c8a2809b0d2e1ab44078763201e2d4c94682e117de340c80881cf049914d601d900488cb2ebc007c465001e1aac16b853504f228641378e3290ff415c43ccd7303722e02232c6ab17ce026c29a8465001e1aac16b931b10f2260c581858314f24cf485048798dae0bf44b88aff12fd14d60078aca88cb1aac5f3809b001e1aac16b931b08ca2c0c35988110fea1f942c18a7921e606e41a387d515b643bc57244658d5642fa226c17d1475003e007809b0d2e1ab440d878910221dbc35582d7089a11948a2809b24b605ec6f09039145911be4988d5f10b50cb60bd8e9e811706e463d400f8136022c232844d065a148413c800f0d560b5c29a846f0c221c7626a8e4e8ac309bc53d446f81361aac16b832d0a42119422682790a6a11bc30e453597ae3ed479b826f01be29ea237c08b08ca113404d853504f2003c35582d70ac218e4137871d1f663ed41e08faf08de3c622b0c87914f6) (ReplayFast.packedGroup 6 0x2ed418983951ef63c6e55d83d5129a2a9c300838501ae12f478d4f7b8caa38a61898bf31bc722d47314cdb99b625126d6c3791b59374e00e8379062622d47f54bbfa5920e025dbc641203922966f180f125da22949824bb59ba612222e4c5c91ef522e68818a77117205ec7ef40fd93822ff45698b2301fa2fa25afc1a3033e2c9e8088c491146240c0f480ed1b7900860d18acf13662ed45df8021176d253e944817d02f62d7a4a3c6a71c51246e021862291c7009c13a800300c2017c4a7894712362c9c47150dfa04e437c11d528d8c1e1b1a945c26f152949fe10081b6a333195467a423d847a02d411f5079a33241e41764e398d0238e44a0496582be45324b1c9650a62258a93dc6a70df21b1a433c6a710cd49ce99d843b27960d949fa526f807a4af2856d0ad141149b61ee926c946f28dc5d749e182f627827e5d30f0c2e433413c8fcaa4db117c28c853d09e93f2e32a91d31f9549ae345926aa4cf32e42838c6e90cf1be44334255911e414c1a3825519d610da92fcba50a0e2e1292dc029002a00ac90984d0a48f47fc1ef52458a4a4edc929524186d6494a91bccb90a1230fa88fc64b223d2396345850d11c948ce03c8416984331fc1b88488944f20b41bd848493d700f43cd44eb88aa13aa4e3c9eb138e289c6104b7ba6fe2dea90bc28f1449473636791cca42345ac831429584020a521b3c67f07f101ee03d83671e11483e009802706fa489273fc267071e17da73ec52700f239fa5bec52700f239f25bdcb7b09fe2df2906c36320d90eee2fb83bb0bdd482e9389012a3df149c0a091ef007103060b580c09fbb0efc1e184809c3f18f470f4f939fba172c7c95207879e4ae28c5c03d053d44be8e88a7a93f744bc27f850513f544be64d850b13e1049e9ec8be5024e44ba734c3471cd138be8ac918b0fc51d8e80787631c5d11d61a88474a40b1a2440651fd868e00ca8fdc06723b1451e0218e0a9e331444332483d8a363c62277c4ef1079271e4f589c6811f145c04748dd802e23720dbc593036d289e27f8a269aef07146bb46758cea451a8dec685246543d665590f48bab1aa42ea4b7180ba2dc2099c2fd0265436634d93bc9ee3148488d4d8d9ee2436268cc8131b192a0e2538a8280370bd400d48039a32200a5fdcfe317f53c0e0158ca08ccb199467c443386a2169213ec27d03ee10ca603c6cf1e06116462e41dd8a06301a0eac1d503b9381e2e48e06a373075c16942918a4205020dbc291036d239e30888e6a36b4d6c65a43c1877e0f042b944c7898e4f227c6c601116a0e144a64f7f9efe3e340f28fac83ab46640ea8cdca35b29c46268b3aa34b313453051a1a3324eba8cfd2c32652382a8cec51509ed466e256932a93d31a2c66042e393d22d041718af088930244224516f853e41ec9c7515da34644d685d8277007a3c52886ca8f0a0e29c2885c33b0b29387602f805b011a025c9e64a918a463d348cf89408fd31fa4548492b867624aa2e4c5c91c3943be17e929ea19b4f9c5d9443985f610e2861d30b1f66189285fd37b24c5414614482f3123e3dc22cad0510b2942ee8c19398a14b46dc034836b06b2428646e802e816300f4058507b943a00ec7f18c4705323892614cc8b03a22bba495c92b053d27ce61c863b197516fe0e288850c3a16fa4e8cc2913e6140c4e84c298a22141461450758c22465a762c6831d89412e7278299177540c63408abf0b79387e0dd8e1e94eb077c3ca92a49163131445849b18c763042472c35111c9266e6d28ad6916312cc4f040b3916202ca3f4c4c5096629d207ec0fd0fd100860e880df004100fe13b803f27710be64cd89b105f22c82764ccc70c6a3302733d1ff083931b63718c6d244a399a1ffc3ff07890dce32086831aa60dcc2de4b7f8d1a2dfa6becb4b174a3b2457d48999afa226488f4ff58a3a3fd49fc48078d16201a70dce1b187d2c9e1c28b26a0470e542e64c918a3a3244244499b85fa0bd44cd5011a42e379a802d38b03ee111c793495f8c7a257a5edc6ab098e2f6a7fac1f71e4d3f1e0c28fc68ccb199470f48cb9196143c28089f092e325c420a403f807e3c527f8cb2d0a1a2cea7e4cb4b0a0e2cea56ad0c315a93f1e0bd8966927f290c31e8ba6917f22fc49f4fb58c7618f45194fb3813a081c48f4fab860a0c1c55a4fa58a1a30d20b6d169228205b41774f9f8a1a4b627c8c07d06ae3c227c7c18b0ae935be6b7927c9edf37ac0788dc296cf30245b349878ffe157c699412387aa141409183070612261a7adc5650ab20ff427a4e119c222a7a522cefd148926f63588e5e936b3d6c73048f7936a23dc4de4f5b9caa0e7c72b4f3782c24a9a793d3cf031615f2733d1ff005d2aee72a8abb1cb920f641e8e66961f0dd485d4abb873a395a552caa506120c1c5874aa5954a0c1455d4f258c7a25b278ccf3f1e0a13da78ac277010602448094efd85ee0bec5904a45945e0bd452245c5a3fa31aa2e1c5c50b863e3a761c8b517e63faa743c6cf2421318e5d982f516a907d655e8cc0808b07d40224b13803200b40308f3d07c52b2634e86f3277e20d2300c6010612318c58944a3959231ac2518c8e9cf73a1c1d08e7a9d0349047414e698b02168255ec63b187d2a9e55e8305060e2a9a726c515252938ee7f48fbb03d23e42718c59b13e938a637c86c89843)) (q (ReplayFast.packedGroup 6 0x2ce45180af075603bc6df81e91b7902be74580ef1ba1020630c82d7009e020405786f9221e0a7c33c828d09461b12057c37909a22e2a040c29f035e02ca010c0650c320b5c010875b0102046c0208299015e0ddc5c788310c8a1adc35d914908121042057c11b05320084020879500ca02043ad861905ae252405781bd128204b4208882d088502be16b894904f2468c07380ae8b571b0435d847b1055046e032808109e6008430c82d702360ddc6ed81df070209e41e6837909a23a2a1e6c6f9203d058600a8db6823713cc30c82d71292063c8f080e718910206010806505ae02041bb811b00824b4414c8b8f00560cec07386b70d76407c6d6411b8c32376c0ef88f881030084032861905ae020402082991292063c06081bd128204b45138667023504b635d910a8237063c89680fd8a6e1ac491140c18f2a09e48d180e70b550206032861905ae443c4a488b50626063c14f81af129e0f32010c0650c320b5c06086c10d7603f4268811b0532485401092630102039c07491a3203e4b32040c4d10c32498c2b684f31891008614c84d105ae1aec3608021179245a40b780e701d2440406788b5002a468c0488161233a407c0408e991cbe26e429889b6804348543ca84d1025a407c2dc85ab1a1608c42b28657248e00822dcc4d1203e1e542b68567104a4aa4010421585da096493e412d8f2a186413c91a30b5649bc1b988b5062601b44868e611146270409680d7042a2f3a2d5c619164d13ce302860b1975046e03280c101fa134408d910f0c320a7c14684a381ce0e5418989b518aa18144a6411ba21e22d418980b303c2077c049809d1992005c014802d0236237403f83d59d3227021e6c8cf1ee504be81e838081fb0b5c06086bb0d82019430c84cb01fa1e5414c9215025e498c221844b168a03a400280ae825f00cc35885370caa2fcc74840fd85ae030426580650066443c30c80fd053e28d4221839524c503f61898537031e1ac445a8df71f063f547188fec8183019430c82d70416408c06086f9031e0de445c8bc9025d030616b861901820a64811820b07aa03f41bc83cd07b635c21e6c2d70c32082c0c7844311722f240b79101116a151472a877d17d903f680f8795094603f445c816f01d24b342ba40fd913a22d41898bcd0c32332481e8e3b079a29dc319865701f9128e0b688b902da1e54664819b24fa4264115865707c600821eac619234649a407383930b9a22e466483730cb638a21e6c175029638ec3f88a7686e733246b7420b890a122433b86e50d89030630c82d715b60a7c33c828d0d8a039c37c8dac8167186447c40af831e2c9a032c0b305ae019405786c30d821aec6e0824f20f609e49ca906703be32dc1c040af80ca3f8c05982d7018207143218dc11e463d3c888910f0d7e0de4073828b0dfe02bc88140c180ca3f8c059875b05ae09e4060811d0b6a313c00e8379025e10443ff8de508850476789829f0b7219e49a840c19fc60b5c9c085b3189e0a7c1bc81af2095019616b80650d863704059806505ae1b0435d86c304f20304268811d03920a645db8d0e823b09e410540c1961e11ec7128bbe80cb02cc3ad806522220714321869726060a2437f8d3f079a3dea032c0b30eb60b5c06080650f2a07042d985b505320474944812f08220dcc2049131031e112c07488b886e7419c22180e706bf157c45c412f86261954761411d84f219543ad83790df22edc32b91310d8a419c8ea932909fa1a3c08e91e506260d7c20884a30abe398c09783d486bf0c4c32a8bf3116a35b4417411d9f660474985406585ae02cc060827900ca082e6ed8cb080cb02cc16b80c104f21ae40328bbb20863fac0f040658eb6443c13c8f7b079a34fc279835f06e6082c12e8064841709e47bd85ab0416019603284bd096229922d5c02926d2039c7f5820889e71d6c7bd83cd20ce039c0cd88b8879b0c4c1e68e5d07aa2534553860101ae40ba1e6c655094639ea060c6550eb62c3c1b7912d053e16cc4a484430a6e10445f986b11d2102ce16b8d770166311c31286c30d821aec2689187049e313c29087950392070414c8b6b217616ac1e69215018209e432a8f3d105644d42798d6f0126111c29f926317e62d7c5dc8e908c4b02cc6238d7705ae1954312879b072a225437c86bf003a0de42e683131d8522566bb824f08864c8c290819b028d1e6e14c86551aee311c16b929b17e61e6c37c8dd28f3707246bb824f1bc6007462185210afa092c2b946258166311c88783131ef60e5455d894d154e18041c284bd1ce902ce16b8b310d861b0435d9187053248548c381c1039235dc44a92630f3602cc2688565176e15b42d592cd10563cf45c38625062604a444cc3d5136902ce26580b30885225632a8d77230e07040e4889517e64ccc44c84d1176a15942d58b871bc52ed65f986551aee09e48c38795176a0c4c45a8fef1f2a07a47df4bb59aee461c5db92ab038207243ca816d170e16341f08020970f20ac79e90c291332fcc32a84cb006602cc87285370d622262598cbb5039207047ef829905ae4a5c94d83950b9a1ae435f85a90b621a1c79e86e91e362cc40488b869e370c4c78d529b874e2aac35c9214a52f19546bb8bb5039207047ef829917e6378c944c16d203b35bc7f5ccc91171378e1898de29fbf25042424bb5a21e) (ReplayFast.packedGroup 6 0x4be416b802100221b0c360808501761a042c5806d00722524019818f0886498c0328bc9169217c412d8b2681770a64352827d105501b6042829905ae00843528d4d010a0a6416b80210d4a4be401082d70d4a004436186c1010a0a6459e806d17922d242f8916b1ab6062c35e8d730e2e088c593406d89a20c4c06888b501fa2d9428a86570c6604ac1e68f5b2346207c01e806d017615e2036c55d00da4672095cbcd113a052c3f8817b0ee10346268926301a213bc0b98565081e04ba07ec31309a222745e688b5025621f45b283cd2346207c07e8121007a0f520b9c4d101a213bc85f812f825245a42b3412b893e22745e6887d116a144c09582b30fe1021616b80110d8600843528085025e461c1b08375178a11ec4228ca0825f021416b80110d86008414f832f1a8a0a340738949221e00cc032818f0a6e312430589f5192a37da068c3131131021616b802100221b0c14f832f1a8a443c14f828d00221344342802105ae1b0c197862121e20344073828b08720ff436086a5025e15d413c910f0c42134424f8313010a147c37481b303ee15641c7840f087e05cc013809f070209940f541f78a3e18842bc841703ee27e41c7408584f20e040ed8093010a111c62481a30c1628322bac2d7002213441e680210d860a7c887832f051646542b48381046e076c04988f88ad31c846e341eb9892404430581eb02522db44ff412f851633240ed812e8acf0c4c4da8c550c162572277c56d25f2498a21cc6a5230e2f146ed81db04ca351491f43fd80220b5c36086c300420a7c1978d45221e22d424f828d09a21a14197862121e204ac43e8313179a227407e83fd079a236481988491cc10ff63b8817b1bd503f60ba85671d361fc205dc8b5062613bc1ea401185ae00843528011053202ec36286e501fa120c13ed2f9167903f616b80210d4a02ec36286f90dc6004414c80fd04fa35341afd2f90b9903f614c86a525f2338a05dc2d70042183c05d818f06be44b407e83fd01ce295400a802b144d0ff688184b10986320207ec065179203f21afc0bb031e0b5c010860f00220a6413e88b901ce03a452a81610896175c555427d86f2063c3338bc9117102ee16b86bf0042183c00880bb225a439c7ec845b0a3a0104374837b08163fd2091c561172102ee16b86bf0042004414c8123179202ec80e420d84de10e208ad03914a102ee5a491670c1e1a940e183cd041a1e6405d92f9088e17dc79381a11d8a145408a853f1f1d08363be81c3106235cc11586e90cae491c106835f1171083645c855f0182068c567830716ad048e16b86bf0042183c2fc8011053206e43528313041a468c93480e725a215a428f86e9231e233c45c879b00da4be453583fd157613e4300895d154e048c52b420d85ae1afc010860f00220a6435281c3079a20c42b4916902de03a44268a55233a027404886e70d0e09f4106860c8ad30c4c45288b903361e6a1afc5690f35004616b80210d4a004436286e50df20a7c0c78685051a120c07388b8802300440c7829f051a039c45c818f221e44b42dc806480230a7c008828d01ce1a1416b80210d4a0d7c7f5800886bf0b5c14f910f051a039c34186850d7e008430786a5056a0d7c13c88a5036615d43738647112a103c46e48959e4e15cc8b581f71a9241122bac27900220a34073910f0dd2147c45c924b11b90d7e008828d01ce0a2c307910f079a0ddc452857506be1b9c2e4938b14d622522bac6851556188487890050dce1bfc47b857503ee23e694c838e91ef332481e8a2091bb0c4c2d58cdb0181233e18988a5916a030244ac8a5220521360b78890909307ac7014845812e0022397c6870e5e4cfa3cdd2f91555172613c80b91f090ace2e48975136e26cc4dc82b3137d17260bd8ab916b62d5c5ae82b316c50c462e4839d1c6d008601086d1062600d41e78ce51f1a43fa010c02103e6008404a8813012e0c4401180e70006023402d805d05ae062c62486c322063dbc094884510920c0c426477da1324a84049927c81fb063c07e477191ee3952032c8b506260192333c8b506263972312c3a31cad16e688185ab86260204258860082572ae45868b59133a1dc45ae40c19cba02066d480ef1b85019629b89bc8043019416b8021010203040958233853201040de82330d821aec1fc9094846736544118c2107f21adc418412b80821e5430c82d704f2468c5c781cb01ce02cc0d585aa8183008403280811b2a186416b829f035e030409583771046252436086e9070208cc1f8c14712ca0512060c619053e06bc88a40818042019430c82d701020a6406090230d821aec90a926307e204b6627856d025a08d469943f189a2110c22593c121f247ba096cc4f0ada34cc2079322818301940108081018206f40e1812d179245a40b780e9220222d441e809d1ee226f2096c02100ca0204060859505321e5416b812d0d821aec26883f907e11656292806887e31e5409681c3037a18646278521046a08c45f98655028e24342b68595116a0c4c5e18fd707e23f922cac97723fe046a096c619041604b41bc80b32206128e8a6809d207904b630c8c4f046202ca060c0650042020414c87950c320b5c13c91a30182039c05986bb025a13448b7824b0d620eae65f8e8e825b18644a481871ef649a48d1893708c6165208dc1a31785))) (q (q (ReplayFast.packedGroup 6 0x1434227872b0ec644ca2b9d1bb16450216042856989962fea042c51317f22f0c5e987a70a1a2f4c5f086d10a262fe400f8c010f6a1de469281b92706021482b44d189a22b4c1838b648acf11542988d0c89a30c042688b2305aa1a9c7c345338d4a4a32289c47916ca35e456985130512415c9c381c514a209e413789071f12183c0e88bfc8a2735e45698b6516460c4c17a851304d609e484081c50c86422c5fe451396ca35e4569830708f23eb41378a51038a190c8458a751efd0ab634e82ad18b2425a277d2c126e913461828b64896b192c31a8e2e88f30b54002443f86121a821cdc28f234247aa11fc799154101b69458ba6802310fc22c867d0cee08fc309806d031e332428e86f909961b247ec839b033640dc29983711122058c4a080110d0a19dc8dc439b89961be422c8ff480db08fc30984d108b21494036848909961b0c924904907361ac4728406d847e184c23c843f0d0a11ec0368279016a294c176901480db11ec11f861308f210fc22d84b512820dec0368525047e11e422e845909de144a036c6130cfa069c8ee806d1a3d144e052923a89df184c33e86770df201b436444d188b60e3a25ac47b00820132247c26f150908fe21f845b08ba1a14340867d0cee41cc0c78525091e1b1410586e3071605140858193229a024c32c801d208a350411f448f8cee116c34286810cfa133499f92f90bda099433b9073031e14940a2916b1c1d11e621f845d08b219dc3079073091e11ec23c818f0186190c91d448f88b619dc34086750c1e4cfc22e86850cfa1b1410586e31a82422a21fc097012a023433e8677032229bc37c84cb0d9219647e182d51b2d06468db8190838f071c0df802e8873067c7e043fd9cc20fce71a81e91c310f5613292eb0bc6177415b832e875327dc963817d17410e7e0798da8865b3a7c0be832d17490e4e7b281e91ebd0d9e3078f9a86bf2a240bf8a3c807f149489681ed20da117401f42e98da2041c90b42b580b6018420d42b380861992145c0f11bf109f61c985cc84d300748a542579bda0e7c6f742358d1a4ada119c369188d0886345863f0fca1d6439991cb07e60882118cf130c823a920fbc313006907ce2ff85810ba507ae01e8825039506ce174917283573f140cfc48f1e62122c79641018202456c32d4173a20605cc82a80f31b7105ce96f8d9e829729c41378b84825b12b42538c5e82573dbc72e411d894e180205dcf391a79008662983c4800b0b5c01086a5000a1b4433d8313006a188405d86c3245217cc132932d224d02ee00286d1062619fc33d867d05ae0084352922f0175046e36883130177339467788b5097a2a9a002c2d700421a9403281f3000a41ec2c5860f02360a6405d872f0d0e1b9437c90bd119a4d8a08dc60f08720472002c2d700ca0084002806d023601b40f986a5053204ac0208233039608940d5872e8257494c10586810d8202ea08dc29f009e01346a2832e80db14940f986a50d7e1b0c374804d03da47dc836912d0532116c22e804104660dec6a082dd0826051c0a28277278235cc0c48e7f1c1d001616b806503e60084352800505323534036811b025a134436286e5025504b6352852102572d2439785930b221a044bb90831f664be435e87170be1046e16b80210d4a001414c8d4d00da019408d84d10d8a0d7c3729009119d046e18982d700421a9400282991a9a01b403281f30df2148436280bb0d0204b40b9811b0256052a0b9c0e7021203a208dc6a50df21b140968c4f0d02046c0b983cd0c4248cc40f4173916a313c09786810a420c4c352811b079a207c5fb855d1c6a370c72b81b31cbd046e2c88647038608d40d090cf07be046a036c2d70d861afc0108005053201940368bc90d4a05cc6ab93c108861e6c29b83791ad105ce3528c4f0a4204bc0b9879b25f207ac3cc8f971f0a24dc0cf41eba5f204bc4458d730dfa08ac085819f8a7e067c71f8dcd1d1239d40d9c4950245067e53b84b10ac248c20b9cc4f0a4205cc3cc8f97126e14fc2b9938b1f0a13945fc41739ae608ac32380c109ca2b441838b6080db1a94189806d06f205cc45a88cf02de039c7f38bc70d6105ce189817312ba4e745534173a5f22aea036c52100da039c0748a55021101b618988cf25f201b2097c23104f10016010829f000a0cbc68e80850042443c14f800505160ad42b4812e8297398472d83a91ca904be07e812b92ba2a9c305834f1cdd021616b8021221e0a7c00282b5221e22d414f86850d4a021412b80fd9cc2212471a4085952e096c1c0400580ca0a7c14680e70d0a443c16b80210d4a1afc36180851b2a208c3748367000a104c0d988dd116a0ad4060408585ae1b0c35f80210bf2019414f828d01ce443c04285e101fa0de4333812f056a04aa097c443249240b4207814c82572f8c6e68e5d054e22fc4ae8601154e113c25a8b0881fb0194887829f051a039c01082d70d7e1b0c6278521010a176c2f0868503e61a9415a80fd06ce00140d98269146234cc207857c81fb148432380fd03362ab422340fd8a4218842a48573279e14fc1c789250032067c06080d183462a92042c2d70d860a7c14680e7221e233c15a806d9576257455385ab2739019616b80210d4a004436186c1010a02ec340858b0b2201b4032804106f64eac40f406585ae008404282990d4a) (ReplayFast.packedGroup 6 0x39823dac56d24911e9e887861f0382204c144829d05ae1b4430e916d0b5216cc2d89031038a0a2414e86d10d52443c7d993b10fa6327418692f90cb217da03ac07524051e6e83f82fb10521e023c9c34f009d1df69868c488ee3204c36890ed196d088e13c8223221d02e687180b919d62f7497b460f8c1e465a3b1c52313751d4e16a86a7050e351c5b488308e970c145d947498272450a260c4c127691cbe2c188068e53133416b8ff68e2f0d8c29184c9099a30b411291a313c600e47a58243222e402a2eec60f0bb91bde28f939a8de710ec4b8442b8c9642a4215926085730ae407346f180b604a442f457183e215c22c6c58d0b79197604b865c8da700a43e3446589921192312ce610c4a396a35ec09b22fd1ac60e88e168d4314c45cb43898712172c3a587928ce329d470b4667860a246a330c2fb04de0c1c90d465781ca033c2424653a68e32d2318cc45097231f2004cc5d0011111686b8e22879712e4553439387263dca199c2eb21b50c0e5de853685971024222851d06ed095626d90348333037c4b941579a320ccc1e583010a52055a064d25f0596032412a81f1033209bc3a44199a11a2b540cc82cb81924fec10783028333497c12a80c904de4fec0cc820f003a1b3c13c81f105961bec1279267175218c2165c6a7050e0b541658fa08b3b1e246264507989a4b4c4104303803a3f2212acc6b0a0e32d2064c1990192443432293fb04aa03248868653060616745bd46538c8a4fec2f1c6d123250c0e064910d0606178c2cec6cf0c8a464c9fd43038192443436c93fb06060b964ab93d7060a204440d81750ede1e248e3832104d603ec17291dc8af719148c94303a7f6026c884864504ab3184367919282af010c66840c9a21a2b540cc89930c6216749fd819909fa46c42bd8d1924be3f2406485071ffe312a064c59d24be4fec0cc84fd236215ec68c8fc906060a0c03e90cf09b6049436a86d30db2317c34e8cb50b0603243f1877f04aa348c83485f90bfe09ac0ba8cb323ba414c5fb86a50342372c32940c9a01e43ec33886f30dea35f4064844f0c9a055a2ced3fb033213f48d8908d0af701f486786cf0d4e4e0c14382d5037a2ac45e583dd0af509562cf859d03720952329d1130bdd18c66328507195d188612d9053277647722f1cb43138517864a8875683f713f436a81fb0de1177635286c48baf1b448c490b48b73420c144810f1dca2e7478145aba3661ba22c8cd2b084915e634e8309237d15ce29584ff0e6a47143d581750fb515c6182820c89d712b4275456b87f640d4221913d06ed144e2d98376842b0a2410a40bb81763cea268c6810d0603521f5cf1502410df623d837c84e709cc6fc43a39bde37cc1d08df484e737bc1d18df284db136c29b4207805e0cec63640858d4a4d3a027c085180a026c0278b64822b07bc318404f810a30144ab880f201e20443fa804f022a1d5c0428c0503020c041828b23060e2b4c14782ed034e1b446008207266606349ac826117fa3f0c8b64115809e0214602895710361e240428c0520fe0604528404f822a0214602895710361e24407900f10221f9446f88db17f2198430f804f1646348c9eb9255060a09ac136827302a2246c21787290ea60fac329883f037233b41c082bb1cc10fae2e08bf2809f02146028bf9022a1a442bc8e0b009e294437b8c00809f021460284d1138219841438bf912ae20443f2869107d60c04534804e87d7021460284d113822fe44ab88110fca1a4466885290796013e6008be922fe20fc28083470372013c5e94115822a02146028957102213444e086d70db215cc17d8b2314a21b440c08bf907d62f4c5439123068e1e9c21b901f00fa15c46c543eb851213444e08085180a0fac5f08e0517d104560428c0512ae20443f284d113822fc437d81150dae15cc17d8b2314a20a249e0818117862fe40708bd31ce241f208ac085180a255c408851317e2206c3c48085180a06040c281148a27021437d8bf1180a13444e08bf924d62f0c47d8f49164513460428c0516ca0bf42688bf10a1615ac2898e0a8ad72d942688bf102fe021460282fd00862b4c90c92750a5a127c551912d17d113460428c05013613440428c0516ca0bf409289571c16206c27e850f0a0a4f443c48bd317d22f84263939702f63074591811506024e6c6ee856b1a95134626885138a2615e647e8bf88a2702146028b6512ae206c3c4818102f60452268c08501363012042c0850a2623846bc8a35000a0a72042cbd3010a2fc42688b65030a15e2289c08517e22d940c28bc30a12144c5fc863b09a21a2c3f8857302362c8a2bcc54317c1046e6bc8005228902165b280851382144c5fc82fd0236132c5e98be111fa2a0a08dc6f90236428c569411b810a270417e86f909a20a8c0bd909d0a52046c28e85771fe62f8400293df02c63cca08dc08513820bf4268817b06461e04151851317f22f4c08d8e6d0c7623641e68bc28aeb1b243528618810b1be4268851317f2148404288fb164635e456982830ae62f845b28575017f037c7a280bf0ece14a43c192650aed15d62898bf90df2021447d8b231af22b4c5f082830d3a134434584cb17a63d142278765115a20222b9c2f516c902165f08085164635e4569828316ca0bd42898bf9178618ec268868b17aa2fa42b98bd30f4e)) (q (ReplayFast.packedGroup 6 0x15f2203c05900a6364a0c6ca6f07fe233c4a184cf1af2313c290805300ae101c0a28d7f22d2104c2d78edb031a04149498ecf1dfe172c77745af8c66014c2d780ef1d4516be029805708da21a4457888304de0c1c3cd441380b2014c77a80ef1d4d101e02a8057080e04e420188eb1bad101e26785210a92133c6bc9137002a039c0b9440380aa01646ef43ff899e313c29086f900aa0164127843b0ea2410449c88fb08060ffc09c84071bbd0ffe0a28417155e0ffc732440380b2014c20184131b25126e37c85af0b6a11e49b786c686fb014c02b88a910ca234c46882fb04de220411a435fa4e20df217fccf107c90ace3bb883b0e46245a10fc50b0a12213a011c0230056266c8d14219843235e46624219843e2a645d5882910361e2486e8bab05f61d5c0dc82b3105220443ac828705da222c0f78c8b194e381413786d504310ace4148a05043e2eac159826f15310ace40d8789043e4fac48a8baa843f060465d8cc3105220443f28043050e0386683883e80f30a249c3405d81c218f410786ab00ba087c1598043105220443f282ff0a4a165c1438e9518f6217c0dc91a304ee169403c834720da1c5c83e42ff856620a440887e50086038410f852500ba18f410785970d560a1c74a8c7b10be4572159c21f01c2083c35582d70a690886394803e843f003c41488110fca18f4348804300ba083c8f28cf901c2087c5ca91fd2395087e007882910361e2440887e50086038462691cb23fa264202ec0e100ba083c2cb86ab043e003c414881110361e2401b88b104420acc6ff89e30f5e27ba159c7af135908864cf8f6d1391038602e820f01c20bec17b8221043e2d2c24d83828443269c9d189a0843f083c00e40e1801e010c064863d1c1501760dd8125041e165c3ab82ff0c7a003c02186650e0649a44ab850b019218f4408881b0fca1e242cf857f00ba2e540708ba080bb017481c40e1a5e6301a01bc7570372087c007863b00860d7c01b82ff1e3100de1af87570372087c0078043006e269c17d826f1052088440840378eae06e431d8703001e010c143850901c20acc4e291e505f64fac34888290d5200dc9c7866b235626921afc7570372087c00780430d5618ec381835f12ce25ac34888290a1203843548cf9103227143d6938f089a047c3f4854e86bf003c31d875703721444159931305fa20a440c87ad2336288a10fc3e725224bd410f8969147a0d7c03683e70d120c9c3c08a5f0e65087e31f83e725ea4a443ab81b90d121b6c3998789102220140339021043e09ac44e826f14164bea44ec75725564bcc112845924d200cc698890c900b26a474b882912fd087e3449021043e07bc828826f172e2e7c58c8bd9105225723a8c43b0ea107de36881f68fab2bfc02746f3805e33dc99841a9a2ce06a401746bd8802186c679428b9d160a2c6e844c7852a0072262c5810bfe387a25fcec92456264c9aa41a98352069c94790648967368c0f38da084bb0fa40b7857684730974402823887ff0d5c015852707ba0ffc13b440b8b6635321d3c4110eb60e9a0eec40b0885073e5f78e2282f32cfc1828b8c82ab055424f809b0d5630240ee81cf096605e47f1818111621fa431c8d748967127c60484b30eae14740e081c90906441446b8940896707742598c8683bb06d40e7c4b3191d06d62c18635001e0a1c536415598123b040aa81dd039e140c0da849f12ca12cc60d8bad20d905562628965036a055426341dd836a127c262896503ba05547f18bda83bb06d424f89651fc6073c28189d8839f073c24f809b0d221abc40887e5101e06d427e868903ba22748e4883e83bb12cc63b41cf836a25940e784b318e506d60da8503097e077426284fd093e1aac95686a30c820d9499d86f283bb292c04d81dd08d62b620eec6bd0966077462046bd8b06259436a809b12e2312c34a86af0d7a4094408834703721fd43ea497192e22ea4532497181361a5435788110fca4d145384965896625944f3850518f12596259849f225a253e4f3850f1895131626289fb093e44b406444c58192127c8968f350192131424f84b318e2140c9068e0887130b54163800483330ac40be819884a309441c44937838a0a6a492c4cd08f1246e1378a8e91fb2a3c1378ba4889b3f1c226895a8b2b1a2c5bf4131895a293202fd1b70b29017617d863d0eb204c4927405b80ba017c02d800722ae36aa47cc6a5215d23de30a8dc091c3147474e848891bf18ec3f28351278d23760e293828ae318e42b848d98df2132c46c48db8cee236623c86c8919f19d426586f90a3a46dc232803f0c8e47c2466cc2d1fee41b414c8e7091934ad46d348c58cea00ea12bc2571bf108f6371823d1b1522e60c284ee90fb1a2c43e48b58a0642223a4c6f9117d19860af87488baf1a7433045b9804616e21bec6cf0bad0ce619c837c88eb143423a48ad8a4a429216fc51105bd0ae606682b8914b140467d47638b26476a1b3c58b06cd06ce428876282d305a40d9489d8c6a232244cca911059225628f8f5a91231a14861487d8c6a231242fc6cf22dd0b7e31f82de856f0adc8d0484d80822e62056c813015921268e0866f18292116834909327851e8636382d514de00122ccc7a110661664940403b88f200ea415c635131d20a602189568fc718dc78347db86b6473a3e3cc49057a) (q (ReplayFast.packedGroup 6 0x5a603a805500b2015c45b892105fa44646ce889b09fa14449cd88e8829301d4494864312a61be407187fb0f561ff43bb805500b2353c480851d23e20462078c05500b2248c276891281c712944a5895300b2015c858814880df01d4037805500b203c442588531a5e05a43e688430eee038c573895281e301d402a805901e20bf445b8d2f0f921e74460895300b2015c6b590b1117a0526307894281e3142c03a805500b2014c07888b71a5e1f343a3817d026903c603a895300aa01646af817f0e7a1d143e1822b0f0e34bc57380f10645045e037885a80eb252c03a81170233015402b88a12232231a08bc05900ae1dcc3ce8d6b2162250c4a9860f1271038e037805500ae211c88c884a80eb231c03a894b01c623cc4a9811700de0bfc02c805710b624c417e85110a2a367491e8938822f1be449840e380de087c08b885b00b2015c17e8d5f0e861d1c3ce80e2822f18dc4794075918e254c28c806f05fe1914898807508c2117c0a440758336045c4a9805100aa014c014801500560a5c08c8c991ef2450403a823c822f254c28c806f05fe191489881490a320f7408b926c8337254c28c806f05fe1914898929509ea0f740a4c95300de014402c805710b624c44a5846f05fa142c3a18d9d0f3a24e485881c7029106362648c7e821b449484182011e0a38b2037c953021a01ba0b4c30700aa01646978801244d03c6183888680e31a9c1cd406f80de007403840e38c5e197c36d40c38d4a3d1a038c05500ae01c446388a1194a1a6c48b4071926214bc48b406f80e2038c754805300b2015c76c806f01863ba485b8e7281870164071805300e2030c0b48efa818701c4029805901c601bc754880b1dd2066c0b38ea701e23bdc0c68495091a3bb477a8d451dd608140f28c950c86030a102c05300b2015c0828ed883cb014c02c80571db217a42ed8ecd1df2166c763820503d23b8a0b4c0f103c9038e078806f033601c40718169218a089c029805710163b5414a91dd21c6093a14ac05700a643140b38ea11dba41843c784950319093e809802b207a45841ef4227813a482a0b4c071218a014c02b8cff00de066c113906f062605a48ee86a7248d089e03880f10541038e037819b24b2089c813824f01e201c402a80531d76038c75e423d85aa3ad2113c06f03364622078c19b0a6d01be038822700de015402980570122042c75891c717821bf2037c071044e149c037814481c71bbc75b406f844e4f04038805300ae01bc17591dd1da6453407186c11d7e3a840788eda80df0a540378093015901be08780710336089c9e08d9900de360c73e823c80df0acc1fd806e85673664028805900a6015c7888ed91d5208040ff810b066619642c88ee91df640ec0f2422783360f8c11342a180a6015c76f8edd0dde3b52113c07100a6016475480571db20bac774810b0336014c02c80571db2444c29d8efb03cb1bbc77b419b80e23b2c28d807100aa014c02b88c703ca3ac48eb8eb7060a22820c6c8b3060a225a038c22700e2015402c8931118e24a41508d2f0a5a1f243d5879d1072340c446828f24020bcc1808229094a4f6c0a4c367128501c6113807d1262231c4798149009e10d40388301060e0c1444692011141052649888c700aa015c0cd822700fa146c479807700a2016418a8eb9129614a4379863725c6117c4a184fb0c260522038c07d0a360acc038807700aa015c7a98f5904be063418a8171114d0ace1eb8449235d089e11381e583ca24c2150c05500b2015c46388a11252421488c422b80aa015c87d822b116e446444d422b8f86015402c8d2e844f24c403e88f31af214244638055125222345d1891683cb015402b8113118e066e4509119060a0aca0c6c50900aa01640298057118e252c450863722320fdc3d1877482934a4c1eb8337078d043602a805900ae1be4290818d0336313c0868825045a05247a881391e2e3d8c0f280f31f5107962678479054105260cd86f907f20f8c0cd8c4f045a0524278805500ae375a0a4c6f903361484412807700a2052409c883d005a32820a4c5210df215dc8f384cf26b9043637c819b07f2014c02b810d218a4f94949878f029213c476e87df1d42125448b414987c64f92086c10d00b2014c0cd8c4f04563b1c1138ee303ca3b348878dca821b066c627822b044e148402a8053021a3acc0a18ead0292372c0f28eae829306240c381ff19f904360cd86f907f2043408983e2821b093c08684f1204e1f7c37c819b07f2444c6e5929300a60f841a2928512860d7c48b837d02923aaa1bec053092a3bcc3778ee686bf3b4478085cb1de1093e8c4920a8337016402980570d9e0f940cd8cff06be34120cdc3e521961b3c03e870503360ccc8d9419b87ca1c0402c80571a2a35643ee8c371ab9063637c805900a6015c0c683e50e0e33fc6ac87051a5230dc8f3418d8df206340cd824f127223ec029805708f20a8468f914b007a36220cdcc4f0a421be40cd8479228a0a8414e86850cf20a3436391350b62347c5fb855d121e302a0cdcc4f0c662fec1be864717f60ffc29086f90bba100c89c8413080e051c0cd8aaa882705142fd8aaa8807104c20384028827195402c80531afe3bac77a8efb08da1712203c5210272115c2a443ff89360dda0c6c5210df2133c1ff818d27724d7c20387ff0272) (ReplayFast.packedGroup 6 0x489479e910302ce12ec0a0820680af423c00480270b9a2aac02a804105aa0a1c02b85212352187c3d3861d259a35dc0e481c10b6216a4354916d2732157c79e90172025015e8478009004e1734555805505aa187c30e92cd0b6216a435487f303a6440a02ac009004e33a46738055073a33ba02ac6e10cfa423c16a8009090e1352020d08f05aa135c84782d500820c5c6774041a11e0b540208055031e0c5c1968df480ab01040048027211e029c55582d50886173430f85b12325010684782d509ad00260208057004e1aa4004908f05820374904404180ae009c02a804119da025c02a40418082025e16a861e8083010435482871a8e0cec2ea8023166a071c017405580ae035401386a900120a1c6d8829d058247cc2f8916b00aa104416591f71a9a31ea02ac057004e0024143876301aa4c343548db106760a7416085f123e615fc34082bd068e127c04b8c7b037201046a681c704820dec0fc847f019618849d5864509ae01542ad856505523a042f5862504e6058420d9029045e20443f285a102f21a8418f8e42812f1a04143809681ab1aa414382d50ea6411c6a3847b13021a1a02bcd79050e0a7c14380570c3213cc6798009211e0b1419d82bd004e01046a681c706f603540de8075221505865c9817b1f4d0356020861909e633cc13c881f05ba4e3c19c8d7302ce10442068dab02aa3f2a02bc0d5001235e484782c117ce09e402b85ad0701015e06a908f050e0a7c0048d790582015c25d82c5038232dc04a80e481ab18742d99382812f284c14f40859b5e00d6226805d13e90026053808505aa009c00486770ce61aa46fe8035012e10440b992490abe125c8aa4097810a0b5401380090d520afc01a84d7080237f462484011bfa1ed42ae86251d0219540f24035806a00243548654806b07142da808505aa00243548dfd0ce6009c04b8411006a261c8c98442812f021416a80090d5237f415f8673004e135423f84d7229215942ad8e8102a6081201ac027082234440b94009810a0b5414380091bfa00d42d680970576035401a81c1012e001c042800905aa37f40b085b5004e19f487e8cb709aa1a8c0698411081210340a28d112205025e042800905aa37f401a8161038216b40208027050e0b4c8c88097263a1a1c65b8d0f01a613542088409081a0514664817282c307042d68041050e0d840b082d32322025c4a0860682c3070416a8287000e0aec4a080d580ae1a1a01ac009010a0b5435e8041080237f401a881f06723f2c0aa8e8a806b0a1c35e8d4d00820cec1bd8523038e10046fe81bd0c8a448426b839718910026020808505aa0a1c0b080091b6220c2004c161010a010416a8027050e071c10e81bd00ea00d41ec8405066e43b406a8a270c8a135c10f934b03b2426c00483970bb21df210fc645050e01d4199821f213e08ea10ec04105aa072c30f8762806b02140b081c70082009c14381bd043a1dc48768ab103421b8401a92210576434c85b92a10bee363c0a0421d850e01d401390f5043a0aec10f86d10cf6202c2fb421f86020b5441684d70c8a4eac1cb9059261a1f1a10ec2d5105a135c6558645004e0a1c9a5803503b200249d583d50aca17642ad930d1d02081631281e58dde3a4a0e3c041004a4b940e5864513ad05862d680270b6617b42d680270b66137c8f94085850e351c0e386a925620b340eb80070536350410281e502c2102c2d6808524f6496a102c1d70d52351c1438d4103ca1a8c38e41e5850e0ee401141c7804e0a1c10282cd05921a9c9b780411bfa464458b80970126079411281c700562b5a102c2050c3a0a1c10e4205850e081410ec6a7059e42e49c14205850e0a6c8a282872172079413d890683cb24dc2008e52838f12bc223415380863782051c1bd24fd009e1c7802b050e009c19f8019067a028c01a815281470e3c19f80190056009c14380a31a8e054e512839481470cf40158027050e0afc15e83410da2335486980a3216e335c670815304e2334c6c780ed19b1066e3ca8238826b0dbc09a417f940613144b7416986120a0c345869d089e14bc39184a10b3243620a4c68b0d1a2b8a09ac6f90996236c8a741199472061453f41179bd21b0c1d140f1891e2e6a071c4c71b2101d66d2894080df389c73c85cb1d2501661b4888504663f6c01985530a6e36bc0c790cd04f23da202bc6730cf633cc82f809b0bde474c67a40558ade063a029c34700bd01460288053001e01bc4a540519296014c00780510fee1ec4414405180a6003c02b894300aa016449c882910221dbc3e281190da20a3c8b6807500a60144230845f0bc1015e02c8057216101d649484ed122d01be4148d671ad5014e463807500de045c17e895300aa014c0bd80e310c21d543c0873f1abe04d443985050a1e21bc89e886881c7045c037807502f60bf44a9805500a60b54071887310ce251c434849f10da143c06b844f08e61d0409a40e380de01d408b8d5f0e8e1f848cd886c80eb045c17e805500a6015c13780e300ea087436a81350e8a1e1c81c40e382f6045a03ac4290f0a40e2037c06f00ea015402c80e3123a03c439e87c309da242a078c06f01c601d408b891d0a0a22ec17e805500a605ec09a40e392a61be408b807500aa016402b80e30ffa1fec3bb87ab01e205240b4850509da22cc17e8d9d1271))))) (q (q (q (ReplayFast.packedGroup 6 0x30b446f8c56801307147898f4f0c860a2482b800920ea09341009369056e066a004c04f00121fba07ac6150d4e0b1a043c35112fa11d2011c5ff194d001609a8005004629bc07a89f115ee2e6c64d92d518f1008e5cd80f5010e329c57b85ff004503d66bc8134810f021c6514023885632a2002c2390082001416b9145040500160028041009e021c01189ed15ea2e5c628817b097a035c07c874d0ea9008e0028041009e008c4d28b8515820d3c25e80d70f961ee439880f501be2e22011c04f000a0104011897b12f22b7c0bd834f097a1e2a011c02302f627c2011c307009e001411583230f061cb401189d5097a03dc06f89de804700140278023097a12c4620402384560c1c19187830e5a001407c80f701ae037c6204005800a09e407881e51c65001611d8087000a013c27986a520e6079429b8aa91ca1001611d808719e600140c783cd0df21474265824b27150016020823d0046071c37c8005009e03a4823844b074d008e49280e7051a008c8f0423d9ca62494145423b8082021c30c84790d4a23640c78af283cb01040024087810e1a5c043813511ba27c462b8c7915ee07945cd4135847232b2043c239195a021c11586150cea04d499d927326ae032462b8c791952329c554868d0d36447a09ac0870cea08ac4f8934d18ae2a0c63c4087826a4e9c09a804104f22a1461389f115ee2e6c247934d00ce0c1c50b8d611a02021c1894135847232b411d89fb026a232a11dcb9b047208ec6568041150a2bdc62b8ae1055e132c554423b808208ec1838af684772a143469357142d08e6007882910361e2411c8b4717364e844f841fd8c6a07f211cc239001e20a440887e5008632a4385883e8473328c0bf82890302026c4ab880f201e20443fa822b26ae27c46548aeb26b24e4499d8ca6845f001c10c422b93e20bf45cd422792be272a01bc037250d069e0d38756843f0164020421d8c9632f2108c07d0c8a10ec69c8424840f0bd415242058a36191403e83dd06ae1072101c041159a07e61898e4683cb05ec8e891f90ea9078e3688c4f00390766368913083a7160418482830d3207442ff843f055a1d943b487c10f2e12442e941c788f21b3205fc307017d062e0aa818282ff0104007405b80b628b20bcc51f241e10ec15a41678b0217fc19441618ca612dc9c6415d8a0a1cca0adc33b1ccd05661b1841682a7265c31c89588253218c9ed406f83c601ba090c4dd0b863e4a07fc6bf0d823a2a049c0930615037637c84790a6503567f685471ee5033e2c480fe815f0d842c640958226310c28d9182811b38e40df927e80b718e45a940078b161aa4021805b0eae0104962933b0c2244fc36f828720f60704122812f245a45b4448808d012a215400388411552064c29f8c8c80b7033c2c586a900861aac3ab8041050e06040e091290c22015c269815b1e3a016c6bd83c9005e12ec05740cf819e0c042c586a9008601043088057057642442f740cf808601043088cf303021d5c06e804100ae4cec89481c1050e162c35480d5019e3cf45c0808d012a062c42e40cf850e1aac2719147019e479206ec04126764ca206ac28722da010499d8521217646a406987df12a2090c19f80d4819f4ec48f5409382b2024a028c0511761029e028815c812f01443cf409380a21c9a02bcced0b16184404990e9012e452c2db86e30a661b9c36f80570086000c99d80a703ae035494985e9019e0e3401e92ab005e2dc46fd40d583b2184410840cfa19a04bc7d78fa11f623edc77083ef0c4e30f2053c6110b16024c02b85b70dbe33b400186a9052648241c68950812f0a3c14e409386b6015c001836d1a420a7202bc6111ca50156297869b09fe13ac16887d68083002402740278d5247cc26f85ec8013015c02a8041211e0b540048027050e029c09080930aca498c41381c9038245b42c580970dd215bc58080cf01ca135404a845b2425025e28e84d48127048484780a705aa009c094861f004e002402080a7024204a437386e30c66423c16a8057012e06e424f805524c61d8c2b685c903d60354699930d02a647cc32c86810afe024c1338261158e111c7c28d73112a03748f28a7904063c2a0a9c2c1189104a62c585b114ce47ca090d08f014e015c02a804105aa002401384d50a3a121c22d845d0252186c090926300d215940468f848253254430e808d10a2300a090c16100ae127c84782d50082054c09086b310221f9400484d5006614740538055004e186c9318c910ab2159412b8e8f0b921f1c6248167028227ac09489631c860c7c4d488211355058602b908f05aa01040a9800909aa1474243845d08b6025c053802702fd0486004804100ae423c16a84d50a3a121c22e845b02a6025c053802702c205e4090817f90260e6c4a883010c3632443e341798a3a121c340861d04f2108c06e4161838a01a430d865d11c5048684782d50012015c26a8033198a010428e848708ba116c04b80a7050e44d4522812113a2058466490d51a4e17920b0d2ab0de204a44a8817e812f19dc04b40dda19a4c3472140d58bda1a0404bcac709a9015e847800905aa010402b8e6b1fb21a8a02bc009004e010484782d500ae3f643518e7480af0e7400480270b9a2aac02a8041211e0b541438c7b00ae147c30f87a70c3a35dc0e481c10b6216a45db86a90abe) (ReplayFast.packedGroup 6 0x167c10c857f0d521a1c23180730129005e36c86d70b2e05fc0058045001e0174021882910221f943e28037185a3a5429288cd03722ccc9c7907708f6001400b91a3039642ec89a8bf70e3203ec08590f909ce0d0c0d1852d14b5005e00b8029273200741f540458d2205fc2cb84c9002618248968044802705fc26488e10026072c3ab404582fe1b5c2cb80170d5e20443f288cd0eae0b7482891e480370d1c3048597008a03c452f801b02d22c540a7416982fe2e1445588d51c16045422c898c8037011402e8a5b1466287c00d8d090a8e3342078c0450c12165c52f8b7501e2053c386846b2409053e0788320822f18ec219411589920132086c6e10dbe1b4437f90cb028503d600580ae817b0bec708877a816b332c7a240af80822a7202ac4ad00a9019602080648157146c0899125111634640ff810d14622f449014093805245c2046c88900090136836804d03da00fc41193e12099021604d8b7880e301c40428c650082321c16c800b0bbe30d46bc8cc1013620a40aa88110f8a023428e84c922563334002408d990e32bc28484ab195e20a440c87ad190e1a5449a82a321921f44868910720e2094c0c6864d0156053c049408580e20a3c04280410732023462f907518d2162446e8c6f013620a43498811102e203c2e287f50f2e403c311933526b2173c22983010c6e109c08a82ec811b021407a8c6f000e0214634828f18de026c4148811101e17143fa900f0c464d6418093d305da4f2c0f783cf216102160e28107011a021471c828f20f202bc2df828f0da21a9c33a92e7009e485464f83810b4e1b0c05e40af8c8605f40ff80af020e02340428e390da202d4675827502d219d40d9804f07c2064c689923d1b02147429b8aa9065a045c74041938dca1be41818ffd1552394435f8e8082fb4bdc66e40858c860a3c0424071997a01c46354085837e08040ea936880e3021404686430da205a433a91511986323c0278385051e1b44353921518761a7c65a8443236a142429784a91fa61534180807082d316fc046c107051e1b44046916c82b306f4981414d9fa23f3c2708f5482632aac1e2804e817b073c5dd8e0706220e7405e411f8016032208cc23302fd03fe5378c8a810b002c0204069a59e2652005cfe10016003c96d811900d24384002800b06c6148c4fe80590aa603fc17184ad05c6047c3198645122227a4042411f88aa047c1e78415086204c4585411f898229640be89848233002c32782330a460d8c243845d0912127c005806921c2001413b807d001e384407f811915e22c1455b8a1b0d160bdc2b941199c2204646448b4114fa1a2c17b857882334eb45aa40ff96962bf462d8c8280d3438403480ff06c636642918cab26c201f400e40ff8016193a034d2db0016003c03486450c8218cc87089fd0aa633043458603010a127c7a640858e661f6407f40698a461bec8f840398fb2466c504400b86c600cc6bc811f18f600e421d818f001601a41b1852313d6122424383b707861a0404280271f95002e01c83630a4621440058118823f08cc034803908760d8c2918d79185a121c37d91a30cfa4f045a2840f04ed04661b18f9907864c8201cc03900d319142918363244a01a207fd0ad197100e68708cab0a4600e4827804a807332ac82780ff06c6148c20a81590dbe1b8c08c80390a4605340eb811e829b07ac787411f8d021aa41dd8f4c80730d8c01c411986c632ac7f0861704ea0f1a07fc3630a4603fc3b584cd0d4e19f43428d65082a1b8c47c865481ff4b6c1b18523090e19dc33e86851aca056463d8d5b22d600f48de819323de01fa042c0430d5600cc0a68537010a2aa47bb40f79c0a0012078c26f14c101d6978881e80471a1403a40059736008c0028ca280771a9437c87a0800b03dc01d80dd000a231407f83070d3a032430780f1023229fa078caa915c1037653780dc807703c457b8ca703a200ec54285d70c9632a201dc0f7023e001407886710c86370447b819b0d86013c01d8c57097a388a08fc023194503fe0788af68047008c078cd7901ed008e57b80ff004608ac07b83070546165c002864703c60c4c13c80f11ac6313c542868b0376285c10687bf03e2071a07fc023150a1a2c07b8023000a03fc115830715c23a5c50b8c570a521e0406490410fca24f402740ff823e14d2011c00501ee0c1c1518023184e076464d80ff06ba315c0c2854318f103fe00280f705460c1c0118c2703b2326c5a3831305ea03fc11e80c918ae05a463c40ff800a013c305823b009e03dc26180ff1c8d08ee67283f883b3191429386f903b20c4c672903e80470f9c011850901ee00142dd8c9b047a15a2011c005054603dc011852518f208f45eb84792485008e0118c5706a232a487987eb0f4a007c63c4023800a03dc18385f90c16008c027823b047b1334456845d03d908ee07b86a5058e326c62b8c790e46454c9bc42398bfe10aa08fcfe108f104662a08a73023e046425687d6845718f454241c7803a2c920c6c6d9063a42aa07bccad031a060465181c7195232b4007882910221f9404d80f7107d071e6568691031a003c41488110fea1f9404d8005105632a20c6d357195a003c414881b0f1220443ac8b9b150a0bec078907f189a0c045a388790ead04d617a82e481f349040c640f78372001461382870082)) (q (ReplayFast.packedGroup 6 0x280400780710e1e321a03ac0530136004c03d815500ea0c1460e8a0080eb004c5d340538026014c036800f050e463c414881b0f12203c80788110fea1d640098ba7197a2a5469182fb20fe01ec180935910fe222c1778cbb2762042c3548c9c80a7003c009809b0d56014c322807d0a4e275c0bf82871b4a2e9c09a807b00ea0172029c5df0026026c0bf80531d7222b40ab807b174e004c17a8e0b1f4a3192029c00f050e177c41487b100261a24002809518561c240078829101e403c04d809700a614b48bc807b24aa0b6c52e8b90812f004c657409582fe148404a85b9115a004c6068005001e20a41438e050026321a04ac17f0bbe003c41487b100261a240228c0d0e12004c03d82f5174d01ee0098b4e80a71ec40098e0525de30641e88c84808712dc81488190f5a20443e2874f024d00ce114829e803707243ab4013801e010c41488110fca014c3ab81b9107e1ec403d803308b2001422e845b0d0a006c00986891b4a06a493b809880a7014c0dc809480a7006c007882900f6004c40887e5008618ec02985a4812b3c3c019c00f211e01ec00d863b008620a440887e502fe02543ab81b90b4a0d1c46a818f0b3e16142c3857f22b20e64143880f0f76403c1518b330066121491c86e1000a127c34386a905860ea46458c751ec24d0c1288498812b14945998c2c8037006c0da8c3a80f7003c00d80430b2e177c41488110fca01ec04b80950b3e06e43ab4095812a006c2cb85df105220440098583165623b45b9828f1cda27340548157000a381460d40a98156249a04bc07b10521ec400d85970d12177c04a8c3b012e1c2417a8b74812f010c41488110fca43cc1a48353107e1a44407801b08ce06741428b751052206c3c4880f201e49548348d230cce10bc0548151048e23bc04b4095905220443f280430d56022c08b407b8036304400d8829002601ec04a828f01c200142dd8e051895038608380aa812b49e4143807b0026369400d89b1105220443fa87e50f62010c34480990e66001475c8c6b21e620fc1f681b91aa217f470e81ef0b8a06dc8e6407b803626c441488110fca010c3448757037220fc03d8c0f0e6501ee3768043003626c441488110fca1d5c0dc859f0afe456441f87b100261a240e181bd04321aa45c08005249a276c17e8b828037003c00d817f00161aac009804300ea20a440887e5050e0384322807b08763b5c002810d140d01ee009800f008620a440887e5050e05fc005801b01c21aac03a8689019203c404a407580561914293807d1f2208148c986d104ed006e0078287105220443f2804301c2006a01bc6450a3e10ec20a920702f9006e007801b02fe002c14380131052203c80786ab006e056403a80f100f6001408689db0a0238144f2410d8d22458c63540f182fe002c00986ab0df60f6c002886b196901ee28c807b005e352c87b929480eb1aac009800f105220440bf801b006e002c40d87890d1249dc04a86d5140e3e7403a4095a4ee206c3c487b10b2e1c249658a0727422d4a03acb3927422e0a01bc28700fa369401b8211219e428202ecdd90b7200ba01bc6450bc601f401b888f20a615ec367810d244246248a6403780fa149c0a383f12386431c8ee401b82fe002c009882910221f9402186450b2e041c4d18179037220fc44f892d1e92230a00bc4f50009004e007882910221f9400b86090036004c03a934516a500d615480048037005c007882910221f943049345175d005e00980170b2e1a240bf801b0a82003c4148811103649ac3c4803501e2002c064918f0e6500d600d85410c1205fc00b8597127e017408f8e0a8037290c00d8a8f012a005c08a83050c12255c40d8789064205fc0058a710b2e003c311824727ae02a4668842f02a214a440788110fca05d434880350876479c70580370dc600145be81791dae2f1c0178197153643cc233834906a60a1443a8096822b004c51641038a4a217c8ae829e80bb005c007805d147620a4519926b1021025600d800f012a20a440d8789102218241438103170a237c5ba41038c12004c08188df2359040e8d28b2c81e3287c182814e812b004c2cb817f008b46dc08a40358b2e463a00dc035001e005c0bf8045001613243ab81b900364f7441488110fca010c34485a5068e1064039c15d0009006e0bf80450016165c00d863b044d006e3448017001e010c41487b110221f94022817f001602543ab81b900261694039801b060a262a04ac95b1f6a267c03991ca80eb20a42ce881a806b003c0218013002e165c02e8a3b169600d49eb4013801e010c2cb80170026463c7054013802600740648095001e20a440887e500861d5c08185f48027062c022807500250256005817e80eb116428e800f0da2165c3ab81b900ea1aa441488110fca010c0bf82191cd22352009c0450b2e004c0d3905080e70d1c1a6924d009e215c0024045808a003c414881b0f1201cc04a850f12d902565c280f112c101ce007882910361e2400b809500e62e14078c14b125d025600780431e4a382a039c82910221d3c8974045801e20a4408801724ae003c41488110e9e1f94021894f268a281c8e88c6a806f14048a34017963e005c2aa80431052204414387e5053e06e441f8bf4802f1b442aa882910221f941438043002e1b5c2cb86ab18f606e48d192690e06) (ReplayFast.packedGroup 6 0x280431982fd11fe198c05f40e5819a0da42fc930f058e1a9c58385ff160503362fc801908f218aa00cc21f02d100562fc862b0ada45f410f816901ca005400c80e70d520332072c5f90c56000c2b6917d1a8e087c0b492d70482091c28e917d0fbe090c04992cd01c9091e1b783b9162103362b685f90c5645f43ef8d4725ae11ec12080cd048b0dd498640cd8ada000c01780cd0d0e162c9928243881a274c09f807a848300a43b180e6844f393c729822725ae392a11dc1650a7101fe27f850300fd08ce1cc8354845f0e641c3404f8742013a115c3ad009d089e1d2804e843f181402742198c16013a109c4b1009d08461c2804e841b136c231420589b60f8a002c4f70009080e27c800483f713ec0024113822600120fac45f000907c6230800483d7146c00241e78a2e00120f1c51500090766367800483af1a6c2b3404d9fc60132022c0590089021e31d80868013204c00441d58992238202cc67500b1073e27f8550839319fc94e41c7868a2c4a0dfc041022906de7368781125d06060df81c7036e002c0208180838f03d40db41bf8106144403d41b780a6143c03d41b59e5612542458f2883671d7462484b301da36ec0f38dbc83530e9c02741a79c2a384c1098d8683473dac7908f5d0b8e322a01ed1ed007906762ff84b4832f127c8154111822200120cac465008202bc0c0c2d70301064e08b9392817b05ec3f84001800202f20c6c0011981062e000821e830300041014039800200e202cc00100b105fe0008b4c82fb000425f417980021d2a0b5c001246d05a60008cc482c300049f3415d80020be20abc0010c0505560008e1a82a7000455e414f8002318a0a3c00103e904d60008a44824f000477e411f8002433208cc00114c5045e00091d2822b0004566410d80021ce2083c0010cd103de000931081e3000476440e1800223d2055c00112a902a60008c92813700045a040998002320a04bc001164102560008bb2811f000460940898002307a042c00116ed020e0008c3e80ff0004618407b8002282203ac00112dd01ce0008cc680e3000465c406980022cba030c001145d016e0008b5480a70004637404b8002139499c8cc080870004585401b80022a7a009c4590009003e368828f0d0d001e1378aca8003001c00980010c661904021809b1c16032408c8c2e800300040098007003613f40c0800f2652451c021c013000e0604806801303021f3a00dc4fd030205fc007882910221a2400585270a3200149a081610ca628dc9c6925100860d2c0a94001802606040bf800f1052206c3c488110d56001c34480010036002c06486fb23e247943998653146e016c9d28c4d12d9006e00080130302001c355800f0df64ca437491f10d9e47944e391468003001c0258013030200743558001216e1bec74385aa8003001c0258013023206043ab82690036020c00380c9003a0494007882910221f1435586890df609e49948e870dd21ccc0028ce119be022466782e107062f940008ce48097004c08c817f000e026c355804b232633cc80383c319dd012e00788291022060400e8689023203243fa817f26760d9449d83cf00961ccc40d878900a628dc0308b4b1eda28aa030c09b189a0c14546405382fe4cec0c0801d0d5618e40298a8b147e3d245144053a676192c8cc919280971b5c5208c33163500f613e804e800f026c348800700c2014c01e9329274e01c201ec053000a01840098279000e190428f875702fe4cec1b281950876012c005803d24de01fc1e7809100d2413c298802b0246039480840538eae14540308007002601cc2d885b302fe18446e487cf00ea014c9128abf0f9e026c4ab881b0f12203c80788110fea02147058f9d00f607ec6344085946e4e343878561125d01ee635870f191d01d604d919e80e70184003801302fe47a4348809b24e64b0c99480718f9e33e2030c1810025001e0098181024a004c04d89570eae070408c8007153631ac03093291876143470582f716a60a24647938901ed01860098007023205fc02993cb267600141e7862d00d1001e009811902fe026c4ab88110fea001c002806127964cec1e780690a62322c8358a7a80d3026c4ab88110f8a021445285c480c3004c08c809b265216ec70580130136255c407900f10221fd40078b1f050e4d641174007802604643ab81c10036026c4ab880f201e20443fa876f0d22014c994800f050e001c9c48b1f19f23fc403085291e7e20f455f80fb142a2eac8c08a9880c34b3c92a8baa80a7003c0bf843b00260d9499d93cb1a6e0f1c009817f279601841ee864106ca06543ab803d1a424cec04d895710361e242d4895100a62de42948e4d178e25b44d78c4d1331014e00989510d9e026c4ab881b0f12203c807806909761b4c8fa805280d32c74009405392da281c02989af189a1bbc0344053935e026c4ab881b0f1241fc4b640138026014c500817f00f601d4038805300161d5c934809500e6023a04ac0130136002c52f8c231c1501ce04d815500e201d40298757234601cc294913b02d636349c792f30d1e0b743568d73101e0c04853407380e201d4005875724d2297c03d800f1052204403983e11ff901ce344807280f701c40298013252101d6038805300264a448c7815501363c2c00980750a1e319203ac013140101c602980750026))) (q (q (ReplayFast.packedGroup 6 0x1d3c3e2878d1e3e007c124928301b20cac11981b907de086a02ec17d006a014c34680190a020a3c02582ef0602002404a811f2065012e00c803500a614043468001005e0174025804106b616f40dc809505f605f43bd405d821e0a3c40988c90001012e087828f102600044a8829e806b1494409800105124ad46238a1d03160d840e0897680030024000801c8053061c08591e2800300a401980008053000407a80950012006401780530a0200a2000c0090002191c00c4001831a00240c1849f00e600bc31e868b1026000404282fb051206ec3bd8501011e2fec29a81d520da0a7c04481ed05ae06941a3869b0a6219dc8f58d2506021c4a000c0350a060634345802f001200045c8403580e60f44281818d0b061a2c0eb928305021f243ce87e303de3c32019c6e30012012a017c009003500a60c68c67000306ec00040198226204c36881eb0dd20064014868505de0bcc12f911a805307ac00285630281006600e800980120c04014811301f600bc40980190152110404140098052043c004807d15390026014811301f600bc4098009031a0a24176807303de160c083801900ce1fec3d5901b010500a637e802f005200cc37b8563238d00ce017802900ba00240c680730b0614a401a881300661a1417981ef0402019c4a087fb00a61eac45a8082806700bc014805d0a4216e4019405d82e2204c290807723060504049818924064502019c009005205c42948301031a48d4039828f05d20bcc0f781170f7900a60178813001200cc02e9245014a00a4379802d01f202ba049c28f05ce45ec11b40298a4200a407c8092814b148443d405d805e204c00c8009031a05540048035031a017414782f303de01cc2c180670fee1edc3858d2480bb00bc052818900ba00d44098521001206348a0831905ae0a0433c86831b1e098c0398205029a4edc1bf8335075e041c2fb930f10f90296148802e80cf1f8c041405d805e061c187802f0a42050c14482f304521fba019c685005e0bcc01987f8806b00bc409852105121bf484185b905e61bcc0ff81f5000a05c45188bd1156500be7be802f03d6044c37d91f10dfa00240c68153005e07ac08986d10602017411682e7028646140b180670a7a00d2033c073079e4ba40b486a925510176180807303d6044c17986850cf21a0c14781fb000a0f3c949805d0fce4ba413185f702d100be004818d00e600bc03f806700e2020c1e880a500860a3c17981ef1aa21fec3d58120814b020c1e88009031a160c34580a50cde0a048ef82ef0f560c0441c922680cf019c03840a581060f440eb80a880cf029407d802f09fe01cc02180b910661f148608067011102e62968d0301290296296810f014a1f143ec807d012a242402940a5814a13fc07d806700e502967be808280fb22b4020406787a234bc941809880bb0bcc178817104fd00d608981eb040500be40982890da21914293807d1f16420c7728dd900ba360c0ad802f087a02b401a809f158609648ee40358216247c5e091c6805f010437d86b50d6e039c9248f56802f264c0c6868b0c8a025402d814f002e01c48c9818503b241a407884ff1019005e02d8179029e01f42938645002e43ec01781c3037a45840c390df19ca157c1cb8d83028a032c060402f814a223c8bb91c6803301f429386450b72420c6ec802f22be02ba00bc77f012a016c834817522c10056030806700d1000e2fc8019002a1a948398241002a35e496b8015002e02e401a85250bf200643529073000603340d0925d012610346f240cd802a00d42fc80190d4a17b42f9826503b600b40d881ad034a449c12d8492806b006400a86a50bf21a0496b85ed223a17ca00bc017077a005400c88f90dca0ec400585f90d4a41cc26c865923ee48a200bc0170bf2005400c86a520e6112c29e40178bf2005400c86a520e6063c00b85f9002a006435290730659005e00b803504aa37dc6ea84e11be1005e2fc801500321a9483984432492077422580b919e2005c96e802911320cb45a286c11bd1005e2fc801500321a94839844b27e615ac29e8016817317e400a80190d4a41cc1b58d54802b00541b58244802b02e41b48041019a17e416b801483c300a445640b9a61a033405c800308c902e6005808307620ef40c6801908620d1c3ff801b0376078405c807a83c317e416f80670f521d7c6d9826b121a08946c240cd84824c342188347001601c404180a9019a14ac1fa8072819b004c1de80cc824301c47fc80a8802f079c00b40b9800617e463f8c2d1c821d8c59e4015802a089a00cc0b900320da498740bf895a14bc1838848817302fc12080b9043e086465d40b9817e090405c82a3072217e4005844909b2196c18c824319762e9c18381e10241090e151844909b20c641518ceb03c217fc1f98307175509061b48aec817302e405f821f00160ef41b485ff089229246438caf174e12b40c2853d21923dd205ccb07017e17e464580b9099a010205cc6a70d9632cc5d58185095a13bc5a882b701721112072c013019b079c24140bf819a0ef41b480e5261e17e41638673017e09042ff8baa848317e41638673017e090417e800b119e17fc50242418bf20b1c33980bf060e1a2c2fc82c70d1e1be4005851d0bfe27cc61c88cf17d6144450240bf8df2002c28e8c35190e2e9c46783072262) (ReplayFast.packedGroup 6 0x2fc5724007800235e401380071c8d007e0078312800f00548a28601000e0c1c2164007a28a001c45f8acb11722ad200bc001001e185400b4007a28a00040038023003e29bc3ca8029129a385c0e884211595001e00080290046007c37c800f0c02351c1098e4f09962a9c003895d04321e4c7298e49109a407c2894007800200a4011800f003e071406e8279128a1e544a68e330d62001a014c0231c8e009e8a283128047000437c90a3099e010200fc0010df2007c267905c803f000482b86f90082351c01186a50a661b24265801f154e25743c98e011c9206ec1bb901f1289008e0209057003e3e341ca8e4a803f010482b81f8802f370400e400f82360002006c00914aa120a004c0010dca148c28e852503ce005c36686c50d4a1a9c136800f001210c40068a5f065a007c0c787cf0a62008c69d81cf1749008e2988d3b213a073c57d401f9722322c6408aef060e04a2004c0010dca005c36286a52766002200bc0010dca005c0bb401b8246063c19688fd003312b42958f74802f000400c871b0dca005c47c82750a4a14740c780190a4604c4224865702e5006600086b90a4a147400b86750dc211f40078a13053e063c00c401783ca005a00cc2b902e5005e00086e50d9219dc2428001002e1b9428e8523001a17741da87d4802f000437281e50ae9003e3738523001e1f7c88082b9002a03a40ac809d0122438c2f3860c802b35e4000400f8a3a063c0b9400d800219d4221400980021b1435281a88003005c0008697002e000402c818b023e09e405782d7037e4e12000c009002a000409a80f1001e025401b8023001a06343458017008a01fc07b803f0e56127c0cb87bb09320262004c0230066002401b8023002e011400b91b7001e03dc1368009006e008c006805f009a0ecc73b400f8046051c00c800f02ae063434581810db61e240138075005e0252007c019003e00a404a8023031a1a2c0b58071001e006a014c017006e00040118044803f000402d40198012053c00f8181002e004c01b8023003200b401480f8805b008c0b54029803e060400b81e1006d007e0148071002e007c01b40298012016c04a8305012a06343458876804f055c0118147005a0632011c023005200240138017001606fc672930d0c3e01947e640238052002400b800b004500a600b800b03ca047c986861f1ff5009e00b800b236e28d40f2829c80470104189400d8052005400b8027001a00d400b8015236e0004292818d02b2017c0118347006e002c6168045012a22b49f081b905ea04249b1811100e6051c03f872e806f005400081bf002a00040209174806b00a400a8017236e00040c68061006a065400b91b702b2008c72c4035802e017c1a391b702b2008c292800b185a011445693e100d206e40bf810926c603ec08884e900e5009e00b8015236e00040c68169006a026c04b80610422017c232800b068e2d2c0bf84ad004e01a40c2863b018a153a01ac169002e00540c680a9042230b404a81b9060a06740394029802a00040c6803502d200a45c88507013500d600b8015041e003629a81e50002005c0058c2d0442468c354800c8053005c00a818d0c7a0004093820f0b0208440058c2d008a06e48d1800d0cee494c1a385a3100e1fb40138789189a025200ac015005200ce04a800900f6016c0ae8147031a1a2c0c086db0f124e8200ac0290036025408c81570302063403d868b002900be08f892e805b1a2c0c087250852020c04a91fb00f500a60c0818d002e002c0148157003601cc2c182191c3d00a6014801700164c32014c029002e002c30f40298012005c0058041022a0c4c0f28fcc804f2d2c2848068801b005c02c800b001a30b44568ff70532040a00fc4c901c9005e0be80170302014c04a807b0d1a009c004801f00b5009e0be801700a601ec04a8161036d005e0298095004e05f4020800d00b600a40418017003600b40dc81bb04620632016c57100e500a6006805b02f2053c04a868d0a1a08d439a9349040e1de43d28161011631ec0e2818d06a2021c23480f308e1009e014802700b500a616c8313022a0b5c723401f82f6081a00ac6db0ebe1ccc3c081bb189a47643bd8014801300a40788073031a1a2c004818100f6025417e87250e561ccc38486db0f3a403c3d98747005a07f40b4828f015601cc00480410146007c6d283d3015200e4038401f80820a3c004807b05fa1a2c0c0805301ae007c038802f068e0554784803700c608a49808136805f014c5b38476805b00a4078800903020634345809500f60bf40218307017900a61449110804f003405740058226001200fc28921de43ac0994019821a0382007c185060a2a4a006c009001a000400e80290512204c00f811f04f2006400781130dfa1f4c18682bf013e06248b588e7022e3912007c001001a0024409801f023e09e400c805905124ad401986e7004e1bf46fd930b057e369c016820d001d009e0008059020e204c14492b5021e369c07d800d003e00cc368802f22da1aa4308802706820832017c07302d2045c0678082803f0a240008009001a09e43f780790b620b5c483401980ae064a006ca9d051e012c17981ef05de0c0401a805300120064000802f024a0b6402e86d705f6010408f84510a02165c5c88af90a621a6c507876d0dea003441987370eb2)) (q (ReplayFast.packedGroup 6 0x1b8c01889d700d60dac0ac912080d71b94018848880cb068c7b34055806200ec0088015006200340b9400580a219240328289001e00fc5838acb1606021c051868b26362bec3408aef0a5e06142568e2b00aa20dc002898280cb01445838acb156a00d40438afb11722bba028c0490c96005458440498ec2012417d83070c9609bc19081d10f061d9c02840498c962a6c325804903a200d417a82fd0b82281c5a98c8f01be029401f805d017e31ac31484a700e63ca2024c64b153601942ff868b00920c1c32585c100d618cc3228c3b11fe239450385c5014a00d2035c1d1054617040cd8e2680cb012410e864b1b822a6a024c04900b600d2024c21d03a20c1c325804900a30aac06f8c8e80931a2c2c0804900a20a0c0e883070d321da438887670f2e20ec3c181f3064605d432585c100ca323c6818045262e14c406281f503e22d2c547893311e2443a032c1751a0614a402380450546323c98b8531018a07645a592c900ba06d2028c69910121d945ef4049860e194434c866f03a22f7c156905b0ed21d9c0a887970f0607cc1908049066212440288791045e00d2031c0110209010655384b9117d00be1b58359002200bc080818f17fe002c020816301c60132020c18f17fe31fc00580110082032c07285032386293c004818f0022018c9b1838b01f6284426340639916192c647404181ca08ec0208e90805f0024241867701ca019c045802f0781001e04c800680bb2f240034057835e001a029c065000d011e0318006808b015c003403180a6001a00fc015003d0046008805d006900a621c81ab033e2412008c015005200442b69249076e470c02381db0cb2164c03f40298106004424f81750002063c014803109fa149429381eb0276005405e86fd163e297c03680450e6601ac2288781117e02ac5b78f9f173d01b6345868d0cc616540a4806d131202d4622406b94be14b48e24031802a00c2023c061243d01165c2814b265d00c600091c30062076c43893028063001c0088001017a063c7d191c300524634092808300a6007461280770cc2383c20f80a10dd200c432c806103920c6c8314031841200c432c864707ce24341fe806b128a1c540228d35034e011c05383aa80ef0fa4000818f23863e8c32c8061039217bc26881a123160512014c0012386063c0308029002a204c03c828921064614707810f242100a600380110136001c0088001031e014c0308015017a02bc049802900ee459409e4077800e004400091c30946063c0308015017a014c05780930052020c49580b902b2076c04b83fc8053001c0c791c300c21a1414c8bff0052354c251807680530054014832e817301841f0833d065e47fa049c67f012607da057c437263a0fe204bc41701a1024e0e3909a8107004400091c3006a00542c580610cb20eec04188710766461a014c38d0069004600a806100e2019c8e1801102b2076c251818f042e023c05e86dd0dc619642f881c90bde36941a0829f1d8a038c09c885880230054030807100ce00a405e8c2501ca063c0c886e50126120c0708cab0022002c1b8838f01c61ffc0574023970a008c625408f80ce063c3729008805300a45c2806100e2025c033818f042e023c07891c3231a005405e8a4315962e9c25c81bb019a10b471d88711f0100a60308071012e019c0c78217011e03240ba80b914e20bec0148c6481730184038809700ce063c0788015019205d405c91c3231a02f425c82fb05ea033406e89451f75033603c8444817301840388067042e023c05c8a19123229ea05cc26f064e1e0492b90c90199023e37286dd0dc60184047858b01b21f6c4a880b9217503c6030807100ce0054064817518be1a340788afb151e018403880670ca6291a078c06100e2019c5d2409780c201c40339249002a0184038827900ce1b8c8e180bd001e03c471f80971f7a08ac7dc40f1801e09e41bc844510e2076c2c78e5d1c1a01b40dd894481c3024c24193b90272004206ec26f1459036602d93ee81a7001c0988057078d01de03b8b28819f2e4415889e0819b01b4581921d174d032e61d864b18710316294853103c6019c2bb40c380123cda057c04f015e14c430040bd8f32346a05cc0d3210d013e72d8e5d009e395a04bc3cb012d01a60348006815f3a0c73b804f1d1102ae48d8324815306145c8403b801209d440a845b0901000601d8000814b08f400040a38186000204fc8f90001026e492800081330e2400040978e920002008c011000102561e680008127082c000409192920002047d08b0001022e16380008113313c000408794de0002042d2b30001020e91f800080ff48a4000407da262000203dd041000101d638f800080e7133c00040718d8a0002034c6bf0001019e37c800080cb1aec00040638d720002030c6a50001017e266800080bb184c000405b8c2a000202bc6c30001014e36080008097132c00040459d0a38840f48e3c808703fc00040418a62325a016c02d13b900fe00a8078807334b410a40378002133401ac1e5000d00ce004875b203100be0b28d16805b2e146258015005a317c96a8ae4805b00545728001000e312c0f284cf14de2e1418386f905fa05ec06f909d0eaa211429485310f06078c3b38ff30aee0aac0b1815f03a21bf459b4029a4ae152a002c1eb0009009e08982ee8047) (q (ReplayFast.packedGroup 6 0xe01a88030002150400a800522d21bf4001849f001e12e400e8deb2386196c7318051002100060028009002a00041898005093e001c06d80c1023a007a003c01500020c4c002849f0016129c3008dc307d2001a005c01500020c4c002849f0036007c6e14001806a003400080470da20a24005807b004e0034002805d007e005401080251b36371423680230025009601a8005093e003c077848d1852368a010c0051b9e03bc6da400b800a127c00c805d001629ac0b9400b806a0034002849f0da20004887802d051201740238015001e05cc918855704de01f401080270dd619140128372801300a42538035001a006400a849f001e00ac645800915d100160058004801317fc004400b808a0002002c035001e001472e881d1d1a014401a800f000a397400a8b071006373406f8c8a800b0c040058015051200fc6b9816d1c463734153800d002a001474680632205003600680348007000c020402f800604b2007c00f013d00ae00186308053000c62f4027800624aa012c00f11f5007e0018aa6802f000c56e401380063192008c00318d1003e0348000801b016c000400980a207441839261159220d433685d0800f39741cf8dea80030054000823f002a0c4c01f8803003e2c9a000c001001a004c06b89af000e0a24013910f005a00540b6803f001e002400080191722001c37e80fb221e00b400a828902da00fc3688b27088a05d4008810100a613ac5d08c5300dd001e003800b802a002a003c001002e001c00c80531cb9005e00a801701d202748718ac507f9005e006802b1cc2005c25183f2803f005c00a801f062602f4144816d0011005e008801500ae1e5414f4001802a000400b800b004a09ac01784a3000e0fa402986730cf200a414f402f802a003413c81590e42438c1899161005e02c439d802a805f00540d991e101d5009600a800b062600941fe80fd002a003485e80e9005737ac0768dc2804b00540058313002203f43ca83fc802f000c00080150da2003c144803f221e05b40168009004a004405e80ad016602dc0188053002e4f044958c5301a5009601f910f002a0a240b6802d164d002603980b28003003400980d7002a260c000800f007e443c016802500560022016c01500710006000800d0026035c00a8983060e26648018283016a279a000c00d0026035c00a8983060e1a74135826f12da3704500802b1332400c1418001065a00940e6905a8003003400980d7002a260c346800113ce074c502402b801a004c06b8dc114021b4401f8025000202544f38a05139e129c0b34025831e0cb4481401380060094135800d002637045c2801515ca3194183802306262cec015818501e6398462f8e5d00e60862015c00305062e1417a83070d3a2a0482d8051039a31a400883928047000c00a8ae5170a003c635823918d2021c0118c5e804b000c00a8ae5000600ac0128b8518be06140098159002a0c1c192877f201e489c016802f002202f40ef83fc805f02341898f64805b08fc2518dea8057000c00380530ce619e400d829f005a00a6044812f0051004e0018279029600d400980730052006e0018067002a0974290802c8027000c0a58279002a009400d806100a619e400983e9005348c471f40138006317c00a8173002605b45534025800600b200dc003170a317c0c2814b04f2005400d849f246201c40478de68037000c0a5827919c22e1462f8185002a006c144803f02da390c8088e3f031e02f46a180270a5a32fa00dc0030192052c13c8b85002a2a9c18983831f7635848198f65006218cc9cf902d031d00660018b85094e2e42009c17310061f7c0b780e901ce04fc2a2802b0892103401e400d801a005401f88a304460852006c015062636a4005cfab018d0026001800900e6021c13c803f00ba003406f800b094e40040a58c6900a24cda006ca7b008601442eb400b9e863cbc0f48f288013000c5c28b91002a00d4000803f00ba129c565807321662eaa001c0350006017c00484828007006c0018677006e01c2001c045001200d4241845d003612241ac836b0016016400191f1102642843234003802a00942a08003006e00d4017906d031d000e01a805f004a1504032803500be00240128313001a00642a280031fba14b40094019801a00942978600801b00d402f80e5006a017c189800d025600d402f800d004a002c30084ad00323d040c2819900660132001c5450012006c03880290cee000c2404033a34e224a014c0d51fd1009601a8029117e024401488bf0a3a00cc012804b009d00ce01488bf0096147401a802f091100a601a80291722006c02c80750016322c01d8033004a2d2c63e8ae9182e0bd4345863b0d3a012424e882e806700cc640403b80be002401d804f877e122201dc05f0012006c038867724b900a600d8029006a017c004848909060efc042402980aa00a4019c04b002200ec01a802f01a500a602a8313006e00440618029005e00cc027402980120044240801304da00a202ac025006e0154032c26d01c9015600d803500ea00dc0068313005300ec05d402580361474025857c803b12b4054401b8dca00c4244803506d601ac018802f002a003402a800b00b21b94034806701ca120c1368685053e072c1128b3d004a006c00e804c803709e400d8029019e0192035c0350dca) (ReplayFast.packedGroup 1 0x200540028007000a002400180808013000c0008541002a001424f87991a3605ca003c541005e12e400c8307002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32344 : (runProg 6 (evenMask 217) (s32344,get4 s32344 0) p32344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h103 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32344 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1054,(R (R Z5044 u56 56) u120 120),Z1054,Z1054⟩,⟨Z1955,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1955,Z1955⟩,⟨Z2674,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2674,Z2674⟩⟩,⟨⟨Z295,(R Z4320 u96 96),Z295,Z295⟩,⟨Z1235,Z5286,Z1235,Z1235⟩,⟨(R Z2183 u122 122),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2961 121),(R (R Z6874 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,(R (R Z4579 u56 56) u120 120),Z620,Z620⟩,⟨Z1553,(R Z5495 u117 117),Z1553,Z1553⟩,⟨(R u62 Z2354 62),Z6057,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,Z7035,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z775 12),(R Z4962 u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1764,(R Z5612 u96 96),Z1764,Z1764⟩,⟨(R u57 Z2509 57),(R (R Z6715 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7535,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,Z5225,Z1102,Z1102⟩,⟨(R u7 Z1981 7),Z5725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2722,(R (R Z6813 u4 4) u68 68),Z2722,Z2722⟩⟩,⟨⟨Z334,(R (R Z4411 u56 56) u120 120),Z334,Z334⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5418 u96 96),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2243,(R Z5824 u117 117),Z2243,Z2243⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z650,Z4627,Z650,Z650⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5519 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z6236,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z7191,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),(R Z4981 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1823,(R Z5633 u96 96),Z1823,Z1823⟩,⟨Z2584,(R (R (R Z6734 u4 4) u68 68) u74 74),Z2584,Z2584⟩,⟨Z3668,(R Z7633 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3966,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R (R Z5243 u96 96) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R Z5753 u107 107),Z2074,Z2074⟩,⟨(R u126 Z2815 126),(R (R Z6836 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4455 u96 96) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5435 u96 96),Z1375,Z1375⟩,⟨Z2259,(R (R Z5860 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3116,(R Z6936 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4698 u56 56) u120 120),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1701 65),(R Z5557 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z6356,Z2454,Z2454⟩,⟨Z3454,Z7287,Z3454,Z3454⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4999 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1858,(R Z5659 u117 117),Z1858,Z1858⟩,⟨Z2613,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2613,Z2613⟩,⟨Z3722,Z7714,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4195,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2936 57),(R (R Z6854 u4 4) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z519,(R (R Z4504 u56 56) u120 120),Z519,Z519⟩,⟨(R Z1469 u61 61),Z5466,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2310,(R (R Z5988 u4 4) u68 68),Z2310,Z2310⟩,⟨(R u126 Z3198 126),(R Z6982 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4927,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R Z5592 u96 96),Z1746,Z1746⟩,⟨Z2489,Z6497,Z2489,Z2489⟩,⟨Z3550,Z7420,Z3550,Z3550⟩⟩,⟨⟨(R Z968 u84 84),(R Z5022 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R (R Z5677 u56 56) u107 107) u120 120),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2649,(R (R Z6774 u4 4) u68 68),Z2649,Z2649⟩,⟨Z3764,Z7787,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1073 u117 117),(R (R Z5054 u56 56) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1961,Z5709,Z1961,Z1961⟩,⟨(R u20 Z2681 20),(R (R Z6800 u4 4) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z308 7),Z4342,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5292,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5805 u107 107),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6878 u4 4) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z626,(R Z4594 u107 107),Z626,Z626⟩,⟨(R u63 Z1566 63),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2362 62),(R Z6112 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3327,(R Z7056 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z799,Z4967,Z799,Z799⟩,⟨Z1788,(R (R Z5617 u96 96) u107 107),Z1788,Z1788⟩,⟨(R u57 Z2518 57),(R (R Z6719 u4 4) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7578 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5230,Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5730,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2738,(R (R Z6817 u4 4) u68 68),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z342 7),(R Z4423 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,(R Z5422 u107 107),Z1361,Z1361⟩,⟨Z2247,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2247,Z2247⟩,⟨(R u121 Z3059 121),Z6912,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,(R (R Z4639 u56 56) u120 120),Z654,Z654⟩,⟨(R u1 Z1663 1),Z5536,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3390,Z7223,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),(R Z4985 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,(R Z5641 u96 96),Z1830,Z1830⟩,⟨Z2590,(R (R (R Z6739 u4 4) u68 68) u74 74),Z2590,Z2590⟩,⟨Z3679,Z7674,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4068,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z5248,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5757 u107 107) u117 117),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2825,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4460 u56 56) u96 96) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1388,(R (R Z5439 u96 96) u117 117),Z1388,Z1388⟩,⟨Z2279,(R (R Z5874 u4 4) u68 68),Z2279,Z2279⟩,⟨(R Z3120 u122 122),Z6955,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z705,(R (R (R Z4710 u56 56) u117 117) u120 120),Z705,Z705⟩,⟨Z1720,Z5566,Z1720,Z1720⟩,⟨Z2463,Z6404,Z2463,Z2463⟩,⟨Z3501,(R Z7297 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u90 Z910 90),Z5005,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1868 u68 68),Z5664,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2629,(R (R Z6758 u4 4) u68 68),Z2629,Z2629⟩,⟨Z3738,Z7730,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z268,Z4215,Z268,Z268⟩,⟨Z1177,Z5270,Z1177,Z1177⟩,⟨Z2145,(R (R Z5780 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u57 Z2941 57),(R (R Z6858 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4523,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1485,(R Z5474 u107 107),Z1485,Z1485⟩,⟨(R Z2319 u61 61),(R (R Z6004 u4 4) u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7003,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4931,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z5598 u96 96),Z1752,Z1752⟩,⟨Z2495,Z6524,Z2495,Z2495⟩,⟨Z3577,Z7441,Z3577,Z3577⟩⟩,⟨⟨(R u20 Z977 20),(R Z5027 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1925,(R (R Z5684 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2658,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2658,Z2658⟩,⟨Z3780,Z7792,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z5214,Z1077,Z1077⟩,⟨Z1968,(R (R Z5714 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2695,(R (R Z6805 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z320 71),Z4364,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,(R (R Z5812 u107 107) u117 117),Z2200,Z2200⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6882 u4 4) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z632,(R Z4602 u107 107),Z632,Z632⟩,⟨(R Z1600 u96 96),(R Z5511 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2368 62),Z6180,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3339,(R (R Z7072 u28 28) u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z808 u96 96),Z4971,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1814 u103 103),(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2547 121),(R (R Z6723 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7601,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z1115,(R Z5235 u96 96),Z1115,Z1115⟩,⟨Z2030,Z5736,Z2030,Z2030⟩,⟨(R Z2745 u61 61),(R (R Z6827 u4 4) u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4434 u96 96) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z5426,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2251 12),Z5841,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6920,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z667,(R (R Z4663 u56 56) u120 120),Z667,Z667⟩,⟨(R u1 Z1674 1),Z5543,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2413 63),Z6296,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3439,Z7245,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z853 65),(R Z4989 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,(R (R Z5648 u96 96) u117 117),Z1845,Z1845⟩,⟨Z2599,(R (R (R Z6743 u4 4) u68 68) u74 74),Z2599,Z2599⟩,⟨Z3708,(R Z7691 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,(R Z4088 u107 107),Z194,Z194⟩,⟨(R u7 Z1148 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5762,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2842 63),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4471,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z5448,Z1392,Z1392⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R (R Z5957 u4 4) u68 68) u74 74),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6968,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4722 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R (R Z5578 u56 56) u120 120),Z1729,Z1729⟩,⟨(R Z2478 u64 64),Z6440,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3519,Z7337,Z3519,Z3519⟩⟩,⟨⟨(R u20 Z926 20),Z5010,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1879,(R Z5668 u117 117),Z1879,Z1879⟩,⟨Z2635,(R (R Z6762 u4 4) u68 68),Z2635,Z2635⟩,⟨Z3752,(R Z7745 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z287,Z4226,Z287,Z287⟩,⟨(R u20 Z1194 20),(R (R Z5274 u56 56) u120 120),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2157,(R Z5789 u107 107),Z2157,Z2157⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6863 u4 4) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4542 u56 56) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1497 u94 94),(R Z5479 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2336,(R (R Z6020 u4 4) u68 68),Z2336,Z2336⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7019,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4952,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z5602 u96 96),Z1756,Z1756⟩,⟨Z2500,Z6661,Z2500,Z2500⟩,⟨Z3593,Z7458,Z3593,Z3593⟩⟩,⟨⟨Z1032,(R (R Z5033 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1937,(R (R Z5690 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2662,(R (R Z6787 u4 4) u68 68),Z2662,Z2662⟩,⟨Z3789,Z7821,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,(R (R Z5219 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1973,(R Z5719 u107 107),Z1973,Z1973⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6809 u4 4) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4388 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1316 90),(R (R Z5304 u56 56) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2210,(R Z5819 u117 117),Z2210,Z2210⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6892 u74 74),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z644,(R Z4614 u107 107),Z644,Z644⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5515 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2382 126),(R Z6196 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,(R (R Z7118 u28 28) u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4976 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R (R Z5628 u96 96) u117 117),Z1818,Z1818⟩,⟨Z2566,(R (R Z6729 u4 4) u68 68),Z2566,Z2566⟩,⟨Z3658,Z7613,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1124 u94 94),(R Z5239 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2053 u56 56),(R (R Z5744 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z2781 62),(R (R Z6832 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4440 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,(R Z5431 u96 96),Z1370,Z1370⟩,⟨(R u12 Z2255 12),(R (R Z5850 u56 56) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3106,Z6926,Z3106,Z3106⟩⟩,⟨⟨Z680,(R (R Z4683 u56 56) u120 120),Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5547 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6328,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3446,Z7258,Z3446,Z3446⟩⟩,⟨⟨Z864,Z4994,Z864,Z864⟩,⟨Z1850,Z5655,Z1850,Z1850⟩,⟨(R Z2608 u122 122),(R (R Z6749 u4 4) u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3715,Z7700,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4110 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z5260,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z5766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R Z6850 u4 4) u68 68),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z455 12),Z4486,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1447,Z5458,Z1447,Z1447⟩,⟨(R Z2294 u76 76),(R (R Z5972 u4 4) u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 Z3193 62),Z6976,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4923,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,(R Z5588 u96 96),Z1740,Z1740⟩,⟨Z2485,Z6472,Z2485,Z2485⟩,⟨Z3528,Z7365,Z3528,Z3528⟩⟩,⟨⟨Z961,Z5015,Z961,Z961⟩,⟨Z1894,(R Z5673 u107 107),Z1894,Z1894⟩,⟨Z2643,(R (R Z6770 u4 4) u68 68),Z2643,Z2643⟩,⟨Z3759,Z7778,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4244 u56 56) u120 120),Z291,Z291⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5281 u107 107) u117 117),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2163,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2163,Z2163⟩,⟨(R u121 Z2957 121),(R (R Z6867 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z4556 u107 107),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R u62 Z1510 62),Z5488,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2345,Z6040,Z2345,Z2345⟩,⟨(R u126 Z3302 126),Z7025,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z765 12),Z4956,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1760,(R (R Z5608 u96 96) u107 107),Z1760,Z1760⟩,⟨Z2504,Z6689,Z2504,Z2504⟩,⟨Z3610,Z7508,Z3610,Z3610⟩⟩,⟨⟨Z1046,(R Z5038 u117 117),Z1046,Z1046⟩,⟨Z1950,(R (R Z5695 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2666,(R (R Z6791 u4 4) u68 68),Z2666,Z2666⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1060,Z5045,Z1060,Z1060⟩,⟨Z1956,(R Z5703 u117 117),Z1956,Z1956⟩,⟨(R u20 Z2675 20),(R (R Z6797 u4 4) u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z296,Z4331,Z296,Z296⟩,⟨(R u57 Z1248 57),(R Z5288 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5800 u107 107),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z2962 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4584,Z621,Z621⟩,⟨Z1554,(R (R Z5496 u56 56) u120 120),Z1554,Z1554⟩,⟨(R u62 Z2356 62),Z6060,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3322,(R Z7037 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4963 u56 56) u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1765,(R (R Z5613 u96 96) u117 117),Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R (R Z6716 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z7536,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z5226 u107 107),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5726,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2729,(R (R Z6814 u4 4) u68 68),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4412 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨Z2244,(R (R Z5825 u56 56) u120 120),Z2244,Z2244⟩,⟨(R u57 Z3034 57),Z6909,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z651,(R Z4635 u117 117),Z651,Z651⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5529 u56 56) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z6240,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z7192 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4982 u96 96) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1824,(R (R Z5634 u96 96) u117 117),Z1824,Z1824⟩,⟨Z2585,(R (R (R Z6735 u4 4) u68 68) u74 74),Z2585,Z2585⟩,⟨Z3670,Z7639,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z4063,Z88,Z88⟩,⟨(R u7 Z1135 7),(R (R (R Z5244 u56 56) u96 96) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5754 u107 107),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 Z2816 126),(R (R Z6837 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4456 u96 96) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1376,(R Z5436 u96 96),Z1376,Z1376⟩,⟨(R u12 Z2260 12),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3117,Z6937,Z3117,Z3117⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4699 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1703 65),Z5559,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2458,Z6360,Z2458,Z2458⟩,⟨Z3455,Z7288,Z3455,Z3455⟩⟩,⟨⟨(R u90 Z907 90),Z5002,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1861,(R (R Z5660 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2619,(R (R Z6755 u4 4) u68 68),Z2619,Z2619⟩,⟨Z3733,Z7715,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z247,(R Z4204 u96 96),Z247,Z247⟩,⟨(R u71 Z1172 71),Z5266,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),(R Z5775 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2937 57),(R (R Z6855 u4 4) u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4508,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1470 u61 61),Z5467,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2313,(R (R (R Z5992 u4 4) u28 28) u68 68),Z2313,Z2313⟩,⟨(R u126 Z3201 126),Z6986,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4928 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,(R (R Z5594 u96 96) u117 117),Z1749,Z1749⟩,⟨Z2490,Z6500,Z2490,Z2490⟩,⟨Z3572,Z7428,Z3572,Z3572⟩⟩,⟨⟨Z969,(R Z5023 u107 107),Z969,Z969⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5678 u107 107),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2652,(R (R Z6779 u4 4) u68 68),Z2652,Z2652⟩,⟨Z3775,Z7788,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1074 u117 117),Z5208,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1962,Z5710,Z1962,Z1962⟩,⟨(R u20 Z2682 20),(R (R Z6801 u4 4) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4358 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5293,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2194,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6879 u4 4) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z628,(R Z4595 u107 107),Z628,Z628⟩,⟨Z1574,(R (R Z5506 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u62 Z2364 62),(R Z6120 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3328,(R (R Z7058 u28 28) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4968,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1791,(R (R Z5618 u96 96) u107 107),Z1791,Z1791⟩,⟨(R u121 Z2535 121),(R (R Z6720 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7581,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1109,(R Z5231 u117 117),Z1109,Z1109⟩,⟨(R u7 Z1993 7),Z5732,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2740 u61 61),(R (R Z6818 u4 4) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4428 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u28 28),Z5423,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2248,(R Z5833 u117 117),Z2248,Z2248⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨Z656,Z4644,Z656,Z656⟩,⟨(R u1 Z1666 1),(R Z5538 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z6268,Z2402,Z2402⟩,⟨Z3425,Z7224,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),(R Z4986 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,(R (R (R Z5644 u56 56) u96 96) u120 120),Z1832,Z1832⟩,⟨Z2593,(R (R (R Z6740 u4 4) u68 68) u74 74),Z2593,Z2593⟩,⟨Z3689,Z7683,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4071 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z5250,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u63 Z2836 63),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4461 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R (R (R Z5440 u56 56) u96 96) u120 120),Z1389,Z1389⟩,⟨Z2280,Z5906,Z2280,Z2280⟩,⟨(R Z3121 u122 122),Z6964,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R (R Z5569 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2472,Z6408,Z2472,Z2472⟩,⟨Z3505,Z7298,Z3505,Z3505⟩⟩,⟨⟨(R Z913 u84 84),Z5006,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u68 68),Z5665,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2632,(R (R Z6759 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3739,Z7732,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z269,(R Z4218 u107 107),Z269,Z269⟩,⟨Z1182,Z5271,Z1182,Z1182⟩,⟨Z2147,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2147,Z2147⟩,⟨(R u57 Z2945 57),(R (R Z6859 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4526,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1487,(R Z5475 u107 107),Z1487,Z1487⟩,⟨(R Z2320 u61 61),(R (R Z6008 u4 4) u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 Z3229 63),Z7010,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z746 71),Z4932,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R (R Z5599 u96 96) u107 107),Z1753,Z1753⟩,⟨Z2497,Z6532,Z2497,Z2497⟩,⟨Z3579,Z7442,Z3579,Z3579⟩⟩,⟨⟨(R u20 Z983 20),Z5029,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1928,Z5685,Z1928,Z1928⟩,⟨Z2659,(R (R Z6784 u4 4) u68 68),Z2659,Z2659⟩,⟨Z3782,Z7793,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z5215,Z1079,Z1079⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨Z2700,(R (R Z6806 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z321 71),(R Z4372 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5299 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2204,Z2204⟩,⟨(R u57 Z3020 57),(R (R Z6883 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z635,(R (R Z4607 u107 107) u117 117),Z635,Z635⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5512 u96 96) u107 107),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2370,Z6184,Z2370,Z2370⟩,⟨Z3341,(R Z7073 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4972,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1815 u107 107),(R (R Z5623 u96 96) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2548 121),(R (R Z6725 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z7603,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,(R Z5236 u96 96),Z1118,Z1118⟩,⟨Z2035,(R Z5739 u117 117),Z2035,Z2035⟩,⟨Z2772,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4435 u96 96) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1366 u28 28),(R Z5427 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2252 12),(R (R Z5844 u56 56) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6921,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z675,(R (R Z4664 u56 56) u120 120),Z675,Z675⟩,⟨(R u1 Z1675 1),Z5544,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2415 63),Z6300,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3441,(R Z7248 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z854 65),Z4991,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R (R (R Z5650 u56 56) u96 96) u120 120),Z1846,Z1846⟩,⟨Z2602,(R (R (R Z6744 u4 4) u68 68) u74 74),Z2602,Z2602⟩,⟨Z3710,(R Z7693 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4091,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5256,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),Z5763,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2848 u56 56),(R (R (R Z6846 u4 4) u28 28) u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4475,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R (R Z5451 u56 56) u120 120),Z1393,Z1393⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R (R Z5960 u4 4) u68 68) u74 74),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u62 Z3189 62),(R Z6972 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4723 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1732,Z1732⟩,⟨(R Z2480 u64 64),Z6448,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3521,Z7338,Z3521,Z3521⟩⟩,⟨⟨Z943,(R Z5012 u107 107),Z943,Z943⟩,⟨Z1885,(R (R Z5669 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2637,(R (R Z6763 u4 4) u68 68),Z2637,Z2637⟩,⟨Z3754,(R Z7749 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z288,Z4227,Z288,Z288⟩,⟨(R u20 Z1199 20),(R Z5277 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2159,(R Z5790 u107 107),Z2159,Z2159⟩,⟨(R u121 Z2954 121),(R (R Z6864 u4 4) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4543 u56 56) u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1498 u94 94),Z5481,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2339,(R (R Z6024 u4 4) u68 68),Z2339,Z2339⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7021,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z754,(R Z4953 u96 96),Z754,Z754⟩,⟨Z1757,(R (R Z5604 u96 96) u117 117),Z1757,Z1757⟩,⟨Z2501,Z6664,Z2501,Z2501⟩,⟨Z3594,Z7459,Z3594,Z3594⟩⟩,⟨⟨Z1038,Z5034,Z1038,Z1038⟩,⟨Z1942,Z5691,Z1942,Z1942⟩,⟨Z2663,(R (R Z6788 u4 4) u68 68),Z2663,Z2663⟩,⟨Z3801,Z7822,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,Z5220,Z1099,Z1099⟩,⟨Z1974,(R (R Z5721 u107 107) u117 117),Z1974,Z1974⟩,⟨(R Z2716 u84 84),(R (R Z6810 u4 4) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z328 71),Z4391,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2212,(R (R Z5820 u56 56) u120 120),Z2212,Z2212⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6895 u74 74),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z646,(R Z4616 u107 107),Z646,Z646⟩,⟨(R Z1605 u127 127),(R Z5516 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2384 126),Z6212,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R Z7154 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4977,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R (R (R Z5629 u56 56) u96 96) u120 120),Z1819,Z1819⟩,⟨Z2576,(R (R (R Z6731 u4 4) u68 68) u74 74),Z2576,Z2576⟩,⟨Z3661,Z7617,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1126 u94 94),(R Z5240 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2067,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2067,Z2067⟩,⟨(R u62 Z2789 62),(R (R Z6833 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z387,(R Z4443 u96 96),Z387,Z387⟩,⟨Z1372,(R Z5432 u96 96),Z1372,Z1372⟩,⟨Z2256,(R (R Z5854 u56 56) u120 120),Z2256,Z2256⟩,⟨Z3107,Z6929,Z3107,Z3107⟩⟩,⟨⟨Z682,(R (R Z4684 u56 56) u120 120),Z682,Z682⟩,⟨(R u65 Z1695 65),(R (R Z5548 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6337,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3447,Z7261,Z3447,Z3447⟩⟩,⟨⟨(R u20 Z877 20),Z4995,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1852,Z5656,Z1852,Z1852⟩,⟨(R Z2610 u122 122),(R (R Z6750 u4 4) u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3716,Z7701,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4111 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5261,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5769,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R Z6851 u4 4) u68 68),(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4501 u56 56) u120 120),Z493,Z493⟩,⟨Z1450,(R (R Z5461 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2295,(R (R Z5976 u4 4) u68 68),Z2295,Z2295⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6978,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4924 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R (R Z5589 u96 96) u107 107),Z1741,Z1741⟩,⟨Z2486,Z6476,Z2486,Z2486⟩,⟨Z3530,Z7393,Z3530,Z3530⟩⟩,⟨⟨(R Z964 u84 84),(R Z5017 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,(R Z5674 u107 107),Z1895,Z1895⟩,⟨Z2645,(R (R Z6771 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3760,Z7779,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z292,Z4314,Z292,Z292⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2164,(R Z5794 u107 107),Z2164,Z2164⟩,⟨(R u121 Z2958 121),(R (R Z6868 u4 4) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z599,Z4558,Z599,Z599⟩,⟨(R u62 Z1515 62),(R (R Z5491 u56 56) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2346,Z6044,Z2346,Z2346⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7026,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z770 12),Z4958,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1761,(R Z5609 u96 96),Z1761,Z1761⟩,⟨Z2505,Z6696,Z2505,Z2505⟩,⟨Z3611,Z7515,Z3611,Z3611⟩⟩,⟨⟨Z1047,(R (R Z5039 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1951,Z5696,Z1951,Z1951⟩,⟨Z2668,(R (R Z6793 u4 4) u68 68),Z2668,Z2668⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1070,(R (R Z5048 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1957,(R (R Z5705 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u20 Z2676 20),(R (R Z6798 u4 4) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z297,(R Z4334 u107 107),Z297,Z297⟩,⟨(R u57 Z1254 57),(R (R Z5289 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z5803 u107 107) u117 117),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2963 121),(R (R Z6876 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,(R Z4590 u107 107),Z623,Z623⟩,⟨(R u63 Z1557 63),Z5497,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2358 62),Z6080,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3324,(R Z7040 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u12 Z777 12),Z4964,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1773,(R (R (R Z5614 u56 56) u96 96) u120 120),Z1773,Z1773⟩,⟨(R u57 Z2515 57),(R (R Z6717 u4 4) u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3617,Z7571,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5228,Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R Z5728 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2731,(R (R Z6815 u4 4) u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z337 7),Z4414,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,Z5420,Z1355,Z1355⟩,⟨Z2245,Z5826,Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z6910,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R Z4636 u117 117),Z652,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),Z5534,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),Z6244,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z7193,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),(R Z4983 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,(R (R (R Z5635 u56 56) u96 96) u120 120),Z1826,Z1826⟩,⟨Z2586,(R (R (R Z6737 u4 4) u68 68) u74 74),Z2586,Z2586⟩,⟨Z3675,Z7671,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4064,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5245 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u103 103),(R Z5755 u107 107),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u126 Z2818 126),(R (R Z6838 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4458 u56 56) u96 96) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1377,(R Z5437 u96 96),Z1377,Z1377⟩,⟨(R u12 Z2261 12),(R (R Z5866 u56 56) u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3118 u122 122),Z6940,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4700 u56 56) u120 120),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1704 65),(R Z5562 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z6380,Z2459,Z2459⟩,⟨Z3456,Z7294,Z3456,Z3456⟩⟩,⟨⟨(R u90 Z908 90),(R Z5003 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1866 u68 68),Z5661,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2620,(R (R Z6756 u4 4) u68 68),Z2620,Z2620⟩,⟨Z3735,Z7727,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z265,Z4207,Z265,Z265⟩,⟨(R u71 Z1174 71),(R Z5268 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R (R Z5776 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u57 Z2939 57),(R (R Z6856 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4518 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1471 u61 61),(R (R Z5470 u56 56) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2316 u61 61),(R (R Z5996 u4 4) u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3202 126),Z6988,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4929,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,(R (R (R Z5595 u56 56) u96 96) u120 120),Z1750,Z1750⟩,⟨Z2491,Z6509,Z2491,Z2491⟩,⟨Z3574,Z7435,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5025 u107 107) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1923 u103 103) u117 117),Z5680,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2655,(R (R Z6780 u4 4) u68 68),Z2655,Z2655⟩,⟨Z3776,Z7790,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1075 u117 117),(R Z5209 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1963,Z5711,Z1963,Z1963⟩,⟨(R u20 Z2686 20),(R (R Z6802 u4 4) u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4359 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5294 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2196,(R Z5809 u107 107),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6880 u4 4) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z629,(R Z4596 u107 107),Z629,Z629⟩,⟨Z1590,(R Z5509 u96 96),Z1590,Z1590⟩,⟨(R u62 Z2365 62),Z6172,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3333,(R Z7059 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z806 u76 76),Z4969,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1794,(R (R Z5619 u96 96) u107 107),Z1794,Z1794⟩,⟨(R u121 Z2541 121),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7588 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,(R (R Z5232 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R Z5734 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2741 u61 61),(R (R Z6820 u4 4) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4429 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5424,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2249 12),(R (R Z5835 u56 56) u120 120),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3092 u64 64),Z6918,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z657,(R Z4660 u117 117),Z657,Z657⟩,⟨(R u1 Z1668 1),(R (R Z5539 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2404 63),Z6272,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3434,Z7241,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4987 u96 96) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1835,(R Z5645 u96 96),Z1835,Z1835⟩,⟨Z2596,(R (R (R Z6741 u4 4) u68 68) u74 74),Z2596,Z2596⟩,⟨Z3706,(R Z7688 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4072 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z5251,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5759 u107 107),Z2083,Z2083⟩,⟨(R u63 Z2839 63),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4463 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5441 u96 96),Z1390,Z1390⟩,⟨Z2282,Z5910,Z2282,Z2282⟩,⟨(R Z3123 u122 122),Z6965,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5570,Z1724,Z1724⟩,⟨(R Z2475 u64 64),Z6416,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3510,Z7323,Z3510,Z3510⟩⟩,⟨⟨Z917,(R Z5008 u117 117),Z917,Z917⟩,⟨(R Z1870 u68 68),Z5666,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2633,(R (R Z6760 u4 4) u68 68),Z2633,Z2633⟩,⟨Z3741,(R Z7739 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z270,(R Z4219 u107 107),Z270,Z270⟩,⟨(R u20 Z1187 20),Z5272,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2151,(R Z5784 u117 117),Z2151,Z2151⟩,⟨(R u57 Z2946 57),(R (R Z6860 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4540 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1495 u94 94),(R (R Z5477 u107 107) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2321 u61 61),(R (R Z6012 u4 4) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u63 Z3230 63),Z7016,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4934 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,(R Z5600 u96 96),Z1754,Z1754⟩,⟨Z2498,Z6597,Z2498,Z2498⟩,⟨Z3589,Z7456,Z3589,Z3589⟩⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z5030,(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1929,Z5687,Z1929,Z1929⟩,⟨Z2660,(R (R Z6785 u4 4) u68 68),Z2660,Z2660⟩,⟨Z3783,Z7794,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z5216,Z1082,Z1082⟩,⟨Z1971,(R Z5717 u107 107),Z1971,Z1971⟩,⟨Z2706,(R (R Z6807 u4 4) u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z324 71),Z4380,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R (R Z5300 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5817,Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R Z6889 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z637,(R (R (R Z4610 u56 56) u107 107) u120 120),Z637,Z637⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5513 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2377 126),Z6188,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,(R Z7076 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4974,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5625 u96 96),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R Z2556 u117 117),(R (R Z6726 u4 4) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,Z7604,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,(R Z5237 u96 96),Z1121,Z1121⟩,⟨Z2041,(R (R Z5740 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u62 Z2777 62),(R (R Z6830 u4 4) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4436 u96 96) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1368,(R (R Z5428 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2253,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2253,Z2253⟩,⟨Z3103,(R Z6922 u28 28),Z3103,Z3103⟩⟩,⟨⟨Z676,(R (R Z4681 u56 56) u120 120),Z676,Z676⟩,⟨(R u65 Z1689 65),Z5545,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z6304,Z2423,Z2423⟩,⟨Z3443,(R Z7253 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),Z4992,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,Z5653,Z1847,Z1847⟩,⟨Z2605,(R (R (R Z6745 u4 4) u68 68) u74 74),Z2605,Z2605⟩,⟨Z3712,(R Z7695 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4096,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z5258,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5764 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R Z6848 u4 4) u68 68),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4478 u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u90 Z1424 90),Z5456,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5964 u4 4) u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u62 Z3191 62),Z6973,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4724 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R (R Z5584 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2482,Z6452,Z2482,Z2482⟩,⟨Z3524,(R Z7354 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z954,Z5013,Z954,Z954⟩,⟨Z1888,Z5670,Z1888,Z1888⟩,⟨Z2640,(R (R Z6764 u4 4) u68 68),Z2640,Z2640⟩,⟨Z3756,Z7773,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4241 u56 56) u120 120),Z289,Z289⟩,⟨(R Z1206 u56 56),(R Z5278 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2161,(R Z5791 u107 107),Z2161,Z2161⟩,⟨(R u121 Z2955 121),(R (R Z6865 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),Z4548,(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨(R u62 Z1504 62),Z5482,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2342,(R (R Z6028 u4 4) u68 68),Z2342,Z2342⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7023,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z758,Z4954,Z758,Z758⟩,⟨Z1758,(R (R (R Z5605 u56 56) u96 96) u120 120),Z1758,Z1758⟩,⟨Z2502,Z6672,Z2502,Z2502⟩,⟨Z3595,Z7483,Z3595,Z3595⟩⟩,⟨⟨Z1041,Z5036,Z1041,Z1041⟩,⟨Z1945,Z5693,Z1945,Z1945⟩,⟨Z2664,(R (R Z6789 u4 4) u68 68),Z2664,Z2664⟩,⟨Z3803,Z7832,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,(R Z5222 u96 96),Z1100,Z1100⟩,⟨Z1975,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1975,Z1975⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6811 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4400,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5308 u117 117),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2213,Z5821,Z2213,Z2213⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6901,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z647,Z4623,Z647,Z647⟩,⟨Z1609,(R (R Z5517 u96 96) u117 117),Z1609,Z1609⟩,⟨(R u126 Z2386 126),Z6224,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,(R Z7168 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z819 1),(R Z4979 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1820,(R Z5630 u96 96),Z1820,Z1820⟩,⟨Z2581,(R (R (R Z6732 u4 4) u68 68) u74 74),Z2581,Z2581⟩,⟨Z3663,Z7622,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3939 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z5241 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2069,(R Z5748 u117 117),Z2069,Z2069⟩,⟨(R u62 Z2790 62),(R (R Z6834 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4447 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R Z5433 u96 96),Z1373,Z1373⟩,⟨(R u12 Z2257 12),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3114,Z6931,Z3114,Z3114⟩⟩,⟨⟨Z693,Z4686,Z693,Z693⟩,⟨(R u65 Z1698 65),(R Z5552 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6340,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3451,Z7262,Z3451,Z3451⟩⟩,⟨⟨(R u90 Z895 90),Z4996,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1855,Z5657,Z1855,Z1855⟩,⟨(R Z2611 u122 122),(R (R Z6751 u4 4) u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3718,Z7703,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4112 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5262,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z5770 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z6852 u4 4) u68 68),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4502 u56 56) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1459,(R Z5464 u107 107),Z1459,Z1459⟩,⟨Z2302,(R (R Z5980 u4 4) u68 68),Z2302,Z2302⟩,⟨(R u126 Z3195 126),Z6979,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4925,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z5590 u96 96),Z1743,Z1743⟩,⟨Z2487,Z6484,Z2487,Z2487⟩,⟨Z3531,Z7412,Z3531,Z3531⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5018 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,(R Z5675 u107 107),Z1902,Z1902⟩,⟨Z2646,(R (R Z6772 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3762,Z7780,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z293,Z4316,Z293,Z293⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5283 u107 107),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2167,(R Z5796 u107 107),Z2167,Z2167⟩,⟨(R u121 Z2959 121),(R (R Z6869 u4 4) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z609,Z4570,Z609,Z609⟩,⟨(R u62 Z1516 62),Z5492,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2348,Z6048,Z2348,Z2348⟩,⟨Z3319,Z7032,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z771 12),Z4959,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1762,(R Z5610 u96 96),Z1762,Z1762⟩,⟨Z2506,Z6705,Z2506,Z2506⟩,⟨Z3613,Z7518,Z3613,Z3613⟩⟩,⟨⟨Z1049,Z5040,Z1049,Z1049⟩,⟨Z1953,(R (R Z5699 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2669,(R (R Z6794 u4 4) u68 68),Z2669,Z2669⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,(R Z5708 u107 107),Z1960,Z1960⟩,⟨Z2680,(R (R Z6799 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨Z298,Z4339,Z298,Z298⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5290,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6877 u4 4) u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z625,(R Z4592 u107 107),Z625,Z625⟩,⟨(R u63 Z1560 63),(R (R Z5500 u56 56) u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2360 62),(R Z6108 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3326,(R Z7055 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z788,(R Z4966 u96 96),Z788,Z788⟩,⟨Z1787,(R Z5615 u96 96),Z1787,Z1787⟩,⟨(R u57 Z2516 57),(R (R Z6718 u4 4) u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3618,Z7577,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,Z5229,Z1106,Z1106⟩,⟨(R u7 Z1990 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,(R (R Z6816 u4 4) u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),Z4416,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,Z5421,Z1358,Z1358⟩,⟨(R u12 Z2246 12),(R (R Z5829 u56 56) u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3048 121),Z6911,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,(R (R Z4638 u56 56) u120 120),Z653,Z653⟩,⟨(R (R Z1632 u28 28) u64 64),Z5535,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6248,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),(R Z4984 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R (R (R Z5640 u56 56) u96 96) u120 120),Z1829,Z1829⟩,⟨Z2589,(R (R (R (R Z6738 u4 4) u28 28) u68 68) u74 74),Z2589,Z2589⟩,⟨Z3677,Z7672,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4067,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z5247,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5756 u107 107),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R (R Z6839 u4 4) u28 28) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4459 u56 56) u96 96) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,(R Z5438 u96 96),Z1384,Z1384⟩,⟨(R u12 Z2262 12),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3119 u122 122),Z6953,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4704,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1712,(R (R Z5563 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2461,Z6392,Z2461,Z2461⟩,⟨Z3458,Z7295,Z3458,Z3458⟩⟩,⟨⟨Z909,Z5004,Z909,Z909⟩,⟨(R Z1867 u68 68),(R Z5663 u107 107),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2623,(R (R Z6757 u4 4) u68 68),Z2623,Z2623⟩,⟨Z3737,Z7728,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z267,Z4210,Z267,Z267⟩,⟨(R u71 Z1175 71),Z5269,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2141,Z5777,Z2141,Z2141⟩,⟨(R u57 Z2940 57),(R (R Z6857 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4522,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1484,(R Z5473 u107 107),Z1484,Z1484⟩,⟨(R Z2318 u61 61),(R (R Z6000 u4 4) u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3207 126),Z7002,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4930,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,(R Z5596 u96 96),Z1751,Z1751⟩,⟨Z2493,Z6512,Z2493,Z2493⟩,⟨Z3575,Z7437,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z974 20),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1924,(R Z5683 u117 117),Z1924,Z1924⟩,⟨Z2657,(R (R Z6782 u4 4) u68 68),Z2657,Z2657⟩,⟨Z3778,Z7791,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨Z1966,(R Z5713 u117 117),Z1966,Z1966⟩,⟨Z2694,(R (R Z6804 u4 4) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),(R (R Z5295 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2198,Z2198⟩,⟨Z3018,(R (R Z6881 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z631,(R Z4598 u107 107),Z631,Z631⟩,⟨Z1591,(R Z5510 u96 96),Z1591,Z1591⟩,⟨(R u62 Z2367 62),Z6176,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,(R Z7070 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4970 u107 107),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R (R Z5621 u96 96) u107 107) u117 117),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u121 Z2542 121),(R (R Z6722 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7598,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2744 u61 61),(R (R Z6822 u4 4) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4431 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z5425,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,(R (R Z5840 u56 56) u120 120),Z2250,Z2250⟩,⟨(R (R Z3093 u28 28) u64 64),Z6919,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4662 u56 56) u120 120),Z663,Z663⟩,⟨(R u1 Z1672 1),Z5540,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2407 63),Z6292,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3437,Z7244,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4988 u56 56) u96 96) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u4 4),(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2598,(R (R (R Z6742 u4 4) u68 68) u74 74),Z2598,Z2598⟩,⟨Z3707,(R Z7689 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4079,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5254 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z5761,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2840 63),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4464 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5443,Z1391,Z1391⟩,⟨Z2285,(R (R Z5956 u4 4) u68 68),Z2285,Z2285⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6967,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4716 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R (R Z5574 u56 56) u120 120),Z1726,Z1726⟩,⟨(R Z2477 u64 64),Z6428,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3517,Z7325,Z3517,Z3517⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5009 u56 56) u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1871,Z5667,Z1871,Z1871⟩,⟨Z2634,(R (R Z6761 u4 4) u68 68),Z2634,Z2634⟩,⟨Z3742,(R Z7742 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z271,Z4223,Z271,Z271⟩,⟨(R u20 Z1193 20),(R Z5273 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2154,(R (R Z5786 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u57 Z2947 57),(R (R Z6861 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4541 u56 56) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1496 u94 94),(R (R (R Z5478 u56 56) u107 107) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2334,(R (R Z6016 u4 4) u68 68),Z2334,Z2334⟩,⟨(R u63 Z3231 63),Z7018,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,(R Z5601 u96 96),Z1755,Z1755⟩,⟨Z2499,Z6600,Z2499,Z2499⟩,⟨Z3591,Z7457,Z3591,Z3591⟩⟩,⟨⟨Z1023,(R Z5032 u117 117),Z1023,Z1023⟩,⟨Z1931,(R Z5689 u117 117),Z1931,Z1931⟩,⟨Z2661,(R (R Z6786 u4 4) u68 68),Z2661,Z2661⟩,⟨Z3787,Z7796,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5218 u117 117),Z1088,Z1088⟩,⟨Z1972,(R Z5718 u107 107),Z1972,Z1972⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z6808 u4 4) u28 28) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4387 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z5301,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2209,Z5818,Z2209,Z2209⟩,⟨(R u57 Z3022 57),(R (R Z6891 u28 28) u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z641,(R (R (R Z4611 u56 56) u107 107) u120 120),Z641,Z641⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5514 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2380 126),Z6192,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,(R Z7112 u74 74),Z3373,Z3373⟩⟩,⟨⟨Z811,(R Z4975 u117 117),Z811,Z811⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5626 u96 96),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2560,(R (R Z6727 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3656,Z7612,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1123 u94 94),(R (R Z5238 u96 96) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2048,Z5741,Z2048,Z2048⟩,⟨(R u62 Z2780 62),(R (R Z6831 u4 4) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4439 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,Z5429,Z1369,Z1369⟩,⟨Z2254,(R Z5848 u117 117),Z2254,Z2254⟩,⟨Z3104,Z6923,Z3104,Z3104⟩⟩,⟨⟨Z677,(R (R Z4682 u56 56) u120 120),Z677,Z677⟩,⟨(R u65 Z1692 65),Z5546,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6308,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3445,(R Z7255 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z859,(R Z4993 u107 107),Z859,Z859⟩,⟨Z1849,(R Z5654 u107 107),Z1849,Z1849⟩,⟨(R Z2607 u122 122),(R (R (R Z6746 u4 4) u68 68) u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3713,(R Z7696 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4102,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5259 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2105,(R (R Z5765 u56 56) u120 120),Z2105,Z2105⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R Z6849 u4 4) u68 68),(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4480 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5457,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5968 u4 4) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 Z3192 62),Z6975,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4922,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,(R Z5587 u96 96),Z1739,Z1739⟩,⟨Z2484,Z6468,Z2484,Z2484⟩,⟨Z3525,Z7363,Z3525,Z3525⟩⟩,⟨⟨Z958,Z5014,Z958,Z958⟩,⟨Z1893,(R Z5672 u107 107),Z1893,Z1893⟩,⟨Z2642,(R (R Z6767 u4 4) u68 68),Z2642,Z2642⟩,⟨Z3758,Z7775,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4242 u56 56) u120 120),Z290,Z290⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5279 u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2162,(R (R Z5792 u107 107) u117 117),Z2162,Z2162⟩,⟨(R u121 Z2956 121),(R (R Z6866 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z4554 u107 107),(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,⟨(R u62 Z1509 62),(R (R Z5485 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2344,(R Z6032 u74 74),Z2344,Z2344⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7024,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z764 12),Z4955,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1759,(R Z5606 u96 96),Z1759,Z1759⟩,⟨Z2503,Z6685,Z2503,Z2503⟩,⟨Z3596,Z7486,Z3596,Z3596⟩⟩,⟨⟨Z1044,Z5037,Z1044,Z1044⟩,⟨Z1948,(R Z5694 u117 117),Z1948,Z1948⟩,⟨Z2665,(R (R Z6790 u4 4) u68 68),Z2665,Z2665⟩,⟨Z3805,Z7849,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5224,Z1101,Z1101⟩,⟨Z1976,(R Z5723 u107 107),Z1976,Z1976⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6812 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4408 u117 117),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5310 u56 56) u120 120),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2242,Z5823,Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z6904,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z649,Z4624,Z649,Z649⟩,⟨Z1614,(R (R (R Z5518 u56 56) u96 96) u120 120),Z1614,Z1614⟩,⟨(R u126 Z2388 126),Z6232,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z7173,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R Z4980 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R Z5632 u96 96),Z1821,Z1821⟩,⟨Z2582,(R (R (R Z6733 u4 4) u68 68) u74 74),Z2582,Z2582⟩,⟨Z3666,Z7627,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3963 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R Z5242 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,(R (R Z5750 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u62 Z2792 62),(R (R Z6835 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4448 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,(R (R Z5434 u96 96) u107 107),Z1374,Z1374⟩,⟨(R u12 Z2258 12),(R Z5858 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3115,Z6934,Z3115,Z3115⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4696 u117 117),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1700 65),(R Z5553 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6348,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3452,Z7267,Z3452,Z3452⟩⟩,⟨⟨Z897,(R Z4998 u117 117),Z897,Z897⟩,⟨Z1856,Z5658,Z1856,Z1856⟩,⟨(R Z2612 u122 122),(R (R Z6753 u4 4) u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3719,Z7704,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4116,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5264 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R (R Z5771 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2935 57),(R (R Z6853 u4 4) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4503 u56 56) u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1461,Z5465,Z1461,Z1461⟩,⟨Z2304,(R (R Z5984 u4 4) u68 68),Z2304,Z2304⟩,⟨(R u126 Z3197 126),Z6981,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4926,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R Z5591 u96 96),Z1744,Z1744⟩,⟨Z2488,Z6492,Z2488,Z2488⟩,⟨Z3534,Z7414,Z3534,Z3534⟩⟩,⟨⟨(R Z967 u84 84),(R Z5021 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u103 103),(R (R Z5676 u107 107) u117 117),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2647,(R (R Z6773 u4 4) u68 68),Z2647,Z2647⟩,⟨Z3763,Z7781,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z294,(R Z4318 u96 96),Z294,Z294⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5285,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2173,(R (R Z5798 u107 107) u117 117),Z2173,Z2173⟩,⟨(R u121 Z2960 121),(R (R Z6872 u4 4) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z615,(R (R Z4578 u56 56) u120 120),Z615,Z615⟩,⟨(R u62 Z1520 62),Z5494,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2351 62),Z6056,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3320,Z7033,Z3320,Z3320⟩⟩,⟨⟨Z774,Z4960,Z774,Z774⟩,⟨Z1763,(R Z5611 u96 96),Z1763,Z1763⟩,⟨Z2507,(R (R (R Z6713 u4 4) u68 68) u74 74),Z2507,Z2507⟩,⟨Z3614,(R Z7522 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z1051,(R Z5043 u117 117),Z1051,Z1051⟩,⟨Z1954,Z5700,Z1954,Z1954⟩,⟨(R u20 Z2670 20),(R (R Z6795 u4 4) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32344 ok32344)
