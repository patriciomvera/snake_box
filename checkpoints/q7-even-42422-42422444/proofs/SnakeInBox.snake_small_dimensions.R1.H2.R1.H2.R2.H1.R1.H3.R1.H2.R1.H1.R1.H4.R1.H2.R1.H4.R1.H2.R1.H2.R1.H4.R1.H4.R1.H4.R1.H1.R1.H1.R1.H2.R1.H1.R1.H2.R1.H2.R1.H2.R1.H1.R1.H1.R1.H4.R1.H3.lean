import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s19328 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126450683002934) (lf 286739) (lf 286739)) (node (lf 65424633159703) (lf 6272568601973985820684) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869901) (lf 999903583229689918) (lf 6241869901) (lf 6241869901)) (lf 3391829)) (node (node (lf 1433735) (lf 1035940071327055948) (lf 1433735) (lf 1433735)) (node (lf 8412670172896167502018) (lf 1044923084412551188) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1876069) (lf 3506559)) (node (node (lf 18143888187405) (lf 122058139672670) (lf 18143888187405) (lf 18143888187405)) (node (lf 100344827939109294114947084) (lf 7674728322658879438870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 202317522370640) (lf 1008922873824018516)) (node (node (lf 126455515504774) (lf 12349472776) (lf 126455515504774) (lf 126455515504774)) (node (lf 1744981) (lf 7969849213937586257956) (lf 1744981) (lf 1744981)) (lf 3211535) (lf 9150593952646429409308))) (node (node (node (lf 11074117765) (lf 1008916274136809530) (lf 11074117765) (lf 11074117765)) (node (lf 1564735) (lf 828753600296828940) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 127557845844056) (lf 14832803997) (lf 14832803997)) (lf 3318163)) (node (node (lf 11879587985) (lf 8265123246295321624660) (lf 11879587985) (lf 11879587985)) (node (lf 1035937878814244998) (lf 972878684514615316) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13208400242012121219110) (lf 94561624227851)) (node (node (lf 2214846487) (lf 96766955520008) (lf 2214846487) (lf 2214846487)) (node (lf 121509793800333) (lf 7453250302382673575962) (lf 121509793800333) (lf 121509793800333)) (lf 974935) (lf 1035951066443415563)) (node (node (lf 33538124898317) (lf 15570763784) (lf 33538124898317) (lf 33538124898317)) (node (lf 990910679573102740) (lf 909828290939273254) (lf 990910679573102740) (lf 990910679573102740)) (lf 3473693) (lf 900814490588217388))) (node (node (node (lf 1138699) (lf 1008926169741606970) (lf 1138699) (lf 1138699)) (node (lf 5033730115) (lf 999900281742016524) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 8191246189211708604484) (lf 53332690018385) (lf 53332690018385)) (lf 3539307)) (node (node (lf 3691241495) (lf 119853881704534) (lf 3691241495) (lf 3691241495)) (node (lf 119310502125765) (lf 792721505414021142) (lf 119310502125765) (lf 119310502125765)) (lf 61030076604459) (lf 9060401206)) (node (node (lf 12819095703) (lf 972859988789870600) (lf 12819095703) (lf 12819095703)) (node (lf 7449731143) (lf 999895885037682720) (lf 7449731143) (lf 7449731143)) (lf 140754200232120) (lf 954848888547098652)) (node (node (lf 1062946280693907596) (lf 127556636950536) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8120901719) (lf 972878685991010346) (lf 8120901719) (lf 8120901719)) (lf 3359035) (lf 1008900881645305900))) (node (node (node (lf 112711552966797) (lf 1008916274136924232) (lf 112711552966797) (lf 112711552966797)) (node (lf 97926681079912863791333380) (lf 5903633724897170210836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 8191327260602071187536) (lf 123709890961569) (lf 123709890961569)) (lf 3506553)) (node (node (lf 1261056276323024916) (lf 1117012562409242714) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 113813212455107) (lf 127555161210902) (lf 113813212455107) (lf 113813212455107)) (lf 15906676941) (lf 918844280247222283)) (node (node (lf 2617548835) (lf 972865486348091400) (lf 2617548835) (lf 2617548835)) (node (lf 6510223437) (lf 8191237162221244547104) (lf 6510223437) (lf 6510223437)) (lf 17249018081) (lf 918820093004709916)) (node (node (lf 12819226791) (lf 6051198665889813790732) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007624) (lf 936857585956028486) (lf 136354476007624) (lf 136354476007624)) (lf 3342663) (lf 1035937872303685686)))) (node (node (node (node (lf 1597573) (lf 1026940568519524406) (lf 1597573) (lf 1597573)) (node (lf 2031801) (lf 7674521151578461880332) (lf 2031801) (lf 2031801)) (node (lf 6510321693) (lf 999906881764573252) (lf 6510321693) (lf 6510321693)) (lf 3539285)) (node (node (lf 1695919) (lf 981896876067078220) (lf 1695919) (lf 1695919)) (node (lf 8412670172895966150788) (lf 792724803814735892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307766132933) (lf 85770967105564)) (node (node (lf 88521223397525) (lf 720652908340805640) (lf 88521223397525) (lf 88521223397525)) (node (lf 121510062301387) (lf 7969885235038023893014) (lf 121510062301387) (lf 121510062301387)) (lf 974947) (lf 123154362794070)) (node (node (lf 19864518664) (lf 111062486171656) (lf 19864518664) (lf 19864518664)) (node (lf 102762974726248130400632852) (lf 7969930278730879074340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326223) (lf 954857684640120876))) (node (node (node (lf 13221798021) (lf 1117002666804314170) (lf 13221798021) (lf 13221798021)) (node (lf 4228341815) (lf 7231889365801174908940) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 130857454469230) (lf 6510338135) (lf 6510338135)) (lf 3375461)) (node (node (lf 1812111379) (lf 9150566961834990714964) (lf 1812111379) (lf 1812111379)) (node (lf 44535120453701) (lf 7305793440084505690132) (lf 44535120453701) (lf 44535120453701)) (lf 130857454854342) (lf 94567060389932)) (node (node (lf 4228112411) (lf 891794094777597960) (lf 4228112411) (lf 4228112411)) (node (lf 8707800064226900869260) (lf 855785094605422618) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986667575) (lf 1035953265466703883)) (node (node (lf 11068532865973856010252) (lf 936853181466918920) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 52232641372183) (lf 127555698212902) (lf 52232641372183) (lf 52232641372183)) (lf 3424553) (lf 9150503889449974857772))) (node (node (node (lf 614411) (lf 1035951066443415610) (lf 614411) (lf 614411)) (node (lf 13356277955) (lf 7969876222341210996748) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 8191291225207982391364) (lf 53332287299617) (lf 53332287299617)) (lf 3441009)) (node (node (lf 1237126) (lf 1117015860944044118) (lf 1237126) (lf 1237126)) (node (lf 128107132035269) (lf 7305631311597431685142) (lf 128107132035269) (lf 128107132035269)) (lf 13355929156955920744490) (lf 136348502523958)) (node (node (lf 270365) (lf 765696601867108360) (lf 270365) (lf 270365)) (node (lf 14966989007) (lf 891813892027105312) (lf 14966989007) (lf 14966989007)) (lf 892989) (lf 85767678803996)) (node (node (lf 3154468903) (lf 972891874627551240) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865737) (lf 108864000622662) (lf 66526426865737) (lf 66526426865737)) (lf 3350935) (lf 109955995090998))) (node (node (node (lf 7527046286980976582794) (lf 1117002666804428872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 125907571876035) (lf 828744804740546580) (lf 125907571876035) (lf 125907571876035)) (lf 141302345441441) (lf 3375485)) (node (node (lf 50031738724379) (lf 1117015860944126048) (lf 50031738724379) (lf 50031738724379)) (node (lf 927853687049044106) (lf 891813891356016662) (lf 927853687049044106) (lf 927853687049044106)) (lf 1957999) (lf 1026930672914726923)) (node (node (lf 11611185285) (lf 882795691481792520) (lf 11611185285) (lf 11611185285)) (node (lf 123709085556937) (lf 1044953871543894048) (lf 123709085556937) (lf 123709085556937)) (lf 3326211) (lf 8486457122796149047324)) (node (node (lf 97318457409680) (lf 828743704692031500) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287955625000986) (lf 1071965574777389126) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244363) (lf 112155958018102)))) (node (node (node (node (lf 4630585349) (lf 1026943867054456886) (lf 4630585349) (lf 4630585349)) (node (lf 11584834534455803985946) (lf 7010456379322219577356) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305051) (lf 127556637884486) (lf 15101305051) (lf 15101305051)) (lf 3359067)) (node (node (lf 2214731789) (lf 1026932872340865100) (lf 2214731789) (lf 2214731789)) (node (lf 98531217785703672605851654) (lf 101166882127892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 129757943210180) (lf 85771235573788)) (node (node (lf 121506840682645) (lf 882782497342062600) (lf 121506840682645) (lf 121506840682645)) (node (lf 130305886871749) (lf 8191291199919214952470) (lf 130305886871749) (lf 130305886871749)) (lf 991349) (lf 126450683002891)) (node (node (lf 90068884532267569981440010) (lf 15570698248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510599237829) (lf 101166882275366) (lf 121510599237829) (lf 121510599237829)) (lf 3408153) (lf 900814488306401324))) (node (node (node (lf 188423) (lf 116554004594746) (lf 188423) (lf 188423)) (node (lf 12819218590) (lf 7969759128750899150860) (lf 12819218590) (lf 12819218590)) (node (lf 105784551419033653416149022) (lf 7969885257028256448574) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506533)) (node (node (lf 5704491029) (lf 9150593983432754987092) (lf 5704491029) (lf 5704491029)) (node (lf 44535120453641) (lf 7674737328758622568468) (lf 44535120453641) (lf 44535120453641)) (lf 130857387475110) (lf 1116987274916986924)) (node (node (lf 6375858207) (lf 720658405899026440) (lf 6375858207) (lf 6375858207)) (node (lf 1695823) (lf 7969903251635556663322) (lf 1695823) (lf 1695823)) (lf 1693419988264583256) (lf 136348770959466)) (node (node (lf 95119232770189) (lf 909834881834975240) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 7674737338654227218470) (lf 53332287348821) (lf 53332287348821)) (lf 3375405) (lf 981879282807259180))) (node (node (node (lf 1663115) (lf 1117019159478976570) (lf 1663115) (lf 1663115)) (node (lf 1613893) (lf 8781541968785162420236) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 7969930297422576746566) (lf 123710025212121) (lf 123710025212121)) (lf 3359091)) (node (node (lf 5972877333) (lf 8412724223781565628506) (lf 5972877333) (lf 5972877333)) (node (lf 1044949476249747652) (lf 792723704437309462) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315742797) (lf 9060401210)) (node (node (lf 794657) (lf 909811792090447880) (lf 794657) (lf 794657)) (node (lf 16040714443) (lf 127555698163744) (lf 16040714443) (lf 16040714443)) (lf 2105565) (lf 1116978477548388380)) (node (node (lf 7449468967) (lf 999917870841004040) (lf 7449468967) (lf 7449468967)) (node (lf 8120967257) (lf 15570763952) (lf 8120967257) (lf 8120967257)) (lf 3473729) (lf 119852807700534))) (node (node (node (lf 1187975) (lf 1008916274808094792) (lf 1187975) (lf 1187975)) (node (lf 117111747322053) (lf 1044917586854330388) (lf 117111747322053) (lf 117111747322053)) (lf 9445746397716005191840) (lf 3473789)) (node (node (lf 86871888846986) (lf 108859503460360) (lf 86871888846986) (lf 86871888846986)) (node (lf 1679437) (lf 127555698081814) (lf 1679437) (lf 1679437)) (lf 909359) (lf 112159246434380)) (node (node (lf 125355869642884) (lf 101166210138120) (lf 125355869642884) (lf 125355869642884)) (node (lf 1008921229322190992) (lf 909823892758544420) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3514795) (lf 1008892084881113116)) (node (node (lf 11879694480) (lf 7453151215494289850380) (lf 11879694480) (lf 11879694480)) (node (lf 122060556427466) (lf 999917876343980120) (lf 122060556427466) (lf 122060556427466)) (lf 3440973) (lf 116554004594742)))) (node (node (node (node (lf 2483200005) (lf 125351439925302) (lf 2483200005) (lf 2483200005)) (node (lf 4094124061) (lf 8781343810401557757964) (lf 4094124061) (lf 4094124061)) (node (lf 15101305045) (lf 999913478834339920) (lf 15101305045) (lf 15101305045)) (lf 3490139)) (node (node (lf 5436088337) (lf 1008922871206690900) (lf 5436088337) (lf 5436088337)) (node (lf 127007083520195) (lf 127555161194516) (lf 127007083520195) (lf 127007083520195)) (lf 1062977070777794724) (lf 85769020735499)) (node (node (lf 990879889489084556) (lf 675621309442588680) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 121510062301381) (lf 828753601236353050) (lf 121510062301381) (lf 121510062301381)) (lf 8121147495) (lf 1035947767908483083)) (node (node (lf 11544125578) (lf 108863999754248) (lf 11544125578) (lf 11544125578)) (node (lf 120960776315076) (lf 1071953479478394918) (lf 120960776315076) (lf 120960776315076)) (lf 3195163) (lf 94565114003500))) (node (node (node (lf 1368199) (lf 116555346772026) (lf 1368199) (lf 1368199)) (node (lf 21475344416) (lf 891809492638416908) (lf 21475344416) (lf 21475344416)) (node (lf 123160269275294) (lf 8781623061066245931070) (lf 123160269275294) (lf 123160269275294)) (lf 3391851)) (node (node (lf 14295408773) (lf 9150621005030519259220) (lf 14295408773) (lf 14295408773)) (node (lf 48933166948361) (lf 7969930269934786052116) (lf 48933166948361) (lf 48933166948361)) (lf 136904835899593) (lf 109960223064118)) (node (node (lf 14966595743) (lf 855766396733407240) (lf 14966595743) (lf 14966595743)) (node (lf 7449747535) (lf 7453250305681208459296) (lf 7449747535) (lf 7449747535)) (lf 141303956054201) (lf 9150359765465805717532)) (node (node (lf 130304007577741) (lf 909835981346619400) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348809) (lf 1071984265803972646) (lf 53332287348809) (lf 53332287348809)) (lf 3522861) (lf 8486484153190006341676))) (node (node (node (lf 81000833945388945089052676) (lf 8265096218100487585864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55530505183301) (lf 8781559983183671934988) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179297) (lf 8191327255104513048646) (lf 123710025179297) (lf 123710025179297)) (lf 3408249)) (node (node (lf 2214764553) (lf 8486529214475047567450) (lf 2214764553) (lf 2214764553)) (node (lf 58829979623499) (lf 891809493309505558) (lf 58829979623499) (lf 58829979623499)) (lf 892973) (lf 9329000506)) (node (node (lf 1008894837821505680) (lf 855771894291628040) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1712209) (lf 1044939577892519968) (lf 1712209) (lf 1712209)) (lf 7449862207) (lf 8265042150715703230492)) (node (node (lf 16040468655) (lf 130857453862920) (lf 16040468655) (lf 16040468655)) (node (lf 136903762026697) (lf 1071961176730878014) (lf 136903762026697) (lf 136903762026697)) (lf 3227973) (lf 7114014774))) (node (node (node (lf 1302667) (lf 8043735291414593568844) (lf 1302667) (lf 1302667)) (node (lf 125907571875973) (lf 828750302298767380) (lf 125907571875973) (lf 125907571875973)) (lf 6913040483) (lf 3383707)) (node (node (lf 1286173) (lf 12349472885) (lf 1286173) (lf 1286173)) (node (lf 44535388872717) (lf 8191210135125922136086) (lf 44535388872717) (lf 44535388872717)) (lf 131407076245678) (lf 112157300195339)) (node (node (lf 6912663591) (lf 127554489204744) (lf 6912663591) (lf 6912663591)) (node (lf 6107603027) (lf 891813892295540772) (lf 6107603027) (lf 6107603027)) (lf 3244301) (lf 981870487788011548)) (node (node (lf 1351829) (lf 1044916486805815308) (lf 1351829) (lf 1351829)) (node (lf 122060489179290) (lf 891817192172601406) (lf 122060489179290) (lf 122060489179290)) (lf 3211601) (lf 1035944469373550646))))) (node (node (node (node (node (lf 548883) (lf 7114244150) (lf 548883) (lf 548883)) (node (lf 1396149973036613654) (lf 7231799293808627335180) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 6241869853) (lf 127556101013566) (lf 6241869853) (lf 6241869853)) (lf 3424597)) (node (node (lf 1695879) (lf 8265123241897275113548) (lf 1695879) (lf 1695879)) (node (lf 7822338331541218279556) (lf 792723704303091732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13134604257418382426180) (lf 3539327)) (node (node (lf 85835946946058649289785356) (lf 127558247948382) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 100344827939107644646129676) (lf 7969876227838769135638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 24696946768) (lf 1035944469373550603)) (node (node (lf 2617548809) (lf 104465416306696) (lf 2617548809) (lf 2617548809)) (node (lf 48933972369477) (lf 7674728330355460833316) (lf 48933972369477) (lf 48933972369477)) (lf 3244303) (lf 9150620974244193681436))) (node (node (node (lf 13221601413) (lf 1026930672914726970) (lf 13221601413) (lf 13221601413)) (node (lf 4228341815) (lf 7969741114352389636108) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1071975470918910040) (lf 14832738461) (lf 14832738461)) (lf 3408225)) (node (node (lf 14027071633) (lf 8412697198885266473044) (lf 14027071633) (lf 14027071633)) (node (lf 1035941177416278150) (lf 127555698065428) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 131407277777095) (lf 94561892663307)) (node (node (lf 4228128799) (lf 101165002031112) (lf 4228128799) (lf 4228128799)) (node (lf 130305886822541) (lf 7674611231267590848538) (lf 130305886822541) (lf 130305886822541)) (lf 974903) (lf 123154362876000)) (node (node (lf 11068532865973856059428) (lf 130854232637448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 52232775721031) (lf 936849888703545382) (lf 52232775721031) (lf 52232775721031)) (lf 3490077) (lf 7822338316140471222316))) (node (node (node (lf 106507) (lf 119853881704506) (lf 106507) (lf 106507)) (node (lf 5033746499) (lf 7305766414088694906892) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 1044943978355015748) (lf 53332690018337) (lf 53332690018337)) (lf 3285391)) (node (node (lf 5838921751) (lf 1117012562409111638) (lf 5838921751) (lf 5838921751)) (node (lf 128106595147973) (lf 828750302432985110) (lf 128106595147973) (lf 128106595147973)) (lf 13355938164705535475786) (lf 123154362794038)) (node (node (lf 14966579351) (lf 999881586956746760) (lf 14966579351) (lf 14966579351)) (node (lf 7449862223) (lf 127555161292832) (lf 7449862223) (lf 7449862223)) (lf 136904768684216) (lf 981870486713974812)) (node (node (lf 1062944631225090188) (lf 1071965570347876360) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287332425) (lf 7969903260431649685546) (lf 53332287332425) (lf 53332287332425)) (lf 3391803) (lf 9150593961442522431532))) (node (node (node (lf 6346382602072256233604) (lf 1026930672914841672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97926681115941660810297348) (lf 6051207677487115059220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 1044953874765119568) (lf 123709890896033) (lf 123709890896033)) (lf 3539321)) (node (node (lf 1261056276323024904) (lf 8486529217773582450784) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 120410282221763) (lf 1071953478404653078) (lf 120410282221763) (lf 120410282221763)) (lf 15906676909) (lf 954873077803057163)) (node (node (lf 2886000675) (lf 999887084514967560) (lf 2886000675) (lf 2886000675)) (node (lf 6510223433) (lf 8191246169420499304480) (lf 6510223433) (lf 6510223433)) (lf 17249009888) (lf 9150503880653881835548)) (node (node (lf 16040452263) (lf 6124985642184786214924) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454554312) (lf 972886382975057990) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3457353) (lf 109958276907062)))) (node (node (node (node (lf 1597575) (lf 1035947767908483126) (lf 1597575) (lf 1597575)) (node (lf 34638576050203) (lf 8781325796003048243212) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 936857586492899398) (lf 6241820749) (lf 6241820749)) (lf 3359063)) (node (node (lf 7600842271574581133446) (lf 9150566957436944203852) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8412670172896167501956) (lf 828753600833699860) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 130307766132901) (lf 85765531074571)) (node (node (lf 88521223397517) (lf 765688905285599240) (lf 88521223397517) (lf 88521223397517)) (node (lf 130306155323595) (lf 8191246163922941165590) (lf 130306155323595) (lf 130306155323595)) (lf 974931) (lf 125353386082390)) (node (node (lf 1400875) (lf 114361021104136) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 1044953871812329508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3211543) (lf 981879282806997036))) (node (node (node (lf 882795696851353733) (lf 981896874993221690) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819218590) (lf 7305676342096147333132) (lf 12819218590) (lf 12819218590)) (node (lf 6510338127) (lf 7305793463174249873470) (lf 6510338127) (lf 6510338127)) (lf 3391845)) (node (node (lf 1812127763) (lf 8412724220483030745172) (lf 1812127763) (lf 1812127763)) (node (lf 48933166964805) (lf 7453367392674450538516) (lf 48933166964805) (lf 48933166964805)) (lf 130857454854310) (lf 981879282806915083)) (node (node (lf 6375596059) (lf 936830091722391560) (lf 6375596059) (lf 6375596059)) (node (lf 8707854109071898132620) (lf 909828290133966874) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2039929) (lf 126450951569419)) (node (node (lf 97318390292645) (lf 972881979022753800) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 1071957877524906022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522857) (lf 8043735273822407524396))) (node (node (node (lf 1155211) (lf 123152416636986) (lf 1155211) (lf 1155211)) (node (lf 13624713411) (lf 7453376395475658784780) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517712) (lf 1044949475913236548) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457393)) (node (node (lf 10604437638) (lf 1035953265466703958) (lf 10604437638) (lf 10604437638)) (node (lf 128107668906181) (lf 7969714098252183502870) (lf 128107668906181) (lf 128107668906181)) (lf 1941613) (lf 109960223064122)) (node (node (lf 6509830173) (lf 96767358222344) (lf 6509830173) (lf 6509830173)) (node (lf 16040730831) (lf 936849888300892192) (lf 16040730831) (lf 16040730831)) (lf 761917) (lf 981870486714007580)) (node (node (lf 4228243499) (lf 999913472794427400) (lf 4228243499) (lf 4228243499)) (node (lf 5973385289) (lf 114361558761552) (lf 5973385289) (lf 5973385289)) (lf 3375425) (lf 112155286782006))) (node (node (node (lf 7527046286980775231620) (lf 8265123239698251857992) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 117111747289283) (lf 7010438369321756573716) (lf 117111747289283) (lf 117111747289283)) (lf 141302345375905) (lf 3391869)) (node (node (lf 85231410240267290920763402) (lf 9150621013826612281444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 981897982156300426) (lf 936849887629803542) (lf 981897982156300426) (lf 981897982156300426)) (lf 909419) (lf 1035937872303685643)) (node (node (lf 15369347237) (lf 891802890870751240) (lf 15369347237) (lf 15369347237)) (node (lf 1008921229322191048) (lf 1044957170078826528) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3350935) (lf 954848890023739420)) (node (node (lf 11879694508) (lf 7010429357724455305228) (lf 11879694508) (lf 11879694508)) (node (lf 12765570287955624935450) (lf 972888581998313546) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3342667) (lf 981896874993221686)))) (node (node (node (node (lf 1409392645) (lf 1035951066443415606) (lf 1409392645) (lf 1409392645)) (node (lf 1414163272302936090) (lf 7453178237092054122508) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14832853205) (lf 936859785516154954) (lf 14832853205) (lf 14832853205)) (lf 3391835)) (node (node (lf 5435957261) (lf 9150621000632472748108) (lf 5435957261) (lf 5435957261)) (node (lf 98531217821735768226848774) (lf 891809493175287828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 129757943210148) (lf 85770967367708)) (node (node (lf 121506840682637) (lf 909804095508938760) (lf 121506840682637) (lf 121506840682637)) (node (lf 112713566560397) (lf 8191327228716233981974) (lf 112713566560397) (lf 112713566560397)) (lf 958565) (lf 7114244107)) (node (node (lf 95669055742090) (lf 130853695766536) (lf 95669055742090) (lf 95669055742090)) (node (lf 121510599237781) (lf 891809494383247398) (lf 121510599237781) (lf 121510599237781)) (lf 3424537) (lf 954857684640153644))) (node (node (node (lf 319495) (lf 981901273039798330) (lf 319495) (lf 319495)) (node (lf 12819218590) (lf 8191120057635816423436) (lf 12819218590) (lf 12819218590)) (node (lf 123710025195679) (lf 8191246185913173721150) (lf 123710025195679) (lf 123710025195679)) (lf 3539301)) (node (node (lf 10537312389) (lf 8486529211176512684116) (lf 10537312389) (lf 10537312389)) (node (lf 48933166964745) (lf 7969885233938512265236) (lf 48933166964745) (lf 48933166964745)) (lf 136904835916005) (lf 9060171830)) (node (node (lf 10805829787) (lf 747680004065902600) (lf 10805829787) (lf 10805829787)) (node (lf 5436465227) (lf 792723705108398112) (lf 5436465227) (lf 5436465227)) (lf 206716307144792) (lf 7822194192156302082076)) (node (node (lf 130303739125901) (lf 936856480001851400) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106603593) (lf 7969885243834116915238) (lf 48934106603593) (lf 48934106603593)) (lf 3391789) (lf 1026915279752052780))) (node (node (node (lf 1155085) (lf 136347495776314) (lf 1155085) (lf 1155085)) (node (lf 55530236715075) (lf 7969903243938975268876) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025212113) (lf 8191291226307494019142) (lf 123710025212113) (lf 123710025212113)) (lf 3391859)) (node (node (lf 2214780937) (lf 8486511200076538052698) (lf 2214780937) (lf 2214780937)) (node (lf 1044953874766045382) (lf 792724803948953622) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 7315742765) (lf 5771837451)) (node (node (lf 123705863954589) (lf 747685501624123400) (lf 123705863954589) (lf 123705863954589)) (node (lf 14966972615) (lf 1071957877122252832) (lf 14966972615) (lf 14966972615)) (lf 1941725) (lf 7822320292945868685340)) (node (node (lf 11879702699) (lf 127557845057544) (lf 11879702699) (lf 11879702699)) (node (lf 8120901705) (lf 130854233178222) (lf 8120901705) (lf 8120901705)) (lf 3506497) (lf 123151745237046))) (node (node (node (lf 1302673) (lf 1026930673317609544) (lf 1302673) (lf 1302673)) (node (lf 125907840344261) (lf 6272586620770541846548) (lf 125907840344261) (lf 125907840344261)) (lf 9445746397716005126304) (lf 3506557)) (node (node (lf 981871590655615114) (lf 15570214920) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 44535388921925) (lf 1071957876451164182) (lf 44535388921925) (lf 44535388921925)) (lf 16040902862) (lf 112155958018059)) (node (node (lf 1368103) (lf 882796790993436680) (lf 1368103) (lf 1368103)) (node (lf 1008921229322158224) (lf 972874287541846052) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3383707) (lf 8265123215508996046876)) (node (node (lf 11879678096) (lf 7674512144379207122956) (lf 11879678096) (lf 11879678096)) (node (lf 122060556427418) (lf 127557845778520) (lf 122060556427418) (lf 122060556427418)) (lf 3457357) (lf 981901273039798326)))) (node (node (node (node (lf 4630683653) (lf 126450951569462) (lf 4630683653) (lf 4630683653)) (node (lf 499757) (lf 828750301761896460) (lf 499757) (lf 499757)) (node (lf 15101305037) (lf 127557308973136) (lf 15101305037) (lf 15101305037)) (lf 3539291)) (node (node (lf 10805715085) (lf 1026937269984608340) (lf 10805715085) (lf 10805715085)) (node (lf 127007486173379) (lf 855785094202769428) (lf 127007486173379) (lf 127007486173379)) (lf 1892455) (lf 1116978478555529244)) (node (node (lf 990878240020267148) (lf 693635708220506120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130306155323589) (lf 828755800259641370) (lf 130306155323589) (lf 130306155323589)) (lf 8121147479) (lf 1117012563684425818)) (node (node (lf 11678343306) (lf 114361557975048) (lf 11678343306) (lf 11678343306)) (node (lf 120960776315028) (lf 855785095410728998) (lf 120960776315028) (lf 120960776315028)) (lf 3277083) (lf 1116987273641410604))) (node (node (node (lf 1630343) (lf 123151745466426) (lf 1630343) (lf 1630343)) (node (lf 21475328032) (lf 909823891147931660) (lf 21475328032) (lf 21475328032)) (node (lf 122610177917086) (lf 1071984267414585406) (lf 122610177917086) (lf 122610177917086)) (lf 3441003)) (node (node (lf 116558702747780) (lf 1117009263874359380) (lf 116558702747780) (lf 116558702747780)) (node (lf 48933703852041) (lf 1044949472692011028) (lf 48933703852041) (lf 48933703852041)) (lf 128108541542600) (lf 112159246352438)) (node (node (lf 10671579287) (lf 882787994900283400) (lf 10671579287) (lf 10671579287)) (node (lf 5302214727) (lf 101166882226208) (lf 5302214727) (lf 5302214727)) (lf 136904835801273) (lf 85765799723036)) (node (node (lf 130303739076749) (lf 936857579513495560) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288983) (lf 855780697632653354) (lf 6510288983) (lf 6510288983)) (lf 3359031) (lf 981879283881033772))) (node (node (node (lf 81000834017446539126980612) (lf 8486457146985404858440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55531042054213) (lf 7969930265536739541004) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490641) (lf 1044953874094030918) (lf 141302345490641) (lf 141302345490641)) (lf 3424633)) (node (node (lf 5972959253) (lf 1026940568922259546) (lf 5972959253) (lf 5972959253)) (node (lf 99739700883462732043010058) (lf 936845489583292438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315693645) (lf 136348502523962)) (node (node (lf 123156108132508) (lf 882793492458504200) (lf 123156108132508) (lf 123156108132508)) (node (lf 53331750412365) (lf 7305793446681575456800) (lf 53331750412365) (lf 53331750412365)) (lf 210014640652382) (lf 8486403079600620503068)) (node (node (lf 11745452199) (lf 5534689831825006821388) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930377) (lf 891820490170613828) (lf 136904298930377) (lf 136904298930377)) (lf 3211591) (lf 136347495383094))) (node (node (node (lf 1433739) (lf 8265096220299510841420) (lf 1433739) (lf 1433739)) (node (lf 125908377247941) (lf 7010483405318030360596) (lf 125908377247941) (lf 125908377247941)) (lf 7181475939) (lf 3408255)) (node (node (lf 18143888236565) (lf 104465416757310) (lf 18143888236565) (lf 18143888236565)) (node (lf 100344827939109294114947140) (lf 1044939577221431318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 131407076245678) (lf 1117004867103031372)) (node (node (lf 88859811120685952352403462) (lf 96768432095240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933395) (lf 936849888569327652) (lf 5704933395) (lf 5704933395)) (lf 3260685) (lf 9150566931048665137180)) (node (node (lf 12416491669) (lf 8781316788803793485836) (lf 12416491669) (lf 12416491669)) (node (lf 1810525) (lf 909831590682116158) (lf 1810525) (lf 1810525)) (lf 3244369) (lf 116555346772022))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136347495612470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1396180759832092710) (lf 7305586270103599759372) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 6510321749) (lf 1071961177267748926) (lf 6510321749) (lf 6510321749)) (lf 3473749)) (node (node (lf 1433759) (lf 8412697194487219961932) (lf 1433759) (lf 1433759)) (node (lf 8412634141899923931268) (lf 7305649324896429572116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13134604257418382426148) (lf 109960223064075)) (node (node (lf 85837127663781805736280076) (lf 666609712007053320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100344827939109294114897932) (lf 8191237156723686408214) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 974965) (lf 1117009264881107028)) (node (node (lf 19864535076) (lf 107763951239176) (lf 19864535076) (lf 19864535076)) (node (lf 48933972254741) (lf 7674737337554715590692) (lf 48933972254741) (lf 48933972254741)) (lf 3260687) (lf 1116978477548781596))) (node (node (node (lf 11074183301) (lf 1035937872303685690) (lf 11074183301) (lf 11074183301)) (node (lf 516155) (lf 8191102043237306908684) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 127558248497246) (lf 1826911) (lf 1826911)) (lf 3490145)) (node (node (lf 14027202705) (lf 8486484175180238897236) (lf 14027202705) (lf 14027202705)) (node (lf 1035941177349128326) (lf 7969849205141493235732) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407277777063) (lf 900814488306286603)) (node (node (lf 6375612447) (lf 855765297221763080) (lf 6375612447) (lf 6375612447)) (node (lf 8707854109071898132676) (lf 7969759136447480545306) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986798679) (lf 123152416636939)) (node (node (lf 11068532865973856059404) (lf 882809985133166600) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232775720983) (lf 972878685722574886) (lf 52232775720983) (lf 52232775720983)) (lf 3522845) (lf 8043699245025388494892))) (node (node (node (lf 221195) (lf 1117012562409111610) (lf 221195) (lf 221195)) (node (lf 5570617411) (lf 7453340366678639755276) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 7969903274725300846660) (lf 53332689952801) (lf 53332689952801)) (lf 3375473)) (node (node (lf 84023517546408279781031942) (lf 1026943867054456918) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 128107132035271) (lf 7010483406417541988374) (lf 128107132035271) (lf 128107132035271)) (lf 13355938164705535475754) (lf 126452897726518)) (node (node (lf 14966841503) (lf 127553415331848) (lf 14966841503) (lf 14966841503)) (node (lf 14027448523) (lf 855785095008075808) (lf 14027448523) (lf 14027448523)) (lf 1153058409375531192) (lf 1008892084880850972)) (node (node (lf 1062946280693858444) (lf 936859778536783880) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769429) (lf 7969930282029413957674) (lf 66526963769429) (lf 66526963769429)) (lf 3473723) (lf 9150620983040286703660))) (node (node (node (lf 7526974222789667537028) (lf 1035937872303800392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 112713432342723) (lf 6124994653782087483412) (lf 112713432342723) (lf 112713432342723)) (lf 141302345441489) (lf 3187075)) (node (node (lf 1261056276323008520) (lf 1026943867457142880) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 120410416439491) (lf 855785094336987158) (lf 120410416439491) (lf 120410416439491)) (lf 15906480301) (lf 109960223178824)) (node (node (lf 1351717) (lf 127554086502408) (lf 1351717) (lf 1351717)) (node (lf 6510223377) (lf 8191291205416773091360) (lf 6510223377) (lf 6510223377)) (lf 3195139) (lf 954848888681562140)) (node (node (lf 16040583343) (lf 6272559594774731063308) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 999907980739330118) (lf 1794139) (lf 1794139)) (lf 3490121) (lf 1117002666804314166)))) (node (node (node (node (lf 106661890015364) (lf 119853881704502) (lf 106661890015364) (lf 106661890015364)) (node (lf 1414164371881812010) (lf 6272586616372495335436) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 6241820701) (lf 972886383511928902) (lf 6241820701) (lf 6241820701)) (lf 3424599)) (node (node (lf 1187857) (lf 1008918473831350348) (lf 1187857) (lf 1187857)) (node (lf 56630687899719) (lf 7305658332095684329492) (lf 56630687899719) (lf 56630687899719)) (lf 128108474179749) (lf 85771235541020)) (node (node (lf 86322065875085) (lf 96766418583560) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912724082829) (lf 7674755344256643710998) (lf 114912724082829) (lf 114912724082829)) (lf 811091) (lf 125351037157387)) (node (node (lf 58827831877675) (lf 118759067680776) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726246480931749908) (lf 1071984265669754916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227927) (lf 1008900880973873196))) (node (node (node (lf 1105927) (lf 1008918473160097850) (lf 1105927) (lf 1105927)) (node (lf 1564846) (lf 7453250294686092181516) (lf 1564846) (lf 1564846)) (node (lf 6510338079) (lf 7969876249829001691198) (lf 6510338079) (lf 6510338079)) (lf 3424613)) (node (node (lf 5570224147) (lf 8486511196778003169364) (lf 5570224147) (lf 5570224147)) (node (lf 40136939708425) (lf 7674728321559367811092) (lf 40136939708425) (lf 40136939708425)) (lf 127558852591782) (lf 1008900880973791243)) (node (node (lf 4228112407) (lf 972858889278226440) (lf 4228112407) (lf 4228112407)) (node (lf 8707854107422429315212) (lf 936849887898239002) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1693419988264583256) (lf 1117019159478976523)) (node (node (lf 97318390292621) (lf 999903577189629960) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 7969849215037097885734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195179) (lf 8265096202707324796972))) (node (node (node (lf 1269899) (lf 1117015860944044090) (lf 1269899) (lf 1269899)) (node (lf 13624729795) (lf 7969885229540465754124) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 8191327254005001420868) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3482023)) (node (node (lf 2214780949) (lf 126450951569494) (lf 2214780949) (lf 2214780949)) (node (lf 128107668971721) (lf 8191075027137100775446) (lf 128107668971721) (lf 128107668971721)) (lf 893035) (lf 112155286781963)) (node (node (lf 6509830173) (lf 101165404733448) (lf 6509830173) (lf 6509830173)) (node (lf 13893198023) (lf 972878685319921696) (lf 13893198023) (lf 13893198023)) (lf 1711431637323710524) (lf 1008892084880883740)) (node (node (lf 7449468971) (lf 127557308121096) (lf 7449468971) (lf 7449468971)) (node (lf 8120901717) (lf 118759605272664) (lf 8120901717) (lf 8120901717)) (lf 3408193) (lf 116553870164022))) (node (node (node (lf 81605370723245044590002182) (lf 981894677043822664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 125907840311491) (lf 7674521155976508391444) (lf 125907840311491) (lf 125907840311491)) (lf 9445746397716005191888) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 1117018059967381604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 981896882577490058) (lf 972878684648833046) (lf 981896882577490058) (lf 981896882577490058)) (lf 909415) (lf 109958276907019)) (node (node (lf 125905692565637) (lf 936838887815544840) (lf 125905692565637) (lf 125905692565637)) (node (lf 8265082710607389065360) (lf 101166882258980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3449251) (lf 9150539909450900865052)) (node (node (lf 97318457409680) (lf 7231790286609372577804) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765561280206010400794) (lf 972891880533196880) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3375437) (lf 1008918473160097846)))) (node (node (node (node (lf 2483134469) (lf 123152416636982) (lf 2483134469) (lf 2483134469)) (node (lf 499771) (lf 7969687071156861091852) (lf 499771) (lf 499771)) (node (lf 14832853197) (lf 999910180299456586) (lf 14832853197) (lf 14832853197)) (lf 3440987)) (node (node (lf 2214731785) (lf 1117004865827848268) (lf 2214731785) (lf 2214731785)) (node (lf 98531217821735768159698950) (lf 936845489449074708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 127558718357668) (lf 981870490002604060)) (node (node (lf 720662262378037388) (lf 936825693675814920) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 121509793849485) (lf 1044953870872805398) (lf 121509793849485) (lf 121509793849485)) (lf 958549) (lf 136348502523990)) (node (node (lf 95669055742090) (lf 104465953177608) (lf 95669055742090) (lf 95669055742090)) (node (lf 119311307415701) (lf 972874287676063782) (lf 119311307415701) (lf 119311307415701)) (lf 3490073) (lf 94563771826220))) (node (node (node (lf 581639) (lf 1008922871206674490) (lf 581639) (lf 581639)) (node (lf 21475344444) (lf 8781415867995595816972) (lf 21475344444) (lf 21475344444)) (node (lf 123160269373646) (lf 7969930293024530235454) (lf 123160269373646) (lf 123160269373646)) (lf 3424615)) (node (node (lf 117108525670533) (lf 1026937270387376212) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933703852101) (lf 1044943975133790228) (lf 48933703852101) (lf 48933703852101)) (lf 128108608659657) (lf 3892756491)) (node (node (lf 10805829783) (lf 96767089754120) (lf 10805829783) (lf 10805829783)) (node (lf 5436465223) (lf 792724804620042272) (lf 5436465223) (lf 5436465223)) (lf 141303956185305) (lf 8043555121041219354652)) (node (node (lf 97318390243469) (lf 972885277557686280) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882133) (lf 7969930279830390702118) (lf 66526426882133) (lf 66526426882133)) (lf 3457325) (lf 1035922479141011500))) (node (node (node (lf 42334217805837) (lf 918844282260521032) (lf 42334217805837) (lf 42334217805837)) (node (lf 55531042021443) (lf 8191264172823892541452) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179345) (lf 1044949476047454278) (lf 123710025179345) (lf 123710025179345)) (lf 3252619)) (node (node (lf 5972959255) (lf 1008926170412744794) (lf 5972959255) (lf 5972959255)) (node (lf 1044953874766045380) (lf 828753600967917590) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 893029) (lf 126450682773515)) (node (node (lf 123705863938193) (lf 96767760924680) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040714439) (lf 7969849211738563002400) (lf 16040714439) (lf 16040714439)) (lf 17181802716) (lf 900805693153017884)) (node (node (lf 11879702695) (lf 1071975465952673800) (lf 11879702695) (lf 11879702695)) (node (lf 123709622493385) (lf 972881984928546878) (lf 123709622493385) (lf 123709622493385)) (lf 3522881) (lf 125351036928054))) (node (node (node (lf 1433745) (lf 1035937872572366920) (lf 1433745) (lf 1433745)) (node (lf 125908377215173) (lf 7453178241490100633620) (lf 125908377215173) (lf 125908377215173)) (lf 9445746397715736690848) (lf 3539325)) (node (node (lf 119857237680266) (lf 936830094205911060) (lf 119857237680266) (lf 119857237680266)) (node (lf 44535388921869) (lf 7305766419586253045782) (lf 44535388921869) (lf 44535388921869)) (lf 16040902830) (lf 1008918475777507404)) (node (node (lf 3691307043) (lf 891803990382395400) (lf 3691307043) (lf 3691307043)) (node (lf 1008921229187940496) (lf 127555161325604) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178765) (lf 8412697168098940895260)) (node (node (lf 1515685) (lf 7969660049559096819724) (lf 1515685) (lf 1515685)) (node (lf 999920078253801626) (lf 130857454403694) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490125) (lf 1008922871206674486)))) (node (node (node (node (lf 4630814725) (lf 136347495776310) (lf 4630814725) (lf 4630814725)) (node (lf 499741) (lf 7453205258689818394636) (lf 499741) (lf 499741)) (node (lf 15101304989) (lf 1071971072872398928) (lf 15101304989) (lf 15101304989)) (lf 3211615)) (node (node (lf 11879456909) (lf 1035944469373567060) (lf 11879456909) (lf 11879456909)) (node (lf 927851487757353094) (lf 891813891221798932) (lf 927851487757353094) (lf 927851487757353094)) (lf 61029808365607) (lf 1116978478823964700)) (node (node (lf 990879889489035404) (lf 720657306387382280) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 114912724033677) (lf 7231889373497756303386) (lf 114912724033677) (lf 114912724033677)) (lf 8121147447) (lf 1026943869403299936)) (node (node (lf 1417261) (lf 118759604551688) (lf 1417261) (lf 1417261)) (node (lf 118761551593620) (lf 882806693175001126) (lf 118761551593620) (lf 118761551593620)) (lf 3375389) (lf 8265042159511796252716))) (node (node (node (lf 4899086345) (lf 125351037157434) (lf 4899086345) (lf 4899086345)) (node (lf 1597507) (lf 972874285931233292) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7674737355146901635140) (lf 1843297) (lf 1843297)) (lf 3457387)) (node (node (lf 1237015) (lf 1026940568519524438) (lf 1237015) (lf 1237015)) (node (lf 12101460473106039078920) (lf 6272586621870053474326) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 136355080093896) (lf 116557292929078)) (node (node (lf 12819095707) (lf 891795194289242120) (lf 12819095707) (lf 12819095707)) (node (lf 7449731147) (lf 855780696961564704) (lf 7449731147) (lf 7449731147)) (lf 140754200363224) (lf 900805692213346332)) (node (node (lf 792728653582860428) (lf 972886377069330440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882121) (lf 972874287944499242) (lf 66526426882121) (lf 66526426882121)) (lf 3408183) (lf 9150566939844758159404))) (node (node (node (lf 95118293082253) (lf 954873079279550536) (lf 95118293082253) (lf 95118293082253)) (node (lf 55531042086981) (lf 8781623033578455236620) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 1044957172628963398) (lf 123710025113761) (lf 123710025113761)) (lf 3449251)) (node (node (lf 5972860937) (lf 9150612001129799385178) (lf 5972860937) (lf 5972860937)) (node (lf 99740291179273090748661770) (lf 972874286602321942) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315693613) (lf 136347495383051)) (node (node (lf 123156108132496) (lf 891800691847462920) (lf 123156108132496) (lf 123156108132496)) (node (lf 53331750395977) (lf 7674728328156437577760) (lf 53331750395977) (lf 53331750395977)) (lf 210014640652350) (lf 8043699236229295472668)) (node (node (lf 12819226795) (lf 5682263784414951669772) (lf 12819226795) (lf 12819226795)) (node (lf 123159866671304) (lf 936856486444400708) (lf 123159866671304) (lf 123159866671304)) (lf 3227975) (lf 109956934729782))) (node (node (node (lf 1695883) (lf 954875278302806092) (lf 1695883) (lf 1695883)) (node (lf 125907840311429) (lf 7305631310497920057364) (lf 125907840311429) (lf 125907840311429)) (lf 6778806339) (lf 3441023)) (node (node (lf 18143888236557) (lf 15570698357) (lf 18143888236557) (lf 18143888236557)) (node (lf 100344237589254090412032012) (lf 7305793441184017317910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 202317522370640) (lf 116557292945492)) (node (node (lf 11678310534) (lf 882798990016725000) (lf 11678310534) (lf 11678310534)) (node (lf 6107619411) (lf 972878685588357156) (lf 6107619411) (lf 6107619411)) (lf 3326221) (lf 8486511165991677591580)) (node (node (lf 12349374612) (lf 5682272791614206427148) (lf 12349374612) (lf 12349374612)) (node (lf 6510321755) (lf 936853188446388286) (lf 6510321755) (lf 6510321755)) (lf 3342673) (lf 1117009263874179126))))) (node (node (node (node (node (lf 1106053) (lf 1008926169741606966) (lf 1106053) (lf 1106053)) (node (lf 1396180759832092694) (lf 7453160222693544607756) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 6510321741) (lf 936856486981271620) (lf 6510321741) (lf 6510321741)) (lf 3490133)) (node (node (lf 1695903) (lf 8486484170782192386124) (lf 1695903) (lf 1695903)) (node (lf 8412670170696942895236) (lf 7674584206371291693076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13134604257418382180388) (lf 9060401163)) (node (node (lf 85837127663780156267462668) (lf 693631310173929480) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 114912724082885) (lf 7674737329858134196246) (lf 114912724082885) (lf 114912724082885)) (lf 958563) (lf 119855827861590)) (node (node (lf 19864535048) (lf 108863462883336) (lf 19864535048) (lf 19864535048)) (node (lf 102762974726248130400632900) (lf 7969885242734605287460) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293455) (lf 94561892745260))) (node (node (node (lf 13221666949) (lf 109958276907066) (lf 13221666949) (lf 13221666949)) (node (lf 516151) (lf 7010528436916257636364) (lf 516151) (lf 516151)) (node (lf 6510338139) (lf 1071978769453793374) (lf 6510338139) (lf 6510338139)) (lf 3514795)) (node (node (lf 1543675923) (lf 981901274113589332) (lf 1543675923) (lf 1543675923)) (node (lf 1646665) (lf 8191210134026410508308) (lf 1646665) (lf 1646665)) (lf 128108608413863) (lf 954857684640038923)) (node (node (lf 2080595991) (lf 882786895388639240) (lf 2080595991) (lf 2080595991)) (node (lf 8117504253868195217548) (lf 8781415875692177211418) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986798647) (lf 1117015861950873696)) (node (node (lf 90673421238057828838834188) (lf 891817184522125320) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106488855) (lf 999900283486847014) (lf 48934106488855) (lf 48934106488855)) (lf 3227943) (lf 8486421102795223040044))) (node (node (node (lf 352267) (lf 1026943867054456890) (lf 352267) (lf 352267)) (node (lf 6644359235) (lf 7453367388276404027404) (lf 6644359235) (lf 6644359235)) (node (lf 53332555735073) (lf 7969930296323065118788) (lf 53332555735073) (lf 53332555735073)) (lf 3408241)) (node (node (lf 10604437638) (lf 1035951066443415638) (lf 10604437638) (lf 10604437638)) (node (lf 128107668906183) (lf 7231844335302459260950) (lf 128107668906183) (lf 128107668906183)) (lf 13355938164705535279146) (lf 126450682740747)) (node (node (lf 1318945) (lf 720660604922314760) (lf 1318945) (lf 1318945)) (node (lf 14027448519) (lf 882806692772347936) (lf 14027448519) (lf 14027448519)) (lf 893021) (lf 1035913683047727132)) (node (node (lf 1433647) (lf 127556905418760) (lf 1433647) (lf 1433647)) (node (lf 6510288981) (lf 104465954111550) (lf 6510288981) (lf 6510288981)) (lf 3522875) (lf 1116987273641803820))) (node (node (node (lf 7527046280383705464964) (lf 109958277021768) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 117111478853827) (lf 792716007721582612) (lf 117111478853827) (lf 117111478853827)) (lf 123709622460577) (lf 3219847)) (node (node (lf 1269787) (lf 1035951066711900256) (lf 1269787) (lf 1269787)) (node (lf 8043708269824413548682) (lf 882806692101259286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130307430383788) (lf 1008916276754251848)) (node (node (lf 6778363941) (lf 101166075904008) (lf 6778363941) (lf 6778363941)) (node (lf 101553310987325458780586000) (lf 8191327234213792120864) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227907) (lf 8043735265026314502172)) (node (node (lf 8781505959783715651750) (lf 792714907673067532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909840411) (lf 127556637818950) (lf 52232909840411) (lf 52232909840411)) (lf 3195211) (lf 954875276826345526)))) (node (node (node (node (lf 872488965) (lf 1117012562409111606) (lf 872488965) (lf 872488965)) (node (lf 1414164371881811994) (lf 792718206208000012) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 6241755165) (lf 999907981276201030) (lf 6241755165) (lf 6241755165)) (lf 3490135)) (node (node (lf 1140957193) (lf 9150593979034708475980) (lf 1140957193) (lf 1140957193)) (node (lf 98530627489893313900199942) (lf 7674593213570546450452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 130307497435301) (lf 85765799510027)) (node (node (lf 88521223348365) (lf 101164465094664) (lf 88521223348365) (lf 88521223348365)) (node (lf 121509793849541) (lf 7969930271034297679894) (lf 121509793849541) (lf 121509793849541)) (lf 1666396741098553426) (lf 126452897726550)) (node (node (lf 90068884478223274941366282) (lf 122057602613256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400518164) (lf 828755801064947750) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3277079) (lf 1026915279751790636))) (node (node (node (lf 73735) (lf 112157300195386) (lf 73735) (lf 73735)) (node (lf 1564830) (lf 7674611223571009454092) (lf 1564830) (lf 1564830)) (node (lf 6376087639) (lf 7674737351848366751806) (lf 6376087639) (lf 6376087639)) (lf 3457381)) (node (node (lf 1220629) (lf 1008922871877861460) (lf 1220629) (lf 1220629)) (node (lf 48933703852103) (lf 7969876226739257507860) (lf 48933703852103) (lf 48933703852103)) (lf 1071984270166769830) (lf 1035922479140667403)) (node (node (lf 6375596055) (lf 127553281097736) (lf 6375596055) (lf 6375596055)) (node (lf 8707854109071898083468) (lf 972878684917268506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 206716307161204) (lf 136347495776267)) (node (node (lf 130304007577771) (lf 891820483057057800) (lf 130304007577771) (lf 130304007577771)) (node (lf 1777753) (lf 7674728331454972461094) (lf 1777753) (lf 1777753)) (lf 3309867) (lf 954857686116761644))) (node (node (node (lf 1400971) (lf 125351439925306) (lf 1400971) (lf 1400971)) (node (lf 111063963566275) (lf 8191246158425383026700) (lf 111063963566275) (lf 111063963566275)) (node (lf 12986944727638820388896) (lf 1044953873959813188) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3539313)) (node (node (lf 1543675913) (lf 136347495776342) (lf 1543675913) (lf 1543675913)) (node (lf 972891882211819716) (lf 1044923084546768918) (lf 972891882211819716) (lf 972891882211819716)) (lf 7315742821) (lf 112159514787898)) (node (node (lf 270353) (lf 891797393312530440) (lf 270353) (lf 270353)) (node (lf 14966972619) (lf 999900283084193824) (lf 14966972619) (lf 14966972619)) (lf 2105581) (lf 85769020981276)) (node (node (lf 4228243495) (lf 1071971067906097160) (lf 4228243495) (lf 4228243495)) (node (lf 6510288969) (lf 122058140155998) (lf 6510288969) (lf 6510288969)) (lf 3440961) (lf 5771837494))) (node (node (node (lf 1187979) (lf 8486511190180933402696) (lf 1187979) (lf 1187979)) (node (lf 125908377182403) (lf 7969669061156398088212) (lf 125908377182403) (lf 125908377182403)) (lf 8302034753247350751392) (lf 3441021)) (node (node (lf 120407194837147) (lf 1117019159479009382) (lf 120407194837147) (lf 120407194837147)) (node (lf 981897982089117834) (lf 999900282413105174) (lf 981897982089117834) (lf 981897982089117834)) (lf 909391) (lf 1117002667811340360)) (node (node (lf 15369281669) (lf 96768163627016) (lf 15369281669) (lf 15369281669)) (node (lf 941365585509941392) (lf 891809494249029668) (lf 941365585509941392) (lf 941365585509941392)) (lf 3482023) (lf 981870486714236956)) (node (node (lf 97318457409680) (lf 7305577262904345001996) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245001371) (lf 127557308907600) (lf 122610245001371) (lf 122610245001371)) (lf 3391821) (lf 1035940071326974006)))) (node (node (node (node (lf 4630618117) (lf 1035953265466703926) (lf 4630618117) (lf 4630618117)) (node (lf 4094124077) (lf 8191048000041778364428) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 972891881070067792) (lf 14832853149) (lf 14832853149)) (lf 3473755)) (node (node (lf 5435957257) (lf 981901273039814740) (lf 5435957257) (lf 5435957257)) (node (lf 113812943986883) (lf 972874286468104212) (lf 113812943986883) (lf 113812943986883)) (lf 129757741613220) (lf 1035913683047514123)) (node (node (lf 990879889489084564) (lf 127552744161288) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 130305886871693) (lf 1044957169407737878) (lf 130305886871693) (lf 130305886871693)) (lf 991351) (lf 136347495612427)) (node (node (lf 95669055742090) (lf 107764488110088) (lf 95669055742090) (lf 95669055742090)) (node (lf 121510330671253) (lf 127555161341990) (lf 121510330671253) (lf 121510330671253)) (lf 3522841) (lf 1008900880973905964))) (node (node (node (lf 1237127) (lf 1035944469373550650) (lf 1237127) (lf 1237127)) (node (lf 175926021685280) (lf 882802293383659532) (lf 175926021685280) (lf 175926021685280)) (node (lf 123160269373598) (lf 8191327250706466537534) (lf 123160269373598) (lf 123160269373598)) (lf 3359083)) (node (node (lf 14295474325) (lf 1035944469642133588) (lf 14295474325) (lf 14295474325)) (node (lf 44535120437257) (lf 7674755343157132083220) (lf 44535120437257) (lf 44535120437257)) (lf 136904835915977) (lf 9328607286)) (node (node (lf 12819112095) (lf 101165136265224) (lf 12819112095) (lf 12819112095)) (node (lf 6376005711) (lf 828753601639006240) (lf 6376005711) (lf 6376005711)) (lf 141303956185273) (lf 8264916049926136627228)) (node (node (lf 130304007577765) (lf 127556502716424) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973401685) (lf 1044953871946547238) (lf 5973401685) (lf 5973401685)) (lf 3506477) (lf 8265123224305089069100))) (node (node (node (lf 80999653353768227677749252) (lf 954873077937373256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 46734412161093) (lf 1044946173620207628) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490649) (lf 8781587036667273412678) (lf 141302345490649) (lf 141302345490649)) (lf 3375481)) (node (node (lf 5972877321) (lf 9150593986731289870426) (lf 5972877321) (lf 5972877321)) (node (lf 1663051) (lf 101166882144278) (lf 1663051) (lf 1663051)) (lf 893005) (lf 7114014731)) (node (node (lf 88521290514576) (lf 101165807435784) (lf 88521290514576) (lf 88521290514576)) (node (lf 16040845519) (lf 8191210140623480274976) (lf 16040845519) (lf 16040845519)) (lf 7986864191) (lf 8043681221830785957916)) (node (node (lf 12819243183) (lf 127558247759880) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930389) (lf 127556100948030) (lf 136904298930389) (lf 136904298930389)) (lf 3547567) (lf 126450682773558))) (node (node (node (lf 1695889) (lf 1117002666804592712) (lf 1695889) (lf 1695889)) (node (lf 117111478853765) (lf 792721505279803412) (lf 117111478853765) (lf 117111478853765)) (lf 9445746396616225063072) (lf 3359103)) (node (node (lf 119857371897994) (lf 96767761621024) (lf 119857371897994) (lf 119857371897994)) (node (lf 42336231399437) (lf 7969849206241004863510) (lf 42336231399437) (lf 42336231399437)) (lf 16040706222) (lf 1035940071326973963)) (node (node (lf 3691372583) (lf 936839987327189000) (lf 3691372583) (lf 3691372583)) (node (lf 5839167571) (lf 855785095276511268) (lf 5839167571) (lf 5839167571)) (lf 3195149) (lf 8486484144393913319452)) (node (node (lf 1515669) (lf 8191020978444014092300) (lf 1515669) (lf 1515669)) (node (lf 120960977551514) (lf 882809992917844030) (lf 120960977551514) (lf 120960977551514)) (lf 3178833) (lf 1026937269984591926)))) (node (node (node (node (lf 10000375941) (lf 109956934729786) (lf 10000375941) (lf 10000375941)) (node (lf 4094009373) (lf 7969714092754625363980) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 999917876880851032) (lf 14832804045) (lf 14832804045)) (lf 3277151)) (node (node (lf 14026940557) (lf 116555346788436) (lf 14026940557) (lf 14026940557)) (node (lf 8486430125394151096454) (lf 936849887495585812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 61029808136231) (lf 94567060127788)) (node (node (lf 1302559) (lf 747678904554258440) (lf 1302559) (lf 1302559)) (node (lf 130306155323533) (lf 7305676349792728727578) (lf 130306155323533) (lf 130306155323533)) (lf 974951) (lf 1035951068658057312)) (node (node (lf 24741897609229) (lf 122058139484168) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960574849172) (lf 891813892429758502) (lf 120960574849172) (lf 120960574849172)) (lf 3391773) (lf 8486403088396713525292))) (node (node (node (lf 598025) (lf 126450683002938) (lf 598025) (lf 598025)) (node (lf 4765294659) (lf 972878683977744396) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051153) (lf 7969885260326791331908) (lf 53332690051153) (lf 53332690051153)) (lf 3506539)) (node (node (lf 5838659603) (lf 1035947767908483158) (lf 5838659603) (lf 5838659603)) (node (lf 114912455614661) (lf 6125039690877872898070) (lf 114912455614661) (lf 114912455614661)) (lf 136355080077512) (lf 116553870131211)) (node (node (lf 14966579355) (lf 936831191234035720) (lf 14966579355) (lf 14966579355)) (node (lf 6375989319) (lf 891809493980594208) (lf 6375989319) (lf 6375989319)) (lf 140754200363192) (lf 918820090991263772)) (node (node (lf 1062946280693907620) (lf 999907975236206600) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973401673) (lf 855785095679164458) (lf 5973401673) (lf 5973401673)) (lf 3424567) (lf 8412724198492798189612))) (node (node (node (lf 112710479093893) (lf 981894675970048072) (lf 112710479093893) (lf 112710479093893)) (node (lf 55531042021381) (lf 8781650055176219508748) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890961617) (lf 7969930299621600002122) (lf 123709890961617) (lf 123709890961617)) (lf 3473785)) (node (node (lf 5972959241) (lf 1035947768177016922) (lf 5972959241) (lf 5972959241)) (node (lf 99740291233317385788735498) (lf 999895884366594070) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7315497005) (lf 136348770959418)) (node (node (lf 123156108116112) (lf 936836688792256520) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436448841) (lf 7969876233336327274528) (lf 5436448841) (lf 5436448841)) (lf 210014640521278) (lf 8265060165114212745244)) (node (node (lf 16040452267) (lf 5903624713299868942348) (lf 16040452267) (lf 16040452267)) (node (lf 136354006204616) (lf 972885283463430212) (lf 136354006204616) (lf 136354006204616)) (lf 3260743) (lf 1008916274136809526))) (node (node (node (lf 1302663) (lf 9150539935839179931724) (lf 1302663) (lf 1302663)) (node (lf 125908377182341) (lf 7969714097152671875092) (lf 125908377182341) (lf 125908377182341)) (lf 7181492323) (lf 3473791)) (node (node (lf 15944730714125) (lf 118759604789336) (lf 15944730714125) (lf 15944730714125)) (node (lf 100344827885064449117683724) (lf 7453367393773962166294) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 24696963180) (lf 116554004594699)) (node (node (lf 15436406918) (lf 909820588183601160) (lf 15436406918) (lf 15436406918)) (node (lf 5839151171) (lf 1071957877390688292) (lf 5839151171) (lf 5839151171)) (lf 3162383) (lf 1008892085552283676)) (node (node (lf 34638307581975) (lf 6124994649384040972300) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869909) (lf 972881985465417790) (lf 6241869909) (lf 6241869909)) (lf 3375445) (lf 123151745466422))))))
set_option maxRecDepth 524288 in
private def p19328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x350609b815c9a7f051421c4d3d87ca10ea69dc04b023534e621085549963011c0e58cb09a6f075c69ac0a503e134ce1a982a49a630b0c14f445d88ba0572697cc930469343601b8d0c9a5b02140ab4d2b83ae31ea694c08518f5349e20f85549a4b075c0f84d23847e0a3a690c40b0a99347e1a982a29a330be402c4d03891a14ec25f41bb8376155267dc53b07c133ce12482a49977118c0ae4c8789aa17ba33cc24905860a1a33ac48d050d19ce04f831d00cd19c62d7818e8cdb1534335c5d5046d199e01081bb0646019a332c53b097919760878d188cab0cec681464d812e33ea321c1cf19e518f601a8cba8c6b108c64345df8576177a075c04501d5016e021805a831f011c0c740ed808a03b2148c0350521015e021805685bb012416e428f806a0a3a14ac03505290a4e01a829282f700cc0bd40c58062031216dc04905b501660218058871714541c5438f8a2a0e3a1c6c51507190e2628a83888323011c0c842df80920b7a297c5110a5d14ce2888532870f14541c344878a26121a241c5130905121628984848c5b197431a460d8cba18322dfc65d0b7d16a632e85a88b2719742c946278cba18b22f7c66d0cd5175e33685ee8b6719b42d9459f8cda167a2b3c6550acd15fe332857e8bab175c2ea45c78bae171a2dcc5d70b7116ae2eb85aa8b4b175c2d245978bae165a312c6270c49186631386188c0f189c30345f58c4e17d22f2c6270bc9168e31385a28c6f193431e45f38c9a17ca2f1c64d0bc518be326862e8a1f19e428745fd8cf218da2e4c5c90bf9187e321861e8acb199c2b2454d8cea1532337c6730a9919ae335854c8cd319a42a646518ce215322b4c66f0a99143e328850e800b15a400245678ace00122b2c5650009332e01c8cca832b013c0ca42e780a20b9a035c04b00d5019e025806682fb00e40be42e980a20ba2176c05105d905fe01c817e830300e40c0419b809e066a0c9c04f032506660278198853f00ec14f406580960192031c04b00c501a6025806881e7013407940f1809a03c207ac04d01e90a8601d82a0854700ec1514c83849a320a68ec4e10aa9346e09a80ca819300dc06445b58c9a16d268cc09b02ad345e272832488c3118468ac4690aa90a9601d82a49a2704e421d4d1181460dba687c4290f6117ae2e485ea9a1b04d40454d0b80e601dc21d4197809e065a27dc1df09f516161a984b080db1614036473b844e1cea684c1d903e1341e03b8d05811207c21a5c34b19b1340e01780490ad633ba460c8d5085223022f3c6670bcd340602781d301150bae02882ea99ff01dc0ae42ef80a20bba67ec03903aa022a67dc2b706cd33ce094804519e533e603b808903d933de33d855a99eb0d2421d4cf3815607fc2c64cf180ee07c2677c333005e090c158829083cb07941184ced86a213da675c1df09ed16262c4806c99d30e541f14ce780e6339604281e899c709b424b457f8afe01b2329c66d0ca6143a670c2270f9d337e043808509ed337624d84fa894b021c04284a509f5336e039808503e132be0ce81e88c4300140368caf0ac916be31085ae818f00dc0a180c68bb319542ec45e18b92178266cc1d909ed16062c0806c9963082c0368cb101d533262888cc899af086c11d4cd5842a089411a4cd38cf6170e33685c299a307ec0e14ccf83aa07c2666c65b0b9d332e0ea817c9993145c2974c9d8cf6184e33686128b83170433c8c9c8cb7197432d45878b0e01b2307c60f0c4e1a02300c66d0c01326e11a8c9b0b81331e29084290abd3316114820e9957026c6554cc38696022a660c13d046116b60c7806d195e16b265fc087197b02241184cbb82c6127c0bd45a78caa169a65cc141019700dc065458d806201b42c680c4996f19e42e045778cce15da638c55f0cef153463886768c5331a43144cb58cce16b22b5c5e100da15ac2c445838b0601b22eec6550bb932ce1a2808a8b1b163432a85829957012c0878caa8b37190c2cd45998cce1662635c07318d532c62cc8caf8cce1602656c1d7046132060288c808c7319b431c4cab803e018a654c67f0c9713fc2b7c56f0c9531ae03a8230845f145c2ae8c6b0a5903de02680f6845b08bc042822c994f09c4652c41f0731328e1ec8ca1896e14f264fc4090296113264ec5cb046d15ce32b85730cee145c2af4c9b8ae6172a64cc5cb0ae619dc64bc5230abd325611b82071927172c2ddc6790b753246300866d0c45323e1b1844a8c07030c10345958cba180a2b8c5710b29184633c86108adb15b42df82068c1719e4305419583b60652646c3d70ac214f21bac55b09fa19dc33c864486d70dac03b83749917148c1138204991314541d98377070d321e20d815a88d709342354c8580a20d3412682ee8bbf0abc4e0429d80760a722c7c5df0c86163a641c03b069a0a72640c34f05dd31fe20d832a82bf106c197415b82be01cc0ad454587b6151263ec4e50aa931ee05081f098f3076427c446b80a20d34173446388d6118c2aa443788b6114c2aa42bf868e00ec15f8249053d10d621b8087086931de2a682350cd619b42e64c7582de0032639c4230aa931c633c8668832f077c0cb462b8cda18aa637c54d0b6a19343384c6d89ca106c2aa4c6b8cae31a633c86768a63144428e853098cf13642814c6584460854106418582f20612296c5110a59) (ReplayFast.packedGroup 6 0x86c3578513099606b41898d5b0dee0d742dc82ff0a990d7635784cb1b110c4e28984cb0c8218dc2dc8d8d0ca10bfe2058d82835b0ef439681ad0a8e0bfc39084050e06365c1ec86eb0e220d8c290842906ea13ac39542ff835a151c20b83bd0e5a158417e85550e06102c37b84e51ab61abc32085b91b1906b620b8045008e0bfc2aa81ad023a051c36a8215044a170410842ff89960c4c17f87211ac2356439486f70a26367a17fc31309960ef439680490086011c3958d7f0c6e0bf438185151b3e194437b821b06061abc12e84e30e510bf61eb8d96835b0ef43968049008e158439081ad0d5e018437b84d707a10a0610a8d7a835b0ef439685610e42010c02384d9043606942d885b70b7218442fa854d0a2614543948d7d0e05069e1de872d0dd606b405782810ac21c840d38703080a0f0c17e86230c020e241bb871085fb0ef439682810ac21c840d38703080a1bac1e183631ae2112a14fc24d053d069e1408551034e0e62140c1ad015e1bac022804900860a0439082ff07f60bf4381841f0842104c37b86970e320d741f586170c3617cc2d283010a92041a17fc1a70c0a0a0439082ff0d5e069c37583c30aaa139427186f706d61ca412c835f188d0bfe0d382ff0c0b0e6438142ff84360a04390851509b2101432886371b210a0614086af04361812140c6eb05020bfc39484e30aa90bfe37582810092010c2aa84cb09ca1bdc395825905fd18160248043008e13640d285b10bfa364a140c41905fa1c0a0d3c2510502069c381827b0e521cac267847b1aa60a2e24186270c75069e14081a70d5e139412881ad015e1bac024804705161c8420283c3071e18142f8c6371b250a2e17e8d9a834f06b414081a70e06136410d828a898f0c442aa428b84a21bac1e586eb035a02bc17e84c70e4214546ce828a898f145420283c30517368c1c741a784f60a2c39484dd034e16c42fe8d84834f13740218047034d0a060d686f70502131c2078d7485ff0d7c6a98d7905fd131e128804300921bdc26b8303062717b42fe8c8e8517087c6ba42818dee0944375804900861c0c20585f109ae0c0a0d8c28100120a2a0d6c1ad0dd636643818c890e420f0c02181b106260d8c52d830706d506c60d686eb1b321c0c6448721078601246d386f706ba0dac62f41ad8dd636643818c890e42131c1e182fd0092011c52482570dee06c45e18d49035a2faa0d8c6eb1b321c0c17e8c890e420f0c20284c71492096c3948d6106c6095c37b804303620cbc1a28373014604746bb8a1e83630c341de872d008e2f140d88555093214dc0fe4a498dd636643818c890e420f0c0248043188a29241b18c47061a0daa6d5c6511b5315bc28144c78dd636643818c890e421abc2028515098d369e024804314a60c741b18c5e9b4b027c033431380460c4c1258282898f0124023872b043613ac2634c898dd6366438182fd077a1cb42b08c890aa9368e303866e99131bac6cc870305fa01246ce85150086132c6cf86f704ae0c0c2f8c5f10b2a32243884da1868a34426cfc4cb09ca356c3578637043619426cec54708161bdc6cd8d5b09c21cac31d872908f6189c12d84829b370ef43968d5f8ac21552647c049008e364a17ec3fb05fa1c846ae841b0822107430a86f70e321a5c2ca825706f202c41c642fd87f6011402480430786323c1f68d5f0e321a5c20a86f706ba095c17e85f10b2a02c41c74c8f87f6012402186170be6323c38c84150dee0d7412b82fc991f184c31183c307f6109c6474d99808a01240218d970e320e6c1fd841f08321bdc390835d07d6185c2f98d669b2f104c1cd43bd877a196466443bd877a1ca431c872b099e354a6cac6010c56120c2868386877b012402383bd0cb218e46c9c72b1aff13346bf4d919b0215526c6c5470a9636260218047034936060248047099636026aac045008635526bec0450092010c6be83eb0e32104c1cf825104ea09ec37586f706ba0bf26bec3fb080e1bdc13d839e898f134c33485fd098d358602480470996138437b83d18e5635646bc8d7e877b0ef4390851707a214b21decd7d077a36346b08d891b1f09d41d04d618a2e35826c6c4191b131c0c1e68532877b145c375852d077a1c426becd7d0a96362432c85c3042536262998d89079a1c0a6c4c517016e14bc34b8d890cb1362e13d84969b1335f42a58043015e01142cf8149020536166a9872a9afb35f46c28d87842a1b526c2c5110cd232dc1094d83816e1c0a6c0c72b1aff13ac2634d7d899a1caa6bdc2250421084e022804704261b526bcc5fd0bd935de0a586969aeb02dc34b43eb884e0faa6b9c595071135c621487109adf07741184d6d8cb214b26b5c151089d35a61b08d6789ae0c026abc4091aad35962fe866887db0ffc1f64d63999a08da0a9c15502a6022a6b0c3af0a593576022804907f6104420c8d5c9abf01140248421082e357638c83ed0e05356e270872b1aa61ca26acc049008635626a9c049008e354a0d3c167034d35661b083009aaf0114021821d1aab05340824d5388f613221f6c37907d9354620a83f685830924160829c9a9f008c03245778aee176a6a6c41d0239352e5ef8be305722f6a5efc2ad05662f7a6a4c4e5065911d603b807509ed11be23a855108dd351e099810901e13516049801705f2016a6a1c4650aa9)) (q (ReplayFast.packedGroup 6 0xb4412886c30d7a0ddc1c586238c02188c202844c8bff258c29480cf01a62afc49983af15be0d6401d86e50e120f6416886fd04a210142268c91071d14a64b18abf00fe01c40ae8933075e2b7c1ac803b1b1e2b346be80d907b20b446b982511af614a41bb85ff07152b36041807f006e2b326c7c07f00e2057404180371b022b3621c8acc92c7258c01b807f010610e44a1496392c6030c3848d8f1b59258e03f807102ba020c6c0843912c52afe03f8adf010610e455f4d93806e2512243c4dd090d317615b8afc96cf00ec5b382b1056e2aa25b3c03b12520aa44934b13806e364a55fc03b18ba254e15889d69267363c03f807102ba254c49980371626034c5b349539266363c4e8438786ee0e1a499c93301be035c03f807102ba020401b81f1158124ce4998adf06b201fc038803b006e05744a9893d12620abc2248d7d1b5e12dc169495380fe01c40ae808101aa07c44aa493380fe01c401c803702ba2afc49980d512a52afe01c803701ae037c55f4b93807600e45c94db3807600e415782bb12e936c66d883b107861b926d8c6e707661c226d3c18313192b7e6c78ade94cb24d40688920923f00e401b891f12660374532491f8072035c068891e962f2c5c38483cf0dc92c5e1dd83bf0dcd2b7e58b8adf18c202045f8cd3517e12b7e01b8da7162200dc0408d3515bd36be36181790e3d369e01d8da7074e314c01d808117cb34d45f24da78e12369c6d6c07f00e205440ae89629b4f1c246d3807f00e200dc0a8815d1599369e58b870900fe01c40ae815101ae2d9a6d1c0370076020c038837318c22c4462982b31b3f0e9c3724d9d8e1e05e43604d9b933a035449b4b179b1e2c5a6c9ca791b26248c01b8d99819a24da6c9c03712ae29e653c80d301b229a253cca79019e2b0a6c7c08300fe10e26c6c0cf15d52dae0698b4e962f363c6c68d8f010601c429d8d91162e0dcc4e54b17962e034c5b54b17806e2c5a6c8c07f00e205726c7c07f010610e46c78037162e01fc04184391b1e275c03f807101a605745b54d8f8a760b3460c4d8d9ab230626c4cc0f093e309a6c3c227192e361611a8d838baa1a0a6c0c1510d8535f60a886e69af705443844d77810201c40f84d75835607a26b9c1510e0135c601d803715d226640698b4896db060c5b64d6189c605ac24b4d5d807626640c18b789ab700ec5e44d59810601c41b94d5588420e622f4c5d90bd133fe0438cfe85cf092c1734d53839205ea144c027050a0a241ca82d28b2b16542e74d3187b2329a64ec47b0905325620e8472991f135420283c31913096c6ca42ff880a0bfa62fc6470a050a2e26a84eb08f60a2c2614c4589ca01840e04beb84d209e40064bc5815e07f2313c6270c9117fe2ff860b0759296e20680b10e31292625a8490890f059c2434a09949228241798a0294930bd417b8b00943f0fac2264a0586d211da396cc690ab91cae30383868e53108c19546d58096013c27186d487eb012c0268421016e046a03ec07d00f20144026843907e91c86028804d08260fda301c5290c051c661bb83b707111c4623d84848e0718dc2e2464b8c96194237bc6510c5e120a375c1c100f601bc0f846d582d6070a280c56f0a0115b62b6867c8d8f085428e822319291abe03c80ca8ad335cc2b446979b460e1a337c1db030118fe0ea81808c77008c033461b887201cc1b84619849234c230bc49f0525185622184491395184e09e80f08c23147c2ae44c78836131a306c0a10272022a302c34706dd17d60e981ab032517c626a835c8bd70bd417989ec8b83086c63b45b989fe16de2b7865e889727d406b89da87d332741f440058bd600121f6c49f140903ae09380ab01d50fae312866e83bb013c0ee808a87a304ec065429f869a0a7a0f9c1b9013a019a0f5c1f300ea07aa1dec42300c204721bac4ed09fd0d7623c848486070ddc1d8838885ff0ddc17f4301889a189434042ff8762331c1c485950cf906b620c8398820f06b434b821d020d069e275855c820f323c31f83bd191e18fc17f81a70c8216940228043035a1a5c1808107015e18642fa863706ea1c846ae83030ca2145438141a78602168c02181ad0d2e011408281470c320ef40d383750e42357423b836906b90ef618085a3008606b434b8045020a041c1de814b0e410dd62d18374877b06b434b83bd0e5a0f5c058870286eb0c040d68d550d2d0d7626b86f6862709c41d04301835a1a5c1de872d081a103c20487030dee1c841eb8ca7034d06b61ae872906261c8420e8301035a1c640228049008e13543958d7f08f618ec31f86270c32120c1f682510c090d761898721077a1cb42b08301034e12e429e4313835a1c640228049008e0ff41f585f10c2d0c0e0d3804900860e846c7825104e21ca437b84db06050c060d68719075e0ef4396804500920c0439083d70e221c0c2908377085e0fb430a860d075a030c3634301875e011402483fd084e0fac309862302a21132109c215042506b66c38417035a155417fc6d5077a1cb42b08721008a011c109c2250422170c2e68151046d06b60218047099606b439484e31b021abc32085b9043606920d6c4cb082e012402381ad09ca1cac37b8d7f0c8218fc2e385f505fe152c10942ff877a1cb402480431ab20c04181872106be094412e86eb0e060f6c1cc41ad8d5e) (q (ReplayFast.packedGroup 6 0xac4159845508b635dc5f6445597e23182090c0010076048422a849d9aee261a22ac45508af35dc4c64455855e35dc4c544518016001c38043e18016001c1cb83ab88360a0a122c03b13322674157899a82f703544ab4121854e020c038836f02020004090817b08b6114c0408071048a155427281ed1319091622d8453048a10dc01d808100e213940f68986848b020403882ab0aaa13940f6898482f70c6c0808001086e0486040803b13a226fc15789cb1a6a263a05fc00b000e0c641cb8282815b155400ec31b06dd000608082a7048a000422a845f08ca267c4eb853b131e251c2aa4005872a0072000c245000235dc4c74001848e04041228001054e11642288457000a0aa40058007017e02b448d8996817f00e40058007123625ca00ec01d159102b6056855500e2001c00e89b70a7612fc27084e30916019c4b48015122102b601b8555003a26dc49d895b0242026429d805b866a00b4056897d008e07242bf8575097e020c038800b000e1384271848b00ce0ba44b489111362067c17a805a815b02040c984e3097d00761ca8afc800b040422b84510aaa09144cd89cd0a760a9c1f08001048a091c4cd89cd02f60e544d98037127e00e44bb808300e2002c00380ad07ca02dc0fd806512da245400e8161000a0ba44e24005808608fc016833b05ee1bc416d80bf00090dfe4e282f7122905ee29d82a707bd0006122803b13760004122803b137e02b6041807f08750006122803b1332270429d8101137e11644ae8099006e24f4090803912ea23c4016890906fe1c5428b8cc90cb2195c634855f0ab6073c0ff83390b1a160c00080ad0b4e194c24e817a86ff091401d8247133204044df845912ba270429d82a707be0dfc0a480b70d350dfe122803b075e091c4cc8101137e11644ae89c10a760a9c1ef8395135e146c296865718d2182c1d5837f007600e44ba856703a2156a2b3c03b006e24f405f8247007626fc48480990ab60ce42b349098076012402289b907de253a2b3c03b006e24f4090803912ea2664016858303f625ac00e81610acd09160808247048a0ab415b8251007600dc484845508ce2c2c0698b62921300ec01c890917622c160fd818317092c06153803b00720ac46088b9f0cea3572122c247048a040257ec00b000e0a1c270828292370e54380c2870506138456446c386de0f8627084be848b0a9c01d80370016001c1228395050e0a0c05d84e118e611a4232845707c2034c58582b116210f865b282b116c5091601d8037048a0ac46208afd08b21b0a122c24518922c0422c80d316b9091622a8467160a034c5b04101820209121e4c2a707c109161e482a7010601fc12282b10872368a122c08300fe091421c89d0879300fc12383c912360304380803b1382258e15384be8e0300ec15389991382020c038837313760d7c37a84e103f6258a1e4c91b048e00ec5c4835907920e545c18245170d0f261ac80c10e4e00ec38083c9175e2e1c5c14baf854e33a25c4c24701822b7c5c44245923603041224b89854e00ec01c8c0b176226ec6748b5a970f26f46068b5b83f6060c5ad4b83807600e45d98db317612d6e5c382bb17092a1662a82bb18b5143e24681831509091e01f8200848b0f4c3934201810201c40f889208007127c0e885830bba0a540018247048a1634100852d0a1e195a55fc92d055e24aa48dc43d06c6246c55f892b15bf0a9c6ac4abf887a2b7c1b1891b157e0a9c041807106e607ec4b64ae788f6133c2424adf810601c4153891b06c60dcc4cd4abf92360a9c041807106e62afa566c41f1593001c63980ba957f0d8c55f83cf13912afe1b18165054e030467489cd1316251c4b1c497097d251e0408071097e138c0f6491b86c60a9c4a3896312362afc15680c119d2020c038803906e6060c5d74abf810601c401d803906e6060c5d8491b928e0a9c48d8363157e0ab40fd808300e200ec1b98b84957f251c4b182a7018233a41b18abf128e07ec48d4abf810601c41b98b82950f11e4241496392c60acc4a3891b06c60a9c041807100720dcc53ecbb503f6060c5c44963879e0d8c153808300e200ec1b98c50928f0d8c153808300e2251c1b98aba928f0d8c153808300e200ec4a383731561251e1b182a701820ab46ac8aad097e00e4547848d03062a1a48dc363054e020c038891b06e62a7a48dc363128e0d8c153808300e2246c01d8363054e020c03882b306e6302a4a3c2a7018200ec1f183951ab22422499cae701a62d1a48dc373182d242660582ad180d19d600580070ce91b0e0698b5a8d0b12242aa45ff807600dc56480cf14f9040615381008ad71394030832e820303041f040ff80fe31cc07940fb81f6247448280fd123503ee07d890901fe251a07dc10101f6241a294c07f00e2057458940c195be24cc294853b01820204038856b03e2356a2b5c08100e20ac40f88980818301fc038815d126614a429d8081018212dc0f8856b1b022cea2b5c07f00e2057401c80370ad635ec0a880c31b5e2b522b5c039006e2cdc56180c31b39030603f807102ba24cc294853b15be00ec01c8037005a1a146be86b916922cdc4ab8ac3066a07fc04b80c101862d140f28b5303a215ac30b452992662afc29485ff01861b0c1ec86b88d8714a42ff80c312c6033c0698933075e2b7c1ac803b07ba) (ReplayFast.packedGroup 6 0xfc00280bf007626644cb89570552119c4cd4003872600fc00280bf00020a9c01d8125000626644cb833f055208fc4cd845f040203f40f7890e81fb15f40418071005a010c04880170b12073c1b7899505e2016407c80fd0c262532100c03b133200dc49b83a9067e020c04085e1052a126c24f84f91345000e01f8003007612720f7c465045e1552001c2a7017e00fc002814f0002000c21281470a9e11cc1178125006e07bc4a2891701220802117c08300e20c7c1b741ef817e07bc1eb8001084a051c002803f029e000c15380fe83df02fc01f8001054e00dc0f783a907be14ec4a241ef854e02fc002803f04ae0f7a0a7c00708be106420e80bb029d000e00080bf000a00fc2aa846503de0ea400141ef806e24ec154893e8007001401f80bf00020e4c2aa8465029e14e419f8125075e1c5428b852d0cbe15bc22a800302bd053e5b3892a8007144434383af010201c40168149029e1a4c001856b021a08bc0f7864312951156288868700020cfc09280bf075e00b4378835f09ae13f40a7800281ff153c2a980ff08e5080602180bf000a00fc00083a904ae0cfc1c983af054e00b4479892f136e080415489cd08ca15542658715000614cc2db84fc84af001c29d856107ae24bc4db86fd0176096c12b841d0e1634743784451839225ea1b6c2a7006e24ec154893f06da25121c9c03f000a02fc153803b007225d44b88973055225dc4bc836d88be119429d80ff0aa908060038393017610741f140ff810601c4361403d8a760f22002c0bf054e020c03880370016001c228800505060e5401e80ff056229c455d836d08ce034c54040ff854e002c0038283072a24ba01ec0bf01fe14ec153800b000e001414183950002114419f83af010601c401c8037005a0804158836f14da2a3c47a812f07521bc434387150a6600f426b865f00061402100c0bf054e001c005800505060e542288001006e24641d486f1054e020c038836f06be24aa002c0ff017e0a9c0058007000a0802122c56f0baa13fc2a4823484030a9c05f820108aa106c22d82451575116e0008451017e03fc100845508b60ea412883af0a76143c15e85e30cbe14cc38a450f817e03fc29d8d77054e12fc24680391512060c541445b88360a9c01b824514d9115610082a71ab235dc54a420188a20ac4100445181fe02fc228803b12522ad429d8039151a0a9c28784be88a303fc05f82a70016001c002c3950506001429c83de86330634632424789da089c30841018aaa14e41f140ff82020a9c07f80bf010601c41b98245803a350a0bdc4671ab1040605f803b02020e544918a9d05622a7a080c2a7007204044cd8ba3183619d40c18b7a8203000408082a701fe02fc21282b11342248c122817b08e614d41ef417b95fa05ec2aa41018076040460542458016001c141800508d205ee29a83e2820300ec580899881ff0a9c05f803b0aa20e4408080ff08a22a72080c3910aa2114449140ff8aa60a9c0058007017e0e441418551082a03fc1878319000200dc1588aeb18262cb41d483e70e0d02fe05f82a70016001c080841b083a1064141817b017609120bdc007017600ec0bd892905722aa20bdc2b30556249a080c101017e0a9c041807106da0c640bd8b17048b00ec4968ab3055a2aba0bdc0bf0aa60a9c080808300e20db42a88acc820302fc000803b048a116c0bd8455048e04045ad8b82848f05ec22a82a7048e36c415982af07460aac37e83971365091e01c8247056229f222ac07f00e204440ac417b800e107420c80ba817f00046bb817b048a02fc4c6860b08aa109415383a30b1a2c5a305c03b084a00dc4dd89bd127a270422083a50e121636236853707a61c5205fc03b017e163415d8be08b1b00ec5f1417b9aee00dc0bd861505662b746bb817b0c2a0acc5f980010c2a35dc0bd860b05662a5c1d482a7010601c41b7858d17bd18566bb803b006e2b640008d7702f6182c153808300e200ec5498d4b17c60e945f3858d06dd182e0bd8d77179a0acc6ad417b854e00ec01b860b133224dc4ce82ab132e00740bd8ade8c1735dc4c68001040235dc4c8803b130e01c4153808306de0e8c15589850b1b0d6400e81fb063a071435485550a6e1c5463385b71991159e1538b1688b700ec22d856715660aec558456785660ac455c445b80762afc494417b88c605ea122c03b048a116c15982b1182d116e60682bb1815115605689d3055e2732229cc430572316a1f0c2ad0566313a056c2b30159091e01b896113922504222812187521c22080c425007600dc4ae89bd0c2a24f41d28708815b0ac46314001854e020412381010002048422a80ad05620ab415983e10ace114c63d847688a70a9c15882ad05660f8422a8083010201c422d836e87c30f846268453188d159e09080ad0202000422a80bf054e155400e8bde817f0acc1588bec815b091c08080010242115401d80ad170602fc15d8b05181502fe01d82a70102314415b8c3f07c211dc63d8be2803b020c038801c815b04840808247000202b42298455054e020c040807100760dbc05f8d4b08b731f40f640bf80e20a9c041836f0202091c0008121015a114c22a831b0aa902b622a82a7010601c401d8c5905720aec6208c53017e02b222ac081007611542b3845b17c9159e01d8d7717c20aec5f144558102)))) (q (q (ReplayFast.packedGroup 6 0x1a0a329c2270fe518f61bc83771179189e21488bc8c370004377461783a6066a30ac08503350bbe100823a8017002c177461386b20f22308c523044e1572177c08305dd181e303863083bf077c0cd460b84e62922302c0a306e517fe25984a88bc711e426a86f68bc312cc24845df8c7216de32384fc8b1b14ec4ab458989da22da2b9cbcb167611145e7456b884e10a444b4567885e231a2b2c08502b915162b9852c8a6312c425584b7053914a61b483db08d914461468ab28a1f12dc255450184e6125a27acd7f09d618dc33f855c89e7358c29844c784fa05b424b445f8a46089c22f449d89da1842239c4d50a9911960e981f083b7076c0cd44618a3e117e0bc800488b7334c2ae445589aa23b2229c129196111461a4861a886f025c32a410186b204021f0c3e108a50fae1a0861687c7024c68c43df814a18121e9c1cd0c790076199801c81e704fc07943c9884615aa1d5c227192d0c0e2028302872715842a2436d862e06cc1b68067072300240c9808905d10db603a819286bb2dc40c18988867f0d4c160430f87b60f5c374825d0dc50b6e1ea81ac852b16cc0d242858c8e13fa141c16709ba0d7212bc35109f508be0b18d5282f70ffc0bd41ef899a135c26a889082f71034205875c829f10641cd4101856208ba056c4ed09d621d2053c0a7139a177c4e940a7815a2a1202dc62709fd007612082f305b5005609a865c80270504119400789e6022427a400589da157433e85bf0409000e26d84828003020c0388037054e0014001800700260acc1588b0f06e6001c0018005000200dc00982b3002a006606c8aca802b0a9c00982b3006e0ac458782ad160600742314013806e0a9c4a082af055624fc49d801d0ace005421b89430746004c6af8714802700dc1e98940800f004c01b8003000a0a9c00c82b11ab2001a029c4230239006600180371aee24d2009c003000a0004153801300320ab422f846508ce00dc2aa801d01b22b1a00cc01300060064002803d054e00741b640138032000c0098d93005b14ec10440138006001401b82b1000f35dc56d40038002033c002800704ae000400c80cd002602bc00182a707be10641cf401b82160192009c3c900070a9c29d80130005001e00080cd04ae0004003801b0002033c153825702f6001c04081ee80370a9c0418071019e257c00e803d06e5004e0bd8964800f0004066800505620a9c12b8019000e364467d8964800f004c00282b1054e095c00c8015050611a4003801b122e0c8c0a7401b8a76155424484be800f095c23482a7002a0014158800b000e0a14016801b122d00b6038800700ce138c0a7401b854e006a009c0050562095c00080a70032004c0808295061e0eac1c882a70016001c2348459005a0a1434282b1138e254c17a83a90de100b622c809300a60cd41588359010231fc27281930086020401c802d18f625bc4c7898912f61144097824300b50c3e6c88282852b095c002801902020e44187833f052a09ec2aa85391b220ac44b18964852b0c3c14a433f8106002c18882e8861f001412b82b10106002c187896507260ba2187c257000a00640808391054e0c3c23483930037002c00d430f800a0a0e15883aa8203014c15882a70016001c1418afd067e0c3c0808393075735dc4aa439388d2131a080c2a702010cfe1538afd0016001c141835900fe01c419f8c7f08460f8c0ac853b12c90cfe005800705062bf4195432187d6113a14ac35f06c61bd2079c3ef01e5016e02d858084af0004067800101a2115a100c6250ba503fe2708c728033000400c80ff019e03444ce40ff8032001401b893705662bb200cc001015e2c4c00282a7006e006449b82b102f6363200cc001015e2c4c002807f00e2033c07f80190752267c22c815c81ff00040578b13000a0a9c4cb82a902f6266a00dc0070d0a0a1200cc001019e0a9c0578b1302f6266c5e28001019e006c4878043003200e44b883af015e2c4c0a38005054e01fc038802d0016001c19a89a10126123433a828505e214a40ab845907ae03e44cf871500b204bc29985750cc615fc2ea81cf0471006e00080af16260a9c03f807101fd006600080cf015e2c4c153807f00e2004c00d8019121e265c4b380ff81fe199c2aa846902b903fe0058007064203fa05fc30706dd00f6232845f0aa900160028d771ab5001601e8005054e00ec1008295017e2f8c15d8be1003a095a05fc2a7052a001401e8201067e340c05f433f840200ec5f34295807a00140008295019e00ec01b8c5d160d0a56100803b054e05ec6a54257810601c42318372845f310c15b8c548403020463d414f88c2364201ec005000200f405785fe81ff0e4414140fd882a0caa05fc03b1726060c5b7403d800a036400040058076000401b893d007a001202dc04702c6159201ec03b0102016a00ac00b000e10641d54005819a2572000c2a7010601c40008373007e001401d80151332265c154899a802b001401f8015000200f405f401580762704001c9b705522732000c03f000a02fc000808100760e4c00180fd002a257402dcc7b130d00560a782a700fe00dc07f89271276256c09783a908ce34544d9865d04ae26dc488809300b600544b4848b097d03fe100846712ca14ec232814f054e155421280fe84030aa4040895f03df31ec4c540fd8006) (ReplayFast.packedGroup 6 0x9ec1cc460d86ae183231dcacd0646138c31d45e993222e5c0c18b7484c3090416e85e904c119de28e852e8a0f10841cf4505899a141431b84c3122e141c33b45058cfe1944282855c97670d1c1514bb198ca088c64d4baf88da028c2384b998a2a10342f74b939b36037c0698aec869f0d3c06f80d315b90d3e49a80d513190b9e1a783ef05cd2d8e124829c927f0d1449f4993827e03c2490c99316c624825c5c047008a28325c4c56108ed2e1e2598492970b250c09a811696d70d3412682a4848b13b424e867f048a1a0a59fc1d919e231e250fc24b05d11a162048a1e8b2f165c1c7461d843a1a12218c43101da166430e4aef843217ba2efc5df09852b8e2b083db0a7915b6291856d192d2b66099804d014632ca19dc4e503d50a3e19d8243051d264e06c80d314cd249e20983f28e4f14842b68cc68e47360c5ad471f95ca0ea45fc471d95de2dac4cf46e7980a127c5fc465f855a312a28cc4290d81033606780cd12c912be4b8849f133104860908083010213da090c121007200ec25780010dce12d438e84d5096e1c9c49384eb0e450486038808103e21c7c56c81210e4e1464297865f0cc615bc2ea8992824300ec01b80c109da2fa40908ae295b31c7c038808103e200e42768b98932700ec01b8993130e2b646c880d3167d264e01b849f09fe2b8c4c9854901a608ea294c41b0a512afe0308abe940b106c50249c7899e271a263c4e5098d2e0e2678c9c96fb13846c543df858a0f7a194c41307310c9e1948553064d137628984dc96f7009c05d4b719ac614ba306c1d90c192dbe26684d711292a86550899d019e2bb25b6c427192d2d9e025805106590f861f089d296cb09bc2484b6381b2033449a4b0f84fe2c3a2b2c0750ac925ce09980f6918b23144b988d694ff2e6c0c1899494f32e2c4e98183176d068e0c681a2947b29e44ab8d991245223e137839e905720ac4208401105920ae1fe8407105521fe44788b1080e21fa447c4050816223a0cfcbbd147a067c5b94a6f844e08943c341e980de01ec0f4492d814205721f1c01707c5006600c8a7f125a034c537494182f222b200ccb61003225025b0c0cd019e25820c7c4c1031d2d7610d823492a7254c1fb4b5b842a089411b4189856e0622596c21519892c5e10b8cc49317262c5ee82ad17c12b7e56f8aa4962308943e44b0f84de0032339c0230ce522865fe8449168915ae2b588a096172e945be818313392c1e11282150abe334c1084b05816e07f2580c20903f91ca6030872895fb08946704adf95be2bda450c899085e228256fc0cf13550f3e1e383ce95b72e445b68980959b044c2aa4acb844e08943ed467d8b7e19f2564c41d1abd2b1e09c8438957f108c6a44abb882e0fc255cc22509392ac61af8ab0956b0d7c6b34ab189ae36aa554c4d7081631da1e1c3c3188d2a761a982d2952b0f341e0889e86170c2c2aa486d90aa100443644c983160b5c2644a9384920a822dbc62b0b6d156e10d861e875b14841d6855a951f13ac4944a8d8bce17e2544c56107b63282502c56107b62812542ca8507fe100443f4a859152102c4454a8384b6121a53ec3ff100d29b6200888c8c1f148406183ab075b183c1d645458a2e1512524c21b1b0d18ce01481708c0f181c11a45ab8b6617320c2c6330b560612396c72d0c891c4611382348c3f089c27586a880db01b430f843080b7133c02d871087d314841be842f07d2157a15ec03f057a121a180c3010abd275e0678adc93a3101438349cb884e343a4e3c47b0989271620283fd1145263e4c78502937f319c318c98f0469181e2e685b303450e361c68607193917962c985ce857b18c42f282bc85f70d7c17d485783c605f21e7c3cf0776215a4dcc3cb076e21824c7c56f0ba1262628a869692fb028c0ae808706e125ee2e68cd692f313ac26689268b7314cc27585b892ef033422646978436054434b854c92eb0d3c17549738852230a4b6c34505d525ae1af8daa92d3256c011811a92c713ac308495f8c8e257627584fe84f309e424a487b8bde33da174c34f05d11e8e0a8823a8de31bc443d44d18f46137c26887ae8f4721f426987a292b7045c08d809b00cd21ee43d840707fa21e243dc87b08022282002c5230009254e1a78438929f013469d494786c6319a4a1c1170236026c0ae493f84960ba249ec4cd09b21eea484c4cd121124ee49d84d109a61ea249dc7c709be2252495c54f0a7924a66c2855c924f16e4664491b895a12ac1aa829c8c171384305491789d6130c284855c922b174411a490f8bde173411d430387620c0a484c4d90f8d23d620283fd114d0bb612582ec80c7007c03148f3880e0ff44444627884e189a478c227198d23b6476840107fa223a476c8d7080e222a464c227101d23162178427119122de45b88d708061e0245bc3fd08121dea448c42f118921d643a8763080e1e0243ac40f0812223a395cc99046d1c2e1138c768e131fcc1fe87f48e0f1eac1fe87ac89bb13742f747018e5618c237bc3ff080a235237ac25d1b291bc61ff840b080a220a377c4290ab51ba620586508d8710143a246a99b0a184234bc5d519ad182628a86968b2f18242cb80e48d37000435c46878eda103c43f466d829a19b2342c227046d19d600480648c470d1417443038852188c181466b849a0d3417446558cd6)) (q (ReplayFast.packedGroup 6 0x90e01f89a0848318c427f423f843a08543a5422f8f860d843d4415f86d2057a0ebcaeb153e033c4cd41d1917e10a446941cd827e03da0e5caa1039629a406e89368397035c06889228393272415b89bc832313941b7418f86a634fa0b1cb931559050627184968263094416b8abe825f089c5ae41238ac631ca08fc21b09b902fe63a826f09c20b8c196409989ca1ca204ac337026215fa045c30d1b4a002431140118896276c008890501a6277c05089e68023279c04a80110c86278a008c0bf13e6279c04a803b013204bc0088339066627ec4f881d900a2022a008c9e7002234244fd401193ce004409189e5039202fc4f9811f120a00bc0c780470b06169c117812f012a00ec04c814113e2014404581d704c227aa0a0c9e70022048c4f281c9017e27cc08f8905005e063c02385830b4e08bc2c385af02c6050426081d7032208a44f5418f93ce3494252412f824627940b181c9120a02fc4f9811f13ce0254017808906620d4c1a6835513ee27c44fd812f0283011c2c385af0cc9048e482818313b902fe4f389f9012a0d1c05f89e3058a0dcc2c783df067607ac482818313c2357c0b584be817f07546234095828227e40e58d0513de24140c789f1017e27b415689ef13f234140e5818f13e202fc4f6823f069627ec1a08011120a00bc14885dd1a6e07340f889eb13be074c04a8122817f0b2405f41cd8396241404c81cc831f27bc0e5834b13f60d046828011120a090c0e8809513be090414885db196a07c40f581d3033a27940b1818e8483241415382b306e6119c4fa41d18092072c1a589fb03a227bc1a08905005e34dc0f881eb03a6067425289e50b0e13040b18670839734140e5824113c9072e0e589f113de27cc0a08011120a33bc2ed8cb502c6072421b8d0913f612940c781d7195d072e4f789f3066a241408f8d05005e02640288cfd13c609044f281f11a12075c4fd89eb094a072c2d383d304c307fc49f4241813201b66bb8d00802327a44f1849b13f234244fd849f13de01b414f801113e60f7c15f834703d6163c6a4401188ca27e468489fb13d2278c24f89ef093601b414f89f1120a279400889ed1a0a1862008c4c106b20cf400882b705ee098424084ba80db0a9c4f489e313f234244fd81d1058a0b1c16189f313da01b404c803b1a0227944fa849b16d627cc04c8241087a1124149406d86a60d344fb89f100920b0c4f682c713ea0a9c482812f00d927a624d863e8c87075432149dd93ce27840e98d748ccb07b40ce818e8c87311c4fc412393ca048c0e5434b8696279a2c7c36f08360dca0e7c0a5039d0a4e0ae89de851f03142c7828e825f04bc09889db197227aa036c02f08820cdc08f857f0bee193414982f108d60f940178441023e026403683a5127d090619c835913e20bdc14984c104822c42252c9eb025a276c0948c12889702640654293823e0d644f882f706660d9a0e7c1d9198507360c189e103d606dc65d418f839a063a0a0cccf13c5026648289f9013227bc60389fb094627a422582c70cc9047e04b8904813331244f984a513c600cc08f8087010a0cd432189db028204ec0a1813513d627744fb89df039e011404c85830bba2414158829318360e8c4fa8c4113f63374148823f13f20b2c4f64c41980e241260dc4a513c6190c4ed814113d6073c08f813b13ba011462489f3026a277c04c8033120a0ac419a85830bba310c620849f183627ea620c291030608fc4f089e913f2340c4f64c1b810e021466e4293894a278c32189db028227ac0e7811f027627740228c4913e604d44ef80990066241415883350b061774043808505250fae1548d2285270a4c1f5849b1835190e6208c4913e60cd425289e3026604e409b890513ba27dc4f580970752190a624c0851a6a279a5d8c2151761311e2538180894b241460389fb094a27e2621c905089727d422580df026a277a603cc4301a6276c0a089eb0286301a621c9df026e27ac09c8c0685bb0ccc12082dc9883277c06989048397011c0e58582983713e44fd4c1387a2277249fc0cb13b50c1e183893e98230fbc6424c078ab227da02ec05d023927264e489b50562311a4e4c2a9055a27223eac227044a1f5255bc227044a1f5a556cb4d12ae035c5614a6181ae037406f8a60926724cc4cb45eb8bd62ab217bcc07156e0bdc4f94c0785f20bcc4f84b118bf2179c16e4755844a089c3e947538ea61d941e587548ea70efc1db8752889b089c58842ef82a20bbc2264bf185620aa44db4bb7844a2eda5b3c5d519a916d62da81a4876b0ddc1da83888db313845b342d980a2012c027804d00aa28b450682d901d21b625b3c41f04f62d9a5f6c3d5029d2fa62a685d516b52f9e0a8830297cb10442aa4be389ca31ca54dc4d90b8129b65a280d315c9253e0678a9a865f089419741158096013408a807900de057420e894e846301ec03c82309327053448746b788220fda197c2270d6d0c4e1ec8312865735444c983f085170cbc195825105ae0a2a479c8f314da23525f0c1c3013b02740324bdf843e10242f74bdd84ba2e0a5e7c4d509fd0d16186809f068a0dba18ec31d1a9d2dc628e8b7097532ea457881ff18052f2e10a8bc5844608d25dec223176f085463b41a3842e068a5dacd951ad901ae00f806a972f138c0b5849296eb0d7c2814acd883e) (q (ReplayFast.packedGroup 6 0x3161d483ea81070004059800c81030284232407f85ea2442038c3ed13fd00ee6068ba5093e308a01bc0b70735002e209839e8003020c1da802d0106020401b8001001607ec00c8c7b006e263401cc9d7152d002e00084571aee0f12000c081071613cc63d83c501020e2c63d8037126a02041c58c7b007225bc040838b00fe13cc2628c7b00e2055c08480f9079a0ed4041803b130e252c1d3800102f2082425b870e800302ac093803b130e0004062828f0b160d742cc80ed07ca002a262c081006e247c28c8c7b0989146606e80d70306298a279c38b0106020401b81fb18f6131406e80d714cd131601b8a648717020c01b84c503f626bc1c544c59aee00e401b834f869e0a4a1e6cd77000200ec01b83cd098a24d46cf8986898b26341e6c083079a131406783c503f62a5a262c03715b90f3606b80dd010600dc1e281fb14cd0f1601c83c501ae2dcc0c18b94878b00e401b8ad103062b4a1dac0830072020403881f10bd207ec040807103e22a6401b8991019e2b821c5c03714c20c2e49880d1123908061858af883ff018427281c48243138c56440e1840208e2060c4db0789020e0708037010603040b183af0a8a245c11386b2810700dc0708083010201fc11985af09ee15642d640c181c20304040807f006e1b2411586db044616ba070c0c107161c54060812107161c140ff80af01c2030c36440e1876e051c07085910ae218042e987190a9608ea1c5c38b00fe051c09080810466131406186fd0da20f3430c438b80fe01c40ab81ff021e02bc0ae814702421464060851b0d821af43fe852d06ee196433186010baa0ed41c5840b04a21aec4a78cd70d3d07fe03f81470182020401b81cb075e08ac0ff84f30c321aca279c07f010208ac26282270aed131601b822715c907fe01b87150db61b2411284c48243146403f8071006e04840ae815707aa02dc0e541218a320304041807f006e058c5898d7107aa02dc0908151158607fc38a83a908721c720ffc037024205445618163075e35c401c856303fe146c29686610c4a1b0434483a9193d07fe06181ff0d2608742794507816e141a28cc519028e000435c80c10c361b9406186c70d95146600086b9010201fc01b8233044e16ba1c9c85716f103061c9869b018212dc040808309f201c40f883930d8a13b45e94393810201fc119807103e2089c5e340c1810201fc0388039006e08cc39c83930242030428c815d02a2158c2d781ff15851ce6040807f0466000439c86b890af127c5bf4739807200dc5d4465f86162bda2f1c5130bc5146e28d851d0d81086610b82190e71040608089cd0cbe3152254c4ad10ae12a2080c10117e22702248c4e104f612424e8c4b904ea0f6429e8551073127265a8877195e2034c4d045058ee610bc3b843e98086012450940e981d20fa2260c4eb0a090b7626082dc938f011c0218049145926fe1ea841907410c2e18583a9074a30c2185cc33074e30da184c3090615266e1d18ae8886f282421b8a0705f22c324a7c4e502bd1d8e23b813908d90bee26b825905f5199603b86648aef253c4ca43eb87d615dc6a246878d0e103420587628ffb1ff41db83cd10091ff63f883c10ff9075e54f899b01b2075c06581351695195602380431455127632a849c93770e8c1d28af49373144c26a8aee936713543fb49b1924a035c53549af94c2036c48cc0d5123119e6014848d0cf11cae113872a8e77089439d493f975e055c238466d881219b249bca81019a2b3a491c1bd0cde17a230cc6190a6518fe4ca8b7703062f1c31f8b9a922f08942a240f181e20fda482c229192d22fe1b1835f11050c1e20983068c63136c31846ef8a421bba195c2e30655068e26981a288bb04e422e48a187aa329a16ec2f305b9190e20c864287d70cd41f54313883e0c4a1a8c35119d514a62b085289133104c1f84341821e0d02435c043171504ee09d80f6863b027c18e485f843626fa42cc4cd122d1f0e0688b608f53101c6b4479b887a27423a5c85f085221aa220c44117f9006e04d801a83bb04f40ee42b587de32020e4c1c913920acc15782ab136507260e4874b05720ad44dd474b987a0aec4d741c9839230fa396c41907ae15842364729883613841b48273064907860f08180878b101c12e83c517691bd611186028ce310a42ee45978162165a16ac429045231c2169c2d519e60b4a332c073087117760a685dc87570eac6d4867e8ad314542b4455f8a42089466a8d830abd190e1eb839a8b0f04942c3463188161bd2183c329060e0fc2314c21d18ed18666668b5a8bbb0eac6c1861c8393072462845db975e0dbc23645b9899a16e22dbc4eb09da23ba2d7ca6d132916b65a98af301a6268a196c41509c20b8c136832c8353087c02a840f18de06a22d3c16b1601163e26a84eb0b6e2e0a27ec72d09f90f3e1e789b910b20efc44c4587808e16b22c1c8a117fd158e59b8ad501a625c226ec489097513160618ae4894b00c401780e28897089466340f5843e08643cd40f181e203d409f83f085eb26cc17a89b0886f282457f43df80ea34b2034c09b00d10f4e3148b82871b13ac4e34361804a008408d434d84ba0e321a5c4c50e0608321a0c09b067b007c032433182d60b0e2a98b0f092d0a4e599895503062cd2148cbb9171a060c4ec4279896a09e2130c2511ac1) (ReplayFast.packedGroup 6 0x10de10a885285ef0bdc06f80d512710bde4ac80d7158901fe17b807f019e10da3b5c395050d1d8604481808d970d7c42f4631843a1e12066c6cb019a24ba28dc0d915490ae628d82b8850f18c414347398ec6055c23b42b9954e2d5c06c89ac85570ae41558738857330ac4d282b318590aae15c82ab134d1d7e11382250f95019e135806700e603da384c589080a13ac384458989d616223a8c44d015a30e21d9c4eb0b120ecc27688cc8e9f1d3c15782bb13851d3e4e782b318ad06fe5f081be8b7716ec45484030ed91d2e11282270f991d26358818d0dbd189e3138bfe8e8b30d44d582b118611cfe20488828dd71bac4d5473993560ab4618472791d210a446747158b6e309a384c4ed11cd1c1e4a983f28aef16dc5e942e185c2093a0dec19b0379020e0b48082843315dc57240f5843203d43a8470588ee11c4052834986920dba380ccd909550a46056800705211bde1ca8b7a8dd730d415b8c2c8d9724dc06c80d314e117ae15b82b117b50bde17b85eb15551a6e01b81b08d27108421181b0819b03344a2466182fe17a232ccba501ae2b5232bcb6913a6034c58a4651972a369c5b94287804e0a1a31dc48d02e10f8662789d307c20adc5d98c628c63002405d415999ca0562317c9850552261a304c34908e116f627584fc8b7710341ff877a828b051465e8d3e8b7313b461445a78a2a1944317825b09061434304458d92ca16344b04401880e100420787728a93100c200875e8a671df420188d28a5f07fc30b835c8a5b1a6c39f84010e8514ae3c484050f1914763a28403100d145e37b8405081a1dfa264c63b0816101444644c7809e012c37543cd89aa23921e0c16b09ca338c36a84c700190cc610a85bc84ff125c136827d0019090e36589c507fe23420afc3310daa3584447827e82831b540b583cd0281000e001897902be0f04401415f8a3a14bc33185d50d26000c0af83c104861d2222ec2751ac1090e28e852f0cae31a400183af006e145c001415f8a3a14bc32b85bb042a088c10380d516e1000e2dc80030fb214cc5b386628007000c28e852d0cc617542dc8701178a0ed43a740038a3a14b433185d50b72000c38487108007147429686630baa196430085b90a56082400186d504de169c6b084c9179602bc128826d107220bc205838e8007147429686630baa1c442dc851d0a5a14ac1048215048618c442785b90e0a018427282150a96152433086250cb23654644825108ba057c00146318a5608242dc8243042a213c2dc851d0a5a196438a86310e0d1c562dc87048c6709bc31944bf807e2602121c52b04ee090a1dec3bd07eb07fc040835c84df141c1fa826f0991070e0e186170389090e22e84bf048518ce58286330a0d1c3e01f89948d83066c0df463b90fa101c45740038006213a2efc6c10eb9131636a84e316ca126413fc27f0019117629584c4882b1c3c283432b882a0caa051c0a308b90fa602283e8817f1c8405f434d89b60d32218c4cd0bbd04ae09584308137026c31d43318daa0cc2264c3c5010511f61ae84c9157d094e129847d09050e2e10d82150f25000e10a854b0a92212c38280031b2a05441c5882e8e1f0fd41f24709843608543cc4707842a20ba382c21510711c0610e82150e9d0c9664183248d27052430e45178a2e14ac3fe869315291bf636282da80bf0dfc689402b80be00aa13bc3f504ed1bde45784090ed51b96372840d07fe1d0a372c7f308061d0236dc7f7080a2042364c6f70d91162e33786db0dee06342c546db8d92063441983fd10691b46384840514f91b2e4e288aa8d9323d445746c78d8e1de420087608d8f100c20788888d8b099c2cc8bec8d8725b4168427989d61bba0b7c16f04f11b061fe875e8c4f2b9406b8994818b2d3c5a58a1b168e2d240628ac28bc705f425545678c4e178a0e8c1d1084e159a306cb6b05a109de28382770c191af605b800a8d731ae43f6840b0fe91aee40a84050ff51ae620384050fcd020e04181fc8d67086c10a87868d0b1a143fa84090e811a7e2728d268d37103c20187ea8d27089c0d34689899a13643d040f1882203c2342c40d0d8519be3cd870707fe1eda0eac66f03a900960108025023912b625682491235186e26c84d70f4d18660f585e883ab06040ea81be86e301d404483708c272dac19341e5827a0792306c2670019087e0a5821f0d09178e44888d08b7b086c3cb4599817200322c8c439027e0fda2c5c3ff080a21020d4c4df035115c610e8b988adb21c4203885482d305a40064545883611da28dc74b084e10bc430451980c2108c08c44f3818608a427986028a17030c39344f38b7a15b42e18425041e039c493438d831a0e3217ac4eb05e91316226822d097e0824601446595ee26ac0698b5488af07ac59d437f80ee021c0ab407f80fe0dfc17982f9122509ae135811a889f369423b4037884200da141c21504361e420eec3d1170906160b381850505000600081dc8663000419842c380020b0a05fc001017d073e00081ce87db000456c43eb800218321f2c001161d0f360008bea82a700040a943c5800231d2006c00100190ed610e80c1829208ea001c40b04ba0304284850b0e02000a1c5c2510c26113a1aec4e500c2070a17ac56f179d0a3e10a85e2813f027c1b7426b92e60472093c1330212055a076c26b1949))))) (q (q (q (ReplayFast.packedGroup 6 0x19403a8009079e01ec029822d0055014e1a3836b0c0a31cc18f805280571bac3aa87d50e96096c1e1400983ee0194064804b041214dc29d8ac9083a01d425184a7022a08b4004802b17c60cec00681990536079c0a98d4d00370c7c23b4009883a139c00483471a2201741b74009883a320c5c4846d0ec60d4c21d829d0d6e002400d807700fe1d7a03dc44d00f608b45c089ab1996060c5d64075841214ec0fb80c9014a08b415587d50e9601d412d89b501b22aba032c1f500c901a6044817c80cb07dc03282090a76032406683df02fa0a32033c495095a05f40f18089058217fa032c1f503ee0824032853d0aa215840ad839b01920c2a032c06502b603240fb830b02b6365c080806680cb07dc0a780c900ca12640be4065841207dc0648537009612cc116806503d6026c0cc80690aa6139c051831f01f5028e2a2873908da0dfc23a8d0b065614c2034c1eb029e03242aa841b061601a407d4065829e032425980a70362026c07881910aa601942cc80a3069d0646231830a81e3072464180f10692154c0e1819108de16146858675053906461ef8c7b0d8103ee1168075033e01da052c22d0137113403b407b889a08b45ea403d807a01960f58d35014a026a025c065009607dc08a404b80ca01e403d822b019201bc025804d0412055c0fb80cd0a76006417b8a6101f61a34111869080cf1134116806682bf2d5428d89aa8203006403ac22d00ea0efc57e407795be01d64d880dd01a224e2033c15b086a0ae2032c1f500ca019c03a8693097608240fb817f00ee0ef40d8869b191a14e42aa85e9037204742f5811a80eb019403381f500e90276694892c80eb12ec1048507013a01d42b081f702fe14f406481011a3e0a8c5d98089051a325204dc089032101d61e783dd07c101960fa8067037a019425d820900ea026c0d8817f0bd207ac05383cf07ba29e2053c56118d9026e25d8209191a056c0af4075952612ec10482870ed60e5c053831d04fa01dc04d807506d634d418d81c4813712ec2b0869f013509f60ad837f08c60c6c68841bd80ce07d404e406583ea0192056c22d17ad019603380ad04fa07dc1ee82090a720274032807782fe0a42032c4bb18da032408082a30542022403b800903e201940de41018202119c066429189761862146cc7b0bd109f610480ad07ae019c0fb815b0976057e06480cc815b019c0fb84bb04120e7429e80c90ac21b0a04ec17f09760a4204dc7051245019e10480670a762e5c056406783ee027401b80670412057c0b584e3172e048429b83cf0192070c04d801882bf07dc04e803700ce2a4c10481eb02be09b42478ac9079e09f4053867306d6014c67f860484db24ac249415f806e082426e8ac9079e05fc317409d8412027429d8b97013a082429d80ad83ea07ac330409d80ce2a4c0fb826d02d6138c0af83c103860c74011809d051a02b2136c1f504d909f611680070ea109b603381f707ca0b0c136827c85872a4c0f580ad051a0324185837f1a210a36116828d0e8a1cec55b874b15fa02c4288428d800e0ecc3a7406784121b7c0fa81f71ac207ac161850704120e8411680ff092e154c06480ad00ce2ecc1558ab70e962bf414683cb137a2acc0678b0880cf07ac03381c90159019e68f82a30542177c23680870012019c4a142c384120b0c36fc53b03ea1252161c1f5058512661ef830a858707dc6b082c3045a07ac24c8bb3015a0aac39d8ab70e962bf414680b107962aca0cfc19f14dd12666b0820903d60e8424b80c90aa602b424c86c3879e1b0a24cc46d1a3e0722056c007045a02b42268bd88743153c29b849885870b0c1d0430b803229843a9814906151b0e0ad80188c97001c21a88c50e2916161ab858483d307a402786df0c1a08945dd460d8e921cc20e0cd6f195a07021b9c4b30a7d01d603a808906e6029a170c4270d850a6e14d82e08bd704cc4964325864a17aa2efcd1f16d60fc22c7c60b06d21ca4139860c8a931364276864a8863103c4b541318b1e04c421843c986ba07fc12881d31a6a0f220a1c3d1028615221e9c4eb07a615722d3c4d50b4d149629284ed0bbd0f0e1b183c28bbf10a443d454988261c1a200c4010bbe152439f473789620b1c25541cf99be073c67680988a3b0b24166839888131474204879887fb1e6c1fe84030e6d1e6e3db84090e691e661fe87428d8710a43b7401f803e070a05fc0bf16f9182620b83f28bbf10042ef454987fa15221a6c4b50d850b5629082d4817f107c05f434388160d32095c3430255066e3048476803f007c0cd40b5884202d413541438286249a3c8c275067b12d424a41bf95fa11341468ab6833706fc19e807503351e2653f8b768ecb0d84135802100cd14062708501092519b610e866c8c0f086c30345018a0212f21b0c36112b5194628a8a9a898b050425e8b9686fb05ac22e84bd09890de61bc876506fa1d9a317cbcd03ea19421bcc37906ee1dba2f5c98b0bd618ba22ac4cd08a90c3618682ce84fb1384006827d092d0b4e54e82d28f031e0c20788928eff0d7c0eb40d981b2033c5af8d1b1605176e4908a7712aa033c56043498b32342c1a487388b33176c043893e894303b42cc447988f21282399c733081a100c3d547338e660ffc39a412b815604aa3bec14902a21e023bcc959019e2b123b6cb990b99) (ReplayFast.packedGroup 6 0x22ac271816b170e0012039c07d0fea13542898bbd106900164568941000901b600188b080cb01f438540518fea156c457404f844a13ac2908928809b086c1138928806b05ac0f5403195962d12013c49b000d008e2c88434803b339c036401582462cdc4b8804f002a2e8c0918b3708ce02745c8401580e600540918b37003a055c0918b37026a2b5401389710cb2033c2348a8b068231b4655401d82462cdc0ad8015804e048c59b8073021e2a2c4b880cf15aa04d40ae802702462cdc0878a8b12e203745d2811300e611a42aa8015173a008c333832303e62b6a00ac02702462cdc0858b19021e2a2c4b880dd174a11645d38469087a00545d083e7003900560918b37004e044c2aa8971012e043c545810b163202a407c8015173e0cd401a831706da01945c78adb08a634ac5cd4015804e0d640918b3712e200c40268a8b0682043c65584e5002a196402883150aaa11a40ad405199560d0431a8d16809b25c4091804d166d00c60138123166e01cc0188a8b009b033c68d8ad48063043c0ab8087026a0b0432c40279442048c59b809502662c640288ad5009a2e744b88659019e2a2c1ca8027015604dc5cd8b9100f204c40188093017603e42298081171d025602880950cb225c204acb9100a22b540188a210126048c59b807312e2033c5458d2b1736055c496812701f2044422c8469163215545d380ab066e114c5c781d3035e064a028c1231a362cda027cd1b0cb1013651082f904a20d640918b371722013c695804c809f048c59b813112e20be4027819d1a8a15f42e4864d087a0272027c123166e34ac5cd813112e200bc049804300e6013c07c83e30aea07b40e3857f025a04a456a83d11631013e0918b371a562e6c0988971005e0be4049804300e6013c2fc85f70bce07b40e381d303b215fc04a8b8f175604a45d382dd163203cc5d0404f8c9a10f40ac404d97360134027805116322e3c193820b0d9d04c619c833717560fac5d34123828e03242b140739722028403980cb0ac5026623d806105160d64098407d80fa02640cb855b0245065e04c807d033a0fec2a58223176208d42c585cd0b86361c596842501ce0fca04cc07d033a0264112822d03d61aec0c684eb1776065c5ec41a78a4e089c2768928824720e4202884a81331f3420287d280fb026403e800310fd026603e809909ca048c0f1407d80fa0266295854b03ce088c11a85cb18d2258c100407d8486078c0d380d90a9609cc03e87d50a4602642028a8f1169026629180d90a962a3c472407d84e6078c0d383fb00fa2f8c2a3854b039e09f43aa82350b9a173c2e8862b0b7e15bc13684ff0a0614243848359040a02640b982e3049212aa13ec5470a9610143a582350ba215bc281843f1b0d09ce0f181a701b21b6c35d81e3034e151c23d826d0c56257a136c485090605941e44005844e00120d3c6b9044e148c2a381a70cfe15bc4ae84c8834f069c26442498a6e020a121c66f0486089c368424383c61bc406c82430a961b2417a8914845711ec2a3854b0695073e11581d9039d08ae0ef8c4484031f0420287ae83cf1e4c202879683c71a1411385230a9624a4275851681b303640b5835c81b3078c28c804d00c2079c06c832d03ff185407b41e78c2e07fa0f1c16b07e9068e05b839e80ab214411281a302ca01543c181e30f8a059c47584151172145454d840b0a02224a0f1c1e311d613541128215046a17442b785b709fd078e02a878303460594112821509c62e5c20a88b9092e145425e827303c5015607c82010f0233542e680550f8a079c4dc88ea80ab33542e685b30402224c10a84df00aa06940c688ee8403089410a8235040223ac2e882f511dd080610081e70f8908060d18165042a33540b385cd11d62df445c8b9909a623ba0f3c225042a08d42e6837d11722e6426688ee83c72aa444941a38346089410a82350b9a18ac26288eb15ce23ba0d1c7c519aa17342d981a311dd07162a681c38baa0ed20a9c52302a506f66008bf907462ffa0dcc48d0361012e025865e836f0f6c294836905a5067e29182050cfa325a0c8c723089505b60c18478814b05b4052824510c905b611387dc814b1f7440f8225042a029427486a882a70c64114845a822b1c442e7865b0ced02963ee8867000621a408a87dd044e13ac0528bf5029f31ac692411590ce12cc431810189aa03ee27580f19952258a06dc90b14560ac451740d982da003206ac4290abd02d606d80df124902962758c3a8147267c1f3894c8137035406b896480ff0ec4214840506ee1bbc1d6867b0d02180431289770e3101ee28a86e880eb09d42834067845a086200ec067151a0072034c021037605c2033c33305e61932032c1bb06c1006600c8a6100ca1f0c06d893080cb298448c891c80bb0bdc2324053876e2bf2025c9bb04010026104804b001207d4259806704d900260fb820900ca0454025800900a6141c01b84a904920cfc0068c831132008c05a40538a7600da004c1f5001100ae0db81ea8013012c00484a90056092448d8069053900ae015804b001208b40298bd70faa1d2c01f825b136d014e6838ccb0e0100ae0258009045a1134254802b19962f5a015c4ab0bd20d5466c400983ee019406482090a6e14ec00486930d3615545f1833b0646066407d80a48013082429d853703ee)) (q (ReplayFast.packedGroup 6 0x10c50b807b1431022e00d843480f7156450840718086011c51a8a330ab2289a020ca59004b156452a401b8036008403884170082146408d83e907ea0b8c01240718082073c27280ef038201c417181690a5d01c60248043148a29642ac855709d601140238b070dad01a611286d2804b07ec041401b80360092010c0450092011c0108061003500960228049008e00863928d7f0c82171c140805a8037006c02280490086011c3d485ed196e0a2c00ec2810dad006e0228049008e1be46bf86410b8e0a043664011808a01240238561083a0044564801b037606cc00e8b21021a042c59c80211786037c4bf402187b600240fe401d959206cc2b08be3083a048402280470cd600844ba82ed05d625b400e808708da042c06583db163e2c740128abc804315845f1866b159206cc0908045008e00841f78a1f0866032c55e8b1f008e011458e802515120f6c16d8007164a2c9c1d385890e1a1bcc389838507060d0a012c045008e0d1459182a912921b8406b830f1649008600e810b0c11007620e856108e232541ed8344803715845f1841d024201240218047003621ac4e3866b0caa00741f78a3307a228041d4870d0da61c4c10a8225098213ac115401d938e19ac32a85610086011c4ba82ed12da28a4517846d05520f6c18786e08037010c024801b159206bc51d401b959206bc0228043141e15845f1841d0242076c0ff80ef07de0d446b783d1003a351c23883d7003500762b08be306a2076c0908643003719ac02184b1020e006c00e802100e2282a010c043075229442ac8a42803b1c3436986f30dfe0974205828e8037289452f849f149d00462b0801b003a009407f8043008e002406481fd02e20664010890b1402033c008402580362b24265841d0ac2010c023808b07ae01ec00481fd0a7e1d94245817100d2009423384591576320c1c880da81172b2400d84cb006e01ec2738037016610742b080a901a20a7c045809f023a36840e4408b8236022c0e440d181a2027c08440d1800e01240218011148e294c52c83850b11027e20e856102162e240cd809e816704fc0d8401d803610742b083db016603444b48115003a19cc0858476803b10740248043008e04740aa8a2d003a28ea08ac3db0ac20b9c125862308d9034654480b303d2041c1ed801b1592107402180470232046c00883d1036e0344518819504ae19ac5118a5d093e2932068c4cb008604540688a02822b010c02383850d4e1afc1138114836f01240218a5301a2281a08cc3db008a011c08c810b02120db45398b2501ba252208cc3db01920062084c04500920462059c3db00362b2420e8561008a01241b482870a520cec059810902160c5c08ccb3112a2037453a410982360c9c6088265056902ce024804306220c8c51d401b9592158408c81b707b602cc00d8287062204241f441b7823202dc56480490086011c09f81b106220c8c0cc8a2c827f158424480090a7d046605b8ac9099604fc0db8119021a01ec0f58049008628dc51d890d055a19ac51c407b8086011c35286e30dc2086c2da807a823310740228043008e073408c8a0d02aa007450741cd827e2b240048045008e07341b68b1a839b01140248b2a836f04fc5648561008a012419d8009039a06dc18b8b2a839b042408683d104d60c2464a83ef039909ae0248043143a244c0698a0680371074087801a836f01140218a0e827f10742b08a8907b602cc1b48287036e1d8c167865d04d502ce2b083db083a02cc14e829b021211dc2388295027e0fbc67a429d8682113a14dc0450086046450a89071a36035c4fe42958092010c5298a1d01be244a148c5ab19ad0a363818d7e8517012402180470f5235e46bf428786d2151213fca9115ae033c4c042738a46065a018c22d0061026e32b809b04e5025e04b806c84fb11545b780d91211031e68d80c708e109ae162861284cb099421182e3061a09aa139c94501be2b3a137c761054509b656e80cf13190926571800884870f6400441c5843a07120c4c1670b9a173c31585a90312121a111c513190d08161b184d5191e317a100c40b156107ce1168009178d07b62b083d7001215020f4c3d7006d079e25c81b683c727440ae41d38c16074a0ecc4e104fd0136291804c836f2a240db41c78436071a0e9cc850699071e26c81a4832f13342de4029805218ea0c9cb5b19261bd20c1c53f151200220aec00904dd056626a812c826310a4052412d904604b42668872825b08541128873025313ac12041278a4e13b4026412395c226440678a98822b2d7410d82950b99044625c8b96817712cc5cb405b8006213402d80bb109103ce4c0853b132102b61b5877e80cb10bc307405b909613ac056884701e6212c23d84cf00b613fc0b286470c5618e40328483043a09443a6847d0a0e20b45ee800481e70cc40568065108d02b62598b9703d61f4c11380ac80cb1f4c0328115109901963e98065022220ec00480c301e5044608883d9104200fc3aa8113845a2652088c5430eaa08b425b870f104101963e984d50a260192079c4b70eaa08b45eb8afb19b6032a05dc755048902a6259853c813315346d585d506b208ec0a38b88812f060c1c9409589d6108c2728098803b33e400e4081846207a2039c41b1abd01b625789a280a305fc00a40058fea01b402887ad00e6) (q (ReplayFast.packedGroup 6 0x7ac032823f009203bc11a82450ba215bc30d8b75110d012603284b301020dac45f8bee802f000c00b83fb09c207ac03280490f7a23242dd885f04f60d641924049847e005c06880db00921b94399855b034e237a06dc3fd0812049c0e88d8681a312cc04080d0802f07ac001801701e6036c10488f881e713840f580ef01e61eac122827b0bc21ee2079ca9b048a23f447c84b30a762b3445240ef844e01ce11287d0802f1384001851501b603bc11387430f16005c039880681df14543288735127a18a206dc7bd11922a6a068c07d09221002052c4eb10a5024e10a8be880eb019401f8acb0225019607a80d100ea15840498009014a2f942aa84190a820ebc06d83790eae019439e40db81a2036c079812d00ea1584049855507f601a206dc07501a2158404985550832029407a80db0eb61f84077885a81eb01d40498ac901a103ce03a808101a103be0a48a5b0b2a187200ec23b0baa007203ac0f500ea1d6410e80f30c3e21c203ac0d100ea03d407980f701de03fc11385c10f3a02ec096810110e103fe079822700fa019e05b80090192019a07bc5130a2a04b40ae800481eb03cc0a880f502621caa07ac28301a201d405d812d01e608540a882270472174417a882681e71f7c0a880a503221f22077c68900ea056405d80d080eb03bc09684d501b61f8443780ef025a03cc11385130cda1d6c21080b70012077403a40f380fa036c3f0822701de04b428984d518ee085441240ef81b621bc05284290fc223c42ee867b0eb618040ae8a4900fa216c3cf83b104c20e1a06dc44d0489024e06d80d109c604b4226851309ca132c07784eb104e21543f18215176e361c205856d10da1094049885c81df13fc1208645042a31a430887c881b707ac22681f281a3000c0688215105103463f2861f10ed02fe67f8d0c81670b84282408b87ca3582044c0890116232c271816b03aa200411380b3001208b43c440b38116232c044800302220152049c3d7060e1cb2045c08b19aa20fa045c4d50ba215bc27f84eb119902263da80891196059c04585cd0c562b9c466408981121ed410d84d903d6024c46387a30ba215bc4a380a513a22274054c07d1311024e26c821b0116175404980a5013f002425f409393a2079c44e8041110102260448054811704bc400408992f22332040c56100120dca03dc4eb114d01d6226806680030004310407180021602035cb5d0e65013e10a804e80d3135428981c4809309ec02440638a2614543fb404987ae06b2023c427085e1ffa022c1510f6d010e4c988d6804b236454488d0804703cc4c6401789b205345ef897a8017117403a800b0e421b64358869d0e361bec30682d88017005c13a845d00ea26fc00588c5086a1df40ad81eb1681005e13a82db002e231413a82db00ea117401181fb0efa056c22b402384ea0b6c00b8413084a0fc4011872708ba0b8c49d8075004a0b5c3c880550b6e11fc26185fd00ea117407a80430cd1008e2098017084a0fc416b827505b601d422e83c516fa1e4449d8727004a01542db847f098603d40218d64802f02e40068275008e01d422e801716fa1e4449d80250b6e015428f807508ba03d4022887a802f09d416d8143082601d422e848103f6005c3328063017e1144024824f052e008a024c27505b61174172824d08720b446738cdf096a15da00bc23d06520ebc20982db054e0e0449383f112023024171824d127601ac6078a41002e098c2ec85790bf6012460c822f066a024c17c83e3043e0d9a024c37107da1c72023c0b9001a09d416d804703ee192a023c2750532074c127404588ba0204021c07508ba1bf43be815b03d623da020c5151a41009634382db10e9006e019802f030d004612885068003000c01280110002087400d804500860524350861d0b9a167c6ab810502061ab4201840d015e1aac17e86a6804b000410e80450086011c0128291034a151c08285a30ba6335a012c14900030004023868b17621a3a00ec51308e500460008049008e004400e8699051a01a200ec0450092011c6ab85a10b3a18dc65b8d7f003900460248047004a35fc32085a50b8e010400880698002011402382810d1d010602480471afe19042e3801b008a0a0402d80a70d99009600d8001008a011c34c86d70e4a0a042e285c70be61a0c55c810715121bb401280a70df100960248043081e2ad2008c0450086087420780108037012402387170a421cbc27a82250db900460a481048003000436e80010022011c2e28637009235fc3974011808a011c140400180220004022804700361ab410986a28037006c0248043008e00940e385b118d217f442c86d6804b006c0228047042e08442e180218b9a335200dc227044a1ad2000c041004201c41f480430092011c516801b148a31ac000401b809201c402180210036009452c401b8042010c024807107d207945228041003604ec503808b14aa01a41d48a4b00f6010c024804709f628b203dc0430092128c52b402581160092020c01b004201c40458043009202241f4813b140e29546608a4500820d5404f8a4a80830124021804080e3022c00d802100f601c44358043008e079451380a9188a336c07b40a9808e010c435813b140228cc2358655013f0ea40344071845a0084045807080f7006c0ef86151ade07fc0458021008a) (ReplayFast.packedGroup 6 0x1ac0408bb6811701a41ff822501d20132001c00301490206001827c80f7000c21b4079800618c203ac003121101ce001845480e3000c402406f80062252035c0030f0901a600188ba80cf000c40e405f80061cc2026c003119d010e00187c68083000c429403180061f6a012c00316dd008e6978602803f263c11a401b95120222008cd3100062284008841f04e2068a008c011086a2314104877d02b62d3a008c011194e0f5400182090efa056c018401184e21af2005c0030015003600f80110086126c020880900362a24012800d114622f431e85670762183a006c01b04ee003200dc00d0036008c004863280470044020801b00ca007c45181eb007e0f2c011401b80ca00440208809044e148c00f800d009a006c44288db06be065a02ac5610305013600880411012089c29188d106c6065c46d4041803e010c024800d03c60134113852300fa02ec02a80410f6d0156113807d149219442b5404d803e010c024880701761e2c26c80a90fe5012654480808087010c40580730489010e113801f0086003422f80490f720364088888700ca0d7c13988de8093117c024404380220154404401180221f440088215044a1354094880c8023010c00884d5003e089c240800d09ce2b2402f804d09d61eea026c51302ce170430388f3031a20aa021c01109aa010c07d87ba8087144c00f8011001a010c26a8227009a292409785c100f610942e6807d0a5218ac5418064808718cc05b804280bf1354022401b8846158463e40118022007c006805f083a006a02fc4d500ce017c032804509d6229c10288d480bf13541138245008a13a4275805f11bd019e0068277001a089c033401b8ac231f426a80fb1111004600f800d09b60044205801b00f6011200dc2f1090202dc28382770d36019400483d701590046034800d0022006a034c4db008a006c12e807a8037089c12284db008a13ac46f84e90036019402fc01f096e2b8c28781731182067a022cca90c21006e26d82270a460f4c1af8b7509fa0eac32386490c9e13c4277862b0bae16a42ea825305f60c1400d823905be049404885e700e1010e1898008808310f43d889cb008a0eec180401f803e332433185d512f2335442140218a4608a448286f5162e15740958206803f0034010801f1151008642280211116010446e84db0816144c5db401f8a0e230c40788450e36085402186c5003d010e010888b0082237426d851311ae23b416a40418042222c006841511522a1426b8515176e2112010c8e109d6003401088dd01b21ef44228153101d008642280210c720034470838d012a1ef2010c0211089005e12d8064801b010c020800d002e017c25b8a890292056c0f58b428093156c46f40178e86010c39a80170eea01040068a49030a1ddc54480b28087010c27284c700820034021804907b2128418940498092010402f800d151208fc034814900fa0072034c041001a017c544807d00921354289823f01a1017e02080490086003411f806909da01ac037852900be2812037c45f081101ae26a8223050901a602484d50a26010c020800d047e1ddc40582271b0e1c2c33684250a5214ca024c041001a005c02440438082003400b804300931dd4404804900ab117c46c40498936009433888bc8087010c2008513047e0152021c0490832005c0f78041001a0f6c11f80430a5a187c36340498a2608fc024805589aa088c32384ff0e1613ac40640438a260262020c0030e36003402086fd00061dec00b88dd047e22dc02188e08083000c3bd801700822372021c513099e010a020c5bb00d10036001800d003f082403a400d801a019400b801f0eea20244518149007e0f2c05880e50bca187200fc065001a00fc00f87430dca1fcc0a4825b0796165a00fc00d00ca089c00f815102921dcc3b3856104b60f2c02083fb02f631f4399806b03120af2020c23f0b4d007e1138065001a00fc11f82370b9e164c00f87670796038c061876e803f0034032801f07960efc44b401f847e089c11b85cf0b260194006803f01ca038c05880c3112d0036006806503d6027a006c00d003e056c1bf80a70ac210641eb8d130b31007e06489c90486026a006c065001a01bc03c82310d5e1a540ab832f007e052417b858c801b005c006854f09ca00240f6854102b6007c21a815b00ca032437b822d0e3a16bc499856704b21d7a006c00d03f20034321815b00820e6c2a881f50a810106121801f819228f2006c00903fa02e4006801f01da14d434f401f803e07f200bc0170daa022c00b816b0daa076400b8003047e0124020806500aa036c45487f30176069c45240db8a2a08fc2f7867b002e036c05d80ef110e091c3f540ef8a2a080206dc003047e1dec218888a80ab133426b88888083050400bc003047e005c020871b0f7a1dec00585bb115214542a480550c1605bc44581a902ca0cf4134800c8083005c11f84b913a20104305858f127a01f421a80db0a2a15ac48140db81b602242a487b081b717bc33d80db11a609e446f40db8a4a15243db4041802e2744024823f00821e943ae887909b21db41da4041802e274411f84d700821d9c28a80d18e161d0a020c4d713a203440e1804081a3225c32987f30ce209140028a89114901260bd8879081e1d9a00bc01700ca000c02487bd11921b2c4454049802e)))) (q (q (ReplayFast.packedGroup 6 0x1d626683cc80e701cc01e800880e701cc001856519fe002427b817d0e6d01ce02880470aca33fc27b85e280d715441cd40158e960052020c425085e0104023847080cb31ac6a04015802a09143b4405580e601540358065134d01ce4d48c2f00e630d202ac9ab00ea30c2026c04d001d000e02a800280930124001407b8176000a038cca1000501be124800280db079c0014069991a000a033c72d00050186571800280bf2a2400140599946000a02bc3db0005014629e8002809b14dc00140478ac2000a01fc3d9000500f625b8002807712e400140358a72000a019c3d7000500ae0fd800e8037006c0014029802a1d02012c0a10049009e00183d900130024007402180622a4c1cc401786fe04e469e4015802a005c002842900fa087402782ee802f005c00780090e96000c54482450ff1005e001800f002a002454482270292030c30e81930b9e16fc1018179106d005610e80138fe2187c44f400f845a004c01480270302003c3c44013802a003c00980c915c9004e001802700260224010800f0776019c0618bff015e0f6417f87f8802b009c0098029030200540198017102605d40bb8017001e2f1c69a8b3f19b6341c0f88c7b03d606ac5fe8c05087202345a2819d177e0ce427585871801009e0018021001e00f2010c22d001e2654014802117ee2f1c69a8d0717fa2d8c01f4021845a003c4ca802900de2ff469a8bc68027004c1168029093606040078c0309761e2401a8bc68027126c014800f004e00ac00984f9197e0d5c1aa81bc802700ac013800f002e00ec009814506a62b1c5ff8b4501be2652009c49b004e00ac01d8b6b0052003c01083d100262ca45fd8c0107ce0132010c027005600ec24d800f00422ffc57283a5180100860148181002a2dac00b8233027a04dc0268021183e30545a780df014500ee014849b0302005400780170dce004c0a28046805700a424d8181005603241168015001e015c373402b804e00a424d800f005613e4043835706aa032c38f8c00805700a424d803a804f009c015403b997e13e2015c0c90052126c0c08015001e005c01d802b00b23014579818f00a1016600a849f00b22ba4028c06d01a6014202cc00f002e063c1638c02805700a424d8181002a003c00b814500561b9c1a98c03158e0b142c1403b8936003c00b803b00ae00ac02c805f183e309422482c51831017e221844518420b1460b4059801e0164162805f180211045ff405f805231ac11981f1026e15ca02cc029001e300c5a881370465015e00782c70ee2300c5a88d2b17a100ee014849b0302005400780170b72362401586e700760b3402884451816127c60e4051801e1b9c0288b491a562f22028c49f16a634ac5e9403b802a00ec2218233026e2d2424f8b52808f005401d8d89074a266a01fc07517f100f625b8c028057022423087fe8053021400b822d0aca003c03d402180be05e4023400f8006005c3aa800f15fa0184010803f1342267429a8029016e2c1421081dd1a7200ac13f4029801e00fc00b87550e76056c0a589568043005c3aa800f15fa01841ee803f1339003e57e8003005212dc55b80170eaa0eec028817f001e000c25b8b0b15b60b1c59f8096801f000c06484b700a2005c3aa83bb156e088400784e9167e2f341ec807f0e95003e0078bcd17a60b1c24f8bc8801f005c2fa809d19b6341c0f5800f036a16b421c819d05960b1c166849f004203142228c0a805300a455180c915e2033c4d0402995fa005c3aa8029016e1d2c0578be680531cec00b87550296005c0ad8b50802f000c2b08059000600f402b856115fa01a401f899d07ae1d2c03887d5002e26844cb802918da06e2038c03f00ae05ac0f58980807b08b400180570ac22f1c038808107ae265460181f9007a075c037807517ee19e45fc40818a82000a038c003178e0f6c66d80cb0c4d019e064821880af000c2b0805700b30f6c2a040578006158402b83730a820f5c02c874b0faa00fc00b8967132e059c0d88c6d14dd0166116878919962f1a02bc057037e00fc4cc826f0546341c56d4057845a18fa027c3bb076e0012018c0030aa215040fb839d0842032420c815b072e0062017c003073215441ce81f70a810086065871c800700bc02780310042000c078404f80ae019c027807080af085430f8020805f1334010400f97fe2f040078163169a0f44597820b02a2016a007c99d005e23fc0a3815b125a03e40998135165e2bb40e580ab041603ac087805b0b3628fc2bd800f011e016402b8453080e137c0d0835b0641017e2178088801b017c174800c80f7032c2d74079844e142a032c2af00c901d6158806480e70acc032406f856e019201fc03f00c901ae15d806480d30efc032406187720192006c3f30019017e1fb800c809b0fe40064043882e0032020c411001900962b280be80172744005402180420094026804100f613cc033402580f60034026842f1b0e019a010c02100ea008401283c100e50086034802100d615c42e680790181008604080690a2a017c021806700822edc2028227043603e411a85cd0b9e172c2e185bf18d2008202fc081001a105c034805f008201ec112808b081601bc2728061046a17342e1801f06b203f4107820d05c6039c0c5808319a2046a045c069008214545db4081808201a41ff85150116) (ReplayFast.packedGroup 5 0x56c0148b43044e053c5ac4003800207ac00480070006015c00680118016011c063841d00290036057826d01ba2992003c00b000a05440f58001015e001c06e8a651a362552003c00b000a0544005807d03d61d2c116838b17aa23ec63b8b3d002e132c2688c7302b50006007800100b6001c5cb800b000a145403e8075176d0006000800b001a1f3403c8830801b002c10a80d5002500060a88303001601f4116800715fa054400687cf048a0004044807b1079003610a849d011201cc5ac4007801207ac003805717e6032457080d71321001e005807d000e003428a801109aa006c10d811f0e16191c00f8bce8037001c00680110016135428a807d00361e34198870a8037002c26a851500fa05440498787000305441e384d50a46089c180823900ce10ac21685cd0b9e172c1b2862b0c02164c2df8c69071e0e24252861104be0954286837b09e2121464581610001004628a80110f1e1efc03c87b28023002c03e84d904361c2c02f890e801b002c0038005001a1fdc03c889a801b002c002815100fa0e2c00e40078012002c0f5801100421364003800d0c3e069c00d807d0e16145444f400d80161fc4006807d081601b43f4400d80161fc428a84d9005e1a5c00d87fe800f002c01084d9002207ac0118027000e00343a5402f91fa1522003c00b00fa01b40248007005e13b45fa402f801601f4024843d005e102c3f740278a4208d449485cd0b9613b4275860118d2331c01780270e3100be005800500921fe2013c00b00fa012440d4023844e008a010c1eb045a29bc5eb40118022018410a805a8023085410d86b300f21e52006c377076e15a2005c021087a002c0138009001a35540ad400b804201ac004800b00b200fc00880310732094401780810faa2adc3af84db09da1bbc33d862b150d00be00480c9045a2bf401f805c80430024010875500d200843aa8419005e1474037402f80421d540198419001200341cc4021801201ac02c8021048a0222010c22d004200bc00480c9002200fc02882c508a2012a028c03f00d60142017c02f00d20b24004402f806606b2010c081045a009c039802f001a008402a4081845a009c064805c80df01ac20c803308ed01ae01a801700d5019e0a880e11ad5017e0a88810803f13b4275800910321354289822d10361f64039803d00be2edc1128215102a2d64223801e806f1d2c1e38754801b0034018839a801b099c039800d054a0afc699806719fd003e037800e806b07dc007402d805a003a00bc035001d00360048267002e00440188d470019005e004801104ce002c00b8289002201844be4017859200dc0ad801700cd)) (q (ReplayFast.packedGroup 4 0x5b42f84005800e1f5412240038006009c00a8027000a00641d78010800b00240058019000610f401383af001a07846358d4102a20012005c14f004e000c21e800b0035005621e8023078e089c00a401b804e0064001843d013a0bda00cccb9000610f4013800b0d5e05444ac80251305001600c802b0525000e0138005045a009c1d78003017a0044029801a802300d403b4003845a009c1d78011076e2bf449c80351a36000a008c009045a009c1d7800d0022006c49c4005800a0edc00483af001a022422f87fe804f009c0168000804f009c4d5814f1319009e004800d156e263459f84ed13a9001e00380088017002c01b40238016013a006c00d00e1001600580048043002c03e401d8016162200dc00b0e95005e0068be2802b002c3f8401380161fe2007c00b116500360268000800f00ec000400382be02d453d80dd12b100060008007000602bc68d81228007001c00080af000608b45eb85db07a2045c20e875502a22d0a001c0070002000c058822d0e762f5a003c00d000202bc66d8006801b003c04e400781960332001c00b001e00140a8807d00062e5c00389b300c6024c3e640078016003c003800502a2000411382390b9631a45b68043001a004c0328bd6802708b459e400d815e07740a7809d0ef1001e005800502a2) (q (ReplayFast.packedGroup 2 0x1fba005c4d5176e1f5a001c0090006002c01a8057044e183c0208d1b0072053c008400b800e0014005800f801e1354009801d0089002e0038021000a145400588e309aa2edc02d400d800200b400b81eb045a2adc5ea400b800e00140448079003e01fa002c003000a147c27684d506ea191c324862b0c5a) (ReplayFast.packedGroup 1 0x24001803d0001000e0028003000e003a001c0050112001c1bb83b70a2a00140018817001610342058747001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19328 : (runProg 6 (evenMask 217) (s19328,get4 s19328 0) p19328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h32 h52 h56 h63 h64 h68 h76 h84 h89 h90 h94 h96 h107 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u25 := (R u89 Z1235 89)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19328 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5476 u91 91) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1361,Z6905,Z1361,Z1361⟩,⟨(R u62 Z2356 62),(R Z7738 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3708⟩,⟨⟨(R u71 Z328 71),(R Z5720 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1759,(R Z7080 u52 52),Z1759,Z1759⟩,Z2560,Z3885⟩,⟨⟨Z663,(R Z6557 u28 28),Z663,Z663⟩,⟨Z1948,Z7267,Z1948,Z1948⟩,(R (R u56 (R Z2902 u24 24) 56) u64 64),Z4562⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R (R Z6829 u24 24) u28 28) u68 68),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2136,Z7535,Z2136,Z2136⟩,Z3384,Z5040⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5525 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1553,(R Z6961 u28 28),Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R (R Z7764 u28 28) u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3756⟩,⟨⟨(R u71 Z368 71),Z5761,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1815 u107 107),(R Z7133 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2635 u52 52),(R Z4195 u91 91)⟩,⟨⟨(R u7 Z710 7),(R (R Z6737 u24 24) u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1968,Z7337,Z1968,Z1968⟩,(R u63 (R u57 Z3030 57) 63),Z4655⟩,⟨⟨Z1084,(R (R (R Z6846 u28 28) u52 52) u68 68),Z1084,Z1084⟩,⟨(R Z2188 u122 122),(R Z7591 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3455,(R Z5254 u117 117)⟩⟩,⟨⟨⟨Z194,(R Z5559 u93 93),Z194,Z194⟩,⟨(R u1 Z1666 1),(R Z6998 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z7800,Z2459,Z2459⟩,Z3809⟩,⟨⟨(R u12 Z499 12),(R (R Z5792 u107 107) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1846,(R Z7191 u24 24),Z1846,Z1846⟩,Z2735,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z6760 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1996 7),(R Z7441 u24 24),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3120 u122 122) u123 123),(R Z4956 u91 91)⟩,⟨⟨(R Z1126 u94 94),(R (R Z6867 u52 52) u68 68),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u12 Z2252 12),(R Z7648 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3589,(R Z5294 u117 117)⟩⟩,⟨⟨⟨Z293,(R Z5673 u107 107),Z293,Z293⟩,⟨Z1735,Z7038,Z1735,Z1735⟩,⟨Z2493,Z7843,Z2493,Z2493⟩,Z3863⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5833 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1898,(R (R Z7246 u24 24) u52 52),Z1898,Z1898⟩,(R u126 Z2815 126),Z4471⟩,⟨⟨(R u1 Z814 1),(R Z6789 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u56 Z2044 56),Z7465,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3302 126),(R Z5008 u117 117)⟩,⟨⟨(R u71 Z1172 71),Z6887,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7713 u24 24),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3651,(R Z5449 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5482 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z6912,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R u62 Z2364 62),(R Z7745 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3715⟩,⟨⟨(R u71 Z332 71),(R Z5728 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1763,(R Z7096 u24 24),Z1763,Z1763⟩,Z2598,(R Z4062 u91 91)⟩,⟨⟨Z679,(R Z6716 u68 68),Z679,Z679⟩,⟨Z1952,Z7274,Z1952,Z1952⟩,(R u57 Z2939 57),(R Z4594 u107 107)⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R Z6833 u24 24) u68 68),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z2159,Z7557,Z2159,Z2159⟩,Z3390,(R Z5212 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5530 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u63 Z1566 63),Z6974,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2407 63),(R (R Z7768 u28 28) u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3775⟩,⟨⟨(R u1 Z392 1),Z5766,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1819,Z7145,Z1819,Z1819⟩,(R (R Z2660 u113 113) u123 123),(R Z4218 u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z6741 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1973,(R Z7353 u28 28),Z1973,Z1973⟩,(R u57 Z3034 57),Z4675⟩,⟨⟨(R Z1102 u24 24),(R Z6851 u68 68),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2207,(R (R Z7595 u28 28) u52 52),Z2207,Z2207⟩,Z3510,Z5266⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5567 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1689 65),Z7012,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z7809,Z2472,Z2472⟩,Z3828⟩,⟨⟨(R (R (R (R Z543 u73 73) u76 76) u91 91) u107 107),(R Z5800 u107 107),(R (R (R (R Z543 u73 73) u76 76) u91 91) u107 107),(R (R (R (R Z543 u73 73) u76 76) u91 91) u107 107)⟩,⟨Z1856,Z7195,Z1856,Z1856⟩,(R Z2744 u61 61),(R Z4362 u91 91)⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R Z6767 u68 68),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u71 Z2012 71),(R Z7446 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 Z3192 62),(R (R Z4970 u93 93) u107 107)⟩,⟨⟨(R u7 Z1141 7),(R Z6874 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2256,(R (R Z7690 u24 24) u28 28),Z2256,Z2256⟩,Z3613,(R (R Z5419 u91 91) u93 93)⟩⟩,⟨⟨⟨Z297,(R Z5678 u107 107),Z297,Z297⟩,⟨Z1741,(R Z7043 u28 28),Z1741,Z1741⟩,Z2499,Z3873⟩,⟨⟨Z609,(R Z5848 u117 117),Z609,Z609⟩,⟨(R Z1920 u117 117),(R Z7250 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2825,Z4491⟩,⟨⟨(R u90 Z907 90),(R Z6798 u68 68),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2067,(R Z7484 u52 52),Z2067,Z2067⟩,Z3327,Z5016⟩,⟨⟨(R (R Z1229 u84 84) u96 96),(R Z6891 u28 28),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2318 u61 61),(R Z7717 u24 24),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3665,(R (R Z5455 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5488 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1471 u61 61),Z6923,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2377 126),(R (R Z7752 u28 28) u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3733⟩,⟨⟨(R u7 Z336 7),(R Z5739 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1788,(R (R Z7118 u24 24) u28 28),Z1788,Z1788⟩,(R (R Z2607 u113 113) u122 122),(R Z4068 u93 93)⟩,⟨⟨Z691,(R Z6723 u68 68),Z691,Z691⟩,⟨Z1956,Z7284,Z1956,Z1956⟩,(R u62 (R u57 Z2966 57) 62),(R Z4603 u107 107)⟩,⟨⟨Z1049,(R (R (R Z6837 u24 24) u52 52) u68 68),Z1049,Z1049⟩,⟨Z2173,(R (R Z7578 u24 24) u28 28),Z2173,Z2173⟩,Z3433,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5542 u93 93) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6978,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2423,Z7778,Z2423,Z2423⟩,Z3782⟩,⟨⟨(R u12 Z453 12),Z5772,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1825,Z7153,Z1825,Z1825⟩,(R (R Z2665 u113 113) u123 123),Z4248⟩,⟨⟨(R u7 Z725 7),(R Z6749 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1977,Z7384,Z1977,Z1977⟩,(R (R Z3094 u28 28) u64 64),(R Z4716 u117 117)⟩,⟨⟨Z1108,(R Z6857 u68 68),Z1108,Z1108⟩,⟨Z2243,Z7613,Z2243,Z2243⟩,Z3527,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5579 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1712,Z7021,Z1712,Z1712⟩,⟨Z2481,Z7823,Z2481,Z2481⟩,Z3833⟩,⟨⟨(R u12 Z550 12),Z5817,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1867 u68 68),(R Z7204 u24 24),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u62 Z2780 62),(R (R Z4386 u93 93) u107 107)⟩,⟨⟨(R u32 (R u12 Z777 12) 32),(R Z6773 u68 68),(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨(R u71 Z2019 71),(R (R Z7451 u28 28) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3202 126),(R Z4977 u93 93)⟩,⟨⟨(R u7 Z1148 7),(R Z6878 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2261 12),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3617,(R (R Z5423 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5689 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1749,(R Z7051 u52 52),Z1749,Z1749⟩,Z2503,Z3877⟩,⟨⟨(R (R Z646 u73 73) u93 93),(R Z6001 u68 68),(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z1924,(R (R Z7255 u28 28) u52 52),Z1924,Z1924⟩,(R u63 (R u56 Z2834 56) 63),(R Z4518 u107 107)⟩,⟨⟨(R (R Z913 u81 81) u84 84),(R (R Z6808 u28 28) u68 68),(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨(R Z2080 u120 120),(R Z7516 u24 24),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3337,(R Z5022 u107 107)⟩,⟨⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6895,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7727 u24 24),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3674,(R (R Z5464 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5495 u91 91) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u62 Z1510 62),Z6931,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2386 126),(R Z7760 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3739⟩,⟨⟨(R u7 Z343 7),(R Z5754 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1794,(R (R Z7126 u24 24) u52 52),Z1794,Z1794⟩,(R Z2612 u122 122),(R Z4107 u117 117)⟩,⟨⟨(R Z702 u94 94),(R Z6731 u68 68),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1961,(R Z7322 u28 28),Z1961,Z1961⟩,(R u57 Z3020 57),Z4631⟩,⟨⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z6841 u28 28) u68 68),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7587 u24 24),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3443,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5547 u93 93) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R Z6985 u24 24),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7793,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3803⟩,⟨⟨(R u90 Z486 90),Z5781,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1833,Z7163,Z1833,Z1833⟩,Z2706,(R Z4322 u91 91)⟩,⟨⟨(R u71 Z740 71),(R Z6755 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1987 7),Z7428,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3116,Z4935⟩,⟨⟨Z1118,(R Z6863 u68 68),Z1118,Z1118⟩,⟨Z2247,(R Z7632 u52 52),Z2247,Z2247⟩,Z3534,Z5287⟩⟩,⟨⟨⟨Z269,Z5665,Z269,Z269⟩,⟨Z1724,Z7026,Z1724,Z1724⟩,⟨Z2487,Z7827,Z2487,Z2487⟩,Z3859⟩,⟨⟨(R u12 Z557 12),Z5823,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1879,(R Z7241 u24 24),Z1879,Z1879⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z806 u76 76),(R Z6784 u68 68),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2030,(R Z7459 u52 52),Z2030,Z2030⟩,(R u63 Z3231 63),Z4995⟩,⟨⟨(R u71 Z1165 71),(R (R Z6883 u52 52) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2282,(R Z7704 u24 24),Z2282,Z2282⟩,Z3635,(R (R (R Z5427 u91 91) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5709,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1754,(R Z7072 u28 28),Z1754,Z1754⟩,(R u57 Z2509 57),Z3881⟩,⟨⟨Z652,(R (R Z6493 u24 24) u28 28),Z652,Z652⟩,⟨Z1937,Z7262,Z1937,Z1937⟩,(R (R Z2876 u120 120) u127 127),(R Z4539 u117 117)⟩,⟨⟨(R u20 Z926 20),(R (R Z6816 u52 52) u68 68),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u57 Z2089 57),(R Z7524 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375,(R Z5032 u117 117)⟩,⟨⟨(R u90 (R u89 Z1322 89) 90),(R Z6899 u52 52),(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7734 u28 28),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3690,(R Z5468 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1362 u25 25) u28 28),Z6909,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u62 Z2358 62),(R (R Z7739 u28 28) u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3710⟩,⟨⟨(R u71 Z329 71),Z5725,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1760,(R Z7084 u24 24),Z1760,Z1760⟩,(R Z2581 u52 52),Z3886⟩,⟨⟨Z673,(R Z6701 u52 52),Z673,Z673⟩,⟨Z1949,Z7268,Z1949,Z1949⟩,(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),Z4571⟩,⟨⟨(R u20 Z973 20),(R (R Z6830 u24 24) u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2138,Z7541,Z2138,Z2138⟩,Z3385,Z5049⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5526 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1554 32),Z6967,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2394 126),(R Z7765 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3759⟩,⟨⟨(R u71 Z369 71),Z5762,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1816 u107 107),(R (R Z7135 u28 28) u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2645,(R Z4199 u93 93)⟩,⟨⟨(R u7 Z713 7),(R (R Z6738 u28 28) u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1969,Z7338,Z1969,Z1969⟩,(R u63 (R u57 Z3031 57) 63),(R Z4658 u117 117)⟩,⟨⟨(R Z1098 u24 24),(R (R Z6847 u28 28) u68 68),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2194,(R Z7592 u28 28),Z2194,Z2194⟩,Z3456,Z5258⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5562 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z1672 1),Z7002,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,(R Z7801 u52 52),Z2461,Z2461⟩,Z3823⟩,⟨⟨(R u12 Z503 12),(R Z5794 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1847,(R Z7192 u28 28),Z1847,Z1847⟩,(R Z2740 u61 61),(R Z4342 u91 91)⟩,⟨⟨(R u71 Z749 71),(R Z6761 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1997 7),(R (R Z7442 u24 24) u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3121 u122 122) u123 123),(R Z4958 u91 91)⟩,⟨⟨(R Z1127 u94 94),(R Z6868 u68 68),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2253,Z7674,Z2253,Z2253⟩,Z3591,Z5296⟩⟩,⟨⟨⟨Z294,(R Z5674 u107 107),Z294,Z294⟩,⟨Z1736,Z7039,Z1736,Z1736⟩,⟨Z2495,(R Z7844 u52 52),Z2495,Z2495⟩,Z3864⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5838,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1902,(R Z7247 u24 24),Z1902,Z1902⟩,(R u126 Z2816 126),Z4475⟩,⟨⟨(R u1 Z823 1),(R Z6790 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u56 Z2047 56),Z7471,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127),Z5010⟩,⟨⟨(R u71 Z1174 71),Z6888,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2294 u76 76),(R Z7714 u24 24),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3656,(R (R Z5450 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5483 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1461,Z6916,Z1461,Z1461⟩,⟨(R u62 Z2365 62),(R Z7749 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3716⟩,⟨⟨(R u71 Z333 71),Z5730,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1764,(R Z7097 u28 28),Z1764,Z1764⟩,Z2599,(R Z4063 u91 91)⟩,⟨⟨Z680,(R Z6719 u68 68),Z680,Z680⟩,⟨Z1953,Z7275,Z1953,Z1953⟩,(R u57 Z2940 57),(R Z4598 u107 107)⟩,⟨⟨Z1023,(R (R Z6834 u24 24) u68 68),Z1023,Z1023⟩,⟨Z2160,(R Z7562 u52 52),Z2160,Z2160⟩,Z3424,(R Z5214 u91 91)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5534 u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),Z6975,(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨(R u63 Z2409 63),Z7769,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3776⟩,⟨⟨(R u1 Z398 1),Z5768,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1820,Z7146,Z1820,Z1820⟩,(R (R Z2661 u113 113) u123 123),Z4223⟩,⟨⟨(R u7 Z720 7),(R Z6743 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1974,(R Z7356 u28 28),Z1974,Z1974⟩,Z3071,(R Z4695 u117 117)⟩,⟨⟨Z1103,(R Z6852 u68 68),Z1103,Z1103⟩,⟨Z2210,(R Z7596 u28 28),Z2210,Z2210⟩,Z3515,Z5269⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5568 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1692 65),Z7016,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2475 u64 64),(R Z7810 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3829⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5802 u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1858,Z7198,Z1858,Z1858⟩,Z2772,(R Z4374 u93 93)⟩,⟨⟨(R u12 Z771 12),(R (R Z6768 u24 24) u68 68),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u71 Z2013 71),(R Z7448 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z3193 62),(R Z4971 u93 93)⟩,⟨⟨(R u7 Z1143 7),(R Z6875 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2257 12),(R (R Z7692 u24 24) u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3614,(R (R Z5420 u91 91) u93 93)⟩⟩,⟨⟨⟨Z298,Z5680,Z298,Z298⟩,⟨Z1743,Z7044,Z1743,Z1743⟩,Z2500,Z3874⟩,⟨⟨Z620,Z5855,Z620,Z620⟩,⟨(R Z1921 u117 117),(R Z7252 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u63 (R u56 Z2827 56) 63),Z4495⟩,⟨⟨(R u90 Z908 90),(R Z6799 u68 68),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2077 u120 120),(R Z7486 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3328,(R Z5017 u117 117)⟩,⟨⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6892,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2319 u61 61),(R Z7719 u24 24),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3670,(R Z5456 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5489 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1472 u25 25) u61 61),Z6926,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨(R u126 Z2380 126),(R Z7754 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3735⟩,⟨⟨(R u7 Z338 7),Z5745,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1790,(R Z7121 u24 24),Z1790,Z1790⟩,(R (R Z2608 u113 113) u122 122),(R Z4086 u107 107)⟩,⟨⟨Z693,(R Z6725 u68 68),Z693,Z693⟩,⟨Z1957,Z7287,Z1957,Z1957⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R (R Z6838 u24 24) u68 68),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨Z2175,(R Z7581 u24 24),Z2175,Z2175⟩,Z3434,(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5543 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6979,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2431,Z7779,Z2431,Z2431⟩,Z3783⟩,⟨⟨(R u90 Z483 90),Z5774,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1827,Z7154,Z1827,Z1827⟩,Z2694,(R (R Z4314 u91 91) u93 93)⟩,⟨⟨(R u71 Z733 71),(R Z6751 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1981 7),(R Z7400 u24 24),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4927⟩,⟨⟨Z1112,(R Z6858 u68 68),Z1112,Z1112⟩,⟨Z2244,Z7614,Z2244,Z2244⟩,Z3528,(R Z5279 u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z5582 u93 93) u117 117),Z247,Z247⟩,⟨Z1715,Z7023,Z1715,Z1715⟩,⟨Z2482,Z7824,Z2482,Z2482⟩,Z3835⟩,⟨⟨(R u12 Z551 12),Z5818,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1869 u68 68),(R Z7216 u24 24),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u62 Z2781 62),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z788,(R Z6780 u68 68),Z788,Z788⟩,⟨(R u71 Z2021 71),(R Z7452 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3207 126),Z4992⟩,⟨⟨(R u71 Z1158 71),(R (R Z6879 u52 52) u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2262 12),(R (R Z7696 u24 24) u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3618,(R (R Z5424 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5694 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1750,Z7056,Z1750,Z1750⟩,Z2504,Z3878⟩,⟨⟨(R Z647 u73 73),(R (R Z6021 u52 52) u68 68),(R Z647 u73 73),(R Z647 u73 73)⟩,⟨Z1925,(R Z7256 u28 28),Z1925,Z1925⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4519 u107 107)⟩,⟨⟨Z917,(R Z6810 u68 68),Z917,Z917⟩,⟨(R Z2081 u120 120),(R Z7518 u24 24),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3341,Z5029⟩,⟨⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z6896,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2344 u105 105) u125 125),(R (R Z7728 u24 24) u52 52),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3675,(R Z5465 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5499 u91 91) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z6936 u28 28),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u126 Z2388 126),(R (R Z7761 u28 28) u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3741⟩,⟨⟨(R u71 Z362 71),(R Z5755 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1803,(R Z7128 u28 28),Z1803,Z1803⟩,Z2613,Z4114⟩,⟨⟨(R Z703 u94 94),(R Z6732 u68 68),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1962,(R Z7333 u28 28),Z1962,Z1962⟩,(R u57 Z3021 57),Z4644⟩,⟨⟨(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R Z6843 u28 28) u68 68),(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R (R Z1075 u81 81) u93 93) u117 117)⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z7588 u28 28),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3446,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5552 u93 93) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R Z6986 u24 24),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7796 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3805⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z5784 u117 117),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨Z1836,(R Z7165 u52 52),Z1836,Z1836⟩,(R (R Z2715 u84 84) u120 120),(R Z4326 u91 91)⟩,⟨⟨(R u71 Z742 71),(R Z6756 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1990 7),(R (R Z7434 u24 24) u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3117,(R (R Z4952 u91 91) u93 93)⟩,⟨⟨Z1121,(R Z6864 u68 68),Z1121,Z1121⟩,⟨(R u12 Z2249 12),(R Z7634 u24 24),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3572,(R Z5288 u117 117)⟩⟩,⟨⟨⟨Z270,Z5667,Z270,Z270⟩,⟨Z1726,Z7027,Z1726,Z1726⟩,⟨Z2488,(R Z7828 u52 52),Z2488,Z2488⟩,Z3860⟩,⟨⟨(R u12 Z559 12),(R Z5824 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1893,(R Z7243 u24 24),Z1893,Z1893⟩,(R u62 Z2789 62),(R Z4414 u93 93)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z6785 u68 68),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z2032,Z7461,Z2032,Z2032⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4997⟩,⟨⟨(R u71 Z1167 71),Z6884,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2285,(R Z7705 u24 24),Z2285,Z2285⟩,Z3644,(R (R Z5429 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5710,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1755,Z7073,Z1755,Z1755⟩,(R u57 Z2512 57),Z3882⟩,⟨⟨Z653,(R Z6497 u24 24),Z653,Z653⟩,⟨Z1945,(R Z7263 u52 52),Z1945,Z1945⟩,(R (R Z2877 u117 117) u127 127),Z4548⟩,⟨⟨Z943,(R (R Z6818 u24 24) u68 68),Z943,Z943⟩,⟨(R u57 Z2093 57),(R Z7526 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3376,Z5034⟩,⟨⟨(R u90 Z1328 90),Z6900,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2348,(R Z7735 u28 28),Z2348,Z2348⟩,Z3691,(R (R Z5469 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5479 u91 91) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1363 u25 25) u28 28),Z6910,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u62 Z2360 62),(R Z7740 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3712⟩,⟨⟨(R u71 Z330 71),Z5726,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1761,Z7088,Z1761,Z1761⟩,(R Z2582 u52 52),Z3927⟩,⟨⟨Z676,(R Z6713 u68 68),Z676,Z676⟩,⟨Z1950,Z7269,Z1950,Z1950⟩,(R u57 Z2933 57),Z4582⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R Z6831 u24 24) u68 68),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z2151,Z7547,Z2151,Z2151⟩,Z3386,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5527 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6968,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2401,(R (R Z7766 u28 28) u52 52),Z2401,Z2401⟩,Z3762⟩,⟨⟨(R u71 Z370 71),Z5763,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1817 u107 107),Z7141,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2646,Z4207⟩,⟨⟨(R u7 Z714 7),(R Z6739 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1971,Z7339,Z1971,Z1971⟩,(R u57 Z3032 57),(R Z4659 u117 117)⟩,⟨⟨(R Z1100 u24 24),(R Z6848 u68 68),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2196,(R Z7593 u28 28),Z2196,Z2196⟩,Z3458,Z5260⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5564 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1674 1),Z7003,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,Z7804,Z2463,Z2463⟩,Z3826⟩,⟨⟨Z519,(R Z5796 u107 107),Z519,Z519⟩,⟨Z1850,Z7193,Z1850,Z1850⟩,(R Z2741 u61 61),(R Z4350 u91 91)⟩,⟨⟨(R u71 Z751 71),(R (R Z6762 u52 52) u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2007 71),(R Z7444 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3123 u122 122),(R Z4959 u91 91)⟩,⟨⟨(R Z1128 u94 94),(R Z6869 u68 68),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2254,Z7678,Z2254,Z2254⟩,Z3594,Z5305⟩⟩,⟨⟨⟨Z295,(R Z5675 u107 107),Z295,Z295⟩,⟨Z1739,Z7040,Z1739,Z1739⟩,Z2497,Z3866⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5839 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1908,(R Z7248 u28 28),Z1908,Z1908⟩,(R u126 Z2818 126),(R Z4478 u107 107)⟩,⟨⟨Z864,(R (R Z6791 u52 52) u68 68),Z864,Z864⟩,⟨(R u56 Z2050 56),Z7480,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3319,(R Z5012 u107 107)⟩,⟨⟨(R u71 Z1175 71),Z6889,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z7715 u24 24),Z2295,Z2295⟩,Z3658,(R Z5452 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z5484 u91 91) u117 117),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R Z1469 u25 25) u61 61),Z6920,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R u62 Z2367 62),(R Z7750 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3719⟩,⟨⟨Z334,(R Z5734 u117 117),Z334,Z334⟩,⟨Z1773,Z7100,Z1773,Z1773⟩,Z2602,(R Z4064 u91 91)⟩,⟨⟨Z683,(R (R Z6720 u24 24) u68 68),Z683,Z683⟩,⟨Z1954,Z7278,Z1954,Z1954⟩,(R u57 Z2945 57),(R Z4599 u107 107)⟩,⟨⟨Z1032,(R (R Z6835 u24 24) u68 68),Z1032,Z1032⟩,⟨Z2161,(R Z7566 u52 52),Z2161,Z2161⟩,Z3425,(R Z5215 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z5535 u93 93),Z88,Z88⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),Z6976,(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,⟨(R u63 Z2411 63),Z7772,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3778⟩,⟨⟨(R u1 Z402 1),Z5769,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1822,Z7147,Z1822,Z1822⟩,(R (R Z2663 u113 113) u123 123),Z4227⟩,⟨⟨(R u7 Z722 7),(R Z6744 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1975,(R Z7357 u28 28),Z1975,Z1975⟩,(R (R Z3092 u52 52) u64 64),Z4703⟩,⟨⟨Z1105,(R Z6853 u68 68),Z1105,Z1105⟩,⟨Z2212,Z7601,Z2212,Z2212⟩,Z3519,Z5270⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5570 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1698 65),Z7018,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),Z7812,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3830⟩,⟨⟨(R u12 Z547 12),(R (R Z5807 u107 107) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1861,Z7199,Z1861,Z1861⟩,(R u62 (R u56 Z2774 56) 62),(R Z4379 u93 93)⟩,⟨⟨(R u32 Z774 32),(R (R Z6769 u28 28) u68 68),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u71 Z2016 71),(R Z7449 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4972 u93 93)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6876 u52 52) u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2258 12),(R (R Z7693 u24 24) u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3615,(R (R Z5421 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5683 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1744,Z7048,Z1744,Z1744⟩,Z2501,Z3875⟩,⟨⟨Z621,(R Z5858 u117 117),Z621,Z621⟩,⟨(R Z1922 u117 117),(R Z7253 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u63 (R u56 Z2830 56) 63),(R Z4499 u117 117)⟩,⟨⟨Z909,(R Z6801 u68 68),Z909,Z909⟩,⟨Z2078,(R (R Z7512 u24 24) u28 28),Z2078,Z2078⟩,Z3333,Z5019⟩,⟨⟨(R (R Z1231 u84 84) u120 120),Z6893,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),(R Z7723 u24 24),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3671,(R Z5457 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5490 u91 91) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6928,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u126 Z2382 126),(R Z7756 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3737⟩,⟨⟨(R u7 Z339 7),(R Z5748 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1791,(R Z7123 u24 24),Z1791,Z1791⟩,(R (R Z2610 u113 113) u122 122),Z4092⟩,⟨⟨(R Z699 u94 94),(R Z6726 u68 68),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1959,(R Z7288 u52 52),Z1959,Z1959⟩,(R u62 (R u57 Z2971 57) 62),(R Z4614 u107 107)⟩,⟨⟨(R (R Z1072 u81 81) u117 117),(R (R Z6839 u28 28) u68 68),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨Z2177,(R Z7584 u24 24),Z2177,Z2177⟩,Z3437,(R (R Z5226 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5544 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),Z6981,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7787,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3787⟩,⟨⟨Z484,(R Z5775 u117 117),Z484,Z484⟩,⟨Z1829,(R Z7156 u52 52),Z1829,Z1829⟩,Z2695,(R (R Z4315 u91 91) u93 93)⟩,⟨⟨(R u71 Z736 71),(R (R Z6753 u24 24) u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1984 7),(R Z7412 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3114,Z4929⟩,⟨⟨Z1114,(R Z6859 u68 68),Z1114,Z1114⟩,⟨Z2245,Z7623,Z2245,Z2245⟩,Z3531,(R Z5280 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z5659 u117 117),Z267,Z267⟩,⟨Z1720,Z7024,Z1720,Z1720⟩,⟨Z2485,(R Z7825 u52 52),Z2485,Z2485⟩,Z3854⟩,⟨⟨(R u12 Z553 12),(R Z5819 u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1870 u68 68),(R Z7217 u28 28),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u62 (R u56 Z2783 56) 62),(R Z4403 u93 93)⟩,⟨⟨Z799,(R (R Z6782 u24 24) u68 68),Z799,Z799⟩,⟨(R u71 Z2022 71),Z7457,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4993 u107 107)⟩,⟨⟨(R u71 Z1161 71),(R Z6880 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2279,(R Z7701 u24 24),Z2279,Z2279⟩,Z3619,(R (R Z5425 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5698 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1752,Z7062,Z1752,Z1752⟩,Z2505,Z3879⟩,⟨⟨(R (R Z650 u73 73) u93 93),Z6149,(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,⟨Z1928,Z7258,Z1928,Z1928⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4526⟩,⟨⟨(R u20 Z919 20),(R Z6811 u68 68),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z2082 u120 120),(R (R Z7520 u24 24) u52 52),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3372,Z5030⟩,⟨⟨(R u90 (R u89 Z1316 89) 90),Z6897,(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,⟨(R Z2345 u125 125),(R (R Z7732 u24 24) u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3677,(R Z5466 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5504 u91 91) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6940,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u126 Z2390 126),(R Z7762 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3752⟩,⟨⟨(R u71 Z363 71),(R Z5756 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1813 u107 107),(R Z7130 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2626,Z4116⟩,⟨⟨(R Z704 u94 94),(R Z6733 u68 68),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1963,Z7335,Z1963,Z1963⟩,(R u57 Z3022 57),Z4650⟩,⟨⟨Z1076,(R (R Z6844 u28 28) u68 68),Z1076,Z1076⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z7589 u28 28),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3451,Z5251⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5553 u93 93) u107 107),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1659,(R Z6988 u24 24),Z1659,Z1659⟩,⟨Z2454,Z7798,Z2454,Z2454⟩,Z3806⟩,⟨⟨Z493,(R Z5790 u107 107),Z493,Z493⟩,⟨(R Z1844 u52 52),Z7176,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z2717 u84 84) u120 120),(R Z4330 u91 91)⟩,⟨⟨(R u71 Z745 71),(R Z6757 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1993 7),(R Z7435 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3118 u122 122) u123 123),(R Z4954 u91 91)⟩,⟨⟨(R Z1123 u94 94),(R Z6865 u68 68),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2250,(R Z7639 u24 24),Z2250,Z2250⟩,Z3574,Z5290⟩⟩,⟨⟨⟨Z287,(R Z5668 u117 117),Z287,Z287⟩,⟨Z1729,Z7033,Z1729,Z1729⟩,⟨Z2489,(R Z7830 u52 52),Z2489,Z2489⟩,Z3861⟩,⟨⟨(R u12 Z561 12),Z5826,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1894,(R Z7244 u24 24),Z1894,Z1894⟩,(R u62 Z2790 62),(R Z4415 u93 93)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z6786 u68 68),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z2041,Z7463,Z2041,Z2041⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5004⟩,⟨⟨(R u71 Z1169 71),Z6885,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7707 u24 24),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3645,(R (R Z5445 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5713 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1757,Z7075,Z1757,Z1757⟩,(R u57 Z2515 57),Z3883⟩,⟨⟨Z654,(R (R Z6525 u24 24) u52 52),Z654,Z654⟩,⟨Z1946,Z7265,Z1946,Z1946⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z4554 u107 107)⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R Z6821 u68 68),(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨(R u57 Z2095 57),(R Z7527 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3380,Z5037⟩,⟨⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6901,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),(R Z7736 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3696,(R Z5471 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5481 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6911,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u62 Z2362 62),(R Z7743 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3713⟩,⟨⟨(R u71 Z331 71),Z5727,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1762,Z7090,Z1762,Z1762⟩,(R Z2586 u52 52),(R Z3939 u107 107)⟩,⟨⟨Z677,(R Z6715 u68 68),Z677,Z677⟩,⟨Z1951,Z7273,Z1951,Z1951⟩,(R u57 Z2935 57),(R Z4590 u107 107)⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R Z6832 u24 24) u68 68),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z2157,Z7548,Z2157,Z2157⟩,Z3388,(R (R Z5208 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5528 u93 93) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6973,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u63 Z2404 63),(R Z7767 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3763⟩,⟨⟨(R u1 Z389 1),(R Z5764 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1818,Z7142,Z1818,Z1818⟩,Z2649,Z4215⟩,⟨⟨(R u7 Z716 7),(R Z6740 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1972,Z7342,Z1972,Z1972⟩,(R u57 Z3033 57),Z4666⟩,⟨⟨Z1101,(R Z6849 u68 68),Z1101,Z1101⟩,⟨Z2198,(R Z7594 u28 28),Z2198,Z2198⟩,Z3501,Z5263⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5566 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1675 1),Z7010,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2469,Z7808,Z2469,Z2469⟩,Z3827⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u107 107),(R Z5797 u107 107),(R (R (R Z541 u73 73) u76 76) u107 107),(R (R (R Z541 u73 73) u76 76) u107 107)⟩,⟨Z1852,Z7194,Z1852,Z1852⟩,(R Z2743 u61 61),(R Z4351 u91 91)⟩,⟨⟨Z758,(R Z6764 u68 68),Z758,Z758⟩,⟨(R u71 Z2010 71),(R Z7445 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z3191 62),(R Z4961 u91 91)⟩,⟨⟨Z1129,(R (R Z6872 u52 52) u68 68),Z1129,Z1129⟩,⟨(R u12 Z2255 12),(R (R Z7688 u24 24) u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3596,(R Z5308 u117 117)⟩⟩,⟨⟨⟨Z296,(R (R Z5676 u107 107) u117 117),Z296,Z296⟩,⟨Z1740,(R Z7042 u24 24),Z1740,Z1740⟩,Z2498,Z3868⟩,⟨⟨Z599,(R Z5843 u117 117),Z599,Z599⟩,⟨Z1919,(R Z7249 u28 28),Z1919,Z1919⟩,(R (R Z2821 u117 117) u120 120),Z4486⟩,⟨⟨(R u20 Z877 20),(R (R Z6796 u28 28) u68 68),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2052,Z7483,Z2052,Z2052⟩,Z3321,Z5013⟩,⟨⟨Z1177,(R Z6890 u24 24),Z1177,Z1177⟩,⟨Z2310,(R (R Z7716 u24 24) u52 52),Z2310,Z2310⟩,Z3663,(R Z5454 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5486 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z6921 u24 24),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R u62 Z2368 62),(R Z7751 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3722⟩,⟨⟨(R u7 Z335 7),Z5736,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1787,Z7102,Z1787,Z1787⟩,Z2605,(R Z4067 u93 93)⟩,⟨⟨Z689,(R (R Z6721 u28 28) u68 68),Z689,Z689⟩,⟨Z1955,Z7283,Z1955,Z1955⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R Z4602 u107 107)⟩,⟨⟨Z1046,(R (R Z6836 u24 24) u68 68),Z1046,Z1046⟩,⟨Z2162,(R Z7568 u28 28),Z2162,Z2162⟩,Z3427,(R Z5216 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5538 u93 93) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),Z6977,(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,⟨(R u63 Z2413 63),Z7777,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3780⟩,⟨⟨Z440,(R Z5770 u117 117),Z440,Z440⟩,⟨Z1823,Z7148,Z1823,Z1823⟩,(R Z2664 u123 123),Z4235⟩,⟨⟨(R u7 Z723 7),(R (R Z6746 u52 52) u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1976,(R Z7358 u28 28),Z1976,Z1976⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4715 u117 117)⟩,⟨⟨Z1106,(R Z6856 u68 68),Z1106,Z1106⟩,⟨Z2242,Z7607,Z2242,Z2242⟩,Z3524,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5573 u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7019,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2480 u64 64),(R Z7813 u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3832⟩,⟨⟨(R u12 Z548 12),(R (R Z5812 u107 107) u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1866 u68 68),(R Z7200 u52 52),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u62 Z2777 62),(R Z4380 u93 93)⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R Z6772 u68 68),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨(R u71 Z2018 71),(R Z7450 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3201 126),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z6877 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2260 12),(R (R Z7694 u24 24) u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3616,(R (R (R Z5422 u91 91) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5688,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1746,Z7049,Z1746,Z1746⟩,Z2502,Z3876⟩,⟨⟨Z629,(R Z5864 u117 117),Z629,Z629⟩,⟨(R Z1923 u117 117),(R Z7254 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u63 (R u56 Z2833 56) 63),Z4506⟩,⟨⟨(R u90 Z910 90),(R (R Z6807 u24 24) u68 68),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2079 u120 120),(R Z7515 u24 24),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3335,(R Z5021 u107 107)⟩,⟨⟨(R (R Z1232 u96 96) u120 120),Z6894,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2336,(R (R Z7725 u24 24) u52 52),Z2336,Z2336⟩,Z3672,(R Z5459 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5494 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 Z1509 62),Z6929,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2384 126),(R Z7759 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3738⟩,⟨⟨(R u7 Z341 7),(R Z5753 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1792,(R Z7124 u24 24),Z1792,Z1792⟩,(R (R Z2611 u113 113) u122 122),Z4103⟩,⟨⟨(R Z701 u94 94),(R (R Z6729 u52 52) u68 68),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1960,(R Z7290 u52 52),Z1960,Z1960⟩,(R u63 (R u57 Z3019 57) 63),(R Z4615 u107 107)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z6840 u28 28) u68 68),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2180,(R (R Z7586 u24 24) u52 52),Z2180,Z2180⟩,Z3439,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5546 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z6984 u24 24),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7791,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3801⟩,⟨⟨(R u90 Z485 90),(R Z5779 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1831,Z7158,Z1831,Z1831⟩,Z2700,(R (R Z4316 u91 91) u93 93)⟩,⟨⟨(R u71 Z739 71),(R (R Z6754 u28 28) u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1986 7),(R Z7413 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3115,Z4930⟩,⟨⟨Z1115,(R (R Z6861 u52 52) u68 68),Z1115,Z1115⟩,⟨(R u12 Z2246 12),(R Z7628 u52 52),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3533,Z5285⟩⟩,⟨⟨⟨Z268,(R Z5663 u107 107),Z268,Z268⟩,⟨Z1723,(R Z7025 u52 52),Z1723,Z1723⟩,⟨Z2486,Z7826,Z2486,Z2486⟩,Z3858⟩,⟨⟨(R u12 Z555 12),Z5821,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1871,(R (R Z7238 u24 24) u28 28),Z1871,Z1871⟩,(R u62 (R u56 Z2786 56) 62),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z6783 u28 28) u68 68),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z2023 71),Z7458,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 Z3229 63),Z4994⟩,⟨⟨(R u71 Z1163 71),(R (R Z6881 u52 52) u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2280,(R (R Z7703 u24 24) u52 52),Z2280,Z2280⟩,Z3620,(R (R Z5426 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5703 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1753,(R Z7071 u24 24),Z1753,Z1753⟩,Z2506,Z3880⟩,⟨⟨(R (R Z651 u73 73) u93 93),(R Z6305 u24 24),(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1931,Z7261,Z1931,Z1931⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4535⟩,⟨⟨(R u20 Z922 20),(R Z6813 u68 68),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u57 Z2086 57),(R Z7522 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373,Z5031⟩,⟨⟨(R u90 (R u89 Z1317 89) 90),Z6898,(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7733 u28 28),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3689,(R Z5467 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5523 u93 93) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 Z1520 62),Z6942,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),(R Z7763 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3754⟩,⟨⟨(R u71 Z364 71),(R (R Z5757 u107 107) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1814,(R Z7132 u28 28),Z1814,Z1814⟩,Z2632,(R Z4194 u91 91)⟩,⟨⟨Z705,(R Z6735 u68 68),Z705,Z705⟩,⟨Z1966,Z7336,Z1966,Z1966⟩,(R u63 (R u57 Z3029 57) 63),Z4654⟩,⟨⟨Z1082,(R (R Z6845 u28 28) u68 68),Z1082,Z1082⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7590 u28 28),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3452,Z5253⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5554 u93 93) u107 107),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u1 Z1663 1),(R Z6997 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2456,Z7799,Z2456,Z2456⟩,Z3808⟩,⟨⟨(R u12 Z497 12),(R Z5791 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1845,Z7189,Z1845,Z1845⟩,(R (R Z2718 u84 84) u120 120),(R Z4331 u91 91)⟩,⟨⟨(R u71 Z746 71),(R Z6759 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1995 7),(R Z7437 u24 24),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3119 u122 122) u123 123),(R Z4955 u91 91)⟩,⟨⟨(R Z1124 u94 94),(R Z6866 u68 68),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u12 Z2251 12),(R Z7643 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3575,Z5292⟩⟩,⟨⟨⟨Z291,(R Z5672 u107 107),Z291,Z291⟩,⟨Z1732,Z7035,Z1732,Z1732⟩,⟨Z2491,Z7833,Z2491,Z2491⟩,Z3862⟩,⟨⟨(R u12 Z564 12),(R Z5828 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1897,(R Z7245 u24 24),Z1897,Z1897⟩,(R u62 Z2792 62),(R Z4416 u93 93)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6788 u68 68),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u56 Z2042 56),Z7464,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5005⟩,⟨⟨(R u71 Z1171 71),Z6886,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7708 u24 24),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3647,(R Z5447 u91 91)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5715,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1758,Z7078,Z1758,Z1758⟩,(R u57 Z2518 57),Z3884⟩,⟨⟨Z657,(R Z6553 u28 28),Z657,Z657⟩,⟨Z1947,Z7266,Z1947,Z1947⟩,(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z4555 u107 107)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R Z6823 u68 68),(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,⟨(R u57 Z2097 57),(R Z7530 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3382,(R Z5038 u117 117)⟩,⟨⟨Z1358,Z6904,Z1358,Z1358⟩,⟨(R u62 Z2354 62),(R Z7737 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3707,(R (R Z5474 u91 91) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19328 ok19328)
