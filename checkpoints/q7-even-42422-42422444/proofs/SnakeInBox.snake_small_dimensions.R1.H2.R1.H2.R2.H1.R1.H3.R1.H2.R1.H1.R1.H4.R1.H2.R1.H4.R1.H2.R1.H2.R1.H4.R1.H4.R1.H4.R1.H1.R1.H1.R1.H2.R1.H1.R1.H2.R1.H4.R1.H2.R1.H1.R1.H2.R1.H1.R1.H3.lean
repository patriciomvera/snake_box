import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s22773 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822320301741961707564) (lf 90117) (lf 90117)) (node (lf 1507506) (lf 1130514568285077542) (lf 1507506) (lf 1507506)) (node (lf 1008925627905638600) (lf 972886383511928902) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3244363)) (node (node (lf 1155211) (lf 1026943872557416544) (lf 1155211) (lf 1155211)) (node (lf 125908377215173) (lf 675614716265152520) (lf 125908377215173) (lf 125908377215173)) (lf 15504023779) (lf 100066028249116)) (node (node (lf 963870385950048390) (lf 1026930673317609544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112163810721930) (lf 675616915288408076) (lf 112163810721930) (lf 112163810721930)) (lf 1957999) (lf 1117015861950873696)) (node (node (lf 1324114368224616454) (lf 138000118751274) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 119311307530437) (lf 972878684648833046) (lf 119311307530437) (lf 119311307530437)) (lf 909407) (lf 1035913683048022044))) (node (node (node (lf 1335431) (lf 8486457131592242069548) (lf 1335431) (lf 1335431)) (node (lf 136902151184567) (lf 1130522265537675312) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869901) (lf 8781560015069509140550) (lf 6241869901) (lf 6241869901)) (lf 3391835)) (node (node (lf 7527046286980976582794) (lf 1117002671636545608) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 98530627489893313900199942) (lf 6494019600652427411464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906676901) (lf 918828891043889196)) (node (node (lf 86871888846986) (lf 1035940071327088716) (lf 86871888846986) (lf 86871888846986)) (node (lf 990904631520952460) (lf 882806691430170636) (lf 990904631520952460) (lf 990904631520952460)) (lf 13651122103079349665842) (lf 774704903854850076)) (node (node (lf 95669055742090) (lf 1130525561388253192) (lf 95669055742090) (lf 95669055742090)) (node (lf 119311441748167) (lf 7305658340891777351716) (lf 119311441748167) (lf 119311441748167)) (lf 3178765) (lf 125356540198952))) (node (node (node (lf 2483200005) (lf 116561118937172) (lf 2483200005) (lf 2483200005)) (node (lf 17181450424) (lf 138004682096720) (lf 17181450424) (lf 17181450424)) (lf 53332690034775) (lf 3359083)) (node (node (lf 1695919) (lf 1008923977160851542) (lf 1695919) (lf 1695919)) (node (lf 40136939708425) (lf 8191237149027105013768) (lf 40136939708425) (lf 40136939708425)) (lf 131407143297191) (lf 112163072041036)) (node (node (lf 794653) (lf 1026937269984641108) (lf 794653) (lf 794653)) (node (lf 13893198023) (lf 891797393312530452) (lf 13893198023) (lf 13893198023)) (lf 991351) (lf 918839887569453084)) (node (node (lf 130303739076749) (lf 138003608223764) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798001593970114710) (lf 8781415882289246978086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178789) (lf 1008918473160097832))) (node (node (node (lf 1237127) (lf 1008918478931624012) (lf 1237127) (lf 1237127)) (node (lf 1613893) (lf 747672307484491784) (lf 1613893) (lf 1613893)) (lf 53332690018385) (lf 3187075)) (node (node (lf 1204243) (lf 136352327729258) (lf 1204243) (lf 1204243)) (node (lf 119310502109321) (lf 747674506507747340) (lf 119310502109321) (lf 119310502109321)) (lf 13355938164705535475754) (lf 136352327884920)) (node (node (lf 15235113123) (lf 1008923971389489238) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 891820483057057812) (lf 1728595) (lf 1728595)) (lf 206716307144792) (lf 8265060165114212745244)) (node (node (lf 167129056116752) (lf 1130512368456482842) (lf 167129056116752) (lf 167129056116752)) (node (lf 5973385289) (lf 999900283755282474) (lf 5973385289) (lf 5973385289)) (lf 3244337) (lf 900819992575541292)))) (node (node (node (node (lf 286731) (lf 9150485875051465343020) (lf 286731) (lf 286731)) (node (lf 101717107957911) (lf 1130534359494672422) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 118759604551760) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211601)) (node (node (lf 1155085) (lf 125356540248164) (lf 1155085) (lf 1155085)) (node (lf 125907840311429) (lf 7969687068957837836296) (lf 125907840311429) (lf 125907840311429)) (lf 15504007331) (lf 918820095219302428)) (node (node (lf 188425) (lf 7896161338824648720460) (lf 188425) (lf 188425)) (node (lf 59928820162635) (lf 828747003226963980) (lf 59928820162635) (lf 59928820162635)) (lf 16040911055) (lf 1117019159478976523)) (node (node (lf 1035923583015338118) (lf 1130485978969063432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118761551708356) (lf 882787995705966614) (lf 118761551708356) (lf 118761551708356)) (lf 17249018049) (lf 1008892085552283676))) (node (node (node (lf 1597579) (lf 9150548925446248644652) (lf 1597579) (lf 1597579)) (node (lf 499739) (lf 1130522266879852612) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 8781623065464292442182) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 1187975) (lf 1026932878112227404) (lf 1187975) (lf 1187975)) (node (lf 118211393167559) (lf 7305703361494888349704) (lf 118211393167559) (lf 118211393167559)) (lf 56631493189671) (lf 12886392843)) (node (node (lf 1946378261) (lf 8486511192379956658252) (lf 1946378261) (lf 1946378261)) (node (lf 1062970472097415308) (lf 909804095912099852) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2023603) (lf 9150359765465805717532)) (node (node (lf 26941055131685) (lf 1130493675819008012) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804250415303) (lf 8781415881189735350308) (lf 135804250415303) (lf 135804250415303)) (lf 3162383) (lf 112163071557672))) (node (node (node (lf 11074084997) (lf 125357211959396) (lf 11074084997) (lf 11074084997)) (node (lf 4765294659) (lf 630578715964833800) (lf 4765294659) (lf 4765294659)) (lf 6376087639) (lf 3285391)) (node (node (lf 139277) (lf 125357211287642) (lf 139277) (lf 139277)) (node (lf 48933703852101) (lf 8781541966586139164680) (lf 48933703852101) (lf 48933703852101)) (lf 2040039) (lf 12885639179)) (node (node (lf 2885984291) (lf 8486511196778003169364) (lf 2885984291) (lf 2885984291)) (node (lf 16040714439) (lf 765702099425329172) (lf 16040714439) (lf 16040714439)) (lf 974935) (lf 1026926278626541596)) (node (node (lf 1062944631225090188) (lf 1130496975025029142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882133) (lf 882806693175001126) (lf 66526426882133) (lf 66526426882133)) (lf 3260711) (lf 1117004865827602472))) (node (node (node (lf 4899282953) (lf 1008922876978135124) (lf 4899282953) (lf 4899282953)) (node (lf 46734143692805) (lf 891787497707831304) (lf 46734143692805) (lf 46734143692805)) (lf 123710025212121) (lf 3416479)) (node (node (lf 5570224147) (lf 9150503904843137646664) (lf 5570224147) (lf 5570224147)) (node (lf 1663051) (lf 882782497342128140) (lf 1663051) (lf 1663051)) (lf 7315742821) (lf 1117002668079775816)) (node (node (lf 88255274378863047984037892) (lf 1026943867054456922) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430150867) (lf 972886377069330452) (lf 14430150867) (lf 14430150867)) (lf 893021) (lf 9150503880653881835548)) (node (node (lf 12953460909) (lf 1130525562596212762) (lf 12953460909) (lf 12953460909)) (node (lf 8120967257) (lf 7969903260431649685546) (lf 8120967257) (lf 8120967257)) (lf 3547567) (lf 1026920782142144556)))) (node (node (node (node (lf 548899) (lf 8265060173910305767468) (lf 548899) (lf 548899)) (node (lf 828762948696850582) (lf 1130514568553513002) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 50033349713947) (lf 891820483728162884) (lf 50033349713947) (lf 50033349713947)) (lf 3391829)) (node (node (lf 81000834017446539126980612) (lf 136351656640618) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8412634141899923931268) (lf 7305649318299359805448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13134604257418382426148) (lf 1116978478823964700)) (node (node (lf 729109) (lf 8486457149184428113996) (lf 729109) (lf 729109)) (node (lf 59928820162629) (lf 693631313797922828) (lf 59928820162629) (lf 59928820162629)) (lf 1958065) (lf 954848888546983964)) (node (node (lf 22542605918217) (lf 1130496974085505032) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232775721031) (lf 7453223280784909303834) (lf 52232775721031) (lf 52232775721031)) (lf 3187075) (lf 1116978477548781596))) (node (node (node (lf 7158066364012550996100) (lf 1116987273641672748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422904347) (lf 1130522267014070342) (lf 3422904347) (lf 3422904347)) (node (lf 15101305045) (lf 1071975465952673872) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 1302667) (lf 963886881375436884) (lf 1302667) (lf 1302667)) (node (lf 7896134315035445444742) (lf 891813890416492552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040911075) (lf 123157517230176)) (node (node (lf 10537353356) (lf 9150611993433217990732) (lf 10537353356) (lf 10537353356)) (node (lf 6376005711) (lf 82468740972564) (lf 6376005711) (lf 6376005711)) (lf 1859795) (lf 954863187030343708)) (node (node (lf 90673421238059478307651620) (lf 137998105182220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118211661586583) (lf 7969876235535350530084) (lf 118211661586583) (lf 118211661586583)) (lf 3293455) (lf 136352327729192))) (node (node (node (lf 13221798021) (lf 918844287360794696) (lf 13221798021) (lf 13221798021)) (node (lf 13624713411) (lf 6272523563778688778248) (lf 13624713411) (lf 13624713411)) (lf 123160269340878) (lf 3391859)) (node (node (lf 3288473609) (lf 1026943873228505184) (lf 3288473609) (lf 3288473609)) (node (lf 12101460469257547055112) (lf 999873890375827464) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1876169) (lf 125357211287563)) (node (node (lf 11208532131) (lf 9150611997831264501844) (lf 11208532131) (lf 11208532131)) (node (lf 53331750395977) (lf 891803990382395412) (lf 53331750395977) (lf 53331750395977)) (lf 16577781975) (lf 7527172387765978988572)) (node (node (lf 16040468655) (lf 137998776270870) (lf 16040468655) (lf 16040468655)) (node (lf 6510288983) (lf 972878685722574886) (lf 6510288983) (lf 6510288983)) (lf 3244331) (lf 116555346772008))) (node (node (node (lf 900799099506311300) (lf 1117009268035223636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 112713432342723) (lf 999873890375335944) (lf 112713432342723) (lf 112713432342723)) (lf 1153045214564942040) (lf 3359103)) (node (node (lf 12013756563) (lf 9150539933640156676168) (lf 12013756563) (lf 12013756563)) (node (lf 99739700883462732043010058) (lf 972854491231715340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315693613) (lf 1026938369496236039)) (node (node (lf 11611185285) (lf 125351439925338) (lf 11611185285) (lf 11611185285)) (node (lf 14430134419) (lf 7453178242589612261398) (lf 14430134419) (lf 14430134419)) (lf 2105595) (lf 8486457122796149047324)) (node (node (lf 1466419) (lf 1130514568150859812) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 8191327243009885143088) (lf 136903762043093) (lf 136903762043093)) (lf 3211591) (lf 918839888643194924)))) (node (node (node (node (lf 1204357) (lf 9150503889449974857772) (lf 1204357) (lf 1204357)) (node (lf 1107986675685179542) (lf 1130534359763107882) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765561280206010400794) (lf 8191327254005001420868) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3408215)) (node (node (lf 112711552966797) (lf 109964048416840) (lf 112711552966797) (lf 112711552966797)) (node (lf 1630279) (lf 7305658325498614562824) (lf 1630279) (lf 1630279)) (lf 15369789637) (lf 126453166161960)) (node (node (lf 6107144219) (lf 963882477557563468) (lf 6107144219) (lf 6107144219)) (node (lf 121509793849541) (lf 7453232280287582666764) (lf 121509793849541) (lf 121509793849541)) (lf 974947) (lf 819749700650762268)) (node (node (lf 1400875) (lf 1130512367248523272) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 7453277323980437848090) (lf 52232641372183) (lf 52232641372183)) (lf 3350935) (lf 1026915279751708712))) (node (node (node (lf 4630585349) (lf 9150611975841031946284) (lf 4630585349) (lf 4630585349)) (node (lf 4094009373) (lf 1130525565817438282) (lf 4094009373) (lf 4094009373)) (lf 14832803997) (lf 3457381)) (node (node (lf 1433735) (lf 1035944475413495892) (lf 1433735) (lf 1433735)) (node (lf 8486466157489704943750) (lf 7305793433487435923464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911015) (lf 12214919274)) (node (node (lf 14765236364) (lf 8412679184486756958292) (lf 14765236364) (lf 14765236364)) (node (lf 7449731147) (lf 747682203089190932) (lf 7449731147) (lf 7449731147)) (lf 991349) (lf 1035927980323160092)) (node (node (lf 97318390292621) (lf 137999044263956) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191327264458147414166) (lf 972867685371740196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195163) (lf 1026930672914726952))) (node (node (node (lf 188423) (lf 109963377459272) (lf 188423) (lf 188423)) (node (lf 14161600707) (lf 630578719991365640) (lf 14161600707) (lf 14161600707)) (lf 1008928926440472734) (lf 3424633)) (node (node (lf 5436219409) (lf 1035953271506518116) (lf 5436219409) (lf 5436219409)) (node (lf 14564270279) (lf 8781650052977196253192) (lf 14564270279) (lf 14564270279)) (lf 61030211084363) (lf 12885770251)) (node (node (lf 11476983971) (lf 1026938369496268886) (lf 11476983971) (lf 11476983971)) (node (lf 12396576851988690042896) (lf 972874282441244692) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2039929) (lf 9150485866255372320796)) (node (node (lf 1450033) (lf 1130494776270176282) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 891803991053746214) (lf 53332287332425) (lf 53332287332425)) (lf 3457325) (lf 136347495645224))) (node (node (node (lf 106507) (lf 125356540199002) (lf 106507) (lf 106507)) (node (lf 125908377182403) (lf 6493929528659879837704) (lf 125908377182403) (lf 125908377182403)) (lf 1859683) (lf 9060024331)) (node (node (lf 118209782145171) (lf 9150548940839411433544) (lf 118209782145171) (lf 118209782145171)) (node (lf 113813212455107) (lf 6272568601973985820684) (lf 113813212455107) (lf 113813212455107)) (lf 1941677) (lf 136347495645191)) (node (node (lf 1026915284114751620) (lf 1026943867457142880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726248130400632900) (lf 6494019608349008805910) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105565) (lf 8265105201110486532124)) (node (node (lf 12282388643) (lf 1130500274633703462) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493385) (lf 972885284000301124) (lf 123709622493385) (lf 123709622493385)) (lf 3342663) (lf 1026926279700283436))))) (node (node (node (node (node (lf 286725) (lf 8265042159511796252716) (lf 286725) (lf 286725)) (node (lf 1458340) (lf 137999850012710) (lf 1458340) (lf 1458340)) (node (lf 1117015867454570708) (lf 999907981276201030) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391821)) (node (node (lf 1269899) (lf 1035951071812173920) (lf 1269899) (lf 1269899)) (node (lf 117111478853765) (lf 7969669054559328321544) (lf 117111478853765) (lf 117111478853765)) (lf 15369789635) (lf 105563586355228)) (node (node (lf 963870386419851398) (lf 9150611991234194735176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 113263322349706) (lf 6051225687487578062860) (lf 113263322349706) (lf 113263322349706)) (lf 7449960551) (lf 1035953265466703883)) (node (node (lf 1324114368157466630) (lf 1130480481410842632) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 121510599237829) (lf 999900282413105174) (lf 121510599237829) (lf 121510599237829)) (lf 210014640652382) (lf 85769021243420))) (node (node (node (lf 1597575) (lf 954857686116761644) (lf 1597575) (lf 1597575)) (node (lf 16711688377) (lf 1130525564072607792) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 972886377069412422) (lf 6241869853) (lf 6241869853)) (lf 3440987)) (node (node (lf 7527046286980775231620) (lf 954875284074168396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 98531217785703672605851654) (lf 7453250292487068925960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15369543845) (lf 963864887317676076)) (node (node (lf 85772310036618) (lf 112157300310092) (lf 85772310036618) (lf 85772310036618)) (node (lf 1062962225558880396) (lf 909828289194442764) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056439) (lf 8264916049926136627228)) (node (node (lf 94569476931722) (lf 1130534357481406472) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311441748119) (lf 7969741127546529169444) (lf 119311441748119) (lf 119311441748119)) (lf 3195149) (lf 12214681640))) (node (node (node (lf 4630683653) (lf 117660630564950) (lf 4630683653) (lf 4630683653)) (node (lf 17181450416) (lf 1130525566756962392) (lf 17181450416) (lf 17181450416)) (lf 6510338139) (lf 3391851)) (node (node (lf 7600842271574581133446) (lf 1026938375670366294) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 48933703852103) (lf 891787498379329544) (lf 48933703852103) (lf 48933703852103)) (lf 9076870067985174806694) (lf 116561118552148)) (node (node (lf 158336117080080) (lf 116555346821204) (lf 158336117080080) (lf 158336117080080)) (node (lf 14966972619) (lf 909811792090447892) (lf 14966972619) (lf 14966972619)) (lf 8121147495) (lf 954868684588482588)) (node (node (lf 792728653582860428) (lf 1130488178931875862) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 828759099599880230) (lf 1777753) (lf 1777753)) (lf 3227941) (lf 1026932871938015272))) (node (node (node (lf 1368199) (lf 1035940076695896140) (lf 1368199) (lf 1368199)) (node (lf 46734412161093) (lf 792708304429285384) (lf 46734412161093) (lf 46734412161093)) (lf 6510338129) (lf 3219847)) (node (node (lf 3422724115) (lf 7896125307828606435400) (lf 3422724115) (lf 3422724115)) (node (lf 13490495625) (lf 765688905285664780) (lf 13490495625) (lf 13490495625)) (lf 13355938164705535279146) (lf 963880280480464968)) (node (node (lf 1351717) (lf 9150593984532266614870) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 972885277557686292) (lf 5839167571) (lf 5839167571)) (lf 16712130745) (lf 8412634117704157593628)) (node (node (lf 167129056083984) (lf 1130514567479771162) (lf 167129056083984) (lf 167129056083984)) (node (lf 8120901717) (lf 7453367404769078444074) (lf 8120901717) (lf 8120901717)) (lf 3309873) (lf 918834391085056044)))) (node (node (node (node (lf 548875) (lf 7822338316140471222316) (lf 548875) (lf 548875)) (node (lf 101717107859607) (lf 1130500274902138922) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189259) (lf 999917876880851032) (lf 52233044189259) (lf 52233044189259)) (lf 3244369)) (node (node (lf 42334217805837) (lf 1117018064128245860) (lf 42334217805837) (lf 42334217805837)) (node (lf 125908377182341) (lf 8191047997842755108872) (lf 125908377182341) (lf 125908377182341)) (lf 1035953273856082082) (lf 954848892238331932)) (node (node (lf 729111) (lf 954875277229064268) (lf 729111) (lf 729111)) (node (lf 44535388921869) (lf 7231817308207136849932) (lf 44535388921869) (lf 44535388921869)) (lf 131407076245678) (lf 774704900767809564)) (node (node (lf 1035927981061849222) (lf 1130488177992351752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960574963908) (lf 891795194960723990) (lf 120960574963908) (lf 120960574963908)) (lf 2105569) (lf 9150593952646429409308))) (node (node (node (lf 1335443) (lf 1008900880974168108) (lf 1335443) (lf 1335443)) (node (lf 4093992987) (lf 1130534361507938372) (lf 4093992987) (lf 4093992987)) (node (lf 6241820749) (lf 999910174259544138) (lf 6241820749) (lf 6241820749)) (lf 3408225)) (node (node (lf 1302673) (lf 1035940077366984780) (lf 1302673) (lf 1302673)) (node (lf 127008023060679) (lf 792708306576998408) (lf 127008023060679) (lf 127008023060679)) (lf 61029808136231) (lf 109963377696840)) (node (node (lf 1946378253) (lf 1008918473831350348) (lf 1946378253) (lf 1946378253)) (node (lf 1695823) (lf 101165136265236) (lf 1695823) (lf 1695823)) (lf 2056419) (lf 105565331357724)) (node (node (lf 26941055131661) (lf 1130494775330652172) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441649815) (lf 7305703376888051138596) (lf 119311441649815) (lf 119311441649815)) (lf 3211535) (lf 116561118134312))) (node (node (node (lf 13221568645) (lf 126456723587174) (lf 13221568645) (lf 13221568645)) (node (lf 5033730115) (lf 5534653800828964536328) (lf 5033730115) (lf 5033730115)) (lf 6376087631) (lf 3309935)) (node (node (lf 3288473613) (lf 126456722931802) (lf 3288473613) (lf 3288473613)) (node (lf 44535120437257) (lf 909801896888844296) (lf 44535120437257) (lf 44535120437257)) (lf 1892553) (lf 123158188318816)) (node (node (lf 2886000675) (lf 1008922871877861460) (lf 2886000675) (lf 2886000675)) (node (lf 16040845519) (lf 792723697592205332) (lf 16040845519) (lf 16040845519)) (lf 7986798679) (lf 1035933477881298972)) (node (node (lf 1062946280693858444) (lf 1130500273559961622) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973401685) (lf 891813892429758502) (lf 5973401685) (lf 5973401685)) (lf 3309863) (lf 116554273030184))) (node (node (node (lf 79791760605864921497911300) (lf 1026937275487649876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55531042086981) (lf 909801896485748744) (lf 55531042086981) (lf 55531042086981)) (lf 141302345490649) (lf 3441021)) (node (node (lf 10403111059) (lf 7896161336625625464904) (lf 10403111059) (lf 10403111059)) (node (lf 50032947060803) (lf 891789696731086860) (lf 50032947060803) (lf 50032947060803)) (lf 7315742797) (lf 1035940071326973963)) (node (node (lf 10773348921001831055364) (lf 1035951066443415642) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14295916739) (lf 111056043720724) (lf 14295916739) (lf 14295916739)) (lf 892989) (lf 954848888949997596)) (node (node (lf 11879686289) (lf 1130534358689366042) (lf 11879686289) (lf 11879686289)) (node (lf 8120901705) (lf 8191327239711350259754) (lf 8120901705) (lf 8120901705)) (lf 3195205) (lf 100067101720620)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412634126500250615852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107986675685277862) (lf 138000118448170) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765570287955625001034) (lf 7969885260326791331908) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3424597)) (node (node (lf 112710479126669) (lf 918844288031883336) (lf 112710479126669) (lf 112710479126669)) (node (lf 8412670170696942895236) (lf 738665111048454152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13134604253569890156580) (lf 12214919208)) (node (node (lf 729097) (lf 954875278302806092) (lf 729097) (lf 729097)) (node (lf 44535388872717) (lf 7969687071156861091852) (lf 44535388872717) (lf 44535388872717)) (lf 1941681) (lf 85767947091996)) (node (node (lf 26940786663433) (lf 1130500272620437512) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232775720983) (lf 828753601236353050) (lf 52232775720983) (lf 52232775720983)) (lf 3195139) (lf 900814488306286632))) (node (node (node (lf 1089541) (lf 1008900881645305900) (lf 1089541) (lf 1089541)) (node (lf 1414163271698956314) (lf 1130525565549002822) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 15101305037) (lf 3375461)) (node (node (lf 1433739) (lf 116561118183508) (lf 1433739) (lf 1433739)) (node (lf 8486430125394151096454) (lf 101164197216264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15504007367) (lf 125356540485732)) (node (node (lf 14765236378) (lf 1117004865827848268) (lf 14765236378) (lf 14765236378)) (node (lf 7449747535) (lf 972859988789870612) (lf 7449747535) (lf 7449747535)) (lf 1859763) (lf 100066027847708)) (node (node (lf 90673421238057828838834188) (lf 1130525561656688652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 135804653068487) (lf 891802891542118436) (lf 135804653068487) (lf 135804653068487)) (lf 3326223) (lf 918844280247222312))) (node (node (node (lf 882795696314450053) (lf 109963377328200) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 14161584323) (lf 6493884492663606050824) (lf 14161584323) (lf 14161584323)) (lf 1008928926440472734) (lf 3252619)) (node (node (lf 5435957257) (lf 1035951072483262560) (lf 5435957257) (lf 5435957257)) (node (lf 12101460473106039078920) (lf 1071931485487497224) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16711983305) (lf 126456723202150)) (node (node (lf 11476967587) (lf 9150621005030519259220) (lf 11476967587) (lf 11476967587)) (node (lf 53331750363153) (lf 972868784883023892) (lf 53331750363153) (lf 53331750363153)) (lf 16577781943) (lf 900805693421453340)) (node (node (lf 11745452199) (lf 1130525562327777302) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 999900283486847014) (lf 66526426882121) (lf 66526426882121)) (lf 3309867) (lf 1117010363385823272))) (node (node (node (lf 109960357789828) (lf 1008923976489762902) (lf 109960357789828) (lf 109960357789828)) (node (lf 117111478853827) (lf 1071931485487005704) (lf 117111478853827) (lf 117111478853827)) (lf 140752589668572) (lf 3383707)) (node (node (lf 945853788618670227) (lf 963880277460566088) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 99740291179273090748661770) (lf 999876089398591500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315497005) (lf 1035945568885194763)) (node (node (lf 15369347237) (lf 1117018059967332442) (lf 15369347237) (lf 15369347237)) (node (lf 963886882651390098) (lf 6272631657866327261206) (lf 963886882651390098) (lf 963886882651390098)) (lf 2056429) (lf 954848890023739420)) (node (node (lf 1499315) (lf 1130525563267301412) (lf 1499315) (lf 1499315)) (node (lf 123709622509769) (lf 891820490707484740) (lf 123709622509769) (lf 123709622509769)) (lf 3227975) (lf 954868685662224428)))) (node (node (node (node (lf 1335429) (lf 954857685043019820) (lf 1335429) (lf 1335429)) (node (lf 1107986125593821334) (lf 1130512369932877872) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 8781623064364780814404) (lf 1810525) (lf 1810525)) (lf 3424599)) (node (node (lf 6346382602072256233604) (lf 1008916280579457096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56630151028807) (lf 747672310303211528) (lf 56630151028807) (lf 56630151028807)) (lf 15369789605) (lf 9329000488)) (node (node (lf 6107127827) (lf 9150548943038434689100) (lf 6107127827) (lf 6107127827)) (node (lf 112713566560397) (lf 747674509326467084) (lf 112713566560397) (lf 112713566560397)) (lf 974931) (lf 864785696924467228)) (node (node (lf 7181017131) (lf 1130514566271811592) (lf 7181017131) (lf 7181017131)) (node (lf 65426780905495) (lf 7453376403172240179226) (lf 65426780905495) (lf 65426780905495)) (lf 3514795) (lf 12886392872))) (node (node (node (lf 1409392645) (lf 1035922479409578028) (lf 1409392645) (lf 1409392645)) (node (lf 141300197695665) (lf 1130534361910591562) (lf 141300197695665) (lf 141300197695665)) (lf 14832738461) (lf 3506533)) (node (node (lf 1695879) (lf 116561118314580) (lf 1695879) (lf 1695879)) (node (lf 1646665) (lf 7453367386077380771848) (lf 1646665) (lf 1646665)) (lf 16577781959) (lf 12214952042)) (node (node (lf 10671579287) (lf 963886875604074580) (lf 10671579287) (lf 10671579287)) (node (lf 6375989319) (lf 765696601867108372) (lf 6375989319) (lf 6375989319)) (lf 958565) (lf 100066027978780)) (node (node (lf 95119232770189) (lf 137999849668628) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571222) (lf 8781623046772594769956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178785) (lf 1117002666804314152))) (node (node (node (lf 319495) (lf 1117002670965456968) (lf 319495) (lf 319495)) (node (lf 15235342531) (lf 675614712372822024) (lf 15235342531) (lf 15235342531)) (lf 122609909481630) (lf 3449251)) (node (node (lf 9731940489) (lf 125357211336804) (lf 9731940489) (lf 9731940489)) (node (lf 119310502125705) (lf 675616911396077580) (lf 119310502125705) (lf 119310502125705)) (lf 61030076801099) (lf 12886040682)) (node (node (lf 12013854883) (lf 117654858448982) (lf 12013854883) (lf 12013854883)) (node (lf 12396644407632502292496) (lf 108863999754260) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1693419988264583256) (lf 7822338307344378200092)) (node (node (lf 26941055115281) (lf 1130496975293464602) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526963769429) (lf 972868784883367974) (lf 66526963769429) (lf 66526963769429)) (lf 3522861) (lf 1026943867054456872))) (node (node (node (lf 221195) (lf 126456051843162) (lf 221195) (lf 221195)) (node (lf 117111747322053) (lf 828744803935240200) (lf 117111747322053) (lf 117111747322053)) (lf 6913040483) (lf 117656804573195)) (node (node (lf 118209782210711) (lf 1008916274136957000) (lf 118209782210711) (lf 118209782210711)) (node (lf 927853687049044106) (lf 6493929530858903093260) (lf 927853687049044106) (lf 927853687049044106)) (lf 15906676941) (lf 1026943869403299936)) (node (node (lf 56627600613411) (lf 1035951066711900256) (lf 56627600613411) (lf 56627600613411)) (node (lf 102762974726248130400632852) (lf 7453250300183650320406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1941725) (lf 9150548916650155622428)) (node (node (lf 12282388627) (lf 138001058676774) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 999906881764573252) (lf 136904298930389) (lf 136904298930389)) (lf 3457353) (lf 105564659859500))))) (node (node (node (node (node (lf 548869) (lf 8412616112101741101100) (lf 548869) (lf 548869)) (node (lf 1507492) (lf 1130522264866586662) (lf 1507492) (lf 1507492)) (node (lf 1117012018962530504) (lf 111063023091786) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3490125)) (node (node (lf 1400971) (lf 123157516992608) (lf 1400971) (lf 1400971)) (node (lf 125908377247941) (lf 8191029983444245594120) (lf 125908377247941) (lf 125908377247941)) (lf 15369789603) (lf 105563586387996)) (node (node (lf 188437) (lf 9150620998433449492552) (lf 188437) (lf 188437)) (node (lf 1679437) (lf 6125012663782550487052) (lf 1679437) (lf 1679437)) (lf 7449960527) (lf 1117018060974129252)) (node (node (lf 127005875298467) (lf 74774642589704) (lf 127005875298467) (lf 127005875298467)) (node (lf 990910679573217476) (lf 7305793441184017317910) (lf 990910679573217476) (lf 990910679573217476)) (lf 2105593) (lf 1116978477548650524))) (node (node (node (lf 1204363) (lf 9150539918246993887276) (lf 1204363) (lf 1204363)) (node (lf 136352328261814) (lf 1130534360165761072) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 1071965570347958342) (lf 6510321749) (lf 6510321749)) (lf 3473755)) (node (node (lf 1216014781417340934) (lf 963882483328925772) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 98531217821735768226848774) (lf 7969759126551875895304) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1062975421309026468) (lf 1008900883591462956)) (node (node (lf 86871821664394) (lf 1117004865827717196) (lf 86871821664394) (lf 86871821664394)) (node (lf 1062970472097464460) (lf 101164465651724) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023651) (lf 8412490002516081475612)) (node (node (lf 95668988559498) (lf 137998104690700) (lf 95668988559498) (lf 95668988559498)) (node (lf 122610110881991) (lf 7453250307880231714852) (lf 122610110881991) (lf 122610110881991)) (lf 3293453) (lf 136351656640552))) (node (node (node (lf 4630814725) (lf 12886392922) (lf 4630814725) (lf 4630814725)) (node (lf 140750441873584) (lf 1130534362850115672) (lf 140750441873584) (lf 140750441873584)) (lf 6510338135) (lf 3441003)) (node (node (lf 1187857) (lf 1117010368217940054) (lf 1187857) (lf 1187857)) (node (lf 44535120453641) (lf 7969885227341442498568) (lf 44535120453641) (lf 44535120453641)) (lf 1892581) (lf 117660630179926)) (node (node (lf 1335331) (lf 1117009263874228308) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 84667764260884) (lf 16040714443) (lf 16040714443)) (lf 8121147479) (lf 105563585986588)) (node (node (lf 1062946280693907620) (lf 1130493676490096662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287348821) (lf 7305703377987562766374) (lf 53332287348821) (lf 53332287348821)) (lf 3162407) (lf 1035940071326973992))) (node (node (node (lf 1630343) (lf 112162400714828) (lf 1630343) (lf 1630343)) (node (lf 55530505183301) (lf 101164196724744) (lf 55530505183301) (lf 55530505183301)) (lf 6510288977) (lf 3375485)) (node (node (lf 1812127763) (lf 8412634141893413404744) (lf 1812127763) (lf 1812127763)) (node (lf 14564270217) (lf 792710503452540940) (lf 14564270217) (lf 14564270217)) (lf 13355929156955920744490) (lf 1008916276754251848)) (node (node (lf 55528357437477) (lf 9150611998930776129622) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107603027) (lf 909835981346619412) (lf 6107603027) (lf 6107603027)) (lf 16711884985) (lf 8486421093999130017820)) (node (node (lf 11879702701) (lf 137999044706330) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 7453376411968333201450) (lf 66526963769417) (lf 66526963769417)) (lf 3391803) (lf 954863188104085548)))) (node (node (node (node (lf 286739) (lf 7896125292435443646508) (lf 286739) (lf 286739)) (node (lf 100617327796375) (lf 1130511270018580522) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 1071975470918910040) (lf 51133398212635) (lf 51133398212635)) (lf 3342673)) (node (node (lf 80999653353768227677749252) (lf 126456051875942) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412670172896167502018) (lf 6272631650169745866760) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1876069) (lf 1008892087498440732)) (node (node (lf 5972877321) (lf 8265096220299510841420) (lf 5972877321) (lf 5972877321)) (node (lf 42336231399437) (lf 7305604284502109274124) (lf 42336231399437) (lf 42336231399437)) (lf 1958125) (lf 900805692213231644)) (node (node (lf 1035927981531652230) (lf 1130493675550572552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120960776315076) (lf 909809593470238742) (lf 120960776315076) (lf 120960776315076)) (lf 2105537) (lf 1026906484061798428))) (node (node (node (lf 1597587) (lf 1026915279752085548) (lf 1597587) (lf 1597587)) (node (lf 417819) (lf 1130514570432561222) (lf 417819) (lf 417819)) (node (lf 6241820701) (lf 8191327257303536304202) (lf 6241820701) (lf 6241820701)) (lf 3440993)) (node (node (lf 1433745) (lf 112163071803468) (lf 1433745) (lf 1433745)) (node (lf 127008023044291) (lf 7969786148149640167432) (lf 127008023044291) (lf 127008023044291)) (lf 65427854647335) (lf 116560447463508)) (node (node (lf 1946329101) (lf 9150593979034708475980) (lf 1946329101) (lf 1946329101)) (node (lf 5436465227) (lf 882787994900283412) (lf 5436465227) (lf 5436465227)) (lf 2056403) (lf 900819991501799452)) (node (node (lf 24741897609229) (lf 1130496974353940492) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415255) (lf 7969786163542802956324) (lf 135804250415255) (lf 135804250415255)) (lf 3244303) (lf 12885639208))) (node (node (node (lf 11074117765) (lf 12886392938) (lf 11074117765) (lf 11074117765)) (node (lf 5033746499) (lf 5682227753418909384712) (lf 5033746499) (lf 5033746499)) (lf 123710025162959) (lf 3482023)) (node (node (lf 5435957261) (lf 12885770330) (lf 5435957261) (lf 5435957261)) (node (lf 48933166948361) (lf 8191264170624869285896) (lf 48933166948361) (lf 48933166948361)) (lf 16711999689) (lf 123158187999243)) (node (node (lf 3422871587) (lf 9150593983432754987092) (lf 3422871587) (lf 3422871587)) (node (lf 1071978770998051014) (lf 891802890870751252) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130775) (lf 105563586117660)) (node (node (lf 11879702699) (lf 1130512368188047382) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 909828290939273254) (lf 53332287348809) (lf 53332287348809)) (lf 3457321) (lf 1008922871206674472))) (node (node (node (lf 79174032212100) (lf 1035944474742407252) (lf 79174032212100) (lf 79174032212100)) (node (lf 97926090784102505085681668) (lf 74772159561736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1153045214564942040) (lf 3473789)) (node (node (lf 12013723795) (lf 8265096218100487585864) (lf 12013723795) (lf 12013723795)) (node (lf 58829979623499) (lf 909804095509004300) (lf 58829979623499) (lf 58829979623499)) (lf 7315742765) (lf 1035944469373550603)) (node (node (lf 11611185315) (lf 123152416637018) (lf 11611185315) (lf 11611185315)) (node (lf 14295916691) (lf 972888576092618772) (lf 14295916691) (lf 14295916691)) (lf 761917) (lf 8265096193911231774748)) (node (node (lf 12953460881) (lf 1130494776941264932) (lf 12953460881) (lf 12953460881)) (node (lf 123709622509781) (lf 7969876242132420296752) (lf 123709622509781) (lf 123709622509781)) (lf 3227973) (lf 1116992774689718316)))) (node (node (node (node (lf 1106053) (lf 8486421102795223040044) (lf 1106053) (lf 1106053)) (node (lf 1107986675685277846) (lf 1130522265135022122) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765570287955625000986) (lf 8781541999571487998020) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3490133)) (node (node (lf 112710479093893) (lf 954873085050912840) (lf 112710479093893) (lf 112710479093893)) (node (lf 8412670172895966150788) (lf 7969732104954111623176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 107598678076771388835266596) (lf 109955994943499)) (node (node (lf 1269787) (lf 8265105227498765598796) (lf 1269787) (lf 1269787)) (node (lf 100344827939107644646129676) (lf 738667310071709708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2105521) (lf 85769020833820)) (node (node (lf 26940786647049) (lf 138001058430984) (lf 26940786647049) (lf 26940786647049)) (node (lf 48934106488855) (lf 7453232287984164061210) (lf 48934106488855) (lf 48934106488855)) (lf 3252619) (lf 918828887084204072))) (node (node (node (lf 872488965) (lf 9150593961442522431532) (lf 872488965) (lf 872488965)) (node (lf 499757) (lf 1130534361642156102) (lf 499757) (lf 499757)) (lf 15101304989) (lf 3391845)) (node (node (lf 1695883) (lf 1008922877649223764) (lf 1695883) (lf 1695883)) (node (lf 8486466154191170060422) (lf 972878683709308936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15504007335) (lf 125356540198923)) (node (node (lf 120956816408716) (lf 963886874530332756) (lf 120956816408716) (lf 120956816408716)) (node (lf 5302214727) (lf 999881586956746772) (lf 5302214727) (lf 5302214727)) (lf 1728691) (lf 1008906382558887964)) (node (node (lf 90673421238059478307602444) (lf 1130534357749841932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609976533143) (lf 7969885242734605287460) (lf 122609976533143) (lf 122609976533143)) (lf 3227927) (lf 954873077803057192))) (node (node (node (lf 1105927) (lf 1026930678417883208) (lf 1105927) (lf 1105927)) (node (lf 15235326147) (lf 7231754255613330292744) (lf 15235326147) (lf 15235326147)) (lf 123160269340830) (lf 3375481)) (node (node (lf 401425) (lf 123158188081248) (lf 401425) (lf 401425)) (node (lf 119310502125765) (lf 8191327221019652587528) (lf 119310502125765) (lf 119310502125765)) (lf 2040009) (lf 126456722931723)) (node (node (lf 12013838499) (lf 1117009263874359380) (lf 12013838499) (lf 12013838499)) (node (lf 12396644407632502292552) (lf 792726996127137812) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16577650871) (lf 8265042150715703230492)) (node (node (lf 16040452267) (lf 1130534358420930582) (lf 16040452267) (lf 16040452267)) (node (lf 5973401673) (lf 1071957877524906022) (lf 5973401673) (lf 5973401673)) (lf 3391789) (lf 123151745499176))) (node (node (node (lf 109960827576454) (lf 1117010367546851414) (lf 109960827576454) (lf 109960827576454)) (node (lf 117111747289283) (lf 6051207670890045292552) (lf 117111747289283) (lf 117111747289283)) (lf 140752589668568) (lf 3408255)) (node (node (lf 5704491029) (lf 8265105225299742343240) (lf 5704491029) (lf 5704491029)) (node (lf 99740291233317385855918090) (lf 1071933684510261260) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1941733) (lf 1117010364392734806)) (node (node (lf 125905692565637) (lf 126450951569498) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734814781461) (lf 6493992586751244533782) (lf 46734814781461) (lf 46734814781461)) (lf 2056413) (lf 9150539909450900865052)) (node (node (lf 1466531) (lf 1130534359360454692) (lf 1466531) (lf 1466531)) (node (lf 136904298930391) (lf 909834889216999492) (lf 136904298930391) (lf 136904298930391)) (lf 3260743) (lf 105564659728428)))) (node (node (node (node (lf 1597573) (lf 8265096202707324796972) (lf 1597573) (lf 1597573)) (node (lf 12953526455) (lf 1130514568956166192) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 909835981749305414) (lf 6510321755) (lf 6510321755)) (lf 3490135)) (node (node (lf 7526974222789667537028) (lf 1026930679088971848) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56630687899719) (lf 7969741112153366380552) (lf 56630687899719) (lf 56630687899719)) (lf 125909316706469) (lf 100067101958188)) (node (node (lf 10404368996933625331722) (lf 1008918473160212556) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 121509793800333) (lf 7453250294686092181516) (lf 121509793800333) (lf 121509793800333)) (lf 811091) (lf 7527046286976412385308)) (node (node (lf 10994736873683535806474) (lf 137997836746760) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 103367511432038939215151174) (lf 909811792493494298) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761) (lf 109963377180712))) (node (node (node (lf 2483134469) (lf 1116987273641803820) (lf 2483134469) (lf 2483134469)) (node (lf 12953518256) (lf 138003205521488) (lf 12953518256) (lf 12953518256)) (lf 1008927826794610844) (lf 3539301)) (node (node (lf 1433759) (lf 1117009268706312276) (lf 1433759) (lf 1433759)) (node (lf 44535120453701) (lf 882780299124572168) (lf 44535120453701) (lf 44535120453701)) (lf 15503777959) (lf 136351656640523)) (node (node (lf 14966579355) (lf 9150548947436481200212) (lf 14966579355) (lf 14966579355)) (node (lf 7449731143) (lf 101165404733460) (lf 7449731143) (lf 7449731143)) (lf 958549) (lf 1116992773615976476)) (node (node (lf 97318390243469) (lf 138000118136852) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076770979996205891734) (lf 7453250308979743342630) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277089) (lf 954875276826345512))) (node (node (node (lf 581639) (lf 954875283403079756) (lf 581639) (lf 581639)) (node (lf 14161633475) (lf 693629111150739464) (lf 14161633475) (lf 14161633475)) (lf 1843297) (lf 3473785)) (node (node (lf 11879456909) (lf 1117018064799334500) (lf 11879456909) (lf 11879456909)) (node (lf 13490512009) (lf 693631310173995020) (lf 13490512009) (lf 13490512009)) (lf 61030076604459) (lf 136352327852152)) (node (node (lf 15235080355) (lf 1117010363385856086) (lf 15235080355) (lf 15235080355)) (node (lf 12396644407632502259728) (lf 12348686356) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 206716307161204) (lf 7896125283639350624284)) (node (node (lf 1369121227708629008) (lf 1130500273828397082) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6510288981) (lf 8191327237512327004198) (lf 6510288981) (lf 6510288981)) (lf 3178801) (lf 1117015860944044072))) (node (node (node (lf 352267) (lf 12214681690) (lf 352267) (lf 352267)) (node (lf 125907840344261) (lf 7231799291609604079624) (lf 125907840344261) (lf 125907840344261)) (lf 7181475939) (lf 123154362793995)) (node (node (lf 819742003734659206) (lf 1117002666804461640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 927853687049044106) (lf 7231799293808627335180) (lf 927853687049044106) (lf 927853687049044106)) (lf 15906676909) (lf 1035951068658057312)) (node (node (lf 1324080283297005574) (lf 9150621011627589025888) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 102762974726246480931749908) (lf 891813891356016662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140754267504860) (lf 1008892084881145884)) (node (node (lf 12416606373) (lf 1130511269750145062) (lf 12416606373) (lf 12416606373)) (node (lf 136903762026697) (lf 909835988728627270) (lf 136903762026697) (lf 136903762026697)) (lf 3490121) (lf 1116998272247857196))))) (node (node (node (node (node (lf 155659) (lf 900814490588217388) (lf 155659) (lf 155659)) (node (lf 101717107957927) (lf 1130525563401519142) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454570696) (lf 999910180299456586) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3178833)) (node (node (lf 1663115) (lf 1117015865104990304) (lf 1663115) (lf 1663115)) (node (lf 117111747289221) (lf 7453178234893030866952) (lf 117111747289221) (lf 117111747289221)) (lf 15504007363) (lf 918820090991050763)) (node (node (lf 1543675913) (lf 1117002666804592712) (lf 1543675913) (lf 1543675913)) (node (lf 44535388921925) (lf 6272586616372495335436) (lf 44535388921925) (lf 44535388921925)) (lf 1648378493627318350) (lf 126450951569419)) (node (node (lf 819750800901554310) (lf 137997836255240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960776315090) (lf 7453367393773962166294) (lf 120960776315090) (lf 120960776315090)) (lf 17249018081) (lf 8486511165991677591580))) (node (node (node (lf 1335435) (lf 8265105209906579554348) (lf 1335435) (lf 1335435)) (node (lf 499755) (lf 138003206307928) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 8191327255104513048646) (lf 6510321741) (lf 6510321741)) (lf 3490139)) (node (node (lf 1187979) (lf 1008918479602712652) (lf 1187979) (lf 1187979)) (node (lf 98531217821735768159698950) (lf 8781415865796572561416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1892455) (lf 12886392967)) (node (node (lf 1286173) (lf 8412724216084984234060) (lf 1286173) (lf 1286173)) (node (lf 8707854107422429315212) (lf 999900281742016524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635) (lf 774704904928591900)) (node (node (lf 1417261) (lf 1130488178260787212) (lf 1417261) (lf 1417261)) (node (lf 122610110881943) (lf 7969759141945038684196) (lf 122610110881943) (lf 122610110881943)) (lf 3326221) (lf 109964048269352))) (node (node (node (lf 9463472261) (lf 123158188703840) (lf 9463472261) (lf 9463472261)) (node (lf 1597507) (lf 1130534363252768862) (lf 1597507) (lf 1597507)) (lf 6510338127) (lf 3457387)) (node (node (lf 1140957193) (lf 123158187999322) (lf 1140957193) (lf 1140957193)) (node (lf 48933166964745) (lf 8191246156226359771144) (lf 48933166964745) (lf 48933166964745)) (lf 15504023753) (lf 12886007898)) (node (node (lf 2617548835) (lf 8412724220483030745172) (lf 2617548835) (lf 2617548835)) (node (lf 14966972615) (lf 972862187813158932) (lf 14966972615) (lf 14966972615)) (lf 974951) (lf 1008911880117026844)) (node (node (lf 1062946280693907596) (lf 1130494776001740822) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106603593) (lf 7969786164642314584102) (lf 48934106603593) (lf 48934106603593)) (lf 3227943) (lf 112157300195368))) (node (node (node (lf 4899086345) (lf 1117004869988712524) (lf 4899086345) (lf 4899086345)) (node (lf 55531042054213) (lf 882780298318872584) (lf 55531042054213) (lf 55531042054213)) (lf 12986944728738600517712) (lf 3391869)) (node (node (lf 3422740499) (lf 918844282260521032) (lf 3422740499) (lf 3422740499)) (node (lf 972888033719779464) (lf 101164465160204) (lf 972888033719779464) (lf 972888033719779464)) (lf 1941613) (lf 1035937872303685643)) (node (node (lf 10773096719422698307588) (lf 1117010363385987158) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107619411) (lf 108857020432404) (lf 6107619411) (lf 6107619411)) (lf 1153058410315055288) (lf 918820093004709916)) (node (node (lf 12953460911) (lf 1130522264061280282) (lf 12953460911) (lf 12953460911)) (node (lf 6510288969) (lf 909820588586516522) (lf 6510288969) (lf 6510288969)) (lf 3350935) (lf 100067101589548)))) (node (node (node (node (lf 548883) (lf 918828888023990316) (lf 548883) (lf 548883)) (node (lf 135801968320663) (lf 1130512369530224682) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 1071978769453793374) (lf 52232909840411) (lf 52232909840411)) (lf 3375445)) (node (node (lf 81000833945388945089052676) (lf 1117019163639873638) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7822338331541218279556) (lf 6493992579054663139336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13134604257418382426180) (lf 1026906486276390940)) (node (node (lf 172041) (lf 8412670172889455689804) (lf 172041) (lf 172041)) (node (lf 59928551710733) (lf 7453178237092054122508) (lf 59928551710733) (lf 59928551710733)) (lf 2105583) (lf 918820090991149084)) (node (node (lf 26940786663461) (lf 1130494775062216712) (lf 26940786663461) (lf 26940786663461)) (node (lf 1761367) (lf 8191327228716233981974) (lf 1761367) (lf 1761367)) (lf 17248821441) (lf 9150611967044938924060))) (node (node (node (lf 1597603) (lf 94565114265644) (lf 1597603) (lf 1597603)) (node (lf 352283) (lf 138001997496390) (lf 352283) (lf 352283)) (node (lf 6241755165) (lf 8781623067663315697738) (lf 6241755165) (lf 6241755165)) (lf 3490145)) (node (node (lf 1695889) (lf 1117004870659801164) (lf 1695889) (lf 1695889)) (node (lf 127008023109831) (lf 882806691161735176) (lf 127008023109831) (lf 127008023109831)) (lf 13208400242012121219110) (lf 117659959091286)) (node (node (lf 121506572230797) (lf 1026932872340865100) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436465223) (lf 891795194289242132) (lf 5436465223) (lf 5436465223)) (lf 2056371) (lf 918834390011314204)) (node (node (lf 26941055082509) (lf 1130512367516958732) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631495) (lf 101166076264484) (lf 122609976631495) (lf 122609976631495)) (lf 3260687) (lf 125357211287592))) (node (node (node (lf 13221601413) (lf 136352328237176) (lf 13221601413) (lf 13221601413)) (node (lf 13356277955) (lf 6051162634893771505672) (lf 13356277955) (lf 13356277955)) (lf 123710025162911) (lf 3359091)) (node (node (lf 139273) (lf 136352327729242) (lf 139273) (lf 139273)) (node (lf 48933703852041) (lf 972852292208951304) (lf 48933703852041) (lf 48933703852041)) (lf 2040037) (lf 125357211574372)) (node (node (lf 6644097059) (lf 1026937270387376212) (lf 6644097059) (lf 6644097059)) (node (lf 53331750412361) (lf 101166210138132) (lf 53331750412361) (lf 53331750412361)) (lf 16712130743) (lf 1116998271174115356)) (node (node (lf 11879702695) (lf 1130514567211335702) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 101166210482214) (lf 66526963769431) (lf 66526963769431)) (lf 3195179) (lf 1026937269984591912))) (node (node (node (lf 900799099506311300) (lf 116560447225940) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97926681079912863791333380) (lf 972852292208459784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709958095064) (lf 3506557)) (node (node (lf 14161207443) (lf 954873079279550536) (lf 14161207443) (lf 14161207443)) (node (lf 58829979639883) (lf 76971182817292) (lf 58829979639883) (lf 58829979639883)) (lf 7315693645) (lf 1008923970718318603)) (node (node (lf 15369281699) (lf 1117015860944044122) (lf 15369281699) (lf 15369281699)) (node (lf 14430134467) (lf 118753162035220) (lf 14430134467) (lf 14430134467)) (lf 1711431637323710524) (lf 8412670146501176623132)) (node (node (lf 864788446912544912) (lf 1130512369127571492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441764553) (lf 972874282441506864) (lf 119311441764553) (lf 119311441764553)) (lf 3162439) (lf 900825490133680172)))) (node (node (node (node (lf 1138821) (lf 918828889097732140) (lf 1138821) (lf 1138821)) (node (lf 9076626847213796245654) (lf 1130525563669954602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955624935450) (lf 972885277557784644) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3359063)) (node (node (lf 112711552835717) (lf 963880284305670216) (lf 112711552835717) (lf 112711552835717)) (node (lf 8412670172896167501956) (lf 828753600028393480) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13134604257418382180388) (lf 123154362794024)) (node (node (lf 50029725442067) (lf 8412679180088710447180) (lf 50029725442067) (lf 50029725442067)) (node (lf 100344827939109294114897932) (lf 828753600296828940) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140753462198448) (lf 1116978477548240924)) (node (node (lf 1333091880732491784) (lf 1130511267736879112) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 47834326425623) (lf 7453250302382673575962) (lf 47834326425623) (lf 47834326425623)) (lf 3318163) (lf 954857684640038952))) (node (node (node (lf 2483101701) (lf 1026915280154820652) (lf 2483101701) (lf 2483101701)) (node (lf 499741) (lf 138002265931850) (lf 499741) (lf 499741)) (lf 14832804045) (lf 3424613)) (node (node (lf 1302663) (lf 1026937276158738516) (lf 1302663) (lf 1302663)) (node (lf 8486466157489772093574) (lf 999900281473581064) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040911047) (lf 126456052113510)) (node (node (lf 120956816408716) (lf 8265105231896812109908) (lf 120956816408716) (lf 120956816408716)) (node (lf 6375989323) (lf 738675003700232212) (lf 6375989323) (lf 6375989323)) (lf 1126035161941164210) (lf 1026920781068402716)) (node (node (lf 97318390292645) (lf 137998775795732) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571270) (lf 7969903257133114802212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277079) (lf 109957203165224))) (node (node (node (lf 73735) (lf 1035937877672640584) (lf 73735) (lf 73735)) (node (lf 13624729795) (lf 7453115184498247565320) (lf 13624729795) (lf 13624729795)) (lf 123160269275294) (lf 3408249)) (node (node (lf 663569) (lf 1117015865776078944) (lf 663569) (lf 663569)) (node (lf 13490512069) (lf 8781623031379431981064) (lf 13490512069) (lf 13490512069)) (lf 136354878750920) (lf 12886007914)) (node (node (lf 15235063971) (lf 1008923970718351446) (lf 15235063971) (lf 15235063971)) (node (lf 101553310987325458780586000) (lf 909820588183601172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1117028512710705334) (lf 8486403079600620503068)) (node (node (lf 16040452263) (lf 1130493676758532122) (lf 16040452263) (lf 16040452263)) (node (lf 8120901719) (lf 7969876236634862157862) (lf 8120901719) (lf 8120901719)) (lf 3440941) (lf 7114276904))) (node (node (node (lf 109960827576452) (lf 123157516910682) (lf 109960827576452) (lf 109960827576452)) (node (lf 125907840311491) (lf 6124994647185017716744) (lf 125907840311491) (lf 125907840311491)) (lf 140752589652184) (lf 3441023)) (node (node (lf 1252047976952643590) (lf 8412679177889687191624) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 99740291233317385788735498) (lf 6051207673089068548108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941709) (lf 126450683035659)) (node (node (lf 15369281669) (lf 136347495776346) (lf 15369281669) (lf 15369281669)) (node (lf 51133264076869) (lf 828753600967917590) (lf 51133264076869) (lf 51133264076869)) (lf 2105581) (lf 963856088204754972)) (node (node (lf 1466515) (lf 1130496976098770982) (lf 1466515) (lf 1466515)) (node (lf 136903762043081) (lf 107764488208452) (lf 136903762043081) (lf 136903762043081)) (lf 3293511) (lf 1008911881190768684)))) (node (node (node (node (lf 1204359) (lf 8412670155297269645356) (lf 1204359) (lf 1204359)) (node (lf 16711622839) (lf 138000521101360) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 8191264204709729747014) (lf 6241869909) (lf 6241869909)) (lf 3359067)) (node (node (lf 7527046280383705464964) (lf 109964048547912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56630687883331) (lf 8191102041038283653128) (lf 56630687883331) (lf 56630687883331)) (lf 15906676933) (lf 100067101990956)) (node (node (lf 711654513434574986) (lf 1026932871938129996) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1062970472097464516) (lf 765688907835981836) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 679987) (lf 7822194192156302082076)) (node (node (lf 783720904639398026) (lf 1130522262853320712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511432038939215151126) (lf 828753601907441700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913) (lf 12214550568))) (node (node (node (lf 4630618117) (lf 109964049170504) (lf 4630618117) (lf 4630618117)) (node (lf 140750441873584) (lf 138003608223824) (lf 140750441873584) (lf 140750441873584)) (lf 1826911) (lf 3457383)) (node (node (lf 1695903) (lf 117660629811286) (lf 1695903) (lf 1695903)) (node (lf 48933166964805) (lf 7969876220142187741192) (lf 48933166964805) (lf 48933166964805)) (lf 127008828350631) (lf 109964048785480)) (node (node (lf 14966579351) (lf 1008922871206723668) (lf 14966579351) (lf 14966579351)) (node (lf 7449862223) (lf 882790193923571732) (lf 7449862223) (lf 7449862223)) (lf 2023543) (lf 900825489059938332)) (node (node (lf 130304007577741) (lf 138000520839188) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061472918) (lf 7969759143044550311974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326241) (lf 112156226453544))) (node (node (node (lf 1122439) (lf 112162400583756) (lf 1122439) (lf 1122439)) (node (lf 15235375299) (lf 738665108095533064) (lf 15235375299) (lf 15235375299)) (lf 53332690051161) (lf 3506553)) (node (node (lf 11879456905) (lf 1117019164310962278) (lf 11879456905) (lf 11879456905)) (node (lf 14564270277) (lf 738667307118788620) (lf 14564270277) (lf 14564270277)) (lf 13355938164705535475786) (lf 136352327729163)) (node (node (lf 12013887651) (lf 8412724221582542372950) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632368042000) (lf 122058139484180) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1693419988264583256) (lf 918820091930968092)) (node (node (lf 1369121227708629008) (lf 1130511268944838682) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 66526426865737) (lf 7453277332776530870314) (lf 66526426865737) (lf 66526426865737)) (lf 3211569) (lf 105565331488812))) (node (node (node (lf 614411) (lf 136351656640602) (lf 614411) (lf 614411)) (node (lf 112713432342661) (lf 7305586267904576503816) (lf 112713432342661) (lf 112713432342661)) (lf 7181492323) (lf 100066028216348)) (node (node (lf 963857191810515078) (lf 9150593976835685220424) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 113263389532298) (lf 7453160222693544607756) (lf 113263389532298) (lf 113263389532298)) (lf 15906480301) (lf 1035951066443415563)) (node (node (lf 10847144904496058220550) (lf 1117015860944126048) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 102762974726248130400518164) (lf 101165136740374) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 974959) (lf 1026906483659063324)) (node (node (lf 12349489316) (lf 1130512369261789222) (lf 12349489316) (lf 12349489316)) (node (lf 9150593986187843240136) (lf 108863999836230) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3195211) (lf 7527172396562072010796))))))
set_option maxRecDepth 524288 in
private def p22773 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x354e0d381de9a9f16746a74cc985720acc16c83ba993b32740bf45b1821226dc09f89c3138e16c40c981911396271468f8cc88b63015c084813f136e270c4e380cf0b61332611789c88b6301ec05f80bd016233242e586290b62029411789c9034a00bc18189cf065a27426a8c0bf017a142c253817f18cb31940f14d4f85660aec03546518cd219442904d4d88ba0d726a5c0bf017a13242854d49871e11742284d47894e142a6a2ca191a3e27d2377c5750a4615c4296807d00fe284467b8c6907320f042398a1308c61bba260c4c10a15350e26e8a389a83129c0c44d3f88c60d7269ec0bf017a34ee25c850a999302f40588c9902fa33244e44d39867e323a69bc0a50b52198469ac5dd03c5324600980a51922164a2e9c6290ba534c669889ea9a3f054c68f4d2d88c634b2699c061027e0e9c07f4d31845e28622f6c6530bd917e62f385f8837302040dc81a09a5f335c0524d2d86620efe052835d077e16a2695c22f1415348e04288849a3f02140db81a2888310741b384410829322e0318c8a9a3b14e468e49bf937e041c4e54d198ae6072c0e48ced839a06922f2c6690bc926e635c89b7992e043c08489b68d731ae44dc45a78c1a179c2d345a58ba618a42d24cdb81ba06f40f749c1810203740de8cda8d7333b44eb86b9021e262c02f89c10092339c684874c8b3316643064ced8a5e33560b182029383017c2ba813719aa339a35cc6b9024122160ac81d303491ae6297821d040104862b8884d048604842ba81330e76342406e89b91a4633b2090c571109a090c2ba80830d72221409e8121027203744e08d230212261a4e0c1050d71221635c8d1f020a270235cc87d192e1ae409e888513a51ae664b89b7010615c442682430d7215d40908c870272006406e806d1a3134a60e781869a4f1574692c56f0cae19a433345cd8c9a1732691c6b90a5e01b402482029a43006402381390245347e43e88858886347c44245bb8b76050a68fc5750ae211ca2afc53906ca0f8c20f855e9917073c6454d1d8a82157268dc52f0405188633486209a33043c4c446598cb6196268bc5b10149184633486109a2b27ac689c58113d1344604181a3034200ac05e8c86992f04ec64b4d0f93b613744f14d0d8ae6145a683c0491a0d342e126801299cb0cec19b8ce49a1334244d28129134d3426096812b1371341e02f806d00e602bc265850a9a0b26240828986997b32f42854d0383b233fa680c04918d533fe2b985710a2d33f608489ce99f731a467cc109139933de5088c69141d33d608489c899e7052c255818299e3194c2e34cef831e064c4c6459f8ca6167a676c10f131533ae4cd8c69133133a626e8a0099cf036c0364ce5940231a44ff45b580b202942da80f699c731a45174ce1940212ac51645a38cc6168a66fc9d913c612ac63489e0988314842b78c410c9d33765178cc5147d329e2488521194e18ca66dc04d0135331e02d8cc6998b0d1c6624cd9825602940478cd78b5219842d04cd58aea011c09b4591806a165c035817f0b3a00442c885ef054532e619c833d145917162fc8599814a16642d945978b8a172c2c885970b3a17dc65c4cd38b5a02922cac0a50b5216b42c885950b3a17cc65cccb900d5334632985f2999f06ec0d04ccd8b9618a42fb4ccb80b601744ff4cc9828a0692663c14b02fd33161da845a99870ce419e8a1d18d2286a660cc69146532fe4f08c6913c532f619585e2997702340ee85a30cc6177a2dac5b50ca616b22f1c0a50b6207842cb85e2997300141514cb780f601f44ed4cb581b203444ce4ca999521712659c6610b8932c633085ee995f0cbc02e80a50b5216b42c885950c0e17cc1ab84410541324633185aa8b77029464885ba995b020c0904cab815607ba2e4c10913a916de2db86490b9132a6330859c994f19cc3274c55810e3152652c5970b95328e023806c994319d464fc6690c8532762e580a50b2e16c264dc2e11911325e0418c969933052c0be4c9781d6049264ac1dd192702942ee8c918cc216a2647c33b066e323651a8c691475322e0a881869913017c0394c8781060492642c27b086e0e12641c3f10acd166e0ad815d0a6d157e1bd86150abe166c32f4c818a86156a2a5c54b053a0e7263fc1f3040131f62a7821f0acd31ce0f98c7298f70da41f8838698f30da463bc439070d18ae23386110cd218aa63ac4f70af931ce10f82008c27196c309461f8c3e19cc32a4617873a183c339861698e307b40f380c298df14342be462d8ab6119c32c865b0c5931b602f80df00d931ae02f82e500e50bee12b82fa98d3021c1a082570605319e0ef8c658b8a19842ee4c63815602bc22b4c618c9216da62fc2b318bb12cc25d853698b702d405d803082af15bc31b865b0cd505560aa81570a6d316603283410561315e04389a118ab0d0c1814c5388660c92628c05f00d9313e2198328989b017c06f80709897017c1718070989317bc1dfc6610c0d0bee043834105f50ee61df8527077111562b8857508ed114622a80bf08a1311e0bb816f006131162968c43887615f2620c6730cc930fe0ea81a089c713ac17684e2987b14e42ae84911877195c31ac6690c6917660d8856f0bb219343364c39886615f261bc42105da1062338c6730ce130d629c854507ae157a619c36b06da00c22adc5390ab5) (ReplayFast.packedGroup 6 0x64c6ac403580f6015c05285ad0ca6171c14c80351402338450e8193030100d603d8057014a16b432985f30b32093401a89f902ce030422d838f05420b145014167810a16a433085c1034206940d3814502a627b401b819502cd00d6126808500ae02942d686530be616642558d7d054e0e3c22d80c1034a287c0a28d0a8027021403d8057014a031c2cc81cd1a3e06e40d081a5034e05140098ccf006a28b2667c5750ae2164e1a3845b08ae045e1d28476806b16ac33185930b5219842d0807b00ae27bc4d78037022d004e03d8057014a16ac33185930b5219842d08035006e26a450089ab049a004a4d4c0570956064464e40358b56198c2c985a90cc2168403d805713e226a412680350027004c04640e580f6015c05285ad0ca617cc2cc8a1113ee333c5078cc5068e03944e44ccf895635f450949f5818e0bac2cc8a3b13ea32e466285c893eb28640428885141201ec2cc8057014a16a42d686610ca616742f98d8f144a064c4fa8a35198a0d1c4ea80e588b603941c785b493eb09344fa82c5148127d6042859900ae0a84035838f006a00dc22d89b513ea03046674d8f8b5a194c2e38a19010a221450480571a8a06440a3817c85d70d2c1758d3b83ae34ea175c5990696116c1758d8b198a0e945198d8d942a04344e44d8b9b1628b41968a2e9b170cd41978a3685d71664288834b00f6015c05285ad0ca617cc2e382eb1b16283c51581d51a8d362e1a5845b071e01ec6628a3302362722519c1d5096e142a515c05713fe283c50d808503aa06940c9814502fd0bae2cc834b08b60e3c02b8d7b049a0a9c15084a7058a142c0ea8a12823703942da40c7845e046c5158a4705d631a4519833d010e01ec50b8885140e12ac6c58a2b142e034406381cd1445362e0438885140e362c6348a331b1a16540c98a229b1731a46c58a329b1b31a45198087039a27cc6c5c2c5147d0bae51582eb01a628fa0dcc1cd03710bae5158a3914560bac6918d5485d728ac6aa8a2b140e046c523833900f6015c05282eb1446361e0c98d3685d702142d586630b2616a433085a1145601ec02b81cd037206840d289b3034e051401a81179b0e02341758013822e004a6c2c581148128ae08d8d8500f616045154d8984a203741944a2b9456034c5204a2b9a72015c05285a90b5a198432986070be631a451a8d391482015c16280870892110c1508357048e0c1418049b180ae282451a8a251456064c01c82c100d5031e06880c701a6284c50f81b91361361e01a80909b0b046c20785811475360e2d686530b8e05f2624c32f01a6142c2538359189236026bcc1931af135f61968057049a35f26c0c0571afb0b141514d7998ca32624f9c057110a069450381531af227ca6b3cd670149357e330860706b1342e0c98c9c995f0a841c780fe8237046c657807b045e285c042888503aa35fc0d28a07147205140a989f3032200dc51f805701a60cb464e80a5094e16ac28586630692164c6858a32995f103c03d822f195e357c042888503aa06940a281531afa35fe04281d5034a00bc1a283029afb015c5168a37140227c41a480d30662064428584a7193932be117833b081e01ec6bd8087068a0bfc1818305005e091c6578a1303aa0692657c07b01a60b146574d7b80ae284451b80cf010a22140ea81a5058a28040a989f11af302940c880371acf16b42cf806a9ac3130451745b1948e0e644ea4599819e16644db80bf017a16c46b089e118d213046b34ce38666338a6bbcd23045e35026a1c5811a8516ce2d980a49aeb160451c4d73946a16045194d718212275419c89ce9adf08bc5074d6d99ee0ce450c4d6b8212274a6afccf7081e285a2d8cd5f136e16646918cb700ae02946b085b09a6334c41178d4e9a83353c50c45b19abe16c42cc89b7017e02f405b80b11ace0c0c6a0825113bd35862cc8d230b6208bc6b08a18937b04a44de4d69860a05041ab4d619ac2353a6b3c5991a4626dc6b2c9b91ac7343c4f542f789ba0bda6b0c5991a4604fc67a4d418b5a194c2f98247005e015c1608d410545357e2d8833d0676291c09f85c89abb118c1df459580ae16526a7c581142d34f66348a3899cb0e642da4cb9997228d419a8a3a991f16a405245b19a7a16664db80bd0162015c2d8859913b2281c672807b019e323c4fc85e3034e068411789f6991f14446474599817a323c2d880b100ae16640678d5d0a22288c6a881450296353a6aec599191e16c40c985111445353e0d28a168b3302fc05e8c8f0a16129c4db80b100ae353c2cc80cf197e35740d2802f028a0c0c64e807f13c5357665b89db0296327265fc337067632fa2ccc0cf00f6353c64780570a22357469b85989abb02fc05e850b01620cdc19d8d5b1aa205140a581a519ed356e25b8a1a9a9f323c0c98511019e16641988a1e8b3326dc6478d5700f6015c2cc8d4e9aaf14444ee4d4f817e02f4647850b0a2212dc50d8a1f08c60b141ae4c8f819e16c44db80bd0162015c6a78a0913d6291c647807b014a16a433085c11aae28640d281a1028a054c0d389f50322356601b81669aaf26dc11789ea9a9f033c2d889b70b02281c4f48d4f1aab08bc50b4cc1998228e26a7c9b713d201ec05f80bd016e02c402b81a5005e05140a9830313e628e40c880370672327405284a7095616a451986611a9d)) (q (ReplayFast.packedGroup 6 0x19d46b08d390b3235546678a2e8ceb190c1958335067628fc51b89ed08ad190e195832f06660cb42dc8c8d08ae13044f68a2c8bdf04244e842f59a4608bc50941678bde00140b382f51a4616646aa845b045e283c1da83a51b19059e2f7807b00ae0bd405280051a4616646aa845713da08bc0b345ef800a348c288807b00ae02942f789c50b0208bc2ffca17068e283a2f7c00500f6015c05282f5045e348c50b834302cf16b432985f30b5219843038d2302ce284217ac51100f6015c052822f0b02363a08dc445144103962d686530be628146c04005800a004c2cc852f0a46039408d851105ea28bc662821b0cea141443e42f5867a290208dc5111a72291c19e83391a7a35ca072c2f5000a039403d80570b32144405285ad0ca617cc52085ef08b60e3c21f811b13950396009852b0a4602d4060834706960d0c0c089fd140628dc26184ab12ea137407288cb05ef07a40d042f5800a144408ecd85147d031e33185fe800b00141978333065a14446464005823a16642ba8571000a116c22b8117018d0a7e04281cd0185031e2cc845b071e144403d8057014a16b432985f3018e16ac33185ff0b521984303859d08ae11744ff8a35023627341d38a31059e0d5c182829f145a0bc604382fe853f004c03d89a906160bdc4d781b9141d031e02b82c51379001608e801300f6015c1a3834b068602942d485ab0b5a198433186530c0e17fc2f9800513fe2804504824d19ba031a002c07b00ae02942d586630bfe16a433085a106860d1c06080b500260a7c1628643145a27bc17a82f109ba0014671429f80f6015c05285ab0cc617fc2d486610b3a0d2c1a3834300260a7c51689ef13520bc214fc22f00f6015c05285ad0ca617cc6c780e50956347c2ca8d7d032227c208ec29f023a16e6198832d198104764e9829f0a2235cc5038c6900f6015c052811d136608bc2dc49b38576019403d8057014a16b432985c7048e004452182b2823b31a42d586630bfe004c03d811d136629144e249b398d216e62d586630bfe004c03d89b31b1d04762d586630b7216a43308607023934c602b80a50b5219842ce806b00063272685c1eb0185274e195829f002601ec02b8d0b014a16ac33185ff1ae631a44e289d31366291617b8d749367160451c8a1705e206e418589b293a70a7c02b80131a160cac03d80a5138a35cc2cc8a071a620b3c15d85ad0ca6171c05d8247002208bc4e9838f056a290e253818293a70cac06080bb016a046c2c089d3142e290c0d283ab1489281e5038581141134c663485ab0cc617fc69889c50656030405a801300f616044f98a3905ee285a698c5ab0cc616e42d486610c0e0cac08ec01300f6003c08e814106b9342e19580c1016a01ec1a28349145a02942d485ab0cc2198c2d085ff13de0bc4002822f19c7283c0dc81a1135e069c04849ef861626bc0dc8d6e9353015c002822f00d6283c0c88d1f13dd0a7e4d4832f00f6015c14f80a499bb0bdc18589f7037226aa14fc057065e0b1414c85110b5a194c2f989bd0b56198c2dc85a90cc2181c291852b098627142b8857508e60b14197829f1b0212ac69f8a06938b08bc6c7429f802601ec007829f023a05044b549bd85320a841528247049a28546708a3a93530b14197829900f6015c288834d014a16ac33185b919ba0e3c4d480bb002616644de49a980f6030405a81151a6216c44f98d1f034a0e644e281451352271a66ec5ad0ca617cc2d586630b7216a43308607016a0b14197801300f6015c1508247001e0c046b4811c948b00ac07f4a2180ae16b432985f3140a0a824dec0ff018202d403d802b01c2069408e822f1379281603d824d045e35ea2f7c33d0532166422d838f00ae2814123824d142a33842f782a4942b021c1814a05867a166422d838f00ae0a9c2558a028027033c00949fd868e28ba4fcc063039e030a4daca19037226d2009c22f002527d6165835693db021c181825100460bfc2b981cf0186037462744c183ae130233ac5990c86116c51a8675074a043452249cb99ba27424d8c057094e32740c98d5a8ceb28d466289d4823701ec08d4643868e0d2c51a45ef858a28da2eec6430cd2170633a858283030d2c52040c780ae0b141508d4906ad004e063807b00260ba40c085931afe17046718c8c8b830cf41978a408b270ba467b81df865e284a0c0c5990686116c1c7808706060944123802f18d2015c0c088851afe06940e680a50b5216b433086530b3a17cc4d8859303be27fa2c9c05705420a9c16084ab13f906062cc834308ae1174043830304a2091c17f830505d233dc5068181058217bc330860706ae284a009c0c70b320bac0098cb9198a35c2009c0c700f6166402b80a50b5216b433086530c0e17cc0098d231422059c5078cc5068e272422d83a5021a28520c0c59900ae116c1c782a1058a284a0b3c24d1a46015c50982c5006b0a841c78d4d08a1004e4fa80c701ca004c01a80c700f6059c2cc89ff198a0d1c4e3845b074a04345024167810a015c05285a90cc217742cc81670182116c0ef8cc5074a164c0c981811aa6068a0c0c5ad0ca6171c02b81808b27288408689ca83bf02142d686530b8e16a433085dd00ae286c0c981df034e068c0c0c14502f9059e04285990aea15c40d081a5034e05140a985930b5219842e08a1b13de) (q (ReplayFast.packedGroup 6 0x1607081170236018c691811d18d2021c17480050b32059c64689e1024a00b418183430b21059e043859900ae06040b38125019e00b4181830106560d0c1828247014a01f44e486ef142d091e2d486610c0e17bc162835882cf00142cc805713ba270c65b89eb01a20cf405285ad0ca617cc0b38a15048e09444ef82c105420e3c1cc845b13d10606002859900ae325c4ee8cb713d6034419e80a50b5a194c2f98167142a00b4123825113be0b04657411d868a34ea08dc11718d2001408d89e1192e33e208dc0e1022e046c04385990302049401683030c860d0c08e418182360ba4002805713d627744ec8cdf067a03440c98167142a09444ef82c11a62165c004817e82cf0d0c442411b98d200142cc8057068a35fc50a802d04a2321c4ef89dd13c2276465b8039058203440c9806b0b3a19842d480a5065e279208bc11702ce038408b8181192e33f408b80e1030200144dc834d0332046c175833905de26a208dcd11019e325c4df85c500fe046a1a6c9cb0b95060600289eb069a27744f189d900fe0ce40c980d1010a015c05285ad0ca6171c2dc817c82cf348c1a68c971389046e0d3811a822f059c69d81670b32172422d845701c206042c98c970aea15c408b8cf88b9303840b381810b26020c64b8599024a007c01685c913fe12dc4d845c981c2059c0c085930106325c2cc80cf024a007c2e481d5005a33d467c89b10f6e33f24d8c5230a5a33223dbc14b00fa26c419b8d6a8b93142c25b8cf88b2700142cc89e313c227642c9845b076a0e944e1810d13cd164e00289e11466276c03f89dd01a227a465f8592830326dc0c045c5938e041c4dd418182ce00144f18d3b01c200144ee800513b2064c0c081d513b6052c19a807f0b63034402b82ff9b0602920c0c24d000a26e428584cb13ca0b1462482ed0f6d059e1a48181192e33e406080b50b320604092802b0176059c17ac4b90311059e0c08c970bde038406780c1016a16640c081250056069464b8cf500fa14bc291821b0ae2059c17a4181800a0d2c06783490656015c4f189e513d2278403f82c51ab9038628885990aea15cc0c080e11a46073c2e2834d010e0bfc1818d8913f103860c080050b3203842d8808718d20c0c4f0802d024916c60708511030200144dc85990b62325c2e281cd0b9226f450889cb992e00144dc84dd19e9172e64b85c88b6300142cc89e113d6333c68940e18a220604002859900ae038422d838f0b620ba40438303005e00b41238c8713d6276466f833d054e17dc31485cb19da001402b8cf313b516c60c0859901c2116c1c78511136e0a6465c800500ae27ac4ec89e3069a12ac1268d1f054e275c2fb8147032218a42e5817e81c314440c080050b3203840438303005a321c68a40e18a220a640c080051372166465c88850b8a07346a0807d1a86020c2cc812501c2325c4ea85b1019e16d22e2c5750b890d360028d6483030d344e580c1016a00144dc859903020d0c4f28a37024a137401581a51425272e288834d023916462c08cc0869b0d3428880c1016a16642c88c97024a00ac0d28cfb138b00144dc8cf50b9226f626e8cfc8b23034c19580c1016a00144dc805713c227ac6348d0f13c6347c0dc81a100fe275c4d381a7014a00dc1858cd701210d3606080bb016a14442cc8591192e049401586430312129c1a6834313790d36288834d0b21190e06080b50b32049401581a5192e0d341a18005137226f44d98643095617224dec0d30656004c67e434d8532030405a8599024a00ac0d2802d058a034c1958057069a0c041828d4100fa03924d9ca19095627da2c8c005137227ac2c88d231365164600289eb058a034c19589b913b212ac2c889b39a1e0d0c6894591800a015c68f81b913ae269c0c88590910b001468a45c5810632b4092801f0b8a030a0b3c00506960d1419580b50b32059c4f18a39192e04944e780e119c9171606e813883bf32c42ce4167800a26e4176807f058a015c072c0a51abe16a2009c05700fe17146be4005819e08bc0b380e5000a004c2cc852f0a4615c40ef8d3905d626a419e83391ada02144428cc1145e090c662821b108926a62b88a19010a2214504824303261eb2175ccc31449077e0b3887d03be33dc174833705d6285a43ec32b1afe28cc6c5467580ae35e217ac2431089059e07282f502cd190e6748a0882cf059c0028cfe8b7305140d181a71929164e02b80a50b5a194c2e381931931059e117859301ca280c509808503aa06840d381668b2703940028a1e81cb03941978333065a16e4646859318d208bc175459386660cbc1968c8d145a35fc117859281cb00142b8857301ca145a0b3c07b0237015c0c98c9481cb039408d8d231a760d246b7411b845e001403d805701ca046c05285ad0ca6171c0b38675141e190c03284b705760b2c159824f141919d60ea8a330a16129c515416780f6015c1a48d8713fd046e0028a1b069228cc69540e5800a15c42b9851702ce34ec117811b02ce0b1403d8057014a190c6bf81d51a8e0392321c07b00ae02942d686530b8e16a4330859d13ee064c035800302f9046e0028a0b1afe0bac08d8a2282cf00142b885730a2e0d2c06080b5058a01ec0b389f31aa9059e1a2811b858a01ec02b80a50b521984303811b06b900162cc80051a46073c0b3832b0c86) (ReplayFast.packedGroup 6 0x69604281a4833f02140cf41a3810a068a159c065056503f603080fc82070184081407580be01d204ec0810139026e040809a81430204050410180c2040207fc06101fd01c602f8070823f020c08f41238106048a15ac06505690ade03282b68563019415845c785d200d22e2c00519d516e612b8c588b5f012462645ad800a268a2d5c005134116a6002899e8b3300144ce4593800a266a2bfc0051331136e0028996898300144c9440f800a2642206c005131d0c0e002898c85ef00144c442f5800a261a15cc00513050296002898a806700cc05281e19546043c5ab40a5806608bc5438073821e2d0a036c58f187100ce17a806d057202945cb807b01aa078458e812b00e600cc0248ba5031e06bc65d407380c22c7406a8b9700f6016c5ab803b00e60b741718be717ca2f8c197831319b1077627f81c4814b016c030807d029607841178b0f019606ac0ce85cf0cc616ac2ef80a503ba063c5c8804900e60b745ce832f1735077606a81dc83c3011c0308ce680db01b40f082f5973208bc5ef41e183020ae402d81e1172e2dec58e80cb05ea2e94024810b17d201ec02f807305c20b6c5f38be317ca0c4c01f832f19b10bd6065805b028e063c0d78c6702f907860a5807d045e2c3c06581ab033a173c33185df03c10ae65de822f17290496303835a80db01b4543810916e101b6117806c81c3019415c406d96f604245514035806a0bd4092805f0aea01b467380ab01c10bd664b80051a0908b60028994824b020c2ba8d2081c304e4656406f80b2016c4e3403580de348c01a8125045a277406a81d7000a262c68389dd01c2278402e81d71a46276c65b89d7035212e465e422d806a01bc69185110249047603182f4806b01bc69180350b25045e0a88178806b00d467f806f006a15c41218d231a760d2c2064035806a01bc6918592806b01bc1168035045e037c6918063023900d60378d23196e045c288822d045e00d2175c2ab077900d669181cf00c628645098339006a283c26d84bd031100d606f805d049a02942d485ad0cc2194c30385f3006a348c03182bb057a01c40258a0c845b348c18141b981be328a08bc06f0a2235da070c349098101be03789e3022e277467f89d901c201fc06a805b0bc6069c0dc89db010a30fa0dcc19b0d71068602f804900e1051600282ea80df15c408b8d0d00de075404281a502a606840d3811700f605145008a1d13e2016c0c780d510fa32520a2c11700de02140ea81a502a60514010801b037202ac05f850b045a1664002898f01aa33bc02d8d50845b008400d80050b32264a0dcc573010a07540d081a502a6072c010801b034e01ec002887d03720d2c06180db045a264a0dcc571048601ec0dc8ce7045b00144c780d519de016c64a41b98aea15c4511840f08e608b450f406f8b2601bc0dc822f05ed06e6297852300de15fc09f81b88b33132c038406f80de164e1178a108b2316bc052457f8ae2045c1218303030215d409a822f135a285c095840f0e890606023805f19cd01be08b830300be15d42b882430302036c023840d0696115c22d847707e601ba206c22f0ae215d42398a171426103c116c463118d06062b88117048615d429785230ae60c940c0834b08ae116c23b83a70373086c1164181845e15c42ba8473135a285c509830b08c6229a08bc117016202f40c089e313b201fc02d840d024a27ac68f81b903420ce44eb89a7034e00f42bf80c902cd15fe18589e4881b07646ab434d809231b2123c04718d906060c08117017a02c40028247133608bc50884db0349091e2888181022e02f405885750a5e148c123821b069a347c0dc81a5026a136c03d8005131e268c4c6898300b60ce401e812b01921cec66c82ed0e650d3608b852f0a46091c10d8181060602ac05b822d008e136217bc0ab016e00146518990845b15d42b98325026a08bc509834d1359060629181170a2214ac26180bd016214bc0c08a3b19c208b410d822f14220bdc425422d827e35d20c0c5110a4614bc123821b045a06e41178180860700141178990845b148c29584c31972332c2ba8573064a04d41168303140626ac1a6c30b02561cba181c5730aea0c941a68302845b08bc1164247822e144405e80b1027e0bbc11782471a8108b603d8a41136a351418580cd007a336208bc117000a10344c5411780f6144408b8085039a06840d381b91a3e103411644db81be008400d84d985ba01c2116c005045a266a206c117010a0734123c247034908b600289a30672263c02d822c86070c0c43d434d895628bc4d7830b0a062192181c88d05da218a123c0df048d0bbe00289a305d716044d042478042006c036422d800a26744c68983007a0c2c06681679a5e024208bc51102ce1444092852f0a46045c10d8a11143206046678d4e830328644c0852b0a46283c26189b310f622341168229082210342bf84db09b2310208bc1170a22059e11781259ac61ae208dc00501ae267208bca110a22286419c89f700b600144c880df00c232dc08b811b014a04760648ca31359046e50c833913ee016c2d686530be63504662845b141e0e3c12689b3054d045e5088a19067227dc02d8117014a035c509411794320ce44fb805b000a264406f85ad0ca617cc2c085ff049a26cc50982a305760af45068077809601da070c32d13c9)))) (q (q (ReplayFast.packedGroup 6 0x291e21d83248d772cf40958ae68d3f1aec516869e9447020404284fd144529161fc8384945b020404281e91459290e0408083087204da09ac081010604d2175c55105d526b61e489ac941310c45044a418bfe345a512c12b15bd1aee5178a2503361aea512ca250d0128fe0438081064928ee23e8490944b28940958a25010202140948ae2826b10d409a4a398b9e19642b04a3786ca0dea51ac36307960dea519c36507ba0dea517c081010604c2516c4f9038d28ae2ef8629091d2896040808501062c1c0968b3a944705cc0e44a218a9a159a50fc12d02522c424dec9bd0b9d1bce3798378943b14e44d64a1b83a605640c447cf839e285a3dac04f013d05863e787bd04ca1ed20afc15f02c214da50cc07d1a2d285e0a881889317093c4c54a138672093425582a6866f01fc19b85e894232fe41658c08941f0d2415b4a0d839a067a505cc3b0ab928261f689c8940f11f424a4a0580a21eda501c30b060e2ba2500caf1021a2b6a4ffc0f1190d27f6028803093ef121c2a9853693eb129427d84fd014527ce06080af0312006c03849f1874a27be1a382b6935f0d044d7450596662cd41d28b2e837f06fc06e809e8897112c282858293db10ec4f4c0990271279e338858293cb11ec24849df88f6329a4eec5890af92756218857c93a310c41c2470983d2091236ac5230af9180e30187090daa272e2c48223048126be12b82b2935313e42be49a38c62191214bc6f306fd0a36146801d052d1c1e2c2857c8e07013c18d8251051d1bfe29984a48de718542b746038c061bb632b8d1c8c07180c3818c9f0e0e1bae27489a88dcf184431a848f0a3a0de2301c6f30dfe162c37386570c421bcc37f89af0c061bac37686f789ea15f2376c07b00fe268c37b82850dd9180e27a860308421bda301c6e70cae188437986ff135e180c03f807913aa0c5413089a30afa163c36a49bf82e6080a4d1c07b00fe14b41c589be8ddb268c37646f38dce195c31086f2937f1bb44d186f68de701ec03f89bf083a1bda373c6f30dce15044e586ff07ca156a4d8c55507811bce2a089b113961bfc2a0855b07b60f3c37686f30502273e1b483889397272c4e889dd139e0a041c649dd8a8226c24ebc58f08d92756275870693a7162c23b49d18862273e37683e30ac1272e2a086e71396156a4e6c5df0c7e13924e5c3c307be0f4c37686f3086227261b48386938f195c2b049c58b1615f24e1c58f048126fe37b84178886105a4dec61306f526ee2f586089373195c2ad49b78b1a15f24dac485090600c24d9c1e51a15268e20f89a293630f0c2ad49af80f601fc20d84310dee268c37649ad9a4a156a4d4c07f00fa26a24d5c6590c8926a623e84e4934f163c2be49a386ca10624d0c24f05aa0ac24c8c2f1142a094462746ef8b4617c20efc2a303be01aa325c435027111d627f832688df11d42bc846e8b4b037c123c04b1895078609d80fc837305e40fa8200819f093c1da86ee80e7033401f83130121010602482e500e100ce0198073177a07845cb834d174a037c02f807b00b606e45ab8c5100ea2c740888105008200640258be916f634cc5f182db13422f9c189864a80e701cc06780730066264412380d7159501ce2d2822f00e526864d08331067630724d0cc2b065e307a4cfc48b0a6d16962d2822f150d267621c857c8b4b00cc11785a4933710ec04f45a5869a2d0c5c88247161e04b42d2499984b6096429b499788660c7a4cacca902fd264e1b483849323032406b8b28931f08ec2be498d83e607fa4c5c2d70565262619885e8930f04fc07e49838a2a15f24c0c01918a1229e20e85ce843307440f741698292067410c8168910b0fbc1b48c8490f711941ab486384920a823dbc25305251bbe1a382b08d7330bc19f8c2c8b4b06b42d246738626023a337c2e3191119b621b83868cd7159411241c1838215f2334c02f0521199e0aa81788ccb0e6407b4453871e114a331c59f00d519861a4824f0565196e0248c50824b17a4092465384920a8a2e8c1570929169601e8149011a16940ce425384aa094c29b42198b861742108c2110a520862327cccd0545059e03c81668c9b016c64e464b81923362324c06518bd004e19a80128b2f01742cb464781a627d2321c3311a7d190602e8cf289b3019426c4637865e3602035c05700d5124e29d8492892b14ec24a417d80b605f2048c0790121067603e819c85470174151408d80f20232179c07f05e50a8602e82a0854f017415342a580ba0a920c1c05b030505fe02d817e81ef016407b408f80f2023a1bfc53d06fd0df629e837c86f714f41bd455d8a7215722b0c5390ac10de629e8378892f14ec24b448f8a76123a248c53b0921186e32d861a8c63196c31b45f38cd217ca301c6690c05175633485d48b87194c2e145e98cc2323a2edc5e90bb518be318862e8c4f18c4313461d8c62187230ac6310c29181631886048bfb18c42fe463f8c9a191a31cc64d0c7d17ee32685fa8c53193431c45218ce61482306c6730c81179e2f3860c8bff18a432545bd8c9216f22f5c6630bd515be337856e8be7199c2b745ef8cca15ba2efc66d0add173e335856e8a43193c29045cb80c634a22e4c54d1905028e04080a2813f020404f418780c6061a17ec08705f90c0604383008317018c0c5418980c606220c6c0630319) (q (ReplayFast.packedGroup 6 0x39c08786ae869f11741a74a6387060a3a346c34f0d1929860c88baa869f118c1a740c9825a032404745c78046005421885c68d5f1abc07345fd8ab617f416846af80be0194030810514fd0e6e2048407086e0da41c540e781ce0e6c3574a5b817602e42854a3780c2017c53e8985857a2a02357c05f0d5e29b2282cc4508760e2a1cdc505059626141cd4091835e0242282c0e7130a01940308504930b0b1416080e700c22b320b5c43514bd039e4c28a370aca0aec52d8407002a008c0b5828f0706039c21f8a5f8b1611ca52dc0e7087e019403089850576008c00a816b051e0e041e085290522170e251820282d705ac02f8a6d02d604240308b3082d705ac16280e7060a0cec2e1805f0176015406b835b0c0e0cdc2f48a6b00f22e9452445c388c6039a0b5c0e700ca2d9c231806500be29a419880d300c62d4415d80550046005452d8cd30b66170c2f3816b05220c141ad416b891a128c5a680370322051c0b54a5b8176019403c807f15d62e945b24a3780ca017c5328b5b058a2d724f3c5350a520f024c2c065130a279c5b482cf16cd279e16382c516dd2616032805f161a29a237ac2c5181119ee1678bfe8b8f10cc1474593831e1932256c0bb00be008c50a84a98b8e164a235cacb061a29621fac41f146d0e6e032806102122e2a1cbc191175d0a9e2ad89e70ca9085e1628c16829f2b1460982cb1845039e073806500be29a40308109165d039e07382c5151505360848b3481d3042459940e780be039c074821707ea2c32074c0e700be29c454f805f16020e3c02f82f5057629bc0748a0908d211ac56c40e980be018c530806114b60aec02a867d14da1abc19780d7174229cc07484a70a22298c02f806314c21a5c26b818f0946297a074c67d00be018452d805516fd039e02f806314c2018452d8a65017601540858a6f14da1abc19782bd01ae1594073829d072e0e6c074814d00f201fc5248ba514d5053668b8ca5030503a602f8a6f14ca15940318a61130a051c0a780e914be18cc32a84a30926156c38240e9829e053429040e780be018c530806114b6261402a867b0dea334c2da8cd1001e039c07482a7095a12a45b04ba189562dfe6698cd1054e003c2da4b618ab6148432a4b0d94de2c061618a6c95b329b43578c030af92a7e22e8a9e95a311f42748490953f2a7c56845fd8bfa197a568c05f069e312c56849838a26260a566c10917112b1e5dc819117b52b0621b89c8953f0d3c545c0611881299e1608bf68dc704b40948b0c869f0d3c37182cf0576085c05d80b7080e11645d0450582122e121a7c6e3059e0d3c030810f02121412509c5410b051b8e1a7805f00ca312c563435389fe0264194434f86a60d3c16182c50dc6143c15d8217017602dc031805f00aa008c22b8ad5153e2b645338a8b00f616cc2fc8a15159a284c1c7840694cf007c05b8c868dc70af416280bb016e017c37184571581297621c838a8dc70aec3718a5d042e102252ec2c317891b8e1618a5d0dc62f1252ec0bb016e017c22b85aa8dc70aec51086e2949b2934524812b14b92936096812914992886011801509ee127c14846e3870615f2359cbf31561077e008800303bd152e2788b0087ef0d8c2a54217842e0fda357c0650d5e0b141658b608d5f019402f86ad94d20af453343fd80c2017c62643f787ee2dfc2b280610b6d0fde5bf83f707fa1aac5bf83f707e21594032805f0d5e132435b829d15610fde1fb8b7f09aa15942678023002a0a4c35686b300be1aac1338aae87ef2dfc51086e3099e2dfc2b28023002a0fdc14986ab00ca2fce16282cb17e5302e0848b769807008c00a849f05252e3e27e857c96ff312c6018b7f00c204245c74c0396fe017c6258ad4978b312c5d0c06500be2b541628c2697070d8c1bc4b7f82262dfa10bc54f043e085a5bfc6e316fe087c23286b096ff017c6258ab6955b2e840ca8bc4950b063c0c88aac8dc7312c5bf8b8300c22e3c371810915092e0e5bf86e302262a16032806100be2b545428395158d1b8e5bf86e300c201941dc8b8304421aba5c1c06116fe01941dc86c48dc7017c6258ab716fe312c03080650772302c6018b83058e0e5426a86e2970304245c04a7b956a042c53d4c4d8b6e2994030805f1657041453d45b78212043c59540f7830616dc07b4c4b817602dc22b4b7f8aca2dfa624c06100be2a145afc10514e1041e55b8b83020e2d7a620c109021e2cc261fc1b703dd2df65be810915611bfe27e81730dfe07fa10bc06300c207cc10b4b7f80c2017c5bf8109156530b617280748b2f165c0bf4c1f827630761d580fe97f3092415f82a097cf051c0bf4b9786ae198e331860a808f011c5cb4be58096326a300c5ed0c012f8e62d82b297bf0d241594bbd815e02b42854ba586362e7612882fc9737166c0c34b9980b2345a5cbc0db00e1290652085068c4b18fc3124b9581fe086a5c8c0630312009c0614b7b8cae18d42474b7186d22d5e2aa85369687099c59ec47d091d2cee21a84728bbb177426f43758a3a0dd424a46058c0a18ea594c555076d2c760fb8202962310742218412961f13fc04c81c68147013c05144af8a0612ba4cac99500d52c060b2849695fb11ec29d8c4095472a8c580830715f92a8e185830d17112a1e29a82009443135420049ad87ea28822a2c5451359) (ReplayFast.packedGroup 6 0xe2c13084969a4313a451d49c987de272268fc0510ccd345627b83289a270dbc2438ca69a23169c1ab4b6796ce2b12687c0d91929208e27884e9104528ee2ad8c3b14750e7e1b3839f082934365b389e29a1710ec67e4d0784c20c9a682c42519410e16221838499fb13dc3834cfb88fa138230dc425083a25021cfc61b073d189631284de906f204c41b47ad8fea05943d64c0f8a76303a67ccb67092d33de1dd83bd068e115a67ac3e707a223aa679c3e1079623d2676c3e711e133ae1b78c4699d30d0c1784ce786de14da205c40b166133961748261063d18ae131835107b218ac56246238c46184c56245c18be6170262bc1150265243662b890c99c7338c27984eb0fd5338e43284ed0fc533861318ac4986f30dc27984eb104530de48984ed101524fe1b28c36921b2434213841d121524364868421127d3376176861e906720cc27584ed102120ce49584f31065336663483b699af0f741f088fe9743109420f896e87cb22d41f28894879b109420f88c6878b335c1e28ba10799335e66e8cd919ad337e20e894499bb24dc4a683d311d933661e483df11e9335e47f83c712c50f3649e83cd11e1333e1e88828980f0f444ae4bfb87ae0fac47a4bdf98d20bc4499cbdf078120f641e84eb09da206241ec83d09e624ca593cc0717f60c345934385888a22fa1b0c361070933362248a12999311244604cc586d20fc41c2440b9a3a2d8432a86710816317a661c11508313306212841d128532fe21484270ecd32f612883008c37186c3114cbb885210743c14cb98f1a13c439344898aa6122429b4caf8a62149c6574287886e02541438328996f1d1420e8746995f06142614b31966224ba654c5391471329e2a88536994713a42768724989b13a46264b6f96de067a650c81b083a20725b2c4f916c91db6650841d08461db2650c93f08521daa64ec4ed1935282e2748a0b1679326e4978ca118bd326627885f2991f0d8c4ae4c6d885a31b2646c41f0856247a5b7c48516dd320e20f842512d931b620f84250ef9319e028829298bf140c2a385828dcf09ac3734c5982ca30f262bc41f0856109448e4c4d89da1fe2379c43308d9164e2c98ae086ff0dfc31d461d88f6150c61e439d8c5e187430a854906c611141ce44958a7a1bca18ac3150c0a1252611c5010a2d204e2748812925f11fc28184de906f20dc27884ef102d20de41b84f3125d204e27684eb1025307e25284d1051d305e026809c982730ec2b0437f8c2a0dfa1a7c4ef069d303e23e84e902af055c2484c098aa2130a601c1410e912f8621b828707151afe02a86be97bf02fc07e4bc5805600b40d280c114292ebe13e835297570df45b3c6150c75059e01d81668cef2d9c33b4b318a822cc43224ba5819a059a5d0c3cf07ca23aa588c3651621187e1b28b110a82187a1cec379073a0af42334b9786e214da4d8c37101f226c2508ca111569157e07a855e8c3f187c2ae4b7f868a29825bdc021017206925b7c153094905d6144817509492d9e32c8d1c96cb07a45304b618be61bb25aec47d16a3150461e49cd8a7627321e2c3d907b60f1447c49cd89d211f44e64b4381a62e5a046c0d50119078e06c81e28027034c009467581a219d2048c03d012128ce20f8a3294ef13a45a14673819a19ca20bc41d082d190e06b8642948b03540f14a2188622912103c15b040d281e0288a7693d704f451040c9807603221a9c43b06a51c262c6870893c713a450349e181d6307a0f0c0eb03c1276e06f84d893b3001462b460380f601fc4f18c6913c201f44ed8d2313b235fc4f5852b0a46180a5a6c123005a32b459ac0bf135b285401a4525896a14922c3c5871359077e25581de8c0712ac261860296670d1c1d289a0966319642ae4b1982ca13c44f24b13839e0632103c2070315165e2f4800b0541077e0ef8596961b052c0c14b01883e10b4215875e95b310c41c34aad8aaa154c15a4a7984d6099c3d94a77836e128c0a9817894eb0334199816694d7122401842a78a820a9a530c58d0a2d292e25b8bde946f2ab40c98a6094430d0c22b49bb89f207ba107c4350b1626a2106c08700c2083c106859b0a6e097c01845258a4a14ac298859b039e06224cdc04f013517ae1648313007e0334197824913362fe42f88cd10bd6182c13683dd06ad266e1648313007e03341e583d104da26ec1ab498387960f441eb894c8d5f037c616468d80ea3224057867d803a0ac22e3c4ef091d0d3e2a1847b16f6157218ec4ef187905fe255817e81cf02a400a899b0135015602a8a6b0d5e039c087806100be2a0c1618a8080ab039c08785c714d61abc07382bb00c2017c011801500aa292c096831d146e2a04147868d070604e218ec0e714d6018402f8055149604b42e3831d0d1a2a0218ec43b0271015602f8a6b00c2171c17b86af057628dc540831d065e0d3c4c18a7900aa017c030806314ee0aec01180150522128c53a818f0d2d0156182867d01ae0154092408d825a02322e3ca6b0d5e0aec51b8a210d5e29ac51b806100be0aec2e382f713892b360f98202946f018451b82c1058a2e22565c43707152b1620f836506f1164e0a38592953f008c05d8a14951701e403f8b1894e704b40948b1294d704140734a638a4e14d410d431d8046005418e8a6294d3303c60384dd17c102360d7808c8d5f))) (q (ReplayFast.packedGroup 6 0x20ce2a88b968a3f13d428f4229812608a409c45c3810e170a400c0a7016607ba22ac4f5142a0bc413b832887b330642c08c1a878b0304400438580963222114c229086a10e41ec843b045210d421c8d61106613d421a843b078a126c1148439083615d4049892d054e1afc098808312ba07cc17b838508a925766a482a6925b15e46114833845213144198439086a0f62419c435087610e46b08acd086a3552381c13b01fd0f1621d84350872106c1148833078a31fc3818409098a086460685811add0f161148899106616bc21c84350aea024c0fe8131190e03ac24d82251b0a10241e280e8913302f46554833812608a441981ef100702ac4014833812602f4401c13113fe080a10ccbbd0431200605781ee8453024c3258093045219ce21c8138807f00fc3394229812608a409c47e782a6068a381c80119ae0f8c3f34229845205cc21d841b045216343818cd710020f8c12187e7846a14e40b181d911de30dc0cd85d88e0708a42c6809302ee3224381824088ab20cc22a4703843a04c4204862b83c203a22f2c95d1aa2259a114c093045204e22e1c251006108a604982050b1a08742e1840909ea10ec2f2841b051e13141148cd7100214e468e88ef0cae13b411a85f2845308a4419845512fe24b44be896f05da140c61744558a72158451c86570c2208d440e881110063384415422988aa158432b86210a72338c51c823504521f943f387e3127e1faa2f2c3010906094425245c38a22090a28fc01b005e307a22ac87f088618aa074c9eb01d229ba147c1e90395024e27a80810126163428f828f138a12b459d8455080a113c2268c710485147e27a84390afa14b429785c307150a3e0498047051e05cc026858d09ea147c2be84090b52163427a857d02220bd228fc58d0876027c06e8242851f024c28f84f5098a024c023843b0406081429a85290a6607dc0f98207094a10240278703051e179412781a703d232141e2810113d62db45b48335113127ae082810f150522fe0878b6291332d4c5ac8b6d00b6035403f85e28ceb046c07245e589ea1ed406e8bbd14c1147e27a858d0afa14ac25287030069067626e819c87ff00bc0158b35190d024e27a8d83012610e41c5838d0a5a0da44e2840685ef2ca46c28cea8127011c27a8093138a0bd421a8133192e041417b43b981563532119c3470565024e6bb851f02de0ee44f58d83098a13d424d8093087601340b1808101120c7c17489af142a2a7c62a80c1068a316c6c081ef0a2e08042b883ff193a08cc5988d1d0cae066c31088cd11aa2c4445d43ff878a0dc459482248773147c02689eb1aee360c2628047010213d404f80a9015a02ac05780dd177a2dbc15984570a2e15e450b8c47026603ac1dc8d8f07fe33246b683850ce90ee61e183b90789147e6c1841989ea0e762528533040508ce68e86570cbe17542f28621166208d40d9856918ae08d4119851f083221144638899116626c41ce88be96631fcc3fb861f0fe92ca60f98b568ceb2b545f58bf10cea2f724f5c3d909ea011c6bb8d83005e13146b1843b03460c7c17489af04ba27ac64e8b290812309c1c287f711aa234c2768b30984f347432b8621054e2b546138c1917d635b4160822f082e226264ec7fd1aca238464e88de965310245948d559a9235526c7c409077127ae4f581329ac70074016809f015603745de8c870a2e15e40994cc99ac60e1466488c69a9321142218846991f352464789449b1b36041004d8b8aa635e429b41b589e606d25f1c24f17c536260fa820297f70fa45fd4d8781de14da0b4c037032205a26c2c555172d360e2518d689b0307d40fb80309afb09e46b54d7983f235e26bdc0bf05650e8e1d683a30a6d20064008cd69af307ec0184d7782e635a26bac1d7031135ce1f183e911d935c628d837899db13ac5984cd799ae33b44a64d6f87b235546b04d6d91aa140c4694d6b963a080c0fa80309aab0a9c426850310952e266aa8b88938b10d44e24d61921a358446b4d69840a080c0f9822487cb026452343d987ca228445e83d911ad0f961f283df07b6226a6b0cd651ac133d61ee8cf49acb233c22188d69ac724346b1462b90fe219c438885b0c56221a6b1c6771ac2235a23ac43b08e9358645788cf117a18ac4504d5f81da0ef233bc6771425356e21a89a68797356c1f083ca9ab722c41ea889497132e2445e4d5587c63552629c3e318a50f2e1e588969ab30054011805f00ca0a541734d578a82282a49dc3e3127535561eb88b098a70f5c49a4b85970a0f841e588f8932326446294b89879623124c8c99105f23152400c3e307d62002477c3e307d623ba49dc3d712752e1649e83d511e129f65c48a7d058a2e12642c3bd130e0eda5ddc43504f632141b58bb70aee0c7c62a846e976f10d423b44e583320ba42724ba7974e2edc26e8bba9aa7093c15a44df88fa137a6a8c2ed123528ee2a08a3a9a9f0d941b188be8b4f10d41f989d286b7169c1ad4d0d9a1a2b126a6c0af08b535261b28367127925a620f896892bf0f5c4af4d4788fe13825efcce917bd29ae2a88537090f121c5354d4589ee09ec18f4d43891200c26a0c3e310390d8613083609a7f09d41c54d3d80a20a4401781788b7f179c2df444198ae110251dc4e902ca28ea69cc47d09d23162609cc13092134ae21287ca9a53) (q (ReplayFast.packedGroup 6 0x2f467581868bff0d24070418d839e1f3c0c6887b15bd05fe06b829905760b941718af115d205fc67085b58492035c197805d0c16179c66882a3094e286c571807d0b65141e00d818883a7144457240f795ea0ccc06c84a701820e3c1558b7515b601640068ae103a62b8c50c85ff0a0e13746348aec801b01640038cd30b6a33c40068182800f001c00480f696eb0ab45ba4d6380e229226b0c0ed1b0d357e06f8d5d821229226aac10901fa2b6a6a8c3b515e5353616e84bd13e60aca6a4c017010e029c576807115de0b7419a8aea9a8b017c06f80c29a83047c56e49fd80fa334a43dc19108a72b9c1058ae0872b094c4fe43359a32035c02e832d00fe0cd4572845319a50cd66a08af30b4a280c57480df01ae0cb43578c5115e2006443d860b19a20cd41ca838f15b604fc07f4d418b4a280c06b832d08c60d5c3058cd1066a0e443578af088a70cb406b805d00fe114c6ae8af288a7017403f832d01ae17a43038cd108a6035c6708af088a70cb403f82e51a022b7c2c98aeb1a8211745f2807515d202ac05782bd08a60cd22c9c9f1094e12f42c94d41865a181c5f28ae914060af41ab4d19857a2ba402582bb191133ee197805d01b202bc1a5834515e62bb403f84630bd2181c67d82bd048e2ba267dc32f06ae091c5014ceb82a2056c10140d381a601aa673c20b15cd335e0c78adf15de002e255833d01b230645248d0115e23384161860b19a2002c1514c1981b2064c0efc2c503bd265618282fc80030004004899480170934576824915d2002c06c832f00ba16cc07285e7060a190c60c8af28bef0cf425582a30bee32943204b7585620ed45acc58115e52b3e16b8a4a842f2b3c10b8abe959f0af41608ace9613335c1f58d7295f70f8c1f4894695ef23441ed88b68d772c2435d43b387520e8429b41ad875e0ecc2cd41ab835606b40d48afa83572bdc0d58b7496af2d5c5ac4b6b88760c7a331c66316d60c34577466386260c1c576435981a6198c1ac451f805e057428f829499c7130c26b4ce1865e1194161835c99b30c1c1ac84dd199f182406382f286b30c1c1ac4cc994361f3c0e4400f801e0a825a5cb7702122a5a5a3c13d19592d0606f807486330c6460c43c9885a10bc488437b86c60f241bd4b3786ca03d41bd49d58b162752539ca73168d274e1fc89d28c4b0fe456c441385da13ac3128412954306b40d58b4a951f14f42e04a25944a2cda529ca2310011b8e3718b4094a329445478a4f0352294a547c1ab035a2a3a546ccd1054529465288a8d035e2a8265dc52903fd1c1e27c8706996f13ac21785f2995732dc2148423118d30ee0e480dd013925b665d8789084625b21a6c34d0489181661d8492862f13bc18b8605092d32761f4894897d703645f54c998aa6086a64bcd5f1909324e0b28ad097670e942dc425d84ba28520d8c23503612a4e54982c7176519a600d866898db0b2c5f641e583ca00c262cc05700b2017453f4a138886284a300c435023d09be12582f30c0209ba5c1c9ad04a200d230bcb8306c6185a584c12d16112c1609681291609077e19e81de9893035c2d94c3783aa0692617c4370719309e29e842d0be52c2e094812d16152d065a08aea96732ce45704b81803a01c25a3caf102562d1a59fc12b167d2d060958b40967304ac59c417f95d22b84575833d028e092415f817e961304a45844a7b94f6044c5c04c1f80520a4260dc15f033d30661a18b9c981b163c1214bf9896a14da5f8cb4d01492f7600c8bdc960f01f403d8b0697d7324c0f14bdd805a0a425d2c07d035232525cbc15903a6061a381c0eb0e052dee1a0825701c1149629287cf094921ee161887a88cf0cfc199846696df13e40e24b6d83ae06321acc32d06b1160e2a185030b052d8e29a852907752d6641283dd10692d5e1f48d4096a710dc1944b3d843a31fa59ac2370be52cc629c8237085e2d8231fc21d1319066623e86290c7e06642484b2b83d22ca62c68242953f315466c470180a2170a37ec0d906b11bee02b8d668dcb12f44c54395865e0e545fc46cb810a074c0614335866a093415046b181a201aa0a6c0611892043c0a646a588f60c7234bc6970d4a1c0402a84d50dc91a9636586a50b1a07a411f821d0d610666541816303320712352ca9f0dfa015437284d10df611ec2a186a509e2316254fc05509961b92108c21d0421023601d808c88eb026423a44df89d2137a541c4e919f51db621b8d448c9f163c59d432398da1db20bac4ff02e9032e2748b3c8123032c0484321864615ec190417f8956193c0bf4a478a7632622e7c4210b9d11560fb8200864f058c24b42298102021c19341eb81f20ef411983ba83cb35e46c2409389ea024c1148173098a07240e58a1b03d62a0c0f2828900e205cc27a81cb08760c1426281a7148e115428a89af0656310c1818ccb0572166401e8ba49507024c27a822902e6072451181e5153e2a0c5bd8b11851635f254fc093045205cc0f284f50872126428f89fe9507079427a81c9010a072c24c85150a3e34642be4485890a147a532c083190e02dc01841e589ea07240e584a503ca12140d24a398aaa339a50bcbbd0a2d27fe0e481cb03ca06924f5c1771b19188e3118b1092ff07cc4fb41b1833606c24becccf106916de2db8b2b14c9257613c836b071524b627984ed1159) (ReplayFast.packedGroup 6 0x2bac16e8a4b003a3222005c00715ea04ec5728aef01ae05fc56d8059065e042c57882e5070a34045748adf057a002c6698cd100820564570818f0021002e03e869515c6063c12e400782762b940bf8adb000e0e4c5758aef00d62b8466b800a800f14040bf8adb05ba2b9c0638ae1027e01fc57685b9135e0e3c2538006827f0b74577833302762b940bf8adb031a2bcc085813f15e1063657780d7066605fc56d805905ba118c0928305031a0bec576418d95de0e1450140c785ba2bbc4d284bd1a9a27cc10380c704b60adc51c818a8277352409d818d15e904ee577800d0276078c575833515d906365a085a515d22bbc16e8aeb03520cd4579818d15d905fe0bf8aee83c70d140e88d4482a703ac0a9417f81d600344d2817f15d62b9c16e80750d1a03f464480af0762082400e864882ff05fc574804b0cdd05fe19780d701d60af412481e31a662bcc231817e83c7092415e832f01ae2bc4232817f80ba03ac00680ff071e0a842fa8cd10b7a334c0a1807b024e35020acc32f057a194a035c2e5066a2bb419786af00ea2f94644804115ca02bc574801d19a20af430589950df9002e575806b15c2002c2558adf17ce33c42f08a4480d70b940f185e119a20106197807517ca32240568ae900360af41248189094e0a8a01bcaeb015e2b840208adf006e2bd460c8a4902fe01d2020c05d01ae0cac057800b15ea0d141a58aed15e601fc12681591a2e17a46698ca50b3a3344150839115e201ac0208a48806f0d14576815900fe035c1958cfb149200dc37d42f3876a28020e9cb1315ce06b61058d6682b7167c678815a8307064c06a8057094e00040c185e882bb093c56740eb81d62b6c00c815d1492042c6358af083070ccc25b8af482bb03ac6b3406b800601aa0adc19303a6000e001817c81d703ac56e818302b62bd40ea815c82b703ac56e818302b62b940e6815c82b706b45708ae701da03bc015820b02b6062a0d6c183015a00640d6819319ae292426c8aea835b286402d80d501d62b7403d8d36834b0cc4577418381d62b7401581a502bb08bc571415b934a0034081855117f105661628d191491054e00680fe823b015c230833101ae17a43038647023a060a063c0c7134a06b4579815b02ba0ecc578846115ea0564571802f0036054c15986e505762ba463482a986662bb4331818309ba092c667415395ea2b8c03e80d7015e0aa46b180e188c20ccc02b82cf077d031e01780e116f617fc15a832b068e2bb457a8af3018e2b840ac8ae309ba0b6416e82d715e229245748a0308c2092c6678646818f0d1c579832b05760b6416e82d715e229245748a0308c2092c01c8647168618240c880c715be0bcc0a984dd15c50a960fc8caf0911097657084b9143508361998cd283a7064c35841a995d60aec0d484ab15c216d432141a995d6092419782bb054633443058642831b2ba45758249065e017404382bb01ae00341a1851115ea063402f80df13f20a7c5708ae309562a344fe418d810e0d0c2888af515d62ba415d800d134a2924173818d094e12ac57087cf039e27e40298b13031200ac6af825d041a2b6a0c6c249065e017415181090bf22b6c1d3870315ba01ec624418381ae2bb4331832d06ad04ee1a4800d03a2351400b89da8023035c02d82e517ca2ba409d82bd15e61a54696400f858a035c19e805d00fa16442f485b318c216742fc8011030612ac57087cf15be00dc035818d15b60e640078664830701f419e801100ba035c68b8ca50b6617e4162859510f62b6c0c6864115c1004602e80d71a2e32942d985f9058a0034253863710f60a940088adb071e040c0c1845282770cd45768343010e003409d8ae501be27e42888ae109562bd209dc4a70276340456f818f15c201d464480ad0a0d04ee09d84a7066a2bb419780d700ba017c0d48ba515c62ef457a84ab14362b820d4c343010e0cbc06b805d001a030c0d48ae109562bd40ea8ba515c506a600686cb15c601f40d48d0e827f03542c9813b9a022b7a006c00d19ce2922006c00d15de33ac57580bf05962ba44c584b716ea2bd2006caef001a0cc4579813f15b63574577800d065a2bb41988af319d62bac09d8af105b62eca09dcaef001a0cc4579813f02162b6a08ec30505f5003657780d71702074c524813b023a2b8402d800d15b604fc6968af2801b04745708aef01ae33ac575800d071e19f41c9c10b15e104ee57780d719d62bac08e8ae1017e01fc03d8aed15ba095c09d813d15b62bcc006838f07260ac416d8af083a7074c03d8add0276359a0e9cb7515ea2bbc06b8b81023a2b84698819303a535961d58ada9703129c6758aeb1aca292416e8ceb15d602fc0558b81056535962538ceb15d62bbc08e8ae100b602fc6b282b3135e093c576807f140603926b2cce119d60b645754ceb95de0474570805b1aca2b6c09d813f15ba2bcc03d80d719ce29241628d2c99cf33ac6734863857a218a675caef1aca2b6c09d8add00f60474570805b01ae04fc57982bb1a59339e0558074830f057c0d2411d823a339c0c3411d823a33ac56d411d823a2bd45ba8a48823b0474055801b18a229246b3c10915b519f605f80ab05b619f40384d659aba33ae055810b00ea0b94578411d817a0472670c11315e12dd60848adb027e2d6250cc33315dd21ee1cc82a4830f))))) (q (q (q (ReplayFast.packedGroup 6 0x52604081c281e703e407941478292051c5df430f86d22742184c8b90a0622ea0b4c31911a900ce27984ef09d600cc1878309163e296458d8169162903c60788122882b10dc63a42ab89de0aaa205c41f166d09762a3825c836313b40d843e587f22eea1dfc32f10c50ede21b8d3e872713dc4cb439183d22dba147c4f9051d0d8e03c8b0686b314e420543578a7a151218ac4ef06290d261f48c068497092c5c2434188ba34120fcc1f909110c6e27b8b7e859b093c12c838a857f23cc22288fa801b06f40064217809e094418d8290829f053c10b82c705860afc55e414f829e0d0416682c915850d0660882cf15710cde3598bfe866b162c37942078b12081a193ccd5092d0c660a0874c85ff13e44ce42f78a7a26f2179c58f176d0b761b28c5708290aae21586e685530aac2a88369076d0a8629c8b60853f059452742978b1610cc239425f89d213c43fd425d88fe12ba126c4d10125092e1f583d707c623aa0d6ccf519e623b41ea8936835706b40d58af8841b12046534207844607fc294856683df07cc17b41e38a06351a0efcc711651074e0f9853683a308d438d411d868604720e6c53d052d06de55e830b157506965518b8682c306940b087c2835b02240d58b73035e2de20d4c999056105860b081a504c61ee20d2ca7902c106760f9897f1a8506364cc82b4830715ec588839c82ff36044d6853682fb13cc277882c805700ac00c817882b70124644415984be0c020a9c43719f9052e27b858b187104fe27784e9124504ee13585c6823b094450a40eb930603ac1f183e9126d03de1f18c9c81d7260c4b1898307ba24f2070cad50b022b5a069c27b185d031e294852714ba01ae1018261064d015e11a8a468083101c1c3403986c609ac2158378806f05c410140119742337c4a6400f89fe0f92006c0dd009a027c4e0843b136e336a004c31b1979001e2bc81388007035c4c4400180022b6c0038d5c8003000406280071492015c0a9838f15de000c658800902262bc41d58aeb058a165a004caef02a60cbc1988d5115d5000e3038007149233845778153000e29241d583a715d62bcc162864280032bbc01b800f00222b840038a49032603540008ae900720b2c02086fb0b3a0024659817c8003031c571808515de00dc0018aeb00ca003c0088ae1000e29240c980d500ae0034127806b19a601fc57683410186075406984a701ee000415d85b881a7000c575807f15da0d044c5406b818e2b8c0428aef00062bac032800f001a01ac06982b301860ac40ea80f681a7001c5248057001e03540088ae100062bac1a08aed03260d1c57983371a69031e5778037001e004457080071492064c02b807d17d501ae0038a49001e004457082bb02b5010601c82cb01a500de0038a490082280401b800315d62ccc1d28ae900d62bba043c4b7141d01ae0038a490072000c575800f00222b840c9832d0596034c576859d03062dea020c00315d603ac00680ff076a00de0d28af280072bbc14c800f00222b840038a49032603540068c19006e0b141978af500822b8c04281d5018619e402b8cd30df633c4001404180222b840a5807d065e001c524800f032616c2009c1fd072900460038a4901d60034035400f800e2924572800f00222b8425e81d280232bbc572800f00ca0034020801106660cb457a8aed03a2021c061401195ca00440098ae315de035c0038a4900ae01f46698cf1161901060098ae3000e292457780d715ca003c008805706560d041a48aed15ea137403e8a408027001c524801303222b7c57780d715ca003c0328057001a0a7c503834706822ba45798aed059601fc696401395de035c572800f00ca00440068041053e004c195834115be2bb40a3807f0c99010657780d715ca003c0328011000e292402b800d15c601f46638cf1194a031c02080c30656345a020cae3010e1a640208aec818f2b8c03e80d7000e292402b81d1041a2bd2020c4b715ea137434d401395de2b940078065000e2924006829f140e0d045748aed00720b2c1ac400f801e2bb45758aef0022001c0098a48801f0104006808713f22b845778aeb0022001c524851115ea031c0c88adf15ce003c0f48c71004200540bc84c5043a1ada007c51115ea2bbc2898515134a15f40038a49018e064456f80e115c6003c57982c506322ba412485f681c3073461f404180822baa063c0071492035c0ef40418022144457a804115dd01ae57381ad1aa901060038a4900262bb41a18b5880232bbc020851115ea004457084ab15d6129c03589af15da0ce403f80071492015c06b80c7039a07bc0db8adf0322051c17f40c781ae01042888af500222b842558aeb094e01ac4d78aed067201fc0038a4915c6052c0638ae9049e262c15a8233078a2bcc0d3819d01c2174c5788b991ac9031e19c82cb04963362035c2bb0a222bd4006806505b20b5c5778ae9023a0a7c0638ae315e601f403540c7801a019414f8ae3000e292457884a7018e0bcc5bd40c795de1194154404180222b84253851103ce2bd42558aeb018e010208ec34706822bcc576807f00d501060068041068e2d62063c00714920b64670406b85ae2ba416c8af10576001c08e8a4880830194061802905650046253800d039e2e44289801119920f12008c7cf0c7e2c4a005c59b0311001e0038af50016) (q (ReplayFast.packedGroup 6 0x208e1008807850609cc2fc48058a6a325a3ffc5f90401077e05580af03bd1fe611a87de8ebb1d74214842f10c11fae395842d10811ee63dc87e909d21faa3dcc4ed09e222223c4c25f189a236a3b1cca319711d7639784270e691d5665f87888e63208c40f84ed129d1c2e385885d085e1cc2385c42d08561cba373c08b0dcd071e0e381c48e0b05bc25647018872257402f838706da136237ec6fd0ffe13ac40346fd89da13cc473421184222014276890088e3113c23846fb885e108c42f46f38efe10843b146ef8846247a373c0f500011b9611b82350e151b761c480150daf10c420346c7893a1b1a1a0c3411942107c41546d3809a04e2367c37103d51ade35b892908562522365c423085e24820f5c55503d51b1e1c08536838f305c0e346c589b2120c0f746c387ae0f8c49c46c188561d9235fc2350ff11ade21284271221074611b81d08d6700bc00e81788d6310ac4a346ab884a10ac3e046a788421daa331c0370cc51a8e29b8575070d0dce015837287fb1a8c1fe89008d4b32dc2e7876a8d470ff427588e48c5b150420e84430c591a86216841f0efd1a762138425121d18de1b786368d371a5c42d4471886211c2187c3ed061d11c61f684708d33162c2198476833313a40cc4697907e21542a08b2b0fc21e7469c8858857f0afc221844911e904de21d81368347057c0d146958a7628aa349c9990c911a0e0f685168cff059430e467d80a212b2319c6330c1a2a0a33cc3690c6d19be25683868ccb0e2c054836d06d605c40b68030842712e410941bf8272013c0df430d861a11ae235830b060e2c82235cbf506262c8a01cc03908d60c1c1898a56861b2c94602830d17ed194e1c586530b79198e0b684ac8ca70da4203464792060f5c47b464387ae238a320c703026518f60fe85c681cf039c10d41a98a6214d40d4459781ba028200ac0150b2d079600a81e4890f00542434637802a29aa0c1c015030505fe00a817e833b00540ce41df802a077a1cac0150729004e00a80128c1300543804607802a362a300c0151369170e00a85c28bff00544f541ef802a07ba2fcc0151b0117de00a8b108beb00546b545e9802a35e228dc0151365137600a8c7089b3005462340c3802a030a018c015006112b600a8c3288b308dc39f43fd89de13a4473439982c62b4217ec4950a36287214ac4ff13b909b615589b883570f8c0d54137813211d409b82e91985084627884e9100d06c60d88ad0836f13fc04c81c8836306c431e41ab8556271a0d2c26b1129067e26e84d8829b13dc62740e79ac203fa01cc1b714a9005601c801504460ff205dc5670a52080205bc24904d9018e2188404802b005401c8b3d0d25018627d806c80ab13bc2e74015802a0154355803900c6018410840a98bd2080a032c2030a6a297202fc2030a6a0e1a011cab708c62aca010c18f1555005600a86970042008c03280a900c2017c0828a808153118c0a64065821e008e0108061002a1a5c02f8023029a118c620402394e2118c5364021802a312a00fc4f7136d005600a8b2b007100562688023003e02a4219843108b20fcc23483c3002a10d405d82fd01ce02dc300841b007200840bc82950c7e20dc33f833f033e1a8c35080650299067e11c816519521c1205cc5f5040502a625680390b1e15f40a586f70a26069400a802102f202e40cf80a9013e06ac34e41a58072163c2568015004218fc37b817880cb019403086e3073206922fac53515b106ae030805f0356042452845e98a6a0e2a2edc535040511662688d5885bb107c16e437b950e297201cc6bf0072132c369403986f600e44c686a686f71afc26886cf06f6058c22c85db0d8111b62c5851688b317a400a80210d7e13440bc84f902c61b3c23d846d06f6150c01c84ad017602dc030805f02961a5c28b85790bea1b0c44286c508b2111408345f587b6156c32b86350926098418f86c705d2187a2f4c01500421afc268817909f2058c367837b0a8612b428a857d0bd21b040a584370d2e1b0c1ed8d210dad17a635f84d10d9e0dec2edc5430d4911b62538a5a86f71afc26a86dc869f108c59a4195832a2a7201cc0bb016e17a41a7845b0bd2176c36e834f0d8a0dec21a86bf0b1611b41e183f9186a1b0c32b8611086a162c256814b0dee1b0401c86ce8bd31a5c2f484430d8d17a605d80b708ae05321bdc68306f61b142f4834f8d7e135436e84ad00ca017c1f9834e86f70dec2edc4d50d7d0dee1bd8224869f0b9c26884cb04c21b3c369834f02961b021bdc37b043e1b721bdc5db0cae184434186bf06f61b0c2f085e982821a5a2f0c43113a5176e10f8c350db9174e11a82370e51171e02881b88b7b10e41c645b5815e027a1bdc42d01ea0dea2d8c5091705167e4d184de867f0cfc512412b825604a4000433f825a04a458141b18bb606c219cc333067e0ce4615459d8a7614f44a8459b87f210c41c6459798660e2a0f2ca3903c916561b388b2834b2a8c0d28aff06262e322c9c4ff189d0d5e3ad87690eba2c041ab459180fa01fc5f44581865e0ccc1968c2086970d2c22d45458a72349a039c3bf0dde01ca283caa1000113761c78bfb07a223fa26ccbfb11f20f9c4b144af864a266c18f4489891224c42798838891313c42778818835306a426144618eaa108c47d4453849e08ca18cc017183d) (ReplayFast.packedGroup 6 0x2594045829e83471f5c13080ef037208742c6897f044621b41c183810efa080c297852911da1b744d480a30a26139c0d186f50f4a25a43f646f58a82156c32b86590c6a1bd4473871305421c9c505872491cf152c377872505411bd629c86e505421bd450586ee90db06e410e89b28fcf006c017895c8faf06e411180ef0bb61f5c20383888faf03bc21880a88e1b1ecc3c987bb0e1a10bc38ac23905410cfe19f819110d91bd638a87d68dbb06e411180ef080e0e0c4d3403980d200e233dc4ad0db906e64a581b88b8f19ec37a42458a1a338a0dcc1b90b1e091407781b90b8e07fc218852f0a26269a162c2c5152d171e38480ef037210c42c785c70fcd21de21884768b8f171c100852f0ded1f9e0dc80ef0862271a15fca7d13120afa2d5c4f710ed06e60dc8204857f261453f41b9837216ac25182be8b5703bc2c681b9080e067c2d484150e121acc2d58051052116ae0dc82bf81de101c4de41b989921c2426786b3056a1c2426780ef0b8e258c22882bf0372133c35985ab02a60c040bc804d0fce239c28889b891cf29a459388e68373006c0dc4963899e171c19b419f92c6067a3e9c3eb0fa5271e543838a92c72fec4b149bd950e0e22086cbd1021a2dda37acc010dea2ad2162cbcb058a2f3a4dcc2230b120912077c0ef136b163403a81ed0485172e2e58242832b06545428a9503262eb20cacbc7032a2e8a493ca9517720b145da40ef924e088c202824b01de18fc4d9c203134b07dc08149a3958e06441658bb0924f0814077c15b01dd155e251814e81df03bc594417f98da2fba077c927044625fc59e81e9080a092c07780190207040407440ef849610140748101020603bc016802b017e131424d855702fd249e49385b6933b2a745eb82cb17b5266e4cd8a9b05862a624cdc2c7059e2f62393c7271951265e19482f0924f31fc49349958c1209440b782928b3f167c568498985960b045c5482987aa20a23e9c3d50fa525fe10e869e92d7056c1c280a889b7166426d82bd0afd25a60348a508efb09e414584a312b90cde19b877d14ce2aca380c2750e01258e1f383d512c5257610e869f0be919ee33d8ab305862ac233dc2c70cf5252e0ad82049283056c1c28917840614d41c441b182ca06c21bfc42d01ea099c1bf8a76904b066c41247bf885a107c3c2477d97e60af455741218232048238ac2370e29180630085e916e10d661ac87be8ee7109c210842f0ef91a962b686a50ee61d6a3b7c3d7122d1c4e389842f08421c82389c71d0846203a388c713083e1c423a1c743084622ca26fc635193e032c67284de8d431a844a084230edd21de4c883348ec3108c21087608f0f1e1c211896a8c0f27dc24386068df71bec39784210e651cd639a842310ed244e489842b084a24aa09bc137158924f60428081039123965628261073916562168594836f11f450581b715a11a9627586a486af13ac45441a584ca0692144c56906ad09de29981f703ea129413b82890061186e472861b12d123564ae80a9051617d22cdc0470b4a072a2cac41f0e890b9e5bd82e68a43353c2ca448f82da17d21b0c47d091e0d8429040b98b3623540b680b88e031c0410047eb8fd60f8c42087eb07d20fac1eb8843107e221442349378ab21344125493187861672426c7790846255a37fc2250dfd1fae3f5884c8faf1f1c2e787d6920711d44a547eb927a25fc39589030f361f7c2768937108e15641128a3b109232a427a89310fd525fe2ac824d12fd260e5d7809292ff156411285610cae18d4102816315a2212249ec559127a35dc424493d88fa13a42ac893d1825257e0ad8d6888eb0dec521827908e9254602381388fef05043fb493996262db428b4931886227544988939144d252e10285c706f5236626588d892930504395493d82c635a249ccbe5045924de2148ca892632754296838a9227244c213894a9147228c17688b291d713ac3f842fd84c60bf20dbc16304c206da360c6c10ebd20b660188d08e0314d4475468389ee1a0a272c15109c917de2fb86f394861bca2ffca4310591676521870080bf10e402f451f8a7216721dbc36b076d139600d851e8827108420944758bfe08120dbc1b709ca11d2493c45502011c9e11a8726921708dc38c4727846e1c9a481c72b04721f7a3a3c2370e8d17de52185f6920308d43fd48ff8e8208e43f8474d8ff608e43a648fb846e1d3247cc271189d0ab62a88533055a17e247bca4311eb01944038202855b0ab426148f382c634a21e0c03518d204741e048ed8a6a0edc47548b1990622c2475cbe10bf103ae1e1847701d5239630d8946916333044a545958b2a22c2471c8e30f0610843b348e3884610bc4914755997e1d54217892a91ab0a0c312c4ad0c4904de13081368e4b08d411b8724911308dc3a4488588622722441c3e912bd1ef621c89c88d571aac3e684270f79218e1eb89088e0b09ec33246f380ca29740bb870485530fbc15446ef8de610bc377485d87d2218a1abcb0106ae10bc3b9c42312151b0620e8760879321741e486c08d4f1a9c3b9842b0ecd1a9e216842f12250d5e2b68b010d4e0d5a43dc3ef139d0b561dd82d5078121b65828b3890d3323448784211281218e1f188688d63162c1fc8bb68d3b1a74358892690bb0f243b843db91060f6c43648398e1e13ac38a482d86f6))) (q (ReplayFast.packedGroup 6 0x10ec00f400d8066088c0498b290066003407781bf131d0036594803312fe001c006806f0c9d0036594821d0446001c019806108122c2402981e70a260034315813080a72ca410e8223000e00cc03084091612079c0f4897f04061a6c29a85291736306c4ce84d70a2614444c782ad00a604bc11789a302c222fa030c36914b900ce111821d000e2ca411d80330a5a148c2ba80350072018403380a3023a0a142398408814714ac2b984a5138205341cd4067806a31a434d84db170604741a282ee80c331a4642802d153d00e65ef802d060100ce594823b12fe088c10e8007006607f44e0803902ee05bc25181b900ce1054030832108122c244d7814f01d20784539872c80cf2ca41118007006607f401c84a1131e126c2518173043a27040b181d900ce0f0c1d980a314120e8c0c9872d0176158447488f10dce202205dc6570baa1f844288239011606d2051c49b0766128c20483690a6e14fc1d681930e5a05cc1e1841b10a21f842798239143a216a033cb29000e25fc033846f00df113c22684dc80cf00cc00380390946273c59484a1087a263a01ccb29043a00cc64581fd0476088c00384d703d2144c28889b7005600e420a814b08122c24033853118120ec4074403983d200ac28884d70aa2322c4e08d3d00de0a4c261869b078634f420d802b02b2048c11f824500721cba037c9cf00ce14c412a8c0880cf154429b84b3190900ce594897f044608740038067040603840198061081201ba019c223043a2ca4033897f01c2080c0fa823b0b96051c05d849f131e106c0788261081211741e184c503d214440518a0d197a00cc526873d0a82156c32e85fb03060a64168872c806700cc0d1833f0e5900ce034803283070d8c526873d0e5a15042ad85fd0cba01742fd82d301ae16042dd40bb8a6602ea0a3cb29043a080c033800700df14a440281f7098a01bc127898b046602fc07e8b6280671b940a3803319521e920a3c6e50f8a1f1c3ca87c909da0d62037c5130739019e594823b12fe088c10e800709ae129c2a881e903ce144c28889b703da106c10185350a6607dc0fa8a0d0d362e6c26182ad055e1374037814b082a102458480f118d208bc033804f14e61d8c0c140678b2226744d187a3174e051c0748067130e193435c8339065a30c2037c41b014220dc029828d08e20e0c078829f057e01a403742bf94e6060e03486e503050a7e526822f07ce0fac3c5429389660eca12ac43d075e11ba117ca89045e2a920dcc481037109163728245107232a2122c7bb0e2e08fe3718a4d0582081e5858b3f000106e641986370061064e15f8193020a1ab453641a38f261c3427987b28327043c0848b2d05822cba0c1cca90e2d040e016829281c3060c46a40bb89ea1292037c3eb07ce1f72003c0bb00de01d402380df000e090a068c0ef051a0c64334805f0cfa0e1a05dc0d10176038426780d100de02ec0708223020603bc1118a43040a1c041008d3d0a5e1c1a070c06f080a101c3258093009e05fc148824f01c105fe21c81331486163420a82750e0227b41ff817912b9038604980e1165634f2070c0930c96013c1488255167a163433485cb040614bc294824513a902ee05d80e081df10e421d828c8177163411180ba81c303442c6806f01c2024c077805f053e0e1a077c06f012603442c6824b051a16a463a40e181a201bc21c843b01260a32068c06f01de0344070817f044613241bd89ef0c9e10020bfc5b900de10142038a4300ca0b341c986650c961b4c2da82b081c30344077806f01c2088c1bd810393861002070c58d00de10140498a4300ca297433285270a5a14c4369857d022e0912068c58d01a203bc037837b05e606b42d4857d0a2608fa068c0d10b1a03bc037821d0446024c2de84d7049616a42be89a90a26143427b86b30d36053c25e82b1133a0d1c070817f032605841ec40d18b1a03bc03780650c7e081c12580930b5215f428984f70d36053c26b84a7097a06544ce816117622afc5f68be701a23192077c06f087210d420080ef00de133c04940ef81de01bc21c8435035a163463f82010a52159c08140ef81de01bc21c8575044607f426b8381029e12cc25d84b70a6e26645b283728207284434d40ef8c7e01bc21c8435035a26ca037c0ef0372088c03789410dae25aa037c58d037225fc11180ef0346040c03783c3033e10c456c838d053f14b41b5805102a31054148410382de128c0bb867a80df06e42c68223043a03bc26b8151020601bc0f489a90b6233fa0d4ccbd006901be07781b9043a088c4bf81a302a2040c02884d70b1a00ac69e81170202121c18284f7082a01bc09186030b52101c22e81a90afe16e44d080af095d06a62cc852305320cbc26181250a2232d42604103886e0e0c5ee810282a303bc0dc81a30446163410e829f07160e34296857d0b1a054428684070a6214b429384d7048a06a41a38472853f06e407782230862101c10e838906da040a0a8c1510b95068e14f80ef163a06e44bf81a3051609e43f380308347068c0dc83818446087434d429f834606e4111821d08321a6a0d1c0ef0b1a06e4111821d0fae068c0cf87d308620a7c0f48391135213045cb8cef08190a7e2c6819f08621f4c1e183810dee0a7a1c0c03504a232f462a8334853f105405183eb105201a41ea891b0ef6) (q (ReplayFast.packedGroup 6 0x10ec27b801f188a1b5434f81df1a3601242d4840303320b6416f802b0d662dac4d68c55126505fe437817f10c90b3621d8a430e0908e613d85bc838708d441d419985be0d4a090c4f10719015e02b87ea80db13fc0f4819880af2cac68e86570a76123402b806d04721ee459a406d8386015c00384f71a3a195c2a0853b00da08dc090834f166a309c3cf82cd053f178414f42cd9a7217844a1412189d213c4090882e80af347432b82cd0472015c38c42cd8386001c15d84f7060a1564246843300da2d34301831d0a020b3453084cb083212bc589859918d2332c1998674863b347432b81c309be1cea11cc735085208e212ac255083a108c3914255905610a43904239883a1cca0e1c7eb06ce058c0e1856b0c3a15b4246800706d614ec68e865709960c720e1c48d06ce058c0e1823904aa09b211cc48d03860dac11c8d1d0caa19c427381e90b1a2184137885e847312341b3816306d6070c11c88ff04761d74136425586ce058c5ae875484731234233836b038608e412a836702c60a8430e834684ab0dac0e184f104aa050438e423986ce058c2b5861d04710dae0e1836b07d20d9c0b184ef0c3a347432b8635092e099434b87470996050439c43e986ce058c277877304d90f6e265897504de25ea1b5c007099613bc1b381630c3a2cc439c41c383861faa18ecb350ec908e640a82390ec9070e003831d06ce058c1ed836b02da05c451686250996150430e81c286d70d9c1ed8007063a058c1b5826d0bc21c2a1b5c36702c615041b58c3d047211f440b41c383861d942af891087b72cac41b431d8fd6001c1b384cb02c61504277831d0c3a11f4446439b84c2355a1bec26b06f90dae2a087670e1e34e438e4367959a010c3f54347925210a43b243438ee61b0219fc02d0d9d0c4620e8760859b1634341404998a2012468d42138aa6084a156c47f06ce104a0cccb650a020662155c3e9067d010e595804284df308c509426d859a15120bfc42b04d635c413640438c7e001c265804281ef09ac24b40438086001c34f88f50735010e188854108e2010c1a383e901ee1aac68e865700ae1e54136879681ef11c43558475046a1e62021cd1d0cae18d418884710ab2010c57d83db01ed010e1888d1d0cae010c0bf863504de208435b805684df2c643f2417f9a3a195c155863502fe1adc02b881482ff2c643f14043862211c434e804302fe207c11a82ac80870c44238869d0a82010c15682350fd1010e68e865f0c5e195c3088007057611c4409836b04820fd4021826f11010c4634f839b086a297c606849f027a0a4e26e8343006a144c6ad426f8ad20a4c316861f062209ba1b5c55b0cae18440bf8ac5048213c41b542fd88560f7c17e441588422422145c92d11d61fea13cca37082a2a420f5c36904f207ac14582790c01127e21a8132892b0fac321448f81be072a1acc843107e0a7442540a181422ef41ac44878862297a238c4710c7e15646b4448187be2b121cdc4710736150441b86fb0a8911d62a08d1d0a8a195c23a8a4709de1e5223ac79909e61f0a238c3810fd5119e265800683232f045d48191154d111e2f08006875b10e410183ad087b00ac217c133027201340df442d84a60f9a1ffc19b07fd0dce1b9897c8833060426b82e30651105651b8a99031e2aa21ffc63315a10fb645788e105da233a1f3c155133d0f8e5218665050609cc115c48f0061027e3108c9f0be608ac49f4041887201041e48139013e02ac1eccc870265027e04f87b507b10f6e58c8b56868f1f341f1834687b3013403243c980562c721d7c6b1000d08ae11584e28083001c2fb84390b3a0fbc02043ad8bee11d42ce86f303fa1b1a156c2ad19510e762af8970855b0ab42a2439b846a242a1c8c3910f0a10843b44391885e108c492438d82ca04ba1c0c4d1000d0dd61f4837486f700dc3ff437587ae1de21b9c3e907ae209a1b5c80f04da206a1b1c711084610b43e543598b2e145a1a3c7db0f8209b43e6433f87ae2582020c16f02ee0054256828100810a9e09c82a702650ce611b874e864314ec2e8430187de0da4411838885e70bcc2a183c885e714e450e855b0d4e2c0432b86590d490bbe2838b4885cf026c06e824485a7074465442d18ab20fac32342cd8a3204ba14fc29f085a108c40d42bf85ce0c7a156c54307b50a9e02781be853f1c7c20f87208527119c22382a684ab13bc2788810848b2ef4236424182fa247a11dc4ef09e21fc20abc1570ff908be0a3874e83eb13dc13d8b5283db09ac5d5813a83cf08d43fe41cd8786264c0cf41bf837e04e20e1c9210c3a247a0dfc09f0156321a0dcc9550a06254a0dac82512a9068e2ef81cd092a18a41ba4187830e0b0c1678ac8830f2b4c1638c2482ff05fc27784f11015060e61d81c482ff207c279890e82c31efc4a284230ee905662ca874282af08e43a741478282235a098c429123904be29d815681e30d9457e40ef87c6218a05dc3d707d22452051c52f00df056c1014007936a001a033c187038500e61f68876806715d42b980351706265a006c4a309ad001e2c68241000e08741118033001a00e403380930d320a5c34d83a5089a2e0c26d4067807200340198223000e019c204852d14ba2f84111809302fd019e63c8b090b5100e6006821d000e14b4291803900690036019800d00a7) (ReplayFast.packedGroup 6 0xc5e882c917920b3c54b804b05862f2c12780a70bd2119406f846f047a211a03ccbcf066201e40628125060a0c2c17d8bcc8007060c15d8bcf015e02340ae8087096e0eac1d28175135e2ddc5e980df01b611ac545805917862c5c04880030b4102360c182bb015e2f540dd8bc913420eac5bb805916962f3c19980c501be036c5e18b1700f234bc04641bb83762f4c5e78333018a0b2c54b80df01b62f0c58b83130122118c1ad41bb979e0ccc0c182bb018a02bc0558b3317660e945e48bcd05620b2c03f8307005a2a5c06f80db183a2f0c58b8b7701220164697418385762f3c1628bcb057a0e145e4408d809602441858bcd04a202345a74091812234045cf408d830602342518b9e83070a4418280c981922d3a089c11317a105d654b8bcf058a0b2c4c58bc880832a5c019c10f169d0046020841b006618fc0ba81830022007c238861a8307088c4ee852f03fd05d627b890c8067243427b80330702186a019c41b006600442c4822313ba0d341164033830600cc2a08d39116100ce0208b3d00820c8c4868341050e00cc008801f0c3500ce1a0890d0082106c14a803503d21c2426a831b044200cc50a403d878e0fda004c57509fa05d400484a303760ca2004c1751a4614bc29585230a5a0c1427e81a7026209f42cd8303081a016c00482b9095200f46bf859914ea16b20bac52b02ea0a9c27e8173039227d4004c00900690a9e2678982850f260c118c4d3000d06fe46f8b3d111d063e20e856f0c4e11020c5c21d0e1104c625285730a6d046615d84a5029e120c52540a58a72134468e86fd1a4901c64a2892504c623f2000c00105dd00ce00e803300e200d400e802d005e31a42e184da80e309fc00e8033005a00bc08c869b0992062c20688550f3a216442b84e90a06151c2d685111a9630dc2608c87081e063c05282310262167c20888528067011c03880af0065046626788fd01261d6408c81be84ff001c3f541bf8a5615c45f881bf00e213145de427582e611c2103c007112d07ee4938a93059e0b0c54841f789d624ba0e9c007044906fe26884f5037e12942d28516837f16bc28b41ad920a140c483418d82b60c420a2c74b0282234a032c0490aa60192027c051009e27fa095c43918ee16f41b682a680cb01940248439091a156459e8d69087a15640248b3d1ad2058c0f98a4300ca05b418e8037095a098463b83c3035214dc23c812a80fb143c637406580ca14c4295853317c227b403e412b8c0a158203ec48d0cce080a032c12b00fa019401a407d8256074c024406598d20ba45f0830500ca348c26584b91912103c2cc85c50b5a01f402e833d028a136c33a4145823a0512032cc69091a130c6bf85090a22285458782750d6601920c2c5090985054e21c81328257012427b8287087228fc256818506d214d43208c98820305943d240d387f2034a009c31917ba19a4009406f800e08942648007020214bc037803505d20d642e24101825628bc0958007004a040400b8c890102020c112856501d2044c52686808257001c1128565025607f40ad8007044a081c0c681ad02a62f743348563072906b608181fa831b04ac0fe815b000e08940c6883e825704ac0038225035a0e141a141ad800e08942b2800702560cec10381bf0cda0db40d641bf922e001c5ee81ad820203a41ea884282570cec0038225040e04ac6858311051a06fc0d68401000e08944d2818c837f081c0958007044a342c14683110676159410784351a1606340fb81bf029d04ae19d800704fe01d43468181070a322400c80ab023e04ac395427f84fe1004003820303ee07ee08081fa84ff001c11285650676001c13f834793de11ba1a1c565122d0cee003883e863b10e433243118302200c03a41038032040a170c181091e01d20dfc2b5003a06fc099418d829e158c0c6427f8e56212c4208843053a03d41f08b68840f001c267822483f70f2c07441df8e7e050444d4015895a0054170838683872f2c19d8bd28257081c37182bd0256287c5a241c191320f1422d418989ea1494272818881e707ec07941a388fe104a007c353001e098417486228307060c3e6841f0fa9060e20e8d2a82ff14ec0d1415f942e01d2000c0010a0e06bc5aa4149906a050439441438cda0a441c4413f82be060a08dc773023504c629d89de824f10a420e83cf0eed046e1a18311026101061e6804081e70dc407940eb9aea1f3c28b40c7812e09fc2c940bd817a02fc2854085810a0522024c01f0fd50106459841d1169007e003855900ae049c2c6801f086a0ebc2d385410c9e03ac2ad86570c6a1844020804302c62b440bf4041800e117415d830509ee052c4c881810b32046c0a185bf06bd007e2c6800700ae156400f83c3018e290c21c88f700920e1c33980410a5a0702063c85d003f16340038057091a007c2ff88f702c615042ad86570caa18d43388ad10092031c27384ef106e24ac49181e904dd031e0b181fd0872290c24b88f3018e09842968665075901262c684f704f6141200fc559091a015c00f804302c6163400385411a3a348432a8671009207a427c81c309de04fc137892a838712342ac8057003e1634003804302c61504690804903d213e468e86550ce2195c31a89e507b5012668e86570c6a15046908913091a20dc4f282a10996070a00fc58d000e)))) (q (q (ReplayFast.packedGroup 6 0x2426884c500ee11c424d8087000e1fac0f984f502e602840b7817700660a640108063012226c40f281231a110246004807709a2001c2388173010e012c0e880a500c614e401985410ac2024432b8a1d053a32dc276880c80970084025409180ee1314004854509d622aa043c4cf0499018e03b807d098a133c004824d00c61d6c3b880910ed5018e267824d001201dc01984c509a2008403186150cbe3472031c47102c6018c04382630ea61d5c048c2ed19d9021e124853900ba1a1c2a0875f0ea21c3c3b2836507be0a6c6408269058211fc1fa86570cba19442e6863901c609740bd8c9101aa065a031c08700c61d7c2408750810f1d5c240878080c713ac23f850300c61d4c1ef82fd1902195c64f822709c101de03e84c5099e13440108009037e093404387910ed21d643ba878500ee098c0fb86450c26018a043c087099e131403e84d10012001c47081bf07da228446788bd03ee191430983e10815021e26784d10012001c4574063958a012e1e1846e8067024404384d1099e1314019802d0566001c6bb83c4806702442c5802109a2021c2678063098a26bc01e800909522cec23784f5000e35dc6b480a1078a2004251804b0d8a07f40194087810e13d4236408789a2131401e802109ea162c3308087149611cc23783a90756096c1b785750a6e12940fe85b68123008423784d1099e01f401e84050122033c2aa81d316f9033e03e84cf09a21014048802113ce162c26284f5000e080c100866b02de03ac10d409180fa133c2688405007a0244061c0071ad102462bf849b07460244558810f16b5024610481d280fb008424340778f221e14176876880c711cc031846e80e30204374823f0d2100ce3f58032807b134427a858b098a00e65a0815e804300e426280bd09ea162c28b84cf00fa2cac262802100e200f4004843f01be030c0df40398042131426889ef099e01c401e843f001213d42c583b9069600e406f81bf0122035c2188469191e033c14e8c251852037416480771829035e03e858b001233a401a8b8e819f06fc48388e9034623f2061c8e1119e231415688ae80fb0e0401084f50b1607042628039017a145a01cc34b0a2d00861c0802100e2030c004803d099e113c22684c5049a086406f807d0b5a033c1c8858b007200242428a0d0432133c41e824d02ae06fc086843f0f6206440da8547151d033e24d80db109d01f62688b40804313d426284d1048a01d42c584f50a2e002467484c5089a142c0eb8035099e134406b84710f62033c010846900f9008626884f5032a0464330827903f6266c16382c30041035e226800900e2133c227849b19d200d406d80c98fd6213a061c44d089e13d428d80c3098a0912061c4cf089a113c28d824d001213d42c580c3038e075428b40719446134400384f50b16200426280d70a2d00f601e850109ea162c28b84d1000e294a01ec58b007a01c426284f518fe24e2038c0c9001201c4226844f0a36037c1c084cf09a2024c2cb803d098a06fc67481050466262c016830d023e1aec3b44105800612ac1f68bfc80e3162c26284d113de00f406480df020a133c0df8009087e06b4048829d0dee10c423481b9078e300201ec0c901be04141c084cf0b1613d426281bf09a210fc00489c5072204444f78547012200f423486f6807b06fc0d6829d08ee042c21881b9007a0f1c30b861900e2184447241118b1600e426284d10012043411281f30aaa04441d3821a82230cfc3628d68821b073c0c4410b8b5e155a082c009020333a401a40df89a20024674803508e205cc2388007078a1fac44c849b01b707bc22d40c98b16140427a85168123036c4b34009899e093414b843309ea162c06484c50afa1b54296852b0a5e0024098811d0121032621984f50b1615f400480c881bb061c61440db88fe151c48d85e509d6140c2ee40d7816602d428540cf800e11c445040c989ee128c2628d15009a0b9a062c763047e0842048c4f7064a12bc06e8a16811f0404445408d84c22daa03cc365026d01660a88c6680830164020407382b60b82020c041128e25340398048808325340208275103901ce45a804103162072020c0110f9a01044a384f102ca01644a6823504d901664e588b480830e0445a403f88f6048201dc43306cd00ce18688668007000c5bb8105169d000e0198a9700762f3c01f8003048e2f24381838f13c20b9468086af1796011c5cf8bc3162e06bc039403f81922f4201dc033152e000c5a7811117a226045f28bc917262d3c0948d3317a600ec15d82db179e070c06b8463007e060458b403b80ea000e0018041162d000e5a78bcf00b22f4c23183310006031401d812d007e2f2403c8d11011d01e65e780af060a0c2c5ce8bcc807f0c4c688803e80b30ee4048805917960e941da808d17a1016602c8bc901b62c5c5e78313071e0efc2f885a300f1024602c8bc9179e2a5c0678bcb16960e9c5e885eb01222c5a067c3a5076a043202cc059152e03245f28bd0819304445a7409181b62a5c02cc059022501e606d80c9162d010606d804080b30e9c605404b85b20ea41d0869280072f3c05789fb0576000c5e882cf05920b0c54b8bc91796036c1278b17056211940488bd30096192403c83b100b22dda048cbcf00062f441618bcb05922f2415d80cf011b042c5bb404b979e) (q (ReplayFast.packedGroup 6 0x1442a9838503e608b41298129042600941528029006100de0278406805f001c01b84a3099e00ba05acd1f040501660288058806f31cc26b402f88e20024049822e803b08bc090803310590036566801d043e00bc2a9800c805f01440f984a3005e040c3db80cf006900be251801d00a2087c005838518b207cc01480b5034e013c0b68037005e182410b825117ba050c182840702960bd44d682b90b320cac0668166816b01440f98117043500be00e84a3005207cc0b6802f17ba00d41ca402f83e600dc10f804f0cda101c01a814a80530144013831902f210dc27f8a3e803b07cc00e8553042900760f982150a9e003465d400b801600b412d801d03e600a40178257006a079412c8607056e02fc07f80af00ea26642a784d70012101c0cf80e880172ab40f9800b0b720ac415a8035017e12f425980e680172ab40f980b507560e8410d800b055e26b407c400b935e0acc01a80c1001502d663f821f000e038c05a82af09ae0cfc049800909b211c411740e3856626b407140f983e60eac1d984bf1931038e0f98c5d076212f464c40b38282231a01bc037095902561f9833480ff13b40f1407b84c2047200fc07b0702025459e801f0d6901ee03d80090da2025436c8d1d13561baa03dc6cd012a01ec03f8d1d0cae188407140958166025436f40b3812a02ca071c4170d9102ce63986a8812b272c59e86bc804b0094016837b005500f602b801f0ab200f2019c07d016613c40d3855901c603e468e86570c6a03ec21c848d1ad2058c09c8497012a09842de80330ca503ee05980e30872069c2468559087a35a207cc0e30166069c2ac82251205038e2788541034e07446558544816708d42a0801109e21512058c4f70a2d029e0a98083000e013c041843918f608940f08139008e16da041c87b05060fbc02783690106009405380b118a203f434f80e30162009407e822514f5020e2658082810b25e40a0878c8107021443d8273139215e41808369100e0a04041804f07ce153411281e90485021643d828304e6013c2fa80a70166021449e869f1375038e2a6888519ed020e1f7852306d214bc071404f86d215540f9804f07de020c071c52b0d45020e56681f301c6013c43d855506d205541f7842d05d603e4028827318b60aa407d8a0908ad02062c682fe809f038c040804f09ad0206566817103e61554040812d02610206093808109fe10dc0f98a3f0cf102061b481f3024e27dc07182910716049c2aa81f30872106c1b489f701c60a44504812d16e211e45668163139e001c6448081026e19e4041821b075604ec11f86848277023c1fe8459025d04de2aa813181f2086a040c081182e06746318c5d136104b609381f3096a2dc2093cacd06d215d40938131025a0e2a098c3690aea2e0c1c5412d8a56155405781a1045a061410583c0824f31a401a40e383e626fa027c127009e0a140d4804f09fa049c1f881f306d22dc4106849d127a038a027cc7b024e0fc40f9855506d215ec2ba843708722dc4129812d03f213340278142825b122c1f3801b027d049e1f88cc50af231f2079c0f906e203cc2aa8b4705a903be00f8afa81db2e5c58981c4803300640968bdd0cd203ba00cc369190a0ef4076801881df049c5f1401986e200b400c80ef139d04b61b489cf077a114c1dd412989462812093c019003a35ec07e40ef8d4612640a140eb8302196c0e540bb8aea25442d4406b84d633e4086402180420f0c2ac80bb00d603bc07588830b3a09d41ba837309da1c52075c0eb017503be07780ba80d702ec03580ef855603ae1f585e101dd01ae27480bb078603ac5fd81271a3a195c31a806a824f03ac2748021054208dc1ba40eb8176355c1e185e10d3203bc1328494817724ec49b86c308fa13a4024855916a2058c31f8b88804304a405d80eb084200841e1812707ae24641cd85bc81df0f5c10340bb80420f0c05d812701de0f942ce82d081df00841e181270b3a03ac210876e81d703bc1e185410aba195c31a86550042106c29c812d01d62b440f88cd4825b0f5c4ad40ef8042049c49883d712b10086629842101de04b405d841b07861564361824b09f609f42638020825b24ec09683771aad04b609483d7082a24d2094c0bb07861a62093c0bb0786049c2ac86990511049e1eb80bb07d6178410340bb824e2fec008812907860f5c4ab8421047202ea094c559083a0d22093c129024e21341e984610cee25b428184cb0f0d04a622f83d710e62cf44604125872e2aca091c17303fd04863fb871a823f1fa400f87ec823b290c18e411989de18d41358326822705b40e54111888622ca035c8f70bfe16f40fe806a81730fe405c410f89f609da086c42b06f9042e21c83e2820b31445de84cb191103ae274836081c70a040f540df85c6166a06ec42b03d9036e0e68b0881af0f841bf40cf80a22652052c3dd027609ac5b340a1800e1e9a048c4e9036d023e003889c80fb2cf400f4077963a3212031c08f0fd9012e23e8320807b08942ff403384f610dc1f788f7022e2b2c3208a628043313c0c082be80130024043807708e2134403e802100660e040b988e311de0a2c6544033800e05cc3a640218096021c004807708e2128c019829900fa131401e84d109ea162c0038173014207440488063014a0084041823e812315a417940218b16) (ReplayFast.packedGroup 6 0xba42e2805d034e130465a80a105e20cac00940a18aea27a204dc8dd167a222a02fc5bd00be31dc09580d1100e198a035c06b109d02460b68d88811715042af801c810f021c27f843704f608a43324087886e07d43b684d1076e285405780bf010e09ec0544087805601341ec809a80db16340f484f904de007600e884500da001a00ecc73003901b626a801d810e0074048806c810f2334036807d003b022c043801c811701b405c897080df002c037406d90fe2cf4467406b8126002a028c2670049007600e84d501410076028801d12de05043c2401d80a20284035801d0722034c0b0406b80a201b44b984e912ed007602888cf0b1e1f643c2806d12e6028405981d9018a20c40b281db003a249405889770a020ffa00ec08b0fb2059422e86f9057617844a2826b01ea0c5c035851d062a0cb400e835c818b014406288ce8167014446780b3018b1c2410e887e81872d940f48105098102ce028806d12e61f6441881650a76030c2ec819b12ed02860288007011e001c03688c90142001c0128745006e035c46640a1800e02cc050800b141201ba059c4c90b0a00942e4894b01660fec1a385c68167001c050c0b3000e1d12036c051099e1344005887e80a3031400584d1018a347432b800b00a201b406180cd11921fd40198a4701a602841b140cd967a031602b88790183134403940a18ad20144036854100ae34740058657018a00cc69c80d301b10146050836702c6030408d80090dde187402884cb01b5030605080c305410286039806d09a20282036c0cf00da062c06084e9119901b606780c30542106c0608d1d0cae18d432e800b019a037c265806c81bf0d9c1cc88e280db13e42f080d909be01b428188ca81b71b2c3c040d981861e0c6138942818309d406080cf84ea033a066c275019a033e02b8878819b062c0598744818b0a7c12a40c3846e030c3a2877f018a1e1402b8d1d0c7e195c0b1863515a21e0a062cc730e65030e0618275046e1d141188784818708d411b87208173024405c40c18316232205cc8c9167a21e2048c5410aba195c31a804909d22b4405c81630c7e03043a280490a82157432b863515a2058c31f8c9f01221eb2060c5410aba195c31a8ad102c60d9a05cc0490a82157432b863515a2058c039853906ce02e420d8b34817313dc31a8ad102c618fc26f85030996232a050c24102fa13c4407401d8bce007204ec26b02fd003e1ee800e812702640cc85aa802b178446b801502821d3a00ac6e1002a0fe405c80d3025500563de88c50a9223dc21c86e111ae111404988af084e02740b68171002a0f440998115119e11441cf810916bd027604988f70872134421e409391ae1ef4462843909a2237429d82cd03ce1ff446784f1031d023e005884e804b001c0128c73107d01ce003800b0fd50096005827f0049007e06c801e80e30d5c46d4061806e107c3fa4059806e165429083788083108c2f9400382e61344267838109fa000c49e810f00160894091400389a2002c2678381044a13f426280ed0082037c268800908e2133c44380590006216c43383510249016623884cf07021ec2020c4cf07021bfa00dc1c7186e006c04e8112806f00ec020811100c222f401b83090ced00ee00488b7006e22e403088bd00b213e468e8657193e01c40b1803b11760c24274892f09be228a038c061117a347432b8635001222dc56888ba80c331cc420405980b2002c42040598012016426a88bc80b322dc3f984f1006e22e433f87aa80a3002c0244037899200dc26288b6806f22f4024802f8996002a014c4d10015007e00f80e4803b007c2d94013803e178a006c01f1929002e00381f3001600741038029186a195c31a800d04ea023c101816315a2227a006c00b18fe001c014821f005e0034009808e805f001c0058009011e1fbc00e80070052008400580a11476227a014c00b18fe087c012c00711410076005801d011e31fc10f80a1000e228444f8d1d0a8213a432b8d39141618d464f87ef009e22540d2889301221164613873e803b13140058c7f043e001c26b80250027024c0ef400d80661fba005c00b001a01440178029006e00740398061043e07cc4ea8405002612c41d181928027002c00e803700e600bc01480590b1615f4234821f13aa10144d8806103e6344c20d89c502960024028800d0a2e0a944e0801302e200c45328071047e1a3c34581ab0d11004e4e081d90786001c44c8cad018a08fc169801280e70164005800d003a0144004857b0aee13e4015803708e634cc0c940618052007410f802480b300a410f80c280a300a410f800712bd00de014821f000e257c006800b029d00be051800d0016136a00ec029043e003400e852d0aea00bc1c58408805f0034014821f003a15d406d800b146228a415e8a3c803b0034005802f003a056c0a7401d805e0034005801d031a053a00ec029043e00bc006800b000e08bc00e836709fe01cc0a7402f8052087c00681f3000e101c2048061009e2dc4017801d845e11c400e402f800e101c204806109360072014c00d00160cdc0ad898c804b002426b400d805e131400640138e521c5c3c781b10f2100360f9800b001a00bc1018553004a082c009852b030a2e0a009c025043e01442a981f304a604a40098059005210dc0a5850f054a05e401b866e804b))) (q (ReplayFast.packedGroup 6 0x11ec043808300c2013c34a801907de31e40418261061e00f40b28080807b00f4022407780e60c82027c01907de31e40398005010a11ec043808300c204ba01ec1410079006602784c90031013e63d857507e2273c267854d00520da404182d71a3e01da00cc3f11582273c267854d003200a60148555009e0da40f9800b139221ec2ba80b480bf012402c847b014a017a04ac24d000901a603489cb088e2cf40204069939601a459e80f5003d01a60b58c0d086a04cc09e813505250096034802480fb0f84012407380fa01cc043808f800e023a049c3f30d31024601281d30b8e0e0c19b404380ae10dc020401b8036010a002c005013501ae002806a811f00140474015800a0052031c00500c5022e002822e810b00140df4081800a052203ec005072101ee002833880f300140ab4073800a0582038c005028d01b600281e680cb00142e94061800a122202fc0051179017600286e080b7001443a4059800a235a02bc00510cd01560028818809300144574045800a1c5a021c00511c101060028870807b00143ee403b800a1ff2019c005110d00c600287ec805b00143a7402b800a1ec2010c0050f49007e002873c8037001459e88908027109c1ee809c801b13443594005818201cc00f801b000a00340098087106e1bbc150401f800a003400987248037001400680130e4a003400d80130d420a8200dc005001a1d8c0458730800b0034002801b0026021200dc013000a01744a7800d0f1a15041ce400589f2008468e86550ce215040068013003a112c00281e900e60aec23684cb0a02091433b8ccd003603ac21f8305029610cc06389d7018616641f986f1003d0016010800d000a01cc1b38087003a1504009803b0abe1d22002c00d0026222400e802d02c601cc00286ef00620a82002c58b1a3a1954338865d0b9a004c0a58005032e076405885010cee333421f809511850086010802b0026062c468402b80262202010c141001a004c39b800d0026062c3a4400d80422cf4006802b0026007468e86570a7201cc04980af10d200c401d88db1152027c28188d88063004c038402b8026007435f802b0f1201cc04380a1006d00ae68e8659002614e441b80af0b9e02844874021803a004c3f5800d1a3a195c310864f087e0ebc21a82dd10d50036039802b13da0084006802b0086347432b86210c22004c47b8af700660072010c00d005600840098099051e2342010c01300862342006c02b002600340c588d1005600340c5801d1a3a195c310861102da05c4010803100671074009803711b601e466e88a88063290c08e843905be19ba010c0130786008463c8afa801b1fac00680ef0fd6004c2b086550ce201b4440402b80621ee401887eb00e600ac47b8032805700c43f58073005600ce00882a10ab208d408f402b805610e4043842e806301cc018843911ee021c21e40318062347432b80130a7200442f98b3d0d7d00c659e8788805b030400987af167a1e82009c07d1a3a195c31a802d00260d9c0b18ad10cb20074019853911f60152009c01302c600f2009c0331a3a00c400986570c6a13bc03d8496807b176c0188041007a09fa020c031006613bc68e86570c6a01cc020805f005a0d9c0b1849704c22884248847913ca07cc47985750a6e154c0a24041887223cc47b4033806200b40098033014e019400688a51156347432a8671115a00742248582801b0034040403380ae00b41b381631a3a195c31a8ad10026062c45640318092347432b8635159a058c018805b15a2017c01688ac8063017c01b402d8092347432b8635002613fc03981f3006200cc5668041167a05a4138802d11f2052c34c83931382148c1f982f908da132c69d80bd172901061388352806301240f98d1d0cae18d4018803399aa2b42018c07300c210cc0098087009201044f680910152025c01884ff00660c7c62a8a15178a0d1402289c108d9011621981dd0a2a11ca019c0731a3a195c308801304c200cc02280210c7e0162030c013009227b403040a980e6021c00984ff009201044f6809113fe0114627806182d2017e0c58012808b004c0b8816300e6347432b86110c6a09840198493092e008428e856903160de445d40418026347432b863509fe24f40b18ad1167a1b6a019c0f30455004e03e8041002602a4376805f0a72097c03085f2802702a4376863500be00cc03982bb002600cc278814b003a0114065854b01421f42022c305006611742788261029a0e4c0c082e90b321714197824906aa182c66885ed0546279402280a1016d02a605980bf0152007205fc48d015e00ca054c48d106e347432c805f0a72004c05440b9887210f41014013891a01cc3f58d1d03e6195c31a8013006e04643d487f1192622b2057c0730027290c009404180be01cc05c8087015e02fc68e86570a72010400e40bf891a20da057c53900be347432c80b900e6021c11d80af0e8102e602f848d003a02e42118789054102e668e865700be0564523871a8167021c03940af8b9e0072054c8a70b9e2042050c41f0541017e3fc8d1d0cae07cc31a820302c62b44480405d8bc201ca02dc4ef01ed004e1fc805e801b004c2b981e903960604009857303d2071469181a70982103402d8cef01aa340c43e800c8027004c01ac575030204e2009c035002615d40de81388027) (q (ReplayFast.packedGroup 5 0x2c003879b06b20094558400d8006000400580070b0e21043cd8359004a2ac46a98aaf00a2133c42440019296000c023800b000e01bc0ad818d00ea028c5a080190a9a02b4101853500ce306c420872b0fbe03d40004009899e000a002c4d5000700140018015011d001659e8003000e178400380050012007c0a080328013000c268808711ee042c2ff81fd0171001600384d116560f22001c009001a000c595803d000a009c00b869f02f22632002c003167a081401e800500062cac0088007008a1acc0098065040207c4265863d0bf20214007804d0a8e0c1400e8d1501e2010a009c0030b1a0d341168053001f000c595803d000a058c022803300260102006c0091386000a004c003043a0104001821d001a003c0198003000e132c0048005000601a410e8b2b010a00c4010805b163218ec30a805d1469003e001821d000e006c019800900d2001400e847d06ca03740498056801b000c10e800f01ea007c00d800307ba001c595802909ee014c268801d1a3600d4002844302c600344ec808d1a1900a60018b2b084a14f40228029000a00742628443010a326c2a3850305da170411a80548053000c595821d091a018c0018b2b043a0114009c031046a004c02b400f8006001c265801d010a110c519860f0ce2317c00d4003805200ac001858b041e01ac0808b3a800700ac00e8029000600b4042800500b200dc007805e805b00bc064402b805a00a4001851f003a01ec0228073006e15bc30a8003000a0d9407a810d05ee0f0c0388699009100a60368045007600dc29e8029000a002400885ef0c1a1314042801b033601fa014c02b006e00ec036804502ca006c23e802900e601dc01f80388053012c036801b009e022401d819b0056059401b84f7008a10ec014805d883e0072014c01b139a00a41748d06809f00ec0158165006e01140cd81b30bae18c458c89e3007300e4042404b808a00ac027807300f2017400280370092012c01d405d809e0024045404f80da00dc027842b0091013e01d80450056012404a804b82ca09ac0144045807a0014274801a807b1344047403989960142014c04b003500660228019141200a4053808a8053013c0b180190072001401e8029000e074c481807300f2303c00d404f807a00640148007044a081201cc03d003200e4251800700ba038201cc4c509ea00f400c802906d20e2c2bc804f00720242027c029003200f450484c5139e013c4f88033003a074c4a58443020d013e1b4838b139e00f400c80290756013c0558c2d0121013e0e9845501f90116003803d89a2132c00c808307de31e4032801907de31e40398005010a) (ReplayFast.packedGroup 3 0x500220024000800b001a003c03e802500260054001801701ea001c53740038006001c05d4013800e2afa007c00f00250056007828c80230044007c019001d004e009805100290036006879a802f00343954015801a2122009c00d1081000e68580028023003401b400780061594003400f800e0014037400b98e6000a003c0031396000c6398003099e000c0078003000a000411688490f36002c4238585000e00644208051004a2abc14684f718862522003c4a7000a00043cd800b108e001c01289ef0045003e264884a8017000c26a800a801b272c001400b800613240018587001a0fec1a380078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22773 : (runProg 6 (evenMask 217) (s22773,get4 s22773 0) p22773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h29 h31 h63 h64 h74 h76 h80 h84 h90 h93 h94 h104 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u15 := (R u31 (R u16 (R u7 Z713 7) 16) 31)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22773 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z6428,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2290 u76 76),(R Z7750 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3665⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5488 u27 27),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1752,(R Z6759 u104 104),Z1752,Z1752⟩,(R u121 Z2535 121),(R Z4064 u27 27)⟩,⟨⟨(R Z543 u76 76),(R Z5694 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6912 u104 104),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z2825,Z4666⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z5906,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z2164,(R Z7253 u28 28),Z2164,Z2164⟩,(R u63 (R u31 Z3231 31) 63),(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5272,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1427,Z6520,Z1427,Z1427⟩,⟨(R u62 Z2356 62),Z7822,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3735⟩,⟨⟨Z297,(R Z5596 u32 32),Z297,Z297⟩,⟨Z1787,Z6818,Z1787,Z1787⟩,(R u116 Z2599 116),Z4210⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5727 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1972 u104 104),(R Z6993 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R u57 Z2948 57) u61 61),(R Z4929 u109 109)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6020,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2217,Z7494,Z2217,Z2217⟩,Z3372,(R (R Z5096 u27 27) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5433 u27 27) u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),(R Z6688 u104 104),(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,Z2402,Z3801⟩,⟨⟨(R u71 Z332 71),(R Z5618 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1822,Z6860,Z1822,Z1822⟩,Z2658,(R Z4426 u32 32)⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5762 u109 109),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u71 Z2016 71),(R Z7061 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4980 u32 32)⟩,⟨⟨Z1121,(R Z6160 u74 74),Z1121,Z1121⟩,⟨Z2241,Z7577,Z2241,Z2241⟩,Z3488,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5457 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1712,(R Z6735 u74 74),Z1712,Z1712⟩,Z2459,Z3866⟩,⟨⟨Z387,(R (R Z5648 u32 32) u117 117),Z387,Z387⟩,⟨Z1859,(R Z6888 u74 74),Z1859,Z1859⟩,(R Z2741 u61 61),(R Z4464 u32 32)⟩,⟨⟨(R u65 Z856 65),(R Z5798 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,(R Z7145 u74 74),Z2083,Z2083⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z5005⟩,⟨⟨(R (R (R Z1206 u23 23) u32 32) u56 56),Z6268,(R (R (R Z1206 u23 23) u32 32) u56 56),(R (R (R Z1206 u23 23) u32 32) u56 56)⟩,⟨(R u12 Z2257 12),(R Z7649 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3547,(R Z5210 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5256,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1370,Z6448,Z1370,Z1370⟩,⟨(R Z2294 u76 76),(R (R Z7759 u28 28) u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3690⟩,⟨⟨Z247,(R (R Z5495 u27 27) u117 117),Z247,Z247⟩,⟨Z1757,Z6775,Z1757,Z1757⟩,(R u121 Z2548 121),Z4080⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z5708,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1927,(R Z6922 u28 28),Z1927,Z1927⟩,(R u120 Z2857 120),Z4703⟩,⟨⟨(R Z966 u84 84),Z5964,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z7267 u104 104),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u126 Z3303 126),(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5283,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u31 (R u29 Z1450 29) 31),Z6616,(R u31 (R u29 Z1450 29) 31),(R u31 (R u29 Z1450 29) 31)⟩,⟨(R u62 Z2364 62),Z7829,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3756⟩,⟨⟨(R u71 Z319 71),(R Z5602 u32 32),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1796,Z6832,Z1796,Z1796⟩,Z2629,(R (R Z4319 u27 27) u32 32)⟩,⟨⟨(R u16 Z653 16),Z5733,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1976 u104 104),(R Z7022 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2957 121),Z4935⟩,⟨⟨Z1077,Z6048,Z1077,Z1077⟩,⟨Z2223,Z7511,Z2223,Z2223⟩,Z3382,(R (R Z5116 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5437 u27 27) u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z1663 1),(R Z6713 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 Z2413 63),Z3823⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z5626 u32 32) u109 109),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1829,Z6868,Z1829,Z1829⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z4439 u32 32) u109 109)⟩,⟨⟨(R u1 Z817 1),Z5769,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2022 71),(R Z7083 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4985 u32 32)⟩,⟨⟨(R Z1127 u94 94),Z6188,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2245,(R Z7589 u28 28),Z2245,Z2245⟩,Z3503,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5466 u27 27),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1727,(R Z6741 u74 74),Z1727,Z1727⟩,Z2481,Z3875⟩,⟨⟨(R u1 Z402 1),Z5661,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1871,(R Z6893 u74 74),Z1871,Z1871⟩,(R u62 Z2777 62),Z4508⟩,⟨⟨Z887,(R Z5817 u109 109),Z887,Z887⟩,⟨(R u121 Z2112 121),(R Z7154 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z3191 62),Z5010⟩,⟨⟨(R u120 Z1223 120),Z6284,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u12 Z2261 12),Z7674,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3620,(R Z5216 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5261,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1388 u95 95),Z6472,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2313,(R Z7798 u104 104),Z2313,Z2313⟩,Z3708⟩,⟨⟨Z270,(R (R Z5504 u27 27) u117 117),Z270,Z270⟩,⟨Z1761,Z6799,Z1761,Z1761⟩,(R Z2582 u52 52),Z4116⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z5712,(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1936,(R Z6927 u104 104),Z1936,Z1936⟩,(R u120 (R u116 Z2911 116) 120),(R Z4911 u84 84)⟩,⟨⟨Z973,Z5984,Z973,Z973⟩,⟨Z2194,Z7314,Z2194,Z2194⟩,Z3318,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5290 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1464 29),Z6640,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u126 Z2386 126),(R Z7845 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3763⟩,⟨⟨(R u71 Z324 71),(R Z5608 u32 32),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1813,(R Z6841 u28 28),Z1813,Z1813⟩,(R u116 Z2640 116),(R Z4342 u27 27)⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5741,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R u7 Z1986 7),(R (R Z7048 u74 74) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121),(R Z4956 u27 27)⟩,⟨⟨Z1098,(R Z6084 u104 104),Z1098,Z1098⟩,⟨Z2230,Z7542,Z2230,Z2230⟩,Z3388,(R (R Z5125 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5443 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z1692 65),Z6719,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2448 u109 109) u127 127),Z3835⟩,⟨⟨(R u7 Z340 7),(R Z5632 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1842 u52 52),(R Z6875 u104 104),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u120 (R u116 Z2704 116) 120),(R Z4447 u32 32)⟩,⟨⟨(R u65 Z840 65),Z5777,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2041,(R Z7100 u74 74),Z2041,Z2041⟩,(R u121 Z3058 121),Z4991⟩,⟨⟨(R u71 Z1165 71),(R Z6216 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2249 12),(R Z7593 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3521,(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5471 u27 27),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1739,(R Z6745 u74 74),Z1739,Z1739⟩,(R Z2503 u80 80),Z3880⟩,⟨⟨(R u65 Z430 65),Z5670,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1893,(R Z6897 u74 74),Z1893,Z1893⟩,(R u62 Z2790 62),Z4597⟩,⟨⟨(R u90 Z907 90),(R (R Z5824 u109 109) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2125 121),Z7182,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3195 126),Z5016⟩,⟨⟨Z1235,Z6380,Z1235,Z1235⟩,⟨Z2271,Z7727,Z2271,Z2271⟩,Z3644,(R Z5236 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5266,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1392 u95 95),Z6492,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2320 u61 61),Z7812,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3718⟩,⟨⟨Z293,(R (R Z5590 u32 32) u109 109),Z293,Z293⟩,⟨Z1765,Z6811,Z1765,Z1765⟩,(R u116 Z2589 116),(R Z4172 u84 84)⟩,⟨⟨(R u29 Z609 29),(R Z5721 u117 117),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1955,Z6965,Z1955,Z1955⟩,(R u57 Z2939 57),(R Z4922 u27 27)⟩,⟨⟨Z1023,Z6004,Z1023,Z1023⟩,⟨Z2207,Z7347,Z2207,Z2207⟩,Z3328,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5301,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u62 Z1520 62),Z6664,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2393 126),Z3780⟩,⟨⟨(R u71 Z328 71),(R Z5612 u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1817,Z6856,Z1817,Z1817⟩,(R u116 Z2646 116),(R (R Z4354 u27 27) u117 117)⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z5755,(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨(R u7 Z1993 7),(R Z7055 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4961 u27 27)⟩,⟨⟨Z1105,(R Z6108 u74 74),Z1105,Z1105⟩,⟨Z2237,(R Z7557 u104 104),Z2237,Z2237⟩,Z3443,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5450 u27 27) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1700 65),(R Z6726 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2452 u127 127),Z3860⟩,⟨⟨(R u7 Z344 7),(R Z5638 u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u116 Z1852 116),Z6882,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2722,(R (R Z4455 u32 32) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5790 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2053 u56 56),(R Z7124 u74 74),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3071,Z5000⟩,⟨⟨Z1182,Z6244,Z1182,Z1182⟩,⟨Z2253,(R Z7613 u104 104),Z2253,Z2253⟩,Z3531,(R (R Z5170 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5482 u27 27) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1746,Z6753,Z1746,Z1746⟩,Z2507,(R Z3903 u84 84)⟩,⟨⟨Z535,Z5678,Z535,Z535⟩,⟨Z1898,Z6905,Z1898,Z1898⟩,(R u126 (R u120 Z2813 120) 126),(R Z4641 u109 109)⟩,⟨⟨(R Z913 u84 84),(R Z5839 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2157,Z7227,Z2157,Z2157⟩,(R u126 Z3202 126),Z5022⟩,⟨⟨(R u121 Z1276 121),Z6408,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2279,(R Z7744 u28 28),Z2279,Z2279⟩,Z3651,(R Z5241 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5251,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z6432 u104 104),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2291 u76 76),(R Z7751 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3672⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5489 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1753,Z6760,Z1753,Z1753⟩,(R u121 Z2541 121),(R Z4070 u32 32)⟩,⟨⟨(R Z544 u76 76),Z5696,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6918,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u63 Z2836 63),Z4675⟩,⟨⟨(R (R Z943 u23 23) u27 27),Z5956,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z2173,(R Z7254 u28 28),Z2173,Z2173⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5273 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1433 90),Z6524,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2358 62),(R Z7823 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3737⟩,⟨⟨Z298,(R Z5598 u32 32),Z298,Z298⟩,⟨Z1788,Z6823,Z1788,Z1788⟩,(R u116 Z2602 116),Z4218⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5728 u109 109) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1973 u104 104),(R Z6995 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2954 121),Z4930⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6028,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2219,Z7497,Z2219,Z2219⟩,Z3373,(R (R (R Z5098 u27 27) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5434 u27 27) u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),Z6692,(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,(R u63 Z2404 63),Z3803⟩,⟨⟨(R u71 Z333 71),(R Z5619 u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1823,(R Z6864 u104 104),Z1823,Z1823⟩,Z2665,(R Z4430 u32 32)⟩,⟨⟨(R (R u16 (R Z782 u15 15) 16) u32 32),(R (R Z5764 u109 109) u117 117),(R (R u16 (R Z782 u15 15) 16) u32 32),(R (R u16 (R Z782 u15 15) 16) u32 32)⟩,⟨(R u71 Z2018 71),(R Z7062 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57),(R Z4981 u32 32)⟩,⟨⟨(R Z1123 u94 94),Z6172,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2242,(R Z7578 u28 28),Z2242,Z2242⟩,Z3491,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5459 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1723,(R Z6737 u74 74),Z1723,Z1723⟩,(R u16 Z2463 16),Z3868⟩,⟨⟨(R u1 Z395 1),Z5654,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u116 Z1860 116),(R Z6889 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z2743 u61 61),Z4478⟩,⟨⟨Z864,Z5800,Z864,Z864⟩,⟨(R u57 Z2086 57),(R Z7148 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z3106 116),Z5006⟩,⟨⟨(R (R (R Z1207 u23 23) u32 32) u56 56),Z6272,(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R (R Z1207 u23 23) u32 32) u56 56)⟩,⟨(R u12 Z2258 12),Z7661,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3550,(R Z5211 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5258,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1375,Z6452,Z1375,Z1375⟩,⟨Z2297,(R Z7763 u28 28),Z2297,Z2297⟩,Z3691⟩,⟨⟨Z267,(R Z5497 u27 27),Z267,Z267⟩,⟨Z1758,Z6776,Z1758,Z1758⟩,(R Z2556 u117 117),Z4084⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R Z5709 u109 109),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨Z1928,Z6924,Z1928,Z1928⟩,(R (R Z2877 u117 117) u127 127),(R Z4904 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5968,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7273 u104 104),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R u126 (R u120 Z3304 120) 126),Z5040⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5285 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1455 29),Z6628,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u62 Z2365 62),(R Z7834 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3759⟩,⟨⟨(R u71 Z320 71),(R Z5603 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1799,(R Z6834 u104 104),Z1799,Z1799⟩,Z2632,(R Z4322 u27 27)⟩,⟨⟨(R u16 Z654 16),(R Z5734 u117 117),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1977,(R (R Z7043 u28 28) u74 74),Z1977,Z1977⟩,(R u121 Z2958 121),(R (R Z4953 u27 27) u32 32)⟩,⟨⟨Z1079,Z6052,Z1079,Z1079⟩,⟨Z2224,Z7515,Z2224,Z2224⟩,Z3384,(R (R Z5117 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5438 u27 27) u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z1666 1),Z6714,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u63 Z2415 63),Z3824⟩,⟨⟨(R u7 Z337 7),(R (R Z5627 u32 32) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1831,(R Z6869 u104 104),Z1831,Z1831⟩,(R u120 (R u116 Z2698 116) 120),(R Z4442 u32 32)⟩,⟨⟨(R u1 Z823 1),(R Z5770 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2023 71),(R Z7084 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57),(R Z4986 u32 32)⟩,⟨⟨(R Z1128 u94 94),Z6192,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2246 12),(R Z7590 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3505,(R (R Z5149 u84 84) u109 109)⟩⟩,⟨⟨⟨Z164,(R Z5467 u27 27),Z164,Z164⟩,⟨Z1729,(R Z6742 u74 74),Z1729,Z1729⟩,Z2486,Z3876⟩,⟨⟨(R u65 Z424 65),Z5663,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1876,(R Z6894 u74 74),Z1876,Z1876⟩,(R u62 Z2780 62),Z4535⟩,⟨⟨(R Z888 u26 26),(R Z5818 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u121 Z2117 121),(R (R Z7158 u74 74) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3192 62),(R Z5013 u109 109)⟩,⟨⟨(R u120 Z1224 120),Z6292,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u12 Z2262 12),Z7682,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3633,(R (R Z5218 u27 27) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5262,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1389 u95 95),(R Z6476 u104 104),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2316 u61 61),Z7799,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3710⟩,⟨⟨Z288,(R Z5587 u32 32),Z288,Z288⟩,⟨Z1762,(R Z6801 u104 104),Z1762,Z1762⟩,(R Z2584 u52 52),(R (R Z4130 u27 27) u84 84)⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R Z5713 u117 117),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1937,Z6928,Z1937,Z1937⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z976,Z5988,Z976,Z976⟩,⟨Z2196,(R Z7322 u28 28),Z2196,Z2196⟩,Z3319,(R Z5061 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5294 u117 117),Z35,Z35⟩,⟨(R (R u29 Z1472 29) u61 61),Z6644,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,(R u126 Z2388 126),Z3775⟩,⟨⟨(R u71 Z325 71),(R (R Z5609 u32 32) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1814,(R (R Z6843 u28 28) u104 104),Z1814,Z1814⟩,(R u116 Z2642 116),(R Z4346 u27 27)⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z5748 u117 117),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨(R u7 Z1987 7),(R Z7049 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121),(R (R Z4958 u27 27) u109 109)⟩,⟨⟨Z1101,Z6092,Z1101,Z1101⟩,⟨Z2232,(R Z7547 u104 104),Z2232,Z2232⟩,Z3390,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5446 u27 27) u109 109),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u65 Z1694 65),Z6720,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2449 u109 109),Z3854⟩,⟨⟨(R u7 Z341 7),(R Z5633 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1844 u52 52),(R Z6877 u104 104),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2706 116),(R Z4450 u32 32)⟩,⟨⟨(R u65 Z843 65),Z5781,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2048,(R Z7103 u74 74),Z2048,Z2048⟩,(R u121 Z3059 121),(R Z4994 u109 109)⟩,⟨⟨(R u71 Z1167 71),Z6224,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R Z7594 u28 28),Z2250,Z2250⟩,Z3524,(R Z5163 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5474 u27 27),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1740,(R Z6747 u74 74),Z1740,Z1740⟩,(R (R Z2504 u80 80) u104 104),Z3881⟩,⟨⟨(R Z436 u74 74),(R Z5672 u109 109),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1894,(R Z6898 u74 74),Z1894,Z1894⟩,(R u62 Z2792 62),Z4603⟩,⟨⟨(R u90 Z908 90),(R Z5826 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2131 u109 109),Z7203,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u126 Z3197 126),(R Z5017 u117 117)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z6392,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2273,(R Z7741 u28 28),Z2273,Z2273⟩,Z3645,(R Z5237 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5269 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1393 u95 95),Z6508,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2348,Z7814,Z2348,Z2348⟩,Z3719⟩,⟨⟨Z294,(R Z5591 u32 32),Z294,Z294⟩,⟨Z1771,(R Z6813 u104 104),Z1771,Z1771⟩,(R u116 Z2590 116),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u29 Z618 29),Z5723,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1957,(R Z6966 u104 104),Z1957,Z1957⟩,(R u57 Z2940 57),(R Z4924 u32 32)⟩,⟨⟨(R u29 Z1032 29),Z6008,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2209,Z7377,Z2209,Z2209⟩,Z3337,(R (R (R Z5089 u27 27) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5303 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1650,Z6672,Z1650,Z1650⟩,(R u126 Z2394 126),Z3782⟩,⟨⟨(R u71 Z329 71),(R (R Z5613 u32 32) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1818,Z6857,Z1818,Z1818⟩,(R u116 Z2647 116),(R (R Z4356 u27 27) u117 117)⟩,⟨⟨(R u71 Z742 71),(R Z5757 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1995 7),(R Z7056 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4962 u27 27) u117 117)⟩,⟨⟨Z1108,(R Z6120 u74 74),Z1108,Z1108⟩,⟨Z2238,Z7563,Z2238,Z2238⟩,Z3469,(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5452 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1701 65),(R Z6731 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2453 u109 109) u127 127),Z3861⟩,⟨⟨(R u71 Z361 71),(R (R Z5639 u32 32) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1853,(R Z6884 u74 74),Z1853,Z1853⟩,Z2731,(R (R Z4456 u32 32) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z5792 u109 109) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2054 u56 56),(R (R Z7130 u28 28) u74 74),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R Z3092 u52 52) u64 64),Z5002⟩,⟨⟨Z1194,Z6248,Z1194,Z1194⟩,⟨Z2254,(R Z7623 u104 104),Z2254,Z2254⟩,Z3534,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5483 u27 27) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1749,(R Z6754 u28 28),Z1749,Z1749⟩,(R u57 Z2509 57),Z3939⟩,⟨⟨Z538,(R Z5680 u109 109),Z538,Z538⟩,⟨(R Z1919 u109 109),Z6906,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u126 Z2815 126),Z4650⟩,⟨⟨Z921,(R Z5843 u117 117),Z921,Z921⟩,⟨Z2159,Z7232,Z2159,Z2159⟩,(R u126 Z3207 126),Z5027⟩,⟨⟨(R u121 Z1277 121),(R Z6412 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,(R Z7745 u28 28),Z2280,Z2280⟩,Z3656,(R (R Z5243 u32 32) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5252,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z6436,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2292 u76 76),(R (R Z7754 u28 28) u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3677⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5490 u27 27) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1755,Z6761,Z1755,Z1755⟩,(R u121 Z2542 121),(R Z4072 u32 32)⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z5700,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1924,Z6919,Z1924,Z1924⟩,(R u63 Z2839 63),Z4686⟩,⟨⟨Z958,(R Z5957 u74 74),Z958,Z958⟩,⟨(R Z2183 u122 122),Z7265,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 (R u120 Z3301 120) 126),(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5275,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6532,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2360 62),(R Z7826 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3738⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z5599 u32 32),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1790,Z6825,Z1790,Z1790⟩,(R Z2611 u122 122),Z4226⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5730 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1974 u104 104),(R (R Z6996 u28 28) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2955 121),Z4931⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6032 u74 74),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2220,Z7506,Z2220,Z2220⟩,Z3378,(R (R Z5100 u27 27) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5435 u27 27) u32 32) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6700,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u63 Z2407 63),Z3805⟩,⟨⟨Z334,(R Z5623 u32 32),Z334,Z334⟩,⟨Z1825,Z6865,Z1825,Z1825⟩,(R u120 (R u116 Z2693 116) 120),(R Z4434 u32 32)⟩,⟨⟨Z811,(R Z5766 u109 109),Z811,Z811⟩,⟨(R u71 Z2019 71),(R (R Z7063 u74 74) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57),(R (R Z4983 u32 32) u109 109)⟩,⟨⟨(R Z1124 u94 94),Z6180,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2243,Z7581,Z2243,Z2243⟩,Z3498,(R Z5143 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5460 u27 27) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1724,(R (R Z6738 u28 28) u74 74),Z1724,Z1724⟩,(R u16 Z2472 16),Z3873⟩,⟨⟨(R u1 Z398 1),Z5657,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u116 Z1864 116),(R Z6890 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R Z2744 u61 61),Z4486⟩,⟨⟨Z877,Z5805,Z877,Z877⟩,⟨(R u57 Z2089 57),(R Z7152 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u116 Z3117 116),Z5007⟩,⟨⟨(R u120 Z1212 120),(R Z6276 u104 104),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2259,Z7667,Z2259,Z2259⟩,Z3591,(R Z5212 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5259,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1381,Z6464,Z1381,Z1381⟩,⟨Z2304,(R Z7765 u28 28),Z2304,Z2304⟩,Z3696⟩,⟨⟨Z268,(R (R Z5499 u27 27) u117 117),Z268,Z268⟩,⟨Z1759,Z6794,Z1759,Z1759⟩,Z2560,Z4094⟩,⟨⟨(R u12 Z555 12),Z5710,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1931,Z6925,Z1931,Z1931⟩,(R u120 (R u116 Z2905 116) 120),(R Z4909 u84 84)⟩,⟨⟨(R Z968 u84 84),Z5976,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7278 u104 104),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R u126 (R u120 Z3305 120) 126),(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5286 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u31 (R u29 Z1459 29) 31),Z6632,(R u31 (R u29 Z1459 29) 31),(R u31 (R u29 Z1459 29) 31)⟩,⟨(R u62 Z2367 62),Z7837,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3760⟩,⟨⟨(R u71 Z321 71),(R (R Z5604 u32 32) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1805,Z6835,Z1805,Z1805⟩,Z2633,(R Z4330 u27 27)⟩,⟨⟨(R u16 Z663 16),Z5736,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u7 Z1981 7),(R Z7045 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2959 121),(R Z4954 u27 27)⟩,⟨⟨Z1082,Z6056,Z1082,Z1082⟩,⟨Z2225,Z7518,Z2225,Z2225⟩,Z3385,(R (R (R Z5119 u32 32) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5439 u27 27) u32 32) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z1672 1),Z6715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2432,Z3830⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1833,Z6871,Z1833,Z1833⟩,(R u116 Z2700 116),(R Z4443 u32 32)⟩,⟨⟨(R u1 Z825 1),Z5772,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2024 u104 104),(R Z7088 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z3047 121),(R (R Z4987 u32 32) u117 117)⟩,⟨⟨(R u71 Z1158 71),Z6208,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,(R Z7591 u28 28),Z2247,Z2247⟩,Z3512,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5468 u27 27),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1734,(R (R Z6743 u74 74) u104 104),Z1734,Z1734⟩,(R Z2501 u104 104),Z3877⟩,⟨⟨(R u65 Z427 65),Z5665,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1879,(R Z6895 u74 74),Z1879,Z1879⟩,(R u62 Z2781 62),Z4571⟩,⟨⟨(R u90 Z895 90),(R (R Z5819 u109 109) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u121 Z2119 121),(R Z7159 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3193 62),Z5014⟩,⟨⟨(R u120 Z1228 120),Z6352,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2269,Z7708,Z2269,Z2269⟩,Z3635,(R Z5220 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1390 u95 95),Z6480,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2318 u61 61),Z7802,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3713⟩,⟨⟨Z291,(R Z5588 u32 32),Z291,Z291⟩,⟨Z1763,Z6802,Z1763,Z1763⟩,Z2585,(R Z4143 u84 84)⟩,⟨⟨Z599,Z5718,Z599,Z599⟩,⟨Z1949,(R Z6954 u104 104),Z1949,Z1949⟩,(R u120 (R u116 Z2922 116) 120),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z982,(R Z5992 u28 28),Z982,Z982⟩,⟨Z2198,Z7326,Z2198,Z2198⟩,Z3322,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5296,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6652,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u126 Z2390 126),Z3776⟩,⟨⟨(R u71 Z326 71),(R Z5610 u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1815,(R Z6844 u28 28),Z1815,Z1815⟩,(R u116 Z2643 116),(R Z4347 u27 27)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5753 u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u7 Z1990 7),(R Z7050 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121),(R Z4959 u27 27)⟩,⟨⟨Z1102,Z6100,Z1102,Z1102⟩,⟨Z2233,Z7548,Z2233,Z2233⟩,Z3425,(R Z5128 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5448 u27 27),Z88,Z88⟩,⟨(R u65 Z1695 65),Z6723,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2450 u109 109) u127 127),Z3858⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z5634 u32 32) u117 117),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1846,Z6878,Z1846,Z1846⟩,(R u120 (R u116 Z2709 116) 120),(R Z4451 u32 32)⟩,⟨⟨(R u65 Z845 65),(R Z5784 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2051 u56 56),(R Z7107 u74 74),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u121 Z3060 121),Z4995⟩,⟨⟨(R u71 Z1171 71),Z6232,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2251 12),(R Z7596 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3528,(R (R Z5165 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5479 u27 27),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1743,Z6750,Z1743,Z1743⟩,(R (R Z2505 u80 80) u104 104),Z3882⟩,⟨⟨(R u12 Z453 12),Z5673,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1895,(R Z6900 u74 74),Z1895,Z1895⟩,(R u126 (R u120 Z2809 120) 126),Z4614⟩,⟨⟨Z909,(R (R Z5828 u109 109) u117 117),Z909,Z909⟩,⟨Z2145,Z7204,Z2145,Z2145⟩,(R u126 Z3198 126),Z5019⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z6400,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2274,(R Z7742 u28 28),Z2274,Z2274⟩,Z3647,(R (R Z5239 u32 32) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5270,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1421 90),Z6512,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2351 62),(R Z7818 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3722⟩,⟨⟨Z295,(R Z5592 u32 32),Z295,Z295⟩,⟨Z1773,Z6814,Z1773,Z1773⟩,Z2596,(R Z4194 u27 27)⟩,⟨⟨(R Z621 u15 15),(R Z5725 u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1968,Z6976,Z1968,Z1968⟩,(R u57 Z2945 57),Z4926⟩,⟨⟨(R Z1046 u23 23),(R Z6012 u104 104),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2210,(R Z7383 u104 104),Z2210,Z2210⟩,Z3351,(R (R Z5090 u27 27) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5308 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),(R Z6676 u104 104),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,(R Z2396 u109 109),Z3783⟩,⟨⟨(R u71 Z330 71),(R Z5615 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1819,(R Z6858 u104 104),Z1819,Z1819⟩,(R u116 Z2649 116),(R Z4363 u27 27)⟩,⟨⟨(R u71 Z746 71),Z5759,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1996 7),(R (R Z7058 u28 28) u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4964 u27 27)⟩,⟨⟨Z1114,(R Z6124 u74 74),Z1114,Z1114⟩,⟨Z2239,Z7572,Z2239,Z2239⟩,Z3472,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5454 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1703 65),(R Z6732 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2454,Z3862⟩,⟨⟨(R u71 Z363 71),(R Z5641 u32 32),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u116 Z1854 116),(R Z6885 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2735,(R Z4462 u32 32)⟩,⟨⟨(R u65 Z853 65),(R Z5794 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2055 u56 56),(R (R (R Z7132 u28 28) u74 74) u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z5003⟩,⟨⟨(R (R Z1203 u23 23) u32 32),Z6252,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u12 Z2255 12),Z7627,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3545,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5484 u27 27) u109 109) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1750,Z6756,Z1750,Z1750⟩,(R u57 Z2512 57),Z3947⟩,⟨⟨(R Z540 u76 76),(R Z5685 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1920 u117 117),Z6909,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z2816 126),Z4654⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5845,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z2161,(R Z7250 u28 28),Z2161,Z2161⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5029 u109 109)⟩,⟨⟨(R u90 Z1316 90),Z6420,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2282,(R Z7748 u28 28),Z2282,Z2282⟩,Z3658,(R Z5245 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5254 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1369,Z6440,Z1369,Z1369⟩,⟨(R Z2293 u76 76),(R Z7756 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3689⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5492 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1756,Z6773,Z1756,Z1756⟩,(R u121 Z2547 121),Z4079⟩,⟨⟨(R u12 Z548 12),(R Z5703 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1925,Z6920,Z1925,Z1925⟩,(R (R Z2848 u23 23) u56 56),(R Z4695 u117 117)⟩,⟨⟨(R Z964 u84 84),(R Z5960 u74 74),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2185 u74 74) u122 122),Z7266,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R u126 Z3302 126),Z5037⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5278,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u31 (R u29 Z1449 29) 31),(R Z6556 u28 28),(R u31 (R u29 Z1449 29) 31),(R u31 (R u29 Z1449 29) 31)⟩,⟨(R u62 Z2362 62),Z7827,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3739⟩,⟨⟨(R u71 Z318 71),(R Z5601 u32 32),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1791,Z6828,Z1791,Z1791⟩,Z2613,(R (R Z4318 u27 27) u32 32)⟩,⟨⟨Z652,Z5732,Z652,Z652⟩,⟨Z1975,(R Z6998 u28 28),Z1975,Z1975⟩,(R u121 Z2956 121),(R Z4933 u117 117)⟩,⟨⟨Z1076,Z6040,Z1076,Z1076⟩,⟨Z2222,Z7508,Z2222,Z2222⟩,Z3380,(R (R Z5115 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5436 u27 27) u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1659,Z6708,Z1659,Z1659⟩,(R u63 Z2409 63),Z3806⟩,⟨⟨(R u7 Z335 7),(R (R Z5625 u32 32) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1827,Z6866,Z1827,Z1827⟩,(R u116 Z2695 116),(R (R Z4438 u32 32) u109 109)⟩,⟨⟨(R u1 Z814 1),Z5768,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2021 71),(R Z7064 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4984 u32 32)⟩,⟨⟨(R Z1126 u94 94),Z6184,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2244,Z7584,Z2244,Z2244⟩,Z3501,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5462 u27 27),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1726,(R Z6740 u74 74),Z1726,Z1726⟩,(R Z2475 u64 64),Z3874⟩,⟨⟨(R u1 Z401 1),(R Z5659 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1866 u104 104),(R (R Z6891 u28 28) u74 74),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2772,Z4495⟩,⟨⟨(R Z885 u26 26),(R Z5812 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2095 57),(R (R Z7153 u74 74) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3120 u122 122),(R Z5008 u117 117)⟩,⟨⟨(R u120 Z1217 120),Z6280,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u12 Z2260 12),(R Z7673 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3613,(R (R Z5214 u27 27) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5260 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1387,Z6468,Z1387,Z1387⟩,⟨Z2310,(R Z7767 u28 28),Z2310,Z2310⟩,Z3707⟩,⟨⟨Z269,(R Z5501 u27 27),Z269,Z269⟩,⟨Z1760,Z6795,Z1760,Z1760⟩,(R Z2581 u52 52),Z4100⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z5711,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1934,Z6926,Z1934,Z1934⟩,(R u120 (R u116 Z2909 116) 120),(R Z4910 u84 84)⟩,⟨⟨Z971,Z5980,Z971,Z971⟩,⟨Z2189,Z7287,Z2189,Z2189⟩,(R u126 Z3306 126),Z5045⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5288 u109 109) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u31 (R u29 Z1461 29) 31),(R Z6636 u104 104),(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,⟨(R u62 Z2368 62),Z7839,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3762⟩,⟨⟨(R u71 Z322 71),(R Z5606 u32 32),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1808,(R Z6840 u28 28),Z1808,Z1808⟩,(R Z2635 u52 52),(R Z4334 u27 27)⟩,⟨⟨Z687,(R Z5739 u117 117),Z687,Z687⟩,⟨(R u7 Z1984 7),(R Z7046 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2960 121),(R Z4955 u27 27)⟩,⟨⟨Z1088,Z6076,Z1088,Z1088⟩,⟨Z2226,(R (R Z7526 u28 28) u104 104),Z2226,Z2226⟩,Z3386,(R (R Z5121 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5441 u27 27) u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1689 65),Z6717,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2434,Z3833⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5630 u32 32) u109 109),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1836,(R Z6874 u104 104),Z1836,Z1836⟩,(R u120 (R u116 Z2703 116) 120),(R Z4446 u32 32)⟩,⟨⟨(R u1 Z827 1),(R Z5775 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2035,(R (R Z7097 u28 28) u74 74),Z2035,Z2035⟩,(R u121 Z3048 121),(R Z4989 u32 32)⟩,⟨⟨(R u71 Z1161 71),Z6212,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R (R Z7592 u28 28) u104 104),Z2248,Z2248⟩,Z3519,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5469 u27 27) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1735,(R Z6744 u74 74),Z1735,Z1735⟩,(R (R Z2502 u80 80) u104 104),Z3878⟩,⟨⟨(R u65 Z428 65),(R Z5668 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1885,(R (R Z6896 u74 74) u104 104),Z1885,Z1885⟩,(R u62 Z2789 62),Z4595⟩,⟨⟨(R u90 Z899 90),(R Z5821 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2123 121),(R (R Z7163 u74 74) u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5015⟩,⟨⟨(R Z1229 u84 84),Z6376,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2270,(R Z7723 u104 104),Z2270,Z2270⟩,Z3642,(R Z5235 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5264 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1391,Z6484,Z1391,Z1391⟩,⟨(R Z2319 u61 61),(R Z7808 u104 104),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3716⟩,⟨⟨Z292,(R Z5589 u32 32),Z292,Z292⟩,⟨Z1764,(R Z6808 u28 28),Z1764,Z1764⟩,(R Z2586 u52 52),(R Z4162 u84 84)⟩,⟨⟨Z606,Z5719,Z606,Z606⟩,⟨Z1950,(R Z6961 u28 28),Z1950,Z1950⟩,(R u120 (R Z2928 u104 104) 120),(R Z4919 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6000,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2204,Z7337,Z2204,Z2204⟩,Z3326,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5299 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6656 u104 104),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u126 Z2391 126),Z3778⟩,⟨⟨(R u71 Z327 71),(R Z5611 u32 32),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1816,(R Z6845 u28 28),Z1816,Z1816⟩,(R u116 Z2645 116),(R Z4350 u27 27)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5754,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u7 Z1992 7),(R Z7054 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 Z2964 121) u122 122),(R Z4960 u27 27)⟩,⟨⟨Z1103,(R Z6104 u74 74),Z1103,Z1103⟩,⟨Z2236,Z7553,Z2236,Z2236⟩,Z3427,(R (R Z5130 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5449 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1698 65),Z6725,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2451 u109 109) u127 127),Z3859⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5636 u32 32),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u116 Z1847 116),Z6880,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4454 u32 32) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5789 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2052,(R Z7112 u74 74),Z2052,Z2052⟩,(R Z3069 u127 127),Z4997⟩,⟨⟨(R u71 Z1174 71),Z6240,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2252 12),Z7608,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3530,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5481 u27 27) u109 109),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1744,Z6751,Z1744,Z1744⟩,(R (R Z2506 u80 80) u104 104),Z3883⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z5674,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1897,Z6903,Z1897,Z1897⟩,(R u126 (R u120 Z2812 120) 126),(R Z4631 u109 109)⟩,⟨⟨(R u90 Z910 90),(R (R Z5833 u109 109) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2147,(R Z7217 u28 28),Z2147,Z2147⟩,(R u126 Z3201 126),(R Z5021 u109 109)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z6404,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2276,(R (R Z7743 u28 28) u104 104),Z2276,Z2276⟩,Z3649,(R Z5240 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5271,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1424 90),(R Z6516 u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2354 62),Z7820,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3733⟩,⟨⟨Z296,(R (R Z5594 u32 32) u117 117),Z296,Z296⟩,⟨Z1779,Z6815,Z1779,Z1779⟩,(R u116 Z2598 116),(R Z4196 u27 27)⟩,⟨⟨(R Z646 u93 93),(R Z5726 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1971 u104 104),(R Z6977 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z2947 57),Z4927⟩,⟨⟨(R Z1072 u117 117),Z6016,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2212,(R Z7491 u28 28),Z2212,Z2212⟩,Z3353,(R (R (R Z5094 u27 27) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5431 u27 27) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z6680 u104 104),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,Z2401,Z3789⟩,⟨⟨(R u71 Z331 71),(R (R Z5617 u32 32) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1820,Z6859,Z1820,Z1820⟩,Z2655,(R Z4422 u32 32)⟩,⟨⟨(R u71 Z749 71),(R Z5761 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1997 7),(R Z7060 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018,(R Z4979 u32 32)⟩,⟨⟨Z1118,(R Z6128 u74 74),Z1118,Z1118⟩,⟨Z2240,Z7574,Z2240,Z2240⟩,Z3475,(R (R Z5140 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5456 u27 27) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1704 65),(R Z6734 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2455,Z3863⟩,⟨⟨(R u71 Z366 71),(R Z5645 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u116 Z1858 116),(R Z6887 u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2740 u61 61),(R Z4463 u32 32)⟩,⟨⟨(R u65 Z854 65),Z5796,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2056 u56 56),(R (R Z7134 u28 28) u74 74),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R Z3094 u28 28) u64 64),(R Z5004 u109 109)⟩,⟨⟨(R (R Z1205 u23 23) u56 56),Z6264,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2256,Z7637,Z2256,Z2256⟩,Z3546,(R (R Z5209 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5486 u27 27) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1751,Z6757,Z1751,Z1751⟩,(R u57 Z2518 57),(R Z4062 u27 27)⟩,⟨⟨(R Z541 u76 76),Z5691,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6911,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 Z2818 126),Z4655⟩,⟨⟨(R Z940 u23 23),(R Z5848 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2162,(R (R Z7252 u28 28) u104 104),Z2162,Z2162⟩,(R u63 (R u31 Z3229 31) 63),(R Z5030 u109 109)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6424,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2289,(R (R Z7749 u28 28) u104 104),Z2289,Z2289⟩,Z3663,Z5247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22773 ok22773)
