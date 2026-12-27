import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102263910350906) (lf 155653) (lf 155653)) (node (lf 810740302977712260) (lf 102266795671606) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6778626117) (lf 1130496975025029142) (lf 6778626117) (lf 6778626117)) (node (lf 16175177901) (lf 7674755344256643710998) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 131953878499386) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1130507971886301232) (lf 130306155323589) (lf 130306155323589)) (lf 974935)) (node (node (lf 12013756563) (lf 954855486690852904) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 14227898452) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 855758700152094728) (lf 119311307530389) (lf 119311307530389)) (lf 3309867)) (node (node (lf 10478020867438799962132) (lf 136350985551916) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1126004372998078618) (lf 138000521404464) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832803997) (lf 855760899175350284) (lf 14832803997) (lf 14832803997)) (lf 3187075))) (node (node (node (lf 1335435) (lf 1080981567373705302) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 7896125297933001785398) (lf 1384489) (lf 1384489)) (node (lf 963883583311200390) (lf 1130511268944838682) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957436039342) (lf 999906875724562464) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 385041) (lf 10469851164) (lf 385041) (lf 385041)) (node (lf 1062946280693858444) (lf 116561118134336) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 1130517868833275972) (lf 6375989323) (lf 6375989323)) (lf 2007277)) (node (node (lf 954862087049461892) (lf 1116985074618515496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 14362116182) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 7010528434717234380808) (lf 122610110882003) (lf 122610110882003)) (lf 3309887)) (node (node (lf 2080595991) (lf 819754094939258932) (lf 2080595991) (lf 2080595991)) (node (lf 4362592315) (lf 1130500272620437512) (lf 4362592315) (lf 4362592315)) (node (lf 53332287299617) (lf 738671705165398036) (lf 53332287299617) (lf 53332287299617)) (lf 102263909990407))) (node (node (node (lf 10000375941) (lf 136348770959460) (lf 10000375941) (lf 10000375941)) (node (lf 401449) (lf 12214681654) (lf 401449) (lf 401449)) (node (lf 663621) (lf 138003205521440) (lf 663621) (lf 663621)) (node (lf 1085498367919390896) (lf 7305793449980110340134) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695903) (lf 7896017203845363302440) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 105559962189888) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1130534362850115672) (lf 1712209) (lf 1712209)) (lf 3482023)) (node (node (lf 2214780937) (lf 819749697026965548) (lf 2214780937) (lf 2214780937)) (node (lf 1107989974220062870) (lf 15033221216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 7674737322161552801800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473749)) (node (node (lf 53330676293661) (lf 7896125296833490157620) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299262110) (lf 1130496974353940492) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134604253569890156580) (lf 8191237155624174780436) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 1080956277062172679))) (node (node (node (lf 139273) (lf 6715425576528734748700) (lf 139273) (lf 139273)) (node (lf 90067113590792198824411146) (lf 105565599039546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263389532298) (lf 1130512369261789222) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056371) (lf 7969876249829001691198) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 102265856147496) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849705) (lf 13691043916) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898670224) (lf 7674512142180183867400) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3391773)) (node (node (lf 85231410240267290920763402) (lf 864785693569187884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 991285) (lf 1080987063388242016) (lf 991285) (lf 991285)) (node (lf 794713) (lf 6493920523659648335884) (lf 794713) (lf 794713)) (lf 3506533)) (node (node (lf 12013887651) (lf 12080431156) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 1130496974890811412) (lf 5033730115) (lf 5033730115)) (node (lf 925797) (lf 7010528442413815775254) (lf 925797) (lf 925797)) (lf 963870384875814966)))) (node (node (node (node (lf 548883) (lf 12885426183) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 8855274924974350483510) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 1130512368188047382) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 882790193923620890) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 864776897476165660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 102261427306554) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1130517867491098672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16712130775)) (node (node (lf 5704491029) (lf 11275108392) (lf 5704491029) (lf 5704491029)) (node (lf 12282405043) (lf 9150593983432754987092) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 972852292208558088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522861)) (node (node (lf 86322065875085) (lf 1080958476085919788) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575931) (lf 1130480481410842632) (lf 4362575931) (lf 4362575931)) (node (lf 12913153249393488019486) (lf 7969759128750899150860) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3416479))) (node (node (node (lf 1597603) (lf 15033524320) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 8855355989767643299894) (lf 3288670247) (lf 3288670247)) (node (lf 963883583311200390) (lf 1130522264061280282) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 7969759141945038684196) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 9150593952646429409308) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 117660629778496) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1130534361507938372) (lf 7449862223) (lf 7449862223)) (lf 7986733119)) (node (node (lf 5838921751) (lf 6715425585324827770924) (lf 5838921751) (lf 5838921751)) (node (lf 134152566636692) (lf 136353804124246) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110881943) (lf 7231979435594699227144) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 6375596055) (lf 9150404814656219037748) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 1130514566271811592) (lf 4228341791) (lf 4228341791)) (node (lf 123710025179345) (lf 891794094777696276) (lf 123710025179345) (lf 123710025179345)) (lf 954848891969896476))) (node (node (node (lf 13221666949) (lf 136348770959462) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824393) (lf 8855446061760190873654) (lf 97318121824393) (lf 97318121824393)) (node (lf 565257) (lf 1130496975964553252) (lf 565257) (lf 565257)) (node (lf 811091) (lf 8781559997477323096102) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 810740299017388072) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 105560230641728) (lf 16040452263) (lf 16040452263)) (node (lf 7584096337) (lf 630578716770140168) (lf 7584096337) (lf 7584096337)) (lf 3293453)) (node (node (lf 5972877321) (lf 7822257251347178405932) (lf 5972877321) (lf 5972877321)) (node (lf 450613) (lf 835684) (lf 450613) (lf 450613)) (node (lf 66526426882133) (lf 7674755336560062316552) (lf 66526426882133) (lf 66526426882133)) (lf 3424599)) (node (node (lf 87046201075363972919820304) (lf 7896161325630509187124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362592317) (lf 1130512367516958732) (lf 4362592317) (lf 4362592317)) (node (lf 56631493189671) (lf 747680004065984534) (lf 56631493189671) (lf 56631493189671)) (lf 11543863340))) (node (node (node (lf 79174032212100) (lf 98966515908636) (lf 79174032212100) (lf 79174032212100)) (node (lf 102815948431523) (lf 8855301948771138011194) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 1130525563401519142) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 7969930293024530235454) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 7896071247040891846696) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 1080976068271964236) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 6124994647185017716744) (lf 14430150867) (lf 14430150867)) (lf 3211553)) (node (node (lf 102815008792731) (lf 8265060173910305767468) (lf 102815008792731) (lf 102815008792731)) (node (lf 991273) (lf 7114375268) (lf 991273) (lf 991273)) (node (lf 136903762043093) (lf 7453151215494289850380) (lf 136903762043093) (lf 136903762043093)) (lf 3457387)) (node (node (lf 55528894308389) (lf 8855446060660679245876) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 1103489670777962516) (lf 13356277955) (lf 13356277955)) (node (lf 827433) (lf 7305766419586253045782) (lf 827433) (lf 827433)) (lf 100064887095350)))) (node (node (node (node (lf 1138821) (lf 1008911876090232839) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 105565330604086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 116561454579844) (lf 1130525562327777302) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584211047) (lf 882809985133166624) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835717) (lf 116558702215196) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 102261695758394) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1130511271360757822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 991321)) (node (node (lf 117110136283283) (lf 136350717116456) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 1117009263874310228) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 6272640657369000624136) (lf 1761367) (lf 1761367)) (lf 3260721)) (node (node (lf 120956816408716) (lf 1116987273641771052) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362575925) (lf 1103464381204840456) (lf 4362575925) (lf 4362575925)) (node (lf 123160269340830) (lf 5682272796012252938260) (lf 123160269340830) (lf 123160269340830)) (lf 3539325))) (node (node (node (lf 2483101701) (lf 1138790) (lf 2483101701) (lf 2483101701)) (node (lf 335911) (lf 954863183674900534) (lf 335911) (lf 335911)) (node (lf 4765294601) (lf 137999849668640) (lf 4765294601) (lf 4765294601)) (node (lf 7583965233) (lf 7969903257133114802212) (lf 7583965233) (lf 7583965233))) (node (node (lf 1695889) (lf 1116978477548781596) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 12885721152) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 1130525565549002822) (lf 16040730831) (lf 16040730831)) (lf 210014640521278)) (node (node (lf 819742003734659206) (lf 98967589650476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691307031) (lf 117654858530902) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631495) (lf 7969849198544423469064) (lf 122609976631495) (lf 122609976631495)) (lf 3195211)) (node (node (lf 14966579355) (lf 7822284277342989189172) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 1130534357481406472) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709958095056) (lf 7305649324896429572116) (lf 123709958095056) (lf 123709958095056)) (lf 810740300963545128))) (node (node (node (lf 319495) (lf 92369446043676) (lf 319495) (lf 319495)) (node (lf 92919873962120) (lf 1116992771199893558) (lf 92919873962120) (lf 92919873962120)) (node (lf 729097) (lf 1130514568150859812) (lf 729097) (lf 729097)) (node (lf 2056437) (lf 7969849217236121141290) (lf 2056437) (lf 2056437))) (node (node (lf 2214731785) (lf 7527091329569755938856) (lf 2214731785) (lf 2214731785)) (node (lf 91880723694654925561987088) (lf 1116998268758081600) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353743) (lf 5534689829625983565832) (lf 132506252353743) (lf 132506252353743)) (lf 3260687)) (node (node (lf 172041) (lf 837764095804915756) (lf 172041) (lf 172041)) (node (lf 450601) (lf 868454) (lf 450601) (lf 450601)) (node (lf 729175) (lf 8191327221019652587528) (lf 729175) (lf 729175)) (lf 3408225)) (node (node (lf 2886000675) (lf 954862084163272756) (lf 2886000675) (lf 2886000675)) (node (lf 4362477601) (lf 1130534357749841932) (lf 4362477601) (lf 4362477601)) (node (lf 843877) (lf 891795194289324054) (lf 843877) (lf 843877)) (lf 954862086109429812))) (node (node (node (lf 106507) (lf 9150395794262824747036) (lf 106507) (lf 106507)) (node (lf 837764100167843978) (lf 116560715481146) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495239061920104516) (lf 1130507971483648042) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958549) (lf 7969885260326791331908) (lf 958549) (lf 958549))) (node (node (lf 5570256915) (lf 864783494545932328) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607913) (lf 1117004865827848268) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134419) (lf 7305586267904576503816) (lf 14430134419) (lf 14430134419)) (lf 3211559)) (node (node (lf 837756402579759242) (lf 9150539918246993887276) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 32439015923739) (lf 136347495776356) (lf 32439015923739) (lf 32439015923739)) (node (lf 123159866687700) (lf 8781316788803793485836) (lf 123159866687700) (lf 123159866687700)) (lf 3457393)) (node (node (lf 88255274378863047984037892) (lf 1080962874132430900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 1130517865612050452) (lf 13624729795) (lf 13624729795)) (node (lf 991273) (lf 7305793441184017317910) (lf 991273) (lf 991273)) (lf 1080963975456096310)))) (node (node (node (node (lf 1204359) (lf 1080980467862077524) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 864791191127326774) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5839118407) (lf 1130494776270176282) (lf 5839118407) (lf 5839118407)) (node (lf 7449960495) (lf 999903577189629984) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046280383705464964) (lf 117658213859356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1116994970223198266) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 1130522266477199422) (lf 5436465223) (lf 5436465223)) (lf 2056379)) (node (node (lf 117110136283269) (lf 92366091092008) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 1080980466318524500) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 7305658325498614562824) (lf 52232641372183) (lf 52232641372183)) (lf 3522869)) (node (node (lf 2214846491) (lf 7084369478396991160372) (lf 2214846491) (lf 2214846491)) (node (lf 4094074909) (lf 137997836353544) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 7010456383720266088468) (lf 1843297) (lf 1843297)) (lf 3441023))) (node (node (node (lf 9463472261) (lf 9060532324) (lf 9463472261) (lf 9463472261)) (node (lf 3288670245) (lf 9150548930943806783542) (lf 3288670245) (lf 3288670245)) (node (lf 729159) (lf 138001863180320) (lf 729159) (lf 729159)) (node (lf 132507191877809) (lf 7305676356389798494246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302663) (lf 774711501998358568) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 136352327729216) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1130525565817438282) (lf 14966972615) (lf 14966972615)) (lf 3219847)) (node (node (lf 7896026205551422750854) (lf 9150395803058917769260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855784546461073558) (lf 1117010363385954390) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8191327264458147414166) (lf 7674728314962298044424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490125)) (node (node (lf 6509830175) (lf 864790091213045812) (lf 6509830175) (lf 6509830175)) (node (lf 105015911309471) (lf 1130488178260787212) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 7305766418486741418004) (lf 7181475939) (lf 7181475939)) (lf 92368037249064))) (node (node (node (lf 1368199) (lf 6862963500321660567580) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 1080963973644107830) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175328513094859710474) (lf 1130496976098770982) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2023651) (lf 7969849220534656024624) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 819747498003709992) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526761) (lf 9150539935839179931724) (lf 97318524526761) (lf 97318524526761)) (node (lf 132506252353681) (lf 7010429355525432049672) (lf 132506252353681) (lf 132506252353681)) (lf 3277079)) (node (node (lf 5972959241) (lf 105564659515436) (lf 5972959241) (lf 5972959241)) (node (lf 532533) (lf 16643981418) (lf 532533) (lf 532533)) (node (lf 6510288981) (lf 666609712812425228) (lf 6510288981) (lf 6510288981)) (lf 3375461)) (node (node (lf 15235063971) (lf 963869283149594676) (lf 15235063971) (lf 15235063971)) (node (lf 1581246) (lf 134700106776596) (lf 1581246) (lf 1581246)) (node (lf 991335) (lf 999881586956828694) (lf 991335) (lf 991335)) (lf 1116991672695062580))) (node (node (node (lf 1155211) (lf 819740900799725596) (lf 1155211) (lf 1155211)) (node (lf 33538393350187) (lf 9150548933142830039098) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323595) (lf 1130517867088445482) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007221) (lf 8191327254005001420868) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 112161460944936) (lf 14161191059) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 963886875335639124) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974708232082422267924) (lf 8191029983444245594120) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3326247)) (node (node (lf 18143888236565) (lf 11543543852) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584825526706189451290) (lf 1117024657037197414) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305045) (lf 7969669056758351577100) (lf 15101305045) (lf 15101305045)) (lf 3424627)) (node (node (lf 99517145063557) (lf 1080962874132480052) (lf 99517145063557) (lf 99517145063557)) (node (lf 15235375299) (lf 134700240994326) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 7674737329858134196246) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 12483354682))))) (node (node (node (node (node (lf 286727) (lf 102261695397895) (lf 286727) (lf 286727)) (node (lf 810742502000967812) (lf 837769592960401462) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6778691653) (lf 1130500273559961622) (lf 6778691653) (lf 6778691653)) (node (lf 15906480301) (lf 8191291199919214952470) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 837755299711893532) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316686594672508964) (lf 136351925076026) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912724033677) (lf 1130511270421233712) (lf 114912724033677) (lf 114912724033677)) (lf 974903)) (node (node (lf 7748434236364146507923) (lf 954855486825070632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 14227914836) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237781) (lf 882780298318970888) (lf 121510599237781) (lf 121510599237781)) (lf 3375405)) (node (node (lf 10478020867438799962124) (lf 1008900881242652716) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1126004372998013082) (lf 138001460928574) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832738461) (lf 882782497342226444) (lf 14832738461) (lf 14832738461)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1117010364392734806) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 112162400469046) (lf 2751782949) (lf 2751782949)) (node (lf 113263053914246) (lf 1130512368456482842) (lf 113263053914246) (lf 113263053914246)) (node (lf 131957436039342) (lf 1071964470836232224) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 385055) (lf 131951865233436) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 954868680830386240) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1103500669115629636) (lf 7449731147) (lf 7449731147)) (lf 1941725)) (node (node (lf 7822230220957683957892) (lf 1080956277062713384) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566751396) (lf 14362132566) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441748119) (lf 7231889363602151653384) (lf 119311441748119) (lf 119311441748119)) (lf 3350935)) (node (node (lf 4228112411) (lf 819754095073476660) (lf 4228112411) (lf 4228112411)) (node (lf 4362592311) (lf 1130507969201946632) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 792714901499150356) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 774704907143184412))) (node (node (node (lf 11074117765) (lf 9329000550) (lf 11074117765) (lf 11074117765)) (node (lf 335881) (lf 131953610063926) (lf 335881) (lf 335881)) (node (lf 5436383241) (lf 138003608223776) (lf 5436383241) (lf 5436383241)) (node (lf 132507124760752) (lf 7674728331454972461094) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695919) (lf 98967321215016) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 105560230625344) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192783) (lf 1130534363252768862) (lf 62128917192783) (lf 62128917192783)) (lf 3383707)) (node (node (lf 270359) (lf 819749697295401004) (lf 270359) (lf 270359)) (node (lf 9076653868811560468630) (lf 15033253984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (lf 3490133)) (node (node (lf 4362346513) (lf 112162266251316) (lf 4362346513) (lf 4362346513)) (node (lf 864796144030826654) (lf 1130500272888872972) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927751) (lf 8781532965983954173972) (lf 7449927751) (lf 7449927751)) (lf 1080956277062172683))) (node (node (node (lf 335881) (lf 7084360458003596869660) (lf 335881) (lf 335881)) (node (lf 90068884478223274941366282) (lf 864793389747929146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112163810721930) (lf 1130514568285077542) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859795) (lf 8781532989073698357310) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 837761896513224744) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607919) (lf 13691076684) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898653840) (lf 7969660047360073564168) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3440925)) (node (node (lf 10404098780955983101962) (lf 8855301941074556616748) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 532521) (lf 1117015860944076896) (lf 532521) (lf 532521)) (node (lf 8120967257) (lf 7010429357724455305228) (lf 8120967257) (lf 8120967257)) (lf 3539301)) (node (node (lf 15235113123) (lf 12080463924) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 1130500273425743892) (lf 5033746499) (lf 5033746499)) (node (lf 7584129065) (lf 7969759134248457289750) (lf 7584129065) (lf 7584129065)) (lf 12214951990)))) (node (node (node (node (lf 548899) (lf 12886007872) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 9150422830154240180278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 116561924366530) (lf 1130514567211335702) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584211051) (lf 891797393312579610) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000834017453136398098442) (lf 9150449837458353291292) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 102261695742010) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 1130522265537675312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16712130743)) (node (node (lf 5704687637) (lf 11275124776) (lf 5704687637) (lf 5704687637)) (node (lf 12550840499) (lf 116555078467668) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406036) (lf 999873890375434248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178801)) (node (node (lf 121506572230805) (lf 1116987273641754668) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124085) (lf 666607519493423112) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162959) (lf 7969786150348663422988) (lf 123710025162959) (lf 123710025162959)) (lf 3441021))) (node (node (node (lf 7158066364012550996100) (lf 1138788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 116560447045686) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436399685) (lf 1130525562596212762) (lf 5436399685) (lf 5436399685)) (node (lf 7584211025) (lf 7969786163542802956324) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187975) (lf 85769021325340) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 963875880487796800) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1130514570432561222) (lf 14027448523) (lf 14027448523)) (lf 7449862207)) (node (node (lf 84023517546408279781031942) (lf 7527082324569524437036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 1008923971389489238) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 7305766411889671651336) (lf 135804250415303) (lf 135804250415303)) (lf 3227975)) (node (node (lf 6375858207) (lf 7822257255745224917044) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 1130517864806744072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709890961617) (lf 936830091722489876) (lf 123709890961617) (lf 123709890961617)) (lf 10470121500))) (node (node (node (lf 13221798021) (lf 1117024658043895920) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 100062404050998) (lf 97318121808009) (lf 97318121808009)) (node (lf 729169) (lf 1130500274499485732) (lf 729169) (lf 729169)) (node (lf 679987) (lf 7969786166841337839658) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 9150395800859894513704) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 1080969471202213952) (lf 16040583343) (lf 16040583343)) (node (lf 6510223377) (lf 7231754255613330292744) (lf 6510223377) (lf 6510223377)) (lf 3162383)) (node (node (lf 729111) (lf 102266124582956) (lf 729111) (lf 729111)) (node (lf 8120623157) (lf 868452) (lf 8120623157) (lf 8120623157)) (node (lf 5973401685) (lf 7969903241739952013320) (lf 5973401685) (lf 5973401685)) (lf 3277151)) (node (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (node (lf 4362592305) (lf 1130514566540247052) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 765694402843901974) (lf 61029808136231) (lf 61029808136231)) (lf 94567328956460))) (node (node (node (lf 756683911430455428) (lf 8264952078723155656732) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 9150449853951027707962) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 1130534359494672422) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007157) (lf 8191291221909447508030) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 105564391079976) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 1117004865827799116) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 6272568599774962565128) (lf 14295916739) (lf 14295916739)) (lf 3178789)) (node (node (lf 102814874558611) (lf 918828888829296684) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 131948912361572) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 7674512144379207122956) (lf 136904298930391) (lf 136904298930391)) (lf 3285391)) (node (node (lf 55528894341157) (lf 9150593965840568942644) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1103490770289606676) (lf 13624713411) (lf 13624713411)) (node (lf 991345) (lf 7674701301061115166742) (lf 991345) (lf 991345)) (lf 100064618692662)))) (node (node (node (node (lf 1204357) (lf 105562445234240) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 8265006136212335362102) (lf 96218610196643) (lf 96218610196643)) (node (lf 954875284410613892) (lf 1130534358420930582) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960551) (lf 891817184522125344) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552966797) (lf 954848889621086236) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 1080966172667330618) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1130512370872401982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712122612)) (node (node (lf 99516339626117) (lf 1008898682219397160) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 116555346919508) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 6494001586253917896712) (lf 48934106488855) (lf 48934106488855)) (lf 3309873)) (node (node (lf 990878240020267148) (lf 1080958476085968940) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 1130485978969063432) (lf 4362575917) (lf 4362575917)) (node (lf 123160269275294) (lf 675621310113693716) (lf 123160269275294) (lf 123160269275294)) (lf 3359103))) (node (node (node (lf 4630585349) (lf 868359) (lf 4630585349) (lf 4630585349)) (node (lf 2751782921) (lf 9150539923744552026166) (lf 2751782921) (lf 2751782921)) (node (lf 5973352519) (lf 138000118136864) (lf 5973352519) (lf 5973352519)) (node (lf 1657386792661942320) (lf 8191264186018032074788) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302667) (lf 6715389554328785485864) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 12885737536) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1130534361642156102) (lf 13893198023) (lf 13893198023)) (lf 210014103650366)) (node (node (lf 963857191810515078) (lf 8264952087519248678956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 1080981565830103126) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 8781505937789120135176) (lf 118211661586583) (lf 118211661586583)) (lf 3293515)) (node (node (lf 12819095703) (lf 7896071253637961613364) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 1103463281961631756) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709958062288) (lf 7969759133148945661972) (lf 123709958062288) (lf 123709958062288)) (lf 819747500218302504))) (node (node (node (lf 581639) (lf 756690506419077148) (lf 581639) (lf 581639)) (node (lf 96768366002312) (lf 100062672502838) (lf 96768366002312) (lf 96768366002312)) (node (lf 1663051) (lf 1130517866685792292) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 8781505956480817807402) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 7896026211044618059816) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 9150666030031676768320) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353741) (lf 5682263782215928414216) (lf 132506252353741) (lf 132506252353741)) (lf 3293455)) (node (node (lf 5972860937) (lf 8855274919476792344620) (lf 5972860937) (lf 5972860937)) (node (lf 8120623145) (lf 16107044966) (lf 8120623145) (lf 8120623145)) (node (lf 8120901719) (lf 8781623031379431981064) (lf 8120901719) (lf 8120901719)) (lf 3440993)) (node (node (lf 11208532131) (lf 9150539922645040398388) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779502624) (lf 1103464382010146836) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6913040425) (lf 909809593067241494) (lf 6913040425) (lf 6913040425)) (lf 963869285364187188))) (node (node (node (lf 221195) (lf 6863008536317934354460) (lf 221195) (lf 221195)) (node (lf 837765199679471754) (lf 954865382295502906) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495237412451287052) (lf 1130511270018580522) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958517) (lf 7969930296323065118788) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 8855301938875533361192) (lf 10134659219) (lf 10134659219)) (node (lf 132503030800529) (lf 9150666036628746534988) (lf 132503030800529) (lf 132503030800529)) (node (lf 48933972254741) (lf 7453160220494521352200) (lf 48933972254741) (lf 48933972254741)) (lf 3227943)) (node (node (lf 837755303000948874) (lf 117659287601196) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11584834534455804051498) (lf 1117024657037197412) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136354006221012) (lf 7231799293808627335180) (lf 136354006221012) (lf 136354006221012)) (lf 3482023)) (node (node (lf 99517145063587) (lf 1116991671688265780) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 1103503964429336596) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 7453367393773962166294) (lf 61030076604459) (lf 61030076604459)) (lf 1116992772206690358)))) (node (node (node (node (lf 1335431) (lf 14362402902) (lf 1335431) (lf 1335431)) (node (lf 819747502366670982) (lf 8855301946572114755638) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6912925767) (lf 1130496975293464602) (lf 6912925767) (lf 6912925767)) (node (lf 110620845065368920025317422) (lf 891820483057057824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980976582794) (lf 123155772080156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 9150666026733141884986) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 1130525565012131902) (lf 6376005711) (lf 6376005711)) (lf 25502318652)) (node (node (lf 810733704834072708) (lf 1080956277062664232) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 1117009263874359380) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 7453232278088559411208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3359035)) (node (node (lf 2214846487) (lf 7896026217641687826484) (lf 2214846487) (lf 2214846487)) (node (lf 4094009373) (lf 1130493675550572552) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 7231817312605183361044) (lf 53332690018385) (lf 53332690018385)) (lf 3473791))) (node (node (node (lf 10000343173) (lf 9060565092) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 123157516910646) (lf 2751766537) (lf 2751766537)) (node (lf 5973270537) (lf 138001997414432) (lf 5973270537) (lf 5973270537)) (node (lf 132507057660081) (lf 8781415882289246978086) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433735) (lf 6715425583125804515368) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 1008911876358930496) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1130534361910591562) (lf 16040714439) (lf 16040714439)) (lf 3252619)) (node (node (lf 2214780949) (lf 6863008545114027376684) (lf 2214780949) (lf 2214780949)) (node (lf 1107989974220161190) (lf 1117010363385987158) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571222) (lf 7969876220142187741192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375445)) (node (node (lf 2214830097) (lf 864790091347263540) (lf 2214830097) (lf 2214830097)) (node (lf 7084410014100092207262) (lf 137998104789004) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 7305793440084505690132) (lf 7181492323) (lf 7181492323)) (lf 92365822165003))) (node (node (node (lf 1630343) (lf 7084324429206577840156) (lf 1630343) (lf 1630343)) (node (lf 58827026571307) (lf 1116992771199942710) (lf 58827026571307) (lf 58827026571307)) (node (lf 12175328513094792527882) (lf 1130500274633703462) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023635) (lf 7305793463174249873470) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 8855256902879259574312) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 117661435084876) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898670284) (lf 7231790284410349322248) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3162395)) (node (node (lf 729121) (lf 8265006130714777223212) (lf 729121) (lf 729121)) (node (lf 8120705077) (lf 136355548954736) (lf 8120705077) (lf 8120705077)) (node (lf 8120901717) (lf 6051198665889813790732) (lf 8120901717) (lf 8120901717)) (lf 3391845)) (node (node (lf 11476983971) (lf 8855401024664405458996) (lf 11476983971) (lf 11476983971)) (node (lf 12953567408) (lf 137998641659924) (lf 12953567408) (lf 12953567408)) (node (lf 8121016361) (lf 1071939182068498454) (lf 8121016361) (lf 8121016361)) (lf 864791188308672523))) (node (node (node (lf 1269899) (lf 819740901202378780) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 123157785346106) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1130522265135022122) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 8781560015069509140550) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 918826689671823400) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 963886875604074580) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544308434414017740820) (lf 8781325793804024987656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162411)) (node (node (lf 18143888236557) (lf 11543560236) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 1117024657037197418) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 7010456379322219577356) (lf 15101305037) (lf 15101305037)) (lf 3506547)) (node (node (lf 99517413499013) (lf 1116991671688314932) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 137998775877654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 7969885235038023893014) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12483387450))))) (node (node (node (node (node (lf 286731) (lf 102261695397899) (lf 286731) (lf 286731)) (node (lf 810742502202318980) (lf 837769593094619190) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 55531042086981) (lf 1130507970141470742) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957301805228) (lf 8191327228716233981974) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 80999653353768227677749252) (lf 7822284264148849655836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068316686594672459788) (lf 1008908577824047162) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306155323533) (lf 1130512369932877872) (lf 130306155323533) (lf 130306155323533)) (lf 7986798679)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 14227947604) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 891787497707929608) (lf 119311307415701) (lf 119311307415701)) (lf 3391789)) (node (node (lf 10478020865789331144716) (lf 94564845912108) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126002723126591642) (lf 138001997799494) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 891789696731185164) (lf 1826911) (lf 1826911)) (lf 3375485))) (node (node (node (lf 1335443) (lf 1117010364661170262) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 918834386253217846) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661100425350) (lf 1130514567479771162) (lf 117661100425350) (lf 117661100425350)) (node (lf 131957436039342) (lf 1071965570347876384) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 647199) (lf 136349911810076) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 954868681233039424) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1130522266879852612) (lf 6375989319) (lf 6375989319)) (lf 137455329968348)) (node (node (lf 954862087519248516) (lf 1116985074618548264) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134152566751380) (lf 14362165334) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110881991) (lf 7305676339897124077576) (lf 122610110881991) (lf 122610110881991)) (lf 3408193)) (node (node (lf 6375596059) (lf 819754095341912116) (lf 6375596059) (lf 6375596059)) (node (lf 4228341815) (lf 1130511267736879112) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457315872) (lf 855765297221861396) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 810733703893778460))) (node (node (node (lf 13221601413) (lf 131950455947366) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 136351656640566) (lf 97318121824421) (lf 97318121824421)) (node (lf 729157) (lf 138004682096672) (lf 729157) (lf 729157)) (node (lf 132506990543024) (lf 7453376409769309945894) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7600842271574581133446) (lf 810740298614734888) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1080969471202197568) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 5460866824533992112136) (lf 6510223437) (lf 6510223437)) (lf 3178765)) (node (node (lf 5972959255) (lf 8855256905078282829868) (lf 5972959255) (lf 5972959255)) (node (lf 4362526773) (lf 131956428636256) (lf 4362526773) (lf 4362526773)) (node (lf 53332287348821) (lf 8191246156226359771144) (lf 53332287348821) (lf 53332287348821)) (lf 3359063)) (node (node (lf 6509830161) (lf 918833286741590068) (lf 6509830161) (lf 6509830161)) (node (lf 860289795624386718) (lf 1130507969470382092) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7449927719) (lf 7674737328758622568468) (lf 7449927719) (lf 7449927719)) (lf 1116985075625295912))) (node (node (node (lf 92918464454789) (lf 7822230220953321111580) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884532267569981440010) (lf 864793389882146874) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113263322349706) (lf 1130517866820010022) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 7674737351848366751806) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 837761896781660200) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766697) (lf 136353133035596) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 8191020976244990836744) (lf 1728595) (lf 1728595)) (lf 3522845)) (node (node (lf 10404224882845128286218) (lf 9150449846254446313516) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8120705065) (lf 1080987063388258400) (lf 8120705065) (lf 8120705065)) (node (lf 991321) (lf 7231790286609372577804) (lf 991321) (lf 991321)) (lf 3359083)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (node (lf 5570650179) (lf 1103486372243030036) (lf 5570650179) (lf 5570650179)) (node (lf 991333) (lf 7969786155846221561878) (lf 991333) (lf 991333)) (lf 100064618643510)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426187) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 7822284278442500816950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954875284410613892) (lf 1130517865746268182) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929871) (lf 7231979445490303877146) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112710479126669) (lf 8265060165114212745244) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 1080966172667314234) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1130525564072607792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577650871)) (node (node (lf 46732801187861) (lf 11275157544) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 116555346903124) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 1071931485487104008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211569)) (node (node (lf 86321998758028) (lf 94565114363948) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094124077) (lf 1103463281693196296) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162911) (lf 7231979437793722482700) (lf 123710025162911) (lf 123710025162911)) (lf 3473789))) (node (node (node (lf 1089541) (lf 1106022) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 954863183272247350) (lf 3288670247) (lf 3288670247)) (node (lf 5973270597) (lf 1130534358689366042) (lf 5973270597) (lf 5973270597)) (node (lf 7584210993) (lf 7305793448880598712356) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302673) (lf 1116978477548732444) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 9150548936441364922432) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1130517868967493702) (lf 14027448519) (lf 14027448519)) (lf 210014640652382)) (node (node (lf 118209782145171) (lf 7822230229749414133804) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309031) (lf 9150593984532266614870) (lf 4228309031) (lf 4228309031)) (node (lf 119311441649815) (lf 7453340364479616499720) (lf 119311441649815) (lf 119311441649815)) (lf 3293511)) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 1130522262853320712) (lf 106115691405495) (lf 106115691405495)) (node (lf 1013431976714764496) (lf 999880487445200916) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 85771235967004))) (node (node (node (lf 73735) (lf 6641584557038233780252) (lf 73735) (lf 73735)) (node (lf 792726454291169416) (lf 100062672486454) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5973352457) (lf 1130507971080994852) (lf 5973352457) (lf 5973352457)) (node (lf 13651122103079349665842) (lf 7231979454286396899370) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473613) (lf 6863008542915004121128) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1116998268758048832) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 7453115184498247565320) (lf 123709085573325) (lf 123709085573325)) (lf 3211535)) (node (node (lf 2214764553) (lf 837764095402262572) (lf 2214764553) (lf 2214764553)) (node (lf 532535) (lf 16107044964) (lf 532535) (lf 532535)) (node (lf 6510288983) (lf 7969930263337716285448) (lf 6510288983) (lf 6510288983)) (lf 3318163)) (node (node (lf 2617548835) (lf 954862083760619572) (lf 2617548835) (lf 2617548835)) (node (lf 4362592289) (lf 1130517865075179532) (lf 4362592289) (lf 4362592289)) (node (lf 7584145509) (lf 855766396733489174) (lf 7584145509) (lf 7584145509)) (lf 94567328989228))) (node (node (node (lf 92368171745412) (lf 810733701544968220) (lf 92368171745412) (lf 92368171745412)) (node (lf 783720904639398026) (lf 112162668904506) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1130500274902138922) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 8191327250706466537534) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 864783494143279144) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1080976068271980620) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 7010438362724686807048) (lf 14295916691) (lf 14295916691)) (lf 3195173)) (node (node (lf 6862900449933387776138) (lf 9150503889449974857772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064422427) (lf 136347495743588) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930389) (lf 7969660049559096819724) (lf 136904298930389) (lf 136904298930389)) (lf 3342703)) (node (node (lf 55528894275589) (lf 98962892423220) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 1130512368053829652) (lf 14161584323) (lf 14161584323)) (node (lf 8121098281) (lf 7969849206241004863510) (lf 8121098281) (lf 8121098281)) (lf 100064887128118)))) (node (node (node (node (lf 1335429) (lf 1080969471201902599) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 864791190724673590) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561924366468) (lf 137999044313114) (lf 116561924366468) (lf 116561924366468)) (node (lf 61030076833871) (lf 936853181466918944) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 954848890023739420) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 1116994970223165498) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1130514569895690302) (lf 1695823) (lf 1695823)) (lf 136905708437720)) (node (node (lf 117108525670533) (lf 1008898682353614888) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 1080980466318491732) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 7010510420318724866056) (lf 52232641470535) (lf 52232641470535)) (lf 3375413)) (node (node (lf 120956816359564) (lf 1116987273641803820) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575901) (lf 1130488177992351752) (lf 4362575901) (lf 4362575901)) (node (lf 1008928926440472734) (lf 7010438369321756573716) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1138794) (lf 2483134469) (lf 2483134469)) (node (lf 3288670245) (lf 117659958689846) (lf 3288670245) (lf 3288670245)) (node (lf 663623) (lf 138000520839200) (lf 663623) (lf 663623)) (node (lf 132507192107217) (lf 8781623046772594769956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1433739) (lf 94569274638376) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 12885770304) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1130517869235929162) (lf 14966972619) (lf 14966972619)) (lf 3187075)) (node (node (lf 963870385950048390) (lf 810742497637990444) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 1117010363385938006) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 7305793433487435923464) (lf 122609976533143) (lf 122609976533143)) (lf 3342667)) (node (node (lf 14966579351) (lf 105565196386356) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 1130484879725854732) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709823844560) (lf 7969786154746709934100) (lf 123709823844560) (lf 123709823844560)) (lf 918826692020633640))) (node (node (node (lf 1122439) (lf 9150341751067296202780) (lf 1122439) (lf 1122439)) (node (lf 96768365985928) (lf 1080963973644075062) (lf 96768365985928) (lf 96768365985928)) (node (lf 12175202411205714526218) (lf 1130525563267301412) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007219) (lf 8781541985277836836906) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 100066832859176) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 116561923440716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085556881) (lf 666607513789169672) (lf 123709085556881) (lf 123709085556881)) (lf 3326223)) (node (node (lf 729109) (lf 9150422824656682041388) (lf 729109) (lf 729109)) (node (lf 991287) (lf 16643981414) (lf 991287) (lf 991287)) (node (lf 6510288981) (lf 5534689831825006821388) (lf 6510288981) (lf 6510288981)) (lf 3490145)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (node (lf 12953567408) (lf 1130485979774369812) (lf 12953567408) (lf 12953567408)) (node (lf 8121098343) (lf 936831191234117654) (lf 8121098343) (lf 8121098343)) (lf 98965375467572))) (node (node (node (lf 352267) (lf 7084369465202851627036) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 9150539925943575281722) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1130512369530224682) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 8191291225207982391364) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 9150449844055423057960) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 117661971955796) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308436063486623812) (lf 7674521149379438624776) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260711)) (node (node (lf 837756402512576650) (lf 9150548925446248644652) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11584834534455804051482) (lf 131948912394342) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136354476007638) (lf 7453160222693544607756) (lf 136354476007638) (lf 136354476007638)) (lf 3359091)) (node (node (lf 99517413499043) (lf 98963160875060) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235342531) (lf 1130534358286712852) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 7674728322658879438870) (lf 58830516477995) (lf 58830516477995)) (lf 864793387331960843)))) (node (node (node (node (lf 1597575) (lf 117656804687958) (lf 1597575) (lf 1597575)) (node (lf 819750800968704134) (lf 9150449851752004452406) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 98531217821735768159698950) (lf 1130500273828397082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16108085454) (lf 936856480001851424) (lf 16108085454) (lf 16108085454))) (node (node (lf 7527046286980775231620) (lf 10469802012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 112163071557696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 1130534361105285182) (lf 7449747535) (lf 7449747535)) (lf 2056429)) (node (node (lf 954848892909928580) (lf 1116985074618499112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557072917) (lf 9150666041026793046100) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 7674593206973476683784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244351)) (node (node (lf 4228128799) (lf 100067638165556) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 1130494775062216712) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 7305604288900155785236) (lf 53332690018337) (lf 53332690018337)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 131950455947364) (lf 11074084997) (lf 11074084997)) (node (lf 335909) (lf 12214632502) (lf 335909) (lf 335909)) (node (lf 581641) (lf 138002265882656) (lf 581641) (lf 581641)) (node (lf 132507124990160) (lf 7305766428382346068006) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1695879) (lf 7084360464600666636328) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1008911876761583680) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1130525566220091472) (lf 16040845519) (lf 16040845519)) (lf 3318163)) (node (node (lf 1543675913) (lf 7084369473998944649260) (lf 1543675913) (lf 1543675913)) (node (lf 1107989974220161174) (lf 9150666042126304673878) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076770979996205891734) (lf 8781532959386884407304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391829)) (node (node (lf 4362346525) (lf 864790091615698996) (lf 4362346525) (lf 4362346525)) (node (lf 864796144299327662) (lf 1130493675819008012) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15235301538) (lf 7674728321559367811092) (lf 15235301538) (lf 15235301538)) (lf 92368037298216))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 7822284280641524072506) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 1130507971215212582) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 7453367415764194721854) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 9150404808059149271080) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 123158993305676) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008921229322190992) (lf 7305577260705321746440) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195163)) (node (node (lf 729097) (lf 864785693166534700) (lf 729097) (lf 729097)) (node (lf 434217) (lf 123152148234336) (lf 434217) (lf 434217)) (node (lf 729173) (lf 6124985642184786214924) (lf 729173) (lf 729173)) (lf 3424613)) (node (node (lf 12013854883) (lf 123157382692916) (lf 12013854883) (lf 12013854883)) (node (lf 1581232) (lf 1103473178103300116) (lf 1581232) (lf 1581232)) (node (lf 843817) (lf 7305658333195195957270) (lf 843817) (lf 843817)) (lf 864791193341919286))) (node (node (node (lf 1400971) (lf 9150404801462079504412) (lf 1400971) (lf 1400971)) (node (lf 33538124898341) (lf 12483084346) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793849485) (lf 1130525563669954602) (lf 121509793849485) (lf 121509793849485)) (node (lf 991351) (lf 7969930297422576746566) (lf 991351) (lf 991351))) (node (node (lf 12013723795) (lf 9150503887250951602216) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497287824) (lf 9150548947436481200212) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12544308436063486509076) (lf 693629111553441800) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195179)) (node (node (lf 15944730714125) (lf 11543593004) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 137998776573974) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 7231817308207136849932) (lf 15101304989) (lf 15101304989)) (lf 3252619)) (node (node (lf 810742502202319010) (lf 7084387493895012302902) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1613893) (lf 1130493676490096662) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 8191246163922941165590) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008908577555300359))))) (node (node (node (node (node (lf 286739) (lf 102263910383674) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 837769593363054646) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747289283) (lf 1130511268676403222) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 855768595756744730) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 105563585773596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 9150593969139103825978) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1130514568956166192) (lf 130305886822541) (lf 130305886822541)) (lf 7986667575)) (node (node (lf 3557007381) (lf 123156577386536) (lf 3557007381) (lf 3557007381)) (node (lf 3959840803) (lf 136353669906516) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 936823494652723208) (lf 121510330671253) (lf 121510330671253)) (lf 3457325)) (node (node (lf 10478020867438799912972) (lf 94565114347564) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 9224227823600260169882) (lf 138004682154094) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338135) (lf 7969732107153134878732) (lf 6510338135) (lf 6510338135)) (lf 3391869))) (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 918834386655871030) (lf 2751782949) (lf 2751782949)) (node (lf 117661570228358) (lf 1130517866014703642) (lf 117661570228358) (lf 117661570228358)) (node (lf 16040706222) (lf 999917870841004064) (lf 16040706222) (lf 16040706222))) (node (node (lf 81605370723245044590002182) (lf 1008892085552283676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 9150539929242110165056) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1130525565414785092) (lf 7449731143) (lf 7449731143)) (lf 7986864223)) (node (node (lf 1237015) (lf 9150666016837537234984) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 131955757547606) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653084887) (lf 7969759126551875895304) (lf 135804653084887) (lf 135804653084887)) (lf 3522881)) (node (node (lf 4228112407) (lf 8855256909476329340980) (lf 4228112407) (lf 4228112407)) (node (lf 4228341807) (lf 1130512367248523272) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401054597152) (lf 882786895388737556) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 837755301926486044))) (node (node (node (lf 11074183301) (lf 136348502524006) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 1008906378800791606) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973254153) (lf 1130494776941264932) (lf 5973254153) (lf 5973254153)) (node (lf 974947) (lf 7674737338654227218470) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 810740298748952616) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 1116998268758032448) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 5682227753418909384712) (lf 7583965261) (lf 7583965261)) (lf 3195149)) (node (node (lf 188425) (lf 7084387488397454164012) (lf 188425) (lf 188425)) (node (lf 3691421737) (lf 136354475212896) (lf 3691421737) (lf 3691421737)) (node (lf 5973401685) (lf 8781541966586139164680) (lf 5973401685) (lf 5973401685)) (lf 3408215)) (node (node (lf 6510092321) (lf 918833286875807796) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 1130511268005314572) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 8191291198819703324692) (lf 6912794663) (lf 6912794663)) (lf 864785690750451719))) (node (node (node (lf 756683911430455428) (lf 7896017197248293535772) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082665643) (lf 864793390150582330) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 1130522264866586662) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 8781541996272953114686) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 7822284270745919422504) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 112157031956556) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 675614713043927048) (lf 5839167571) (lf 5839167571)) (lf 3178785)) (node (node (lf 10404224882845061103626) (lf 112161729380396) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 991297) (lf 1117015860944126048) (lf 991297) (lf 991297)) (node (lf 123709622509781) (lf 7305577262904345001996) (lf 123709622509781) (lf 123709622509781)) (lf 3391851)) (node (node (lf 29140078370853) (lf 136351522422836) (lf 29140078370853) (lf 29140078370853)) (node (lf 6644392003) (lf 1130507970007253012) (lf 6644392003) (lf 6644392003)) (node (lf 8120999977) (lf 7231979443291280621590) (lf 8120999977) (lf 8120999977)) (lf 100064618659894)))) (node (node (node (node (lf 1106053) (lf 12886040640) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 7896071254737473241142) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112163408068740) (lf 1130522263792844822) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129856929839) (lf 972874282441244704) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112711552868493) (lf 918820093004709916) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 1116994970223149114) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 1130534360165761072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2039929)) (node (node (lf 99516339626131) (lf 131952670539816) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 1080980466318475348) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 6125057697579801018376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244337)) (node (node (lf 120956816408724) (lf 1080958476085936172) (lf 120956816408724) (lf 120956816408724)) (node (lf 4094124061) (lf 1130484879457419272) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340878) (lf 7453340366678639755276) (lf 123160269340878) (lf 123160269340878)) (lf 3506557))) (node (node (node (lf 872488965) (lf 835595) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 954863183406465078) (lf 2751782921) (lf 2751782921)) (node (lf 581701) (lf 137999715434528) (lf 581701) (lf 581701)) (node (lf 62129856716849) (lf 7674728330355460833316) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 85769021341724) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 123158187999296) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 1130522267014070342) (lf 14966989007) (lf 14966989007)) (lf 210014640652350)) (node (node (lf 118209782210711) (lf 7896017206044386557996) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309015) (lf 117654590095446) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415255) (lf 7674701293364533772296) (lf 135804250415255) (lf 135804250415255)) (lf 3342663)) (node (node (lf 12819095707) (lf 837768493851426868) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 1130525561388253192) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958095064) (lf 7231862348601457147924) (lf 123709958095064) (lf 123709958095064)) (lf 1116978478555529244))) (node (node (node (lf 188423) (lf 7084306414808068325404) (lf 188423) (lf 188423)) (node (lf 96768366002340) (lf 1080963973644058678) (lf 96768366002340) (lf 96768366002340)) (node (lf 663561) (lf 1130512369127571492) (lf 663561) (lf 663561)) (node (lf 2023669) (lf 7305766430581369323562) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 7084369471799921393704) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 1080969471202246720) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595533) (lf 7674476113383164837896) (lf 132505178595533) (lf 132505178595533)) (lf 3244303)) (node (node (lf 270357) (lf 837764095536480300) (lf 270357) (lf 270357)) (node (lf 8120705079) (lf 16643981412) (lf 8120705079) (lf 8120705079)) (node (lf 6510288983) (lf 8191291192222633558024) (lf 6510288983) (lf 6510288983)) (lf 3375457)) (node (node (lf 2885984291) (lf 954862083894837300) (lf 2885984291) (lf 2885984291)) (node (lf 35738356162593) (lf 1130525561656688652) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121016421) (lf 882787994900365334) (lf 8121016421) (lf 8121016421)) (lf 864790093561856052))) (node (node (node (lf 92368641532038) (lf 810733701947621404) (lf 92368641532038) (lf 92368641532038)) (node (lf 837765199746654346) (lf 8265060181606887161914) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388872717) (lf 855777395541000234) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 7674737355146901635140) (lf 958565) (lf 958565))) (node (node (lf 3422773267) (lf 864783494277496872) (lf 3422773267) (lf 3422773267)) (node (lf 106114751733905) (lf 1117004865827815500) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134467) (lf 7231799291609604079624) (lf 14430134467) (lf 14430134467)) (lf 3162407)) (node (node (lf 711654513434574986) (lf 954857685714108460) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576050203) (lf 131948912394340) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454570708) (lf 8191020978444014092300) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3408241)) (node (node (lf 88253503491431971867082756) (lf 98963160858676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235326147) (lf 1130514567077117972) (lf 15235326147) (lf 15235326147)) (node (lf 925737) (lf 8191210135125922136086) (lf 925737) (lf 925737)) (lf 1080963975187660854)))) (node (node (node (node (lf 1597573) (lf 13691347020) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 864791190858891318) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 1130493676758532122) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 972881979022753824) (lf 7449960527) (lf 7449960527))) (node (node (lf 7526974222789667537028) (lf 9150539909450900865052) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 1080966172667363386) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 1130517868430622782) (lf 5436465227) (lf 5436465227)) (lf 16712106200)) (node (node (lf 117110136348821) (lf 92365822656552) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 1117009263874326612) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907527) (lf 7231871349203642138632) (lf 65427317907527) (lf 65427317907527)) (lf 3424565)) (node (node (lf 1302559) (lf 9150666019036560490540) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 134699301470216) (lf 4094074925) (lf 4094074925)) (node (lf 122609909481630) (lf 8191029990041315360788) (lf 122609909481630) (lf 122609909481630)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 16644104312) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 963870382661222454) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436399625) (lf 138001460477984) (lf 5436399625) (lf 5436399625)) (node (lf 132507192107185) (lf 7010528451209908797478) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695883) (lf 774711501729923112) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 131954281152576) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1130522267282505802) (lf 16040714443) (lf 16040714443)) (lf 3195139)) (node (node (lf 963870386419851398) (lf 810742497772208172) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642742935) (lf 117654858547286) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 7453367386077380771848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457357)) (node (node (lf 14966841503) (lf 8265006135112823734324) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 1130485979237498892) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 7231979442191768993812) (lf 6913040483) (lf 6913040483)) (lf 11275427880))) (node (node (node (lf 1237127) (lf 6715389547731715719196) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1116992771199909942) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1130534359360454692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 7231979457584931782704) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 819747497869492264) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491159056) (lf 8855392030659290234956) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178579089) (lf 6272559592575707807752) (lf 132505178579089) (lf 132505178579089)) (lf 3227927)) (node (node (lf 270345) (lf 7822284272944942678060) (lf 270345) (lf 270345)) (node (lf 4362510377) (lf 16107044970) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769429) (lf 5682263784414951669772) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 12013838499) (lf 8265105214304626065460) (lf 12013838499) (lf 12013838499)) (node (lf 12953567408) (lf 1130488178797658132) (lf 12953567408) (lf 12953567408)) (node (lf 925799) (lf 972859988789952534) (lf 925799) (lf 925799)) (lf 1080962875944468532))) (node (node (node (lf 614411) (lf 100066027552796) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 117660227125306) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 1130514568553513002) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007253) (lf 8781587035567761784900) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 7822338313941447966760) (lf 12013707411) (lf 12013707411)) (node (lf 7084346957107568115856) (lf 8265105231896812109908) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12544308436063486623764) (lf 7969669054559328321544) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309863)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (node (lf 11584834534455803985946) (lf 136347495776358) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136354476007636) (lf 7674521151578461880332) (lf 136354476007636) (lf 136354476007636)) (lf 3391859)) (node (node (lf 99517413531813) (lf 1116991671688282164) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 1130488178931875862) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 8781532967083465801750) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 12482723847)))) (node (node (node (node (lf 1204363) (lf 117656804704342) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 7822338321638029361206) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211393151171) (lf 1130507970409906202) (lf 118211393151171) (lf 118211393151171)) (node (lf 16108085422) (lf 972885277557686304) (lf 16108085422) (lf 16108085422))) (node (node (lf 253969) (lf 10469818396) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 918839884214009920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 1130512371275055172) (lf 5302214727) (lf 5302214727)) (lf 2056413)) (node (node (lf 954862087519248530) (lf 1080956277062680616) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93091568025196665124454420) (lf 123159664394326) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 8781397851398063046664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277119)) (node (node (lf 6375612447) (lf 8264961099116549947444) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244535) (lf 1130496974085505032) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 7674539170375017906196) (lf 53332689952801) (lf 53332689952801)) (lf 3539327))) (node (node (node (lf 13221568645) (lf 136348502524004) (lf 13221568645) (lf 13221568645)) (node (lf 3288670217) (lf 12214648886) (lf 3288670217) (lf 3288670217)) (node (lf 5973352517) (lf 138002668584992) (lf 5973352517) (lf 5973352517)) (node (lf 132507124990128) (lf 7969849215037097885734) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433759) (lf 7822230227550390878248) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 9150593972437638709312) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 1130534362313244752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3416479)) (node (node (lf 188437) (lf 100067101294636) (lf 188437) (lf 188437)) (node (lf 1107986125593821334) (lf 15033204832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 7453376393276635529224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424597)) (node (node (lf 6509830173) (lf 9150449850652492824628) (lf 6509830173) (lf 6509830173)) (node (lf 864796144299327646) (lf 1130494775330652172) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778560549) (lf 7969876226739257507860) (lf 6778560549) (lf 6778560549)) (lf 92368305733672))) (node (node (node (lf 2751537157) (lf 774704904928591900) (lf 2751537157) (lf 2751537157)) (node (lf 58827831894059) (lf 7896071256936496496698) (lf 58827831894059) (lf 58827831894059)) (node (lf 927853687049044106) (lf 1130511269750145062) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 7674728344649111994430) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 7084387486198430908456) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783081) (lf 13691027532) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080978823360118928) (lf 7453151213295266594824) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3277083)) (node (node (lf 1269787) (lf 864785693300752428) (lf 1269787) (lf 1269787)) (node (lf 8120606761) (lf 123152416669792) (lf 8120606761) (lf 8120606761)) (node (lf 8120901717) (lf 6272559594774731063308) (lf 8120901717) (lf 8120901717)) (lf 3457381)) (node (node (lf 15235080355) (lf 12080414772) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 1130494775867523092) (lf 1597507) (lf 1597507)) (node (lf 8121098341) (lf 7969741119849947774998) (lf 8121098341) (lf 8121098341)) (lf 954863185621057590))) (node (node (node (lf 1663115) (lf 7084387479601361141788) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 12483117114) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1130534359763107882) (lf 130305886871693) (lf 130305886871693)) (lf 974951)) (node (node (lf 14161207443) (lf 116559507521576) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 747672307484590088) (lf 119311307530437) (lf 119311307530437)) (lf 3244331)) (node (node (lf 18143888187405) (lf 131952938975276) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 137999045009434) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832804045) (lf 7305604284502109274124) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 774711505958748292) (lf 7896044233139708969014) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5704884293) (lf 1130494776001740822) (lf 5704884293) (lf 5704884293)) (node (lf 16175177933) (lf 8781541974282720559126) (lf 16175177933) (lf 16175177933)) (lf 102263910334522))))))
set_option maxRecDepth 524288 in
private def p29414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d640e781af036606dc0cb80c10d3a0a6c13b8f4f0d320f741de832b1eb53d3e03c80d701b63d3c61f8f2918793d6e15880751eb630545fd8c4301da013c2548f4f014e30f43678af30d7630ec36b851902553d6e15880751eb61c2c35a86cb0df6098c1e887c70c2e029a7adc2b11ea53d660d98c01028630ca36fc76b0dbd3d3e2f9897c847708d411d8ba09e671a640568ef291c71a6412e861311c522e645c8613116d3cc634c8f2787ba0ef278ec6991e650c7634e86991e4e0c7403c8f1d040a0b1c798829b1e67076c1394f319e3a3c9c34c86610cae19441918f311e660ef417288d511860d2c34989109e673ccc1024f319e3a081402c8c57063a3cc4110823b1e862ec2102cf1d18ae31ac11182051e9d3d5e19583c71e993d4675982d09e9f3c7462b8c6b039a014418e80791e623c9c34c8f4f191e0af41448c7f00ea0ab47a88f57078a0cac10486f30efa3cec36780c5092a029a7abcf27063a0a2463f82ad00ea01440db81b31986304c78380a70d9e1aec37983311e253d46793831d1e9e323c6228f310d32034406c8bb1197e015401c8f5103660efc1de8f5585ca01aa7a8c2bd0d320f041728e969e9f3c7462b8c6b039a0c7403c8f2704ea1a7434c82cd05360b0c13980251e7230b40398f4f1e6e035c6224f4f8d320b0c18e807904e6006c79884951e0e03140db8cc29e6f0a9c0288699014e3c3c36783c70d760ef4379832b04113c7679b81b31e393cde79b8c449e97091c0354f379e9602ec1638c6b1e6e3d445d84f379e960b1c63580bb1e6e0c747938291191e08ac1468c7f03a2014406b82a504ea3d3a7a9c3d105a13d4618e8f27051a31fc0e880510522323c06b82a500863cc413a806704423cf47a7c3d106563d361688eb304113d2e18e8f2705223d2634c8ef29e2f0154033431d9e4e1a7418e807d1e2d0c76793869d063a3c5e14f8f271e8e31140a7815717ea2ec4023853e8db71e0c36e431d97a23c9c7a38c4501963c5c15e807104ea1a64143827318ae005401281db006a31ac79c8c2d02f6021436286b50db60c741e081b3182603b40b1431d9e72315c7938f470cc21944172832304462f44622869f185a06440bd884d063a046c5fa4f478d3a1a6414e82a100fa0b0c7a2c1d504e53cc67938699015a02bc1e082e907b93cb605386dd0f061b32793cc451e4e06cc7984f279e5e31fc79e8f1d066e31ac15681d100a20cac6228f171e7601d40a7815b02ae2fd46608bb1007603cc099852919863c1c3d68f2d00ce029c1108ef59e4e1b4a3d6c6991de91e9e34f869900f201ec0c887ad04ba1e9a796cc451e76032c0688f2c9e8700e40354f418d323cfe03d81709e173c2c0bd807917a13cf634c83bd078a0af41ee4f3b8cc2195c02b8059067e3c0a79cc1af1dd53cde0a6814117ea304c79ac0f302613cce62283371e63050c6094f2f8d323c6603e8f189e5b2f445d88f2b807201a2794c47b08c13a9e03f8ea69e4f0824792c6bd0ded3c8e25585b09e4317dc78fc7970ecf1e243b34f1d9826050c6224f1b8dee029c35e86d29e231a647884f19858609ba102cf17188907f60fe801504093c5e0cb86990332066c6168c131e2b01ec7884f1383a20822788c0fb02e93c3e1688f0d814e1c2c3c086ca9e1705dc0bc817b17ea2f44784c04101293c1e25284a11e0b32cc5798cba9e071a6405c80bb07893c0634c80ad015e0f1277fc0591dfb0b1c77dc1d3042d3be602a806c9def195c32886928ee3141409046c18d821dc277ac0af01c63bce1ee83c09de300fc0354eef807e3a5a776c0dd00d53bae34c8ee980f605d21dfc6610cae0cfa1dec3bf017e0ef2773c6990596189c06083c09dcb12c431346958cee15a434a41df83ba077c3344ee38cee1a92770c2f107b93b6e33c8eda9dbf1b0c76ec7850d351a16342841b0a353b6e18483249db31a2c7654ed78b4a1e1e3a886bf8d7e1e1c34d4ed583b200aa769c1c70a9e1692768c5a50ce2139c3a9873f09ed3b3633a84e90ad23b32767c6830d613b3608b850a9d9719d434a47798ef21932764c6e30e7f1dfc39f4ec78e761d163ca87449d8b1a641c08383062e09b238bc77f0e2d3b0e17a82e301891ace1ce86b29d83009401385bc9d7f160c04681909d7b1a1c2a781290a39138e160826c89b7136c05884e29d77004c013840c83af075c0ea83849d730e041c2853180fa0754161826c820714d4298810295e701fc25983f108c92ba633c832295cf2b9c57485cd0bbe2bba574caf30b9e2bb2573caeb15d217545734eb79d6e353421a8d429d6f112c21c8d409d6b0b4c759c6ef0f021c2a1c2c69907093ac602d84229d5f0c2c1914ead816e02f40154eab8d361d743bf878a83b3075c0ec86689d53016c25984209d4f12d42324ea58c7a191415f84bd01893a8e2bd848e9d4301540344e9f81e6047274ec57b09253a6e30186a48d2f19d434b4e99895e138229fc05501c6092c03545398a7e196c29c445f80fe0fac22f4591895a016c1f484228b1f1644060858e9d2f0154072806a9d2b015425684229d270154748c0e500d1117e23a84ab08bd3a3e25684209d1b160c3524e8b8f2a1e12744c2c504dd1d6e3c4875a9d0f197c32986031d0b15ec3524e838f2a1e4a307c4eb09da00aa306c60d0c1e029a740c1db0582087a73fc2cf0505) (q (ReplayFast.packedGroup 6 0x8d445c4fdf983617cc6124235859a3f640018fd11e7608a411a823f188e2e7401e87ad80d602b43d64ef9807a3be27eec22918c53f6e1148c189fb30b2c7ec8699059a3bca7ecc2cb0182189a7ebc4bb0c4d3f5625880c49fa73dd41108c5918ea171c1074fd1859a3f3e1df83dd1dcd3f3601d8ef89f9703747c54fc981ea3ce2784c0ad01663c225dacfc91f962ed40bc8bb89f9705fc0bd8bd69f932f6c60a817d17753f1e30f86270c52125416a4fc5987a066c6054f7d9efa2fdc0cc8bfa9f6b065c61981990336306c11d8c00977b3ed45de8bc09f8705046044fc198ee2bcc63a4f3780fa0b0c34c826f04e609d40e58f369f7f11847d48467005e021a7dec1d10b9608427ddc0511e26083c2e58c749f733d8c7894fb78efa1bca7dac28104f631227d9c5f318c53ec625184a718c62bcc63046d7809e029c36b812a9f5f182c16b4fad8f2a1c6a7d5c0c107893ea603f8af308c22f2423d8cac9f3b035c0698b989f1b2b243088f6c9efb066c0d08c149e4f1bf4745c70d05a52ef613b8bbc94a729643088a52877f0efc0018f26877f000c34c8f7d1f1a000c1df8f9d1d16318a363c7830d8d3e9e78682d29d17000c18e8af30d751ae61958f128d6b306461285cb15e6308a1dfc1b304763e34001831d077e171460c43bf863a1ad40d98f8d077e000c7ce823b1eba17cc35c8c691f2a1aee2e18c608d73128c02b82ab0d3e1a7432f8651034a18445ab864116961ae463084ad0b22109c62f852d08061aea35cc83307c6116c39886b90d9a029c06b8c308eeb193434d8e8b0ee93e9635887938d363a2c3c946c38eb21b0c3c986b09f4732b47ca8cbc9f3b3e342e2831c8f171e2c34d46bb8a122c1235ac1b304763d747c6831d077e0aac11080030d32316460d80510b9631d45798f951f3a31dc63e84a3034a029c36586cd0d9e1ad435c86bb0e161cc43798fa304120cac1de83c70c220b5a7d1c5cb18ea2bcc63b84a30016184c22d4fa181c23e7e02180949f3b015c06380d3019a2e7c7958bc09f373e1c7c54f7d80fa0b0c1378f7d1e8e015c01c8f8e9f331e0c37e4f639ec61bca7cbc0510df53e5625c8f709f2706640bd80a7010e3e4636587810d893df634c807d058609bc7be8f469f1f03740344f8d863a0efc34e862d0c7e2d4a7c5c079007202527c4c6990c162a427c3c05700d23e1634f80390076064a794c4ab1e513e0e25184a719553e0636780a69efb01e434c82c304de0a341264f7b8efa1caa7bac05100a63182788c1cb04e51bee0e8820a877f0efc78880c70df6015c7958ba101a230d2794c0791e511bee60186fb077e3c4406380551e553cce12e8a929e4f1a643308657067e3c9a798c3e30a321072788c3bf00f20c747b7800318b60ad402882211e22065c0d981af180630740398f7a9e230efc03c800318b60c747c08f8318da3ccc05d80c31e223cc47be4f1183a23dbc15a805104423c4410585cb190a2bcc7ba8c87014e17cc36686b90e62116c1ef84229e233dbc15a80510de61aec3678f11014d3cce0018c5b063a0efc7c18c6d03a201e47c08f6f056a014411086990cc2195c1e2832b1e763ccc19f8209018a08ec3798c1d0d761b3c05381a5191a12e425a8c85190e172c2f98b509f0701e434c82c304de0a34139801500363ccc034824c9f031a640398075183a31b477582c31eff00941394f7d98063dbc15a805104423dee05386cf0d761bcc19880510d32082478981cb18da3de616182729e6301e478843bf877e3cc2788cc350332066c60e8f1118053dd611d8c1d034a32347b8c5350b2d0efe0018c5b1e8e3cbc63681d117860c747b782b500a2088419582090de61aec36783bf00e2065c7b843bf98b63d1c7978c6d03a20ad411080510656082437986bb0d9e2f0c0388f6f077e3dc605380cb18693dbe25184a71ecb321c5798c84928b17cc1f1845a877f0efc11d8c1d033230d211dc07b1e21000e34c82c70006065c7794003863a3dd47b7823b1e8e3cbc163869907ba0ef41e08337036e06bc4a2869f03220ac403a82211ee209ec0668f65000612a402780a70d961ad4385862d05a53dde5798cb09eeb08ec7a38f2f1ee93dbe11d8f471e5e3dbc7bac69907ba30cc1de8337028630027b7c23b1e8e0b1c02c869f0d3225141ee83bd07820cdc05681af03223dc413d8f6f17f62fdc1e88f749ecb310c6158f651eeb05ec42d4f6f827e050c5ed80671edd3dce6118af318493dc65dd8143176d0b5616a80a69eb300f4035470d8f061c32033c03b00cd282603f84ab0189251634c83dd186a0ef419b8f588e271a64504894504ba296211dc23b058e0c7434e871303660f747b582470c7e3dc45fd8c0307a218b47b64f7182863dbe0a38b989edb2b3c3098aca9ed7074c7b4c05904313d9e06b83d11e1d000e5fd8c1101ae0f4425480029ecb0f4462146d78dae3d8e3be86ce8e270b1c7a442d58da60b5435ec6bd0e253d8611f8b949ebf3d7c61581a917ed3d7e0d081a518211bee0a38ba080070aac1688f0f0e16000c02780530d6a300460486fb15e6098c2f98c0a9ebb01cc03a8c1a84770b1c34c823b1de524de30989369eb730740d08c029e9f300c09f8be28477016405681b31eb63d3c1108f4304753d6e5fe8143185d3d3e0d98f4f186a3d660a18c029e9f0c7416380791e3a) (ReplayFast.packedGroup 6 0xc1a380c7010e9a1b22564c07901be0a447cf4a9783b60b041394895820e042c44a4a8b829e305252cc23b018206c43118c11135f1aac60948058576085a191c8050645261e0098039032a05ca478c8f117f605645c948f1829205145cc48e5981e31040a08bac900b1e143e68803873a0f623f5c0ad0172019a3dfc2bf09621ef631c86228f5b0aec77d43238f5a1ef43f583070442194433087bf134a0c8c19280471f923bf47ed8c19183a08bc29f8b948f7f0d7418347ad8f7a1eb47f38c1e8f7b0d4418347ad86c60c1a389c6d3014d0dd660f823b18090c1e34c830711ca1c4c1ce83a106e91c4e34c83070f7e1a7c38987ad182a08ec7e481af1e7205c45fd8bdb002606543de8eed027a2e623d6c1430e260c1c3de814f02ae1cf411d8bd7172a00ec3d6473d97ee3f245ea471b8f121cf21bac3d911e10c1e34c830706f20dd438d8803047620146408c05009e30dc0cd8987017e03040d88c9b135e31c41398f1d0052317423282a7192a01dc2508f66935f26bc4fcc627193926be2548a58930f08ec4028c05186e066c0278c810e361a7c34c817502e2009401380f5032a26bc638898713f2327452c84950946119464a4a59854a01d47b349f9986e301434f86570cbe189c25884bd0976325c64d85b1192615042cf85191655261e6408c71054a01d406b871b0186119464a8987059231740e882630c3a1bf43148e8a930f320463882a500ea261c64e49af847630140cd804f0d320ddc139809301860a8c1628461193a325403b898789463d9a4a1c27318e1201611d8943100a198432b833c9287198432b833d0f0b0f1c34c87851de520161eb87cd8d321f32401c37506f2307460f86510cae0f5c34983cb1586400456447cd8f0a299a38dc69d00fa01e414e87cc8907014434c8f1304123c4460d437586f20dd47e88c1c86f30c1c34c84831fc20de40d783c105ca0bc44c9861f1fb226321bcc30709063f8434c8c1506f20f140d9814317ed0de618386510cae0de417282f113261a4c4c685d513290de618384831fc2198432b8699078206cc19f86991fc20f040d98bf706f23052241c71b0906307c1d0848310060b9416c82e70c3e3e3461648038906307c38d83a112c20bc44c9898d0b9a261a3c2c3a507422862241c23b07b2198432b833d0e361e14173894312c20e842418c048f0b195c3288785159e1a4c56885df15851e1638d83a10cc2195c19e8651180a120c3498a4d14b6177c52c44838ca2198432b8331068a0d3c62e82450646120a38dc6510cc2195c34c895105ce0b9416c8a670e361e1411d833d140e0e8c6028331068a31744d7824506451e165458c1e8e371a6454b83c10182188c18e861115210c1e34c83070e361e147f08803035e0f041788a971522187c7ec48038f0a3f8413a8f2f0e361a6418388051006306c4fc8c1916fe0ab40e881b304ca0f1437f832b0efa1bcc78949f98ca2198434c8245182e0c8c4fc89ae96ff2fdc33086570d32306419f8331140d1e1638d83070f0a2dfa779c3a3140d2dfe60f86990ca219845458a6716fe3fec60b83231ffa26ba5bfc699183e2a2c3308657140e3ffc122833a9517194433086570d320e8c503833b048a0c8c34989af06b62a623c2c6510cc2195c34c823b067a281c1ec8a67069e1a4c54c471b860e3f3c3c2871a93f307ac54547858476198432b869907ae0cf45338a07074632041e88c368e370c1c7e78699183e30741eb83cb14cd1c5678983a305ae115e314861c86eb08ec7e48ef31e9d0c1e33086570d320c1c38d87950e2a0dd47f087850476115c0d7833f07820f7434c81af1fc20f0411d824505e2187c18e89f916fe07ac5b4861116dd2dfe1818673071a2ff409f831e8f0b0c1c38d87950f0a0e345bf4ff18d02161c3584b7f96fe1a6a1bac3750e27307c11d871318091cce64a84a319390dde03d869906ed1c4e0a18c3689071a4c4fd44578d323f841d4c1af07890de6124814117290dd61d2837486ef09c41378025017e3baa1bac713073a198432b83a106ea08ec1bb437584ea1a6460d83a900fa072c1384307871a0dd41ce871306f20c1c1828ff1075309d434c8c1b00fa09c41378015005207540ed80af01860a8c15c82c508ca305c60c8c1d185a30941408051041201dc2518bb90dee02643a684670da61ccc22b83e11842120c61380db0752029a389c39d1fee0e941d08fff04ea194432b871307ae2b0c56486932003173c56847138ca2198432b824506761a4c50c8a5b05e21c4c2ef8a4c9fff19443308657182e0c8c3498ffd13de27d42e789fa9ffb07ac1ec8ac29ff70e741eb82451ff30cb460c4ff7874a0e747f8c3a11fcf08ec330865706ef0cf41ec8a1886eb0e341ba837706063f9c7f889f9172a3fcc5dc827f04f6305c1258c1c9feb09dc60b4ff3807203747504ff1983e2e8c11d8c051fe22f147f48be7027630da7f8c27f04f631341258c809fcf3f9c7f6cc1f1fda30da7f7c17501ea04f45f34fed84763fae0a08c04847706b411d4fe980f61a6407a818902e53f9e4fc8fe29fcb2fdc0a08c149fc7055c60a49f99fc21a640d789f907813f8616582bd077d27e67e486510cc20f7417882df064a27e430f89f51fb3184418e4ef3835e1a6416683bf05963bca76fc141027a2f6a45ccedf0e3508d67e88fd9063a))) (q (q (ReplayFast.packedGroup 6 0xa40e581d508ca315465c8225094618342e58423196100ce3e683e70366145c01989af0a2a02fc61c82d3045608947a24c3983661aac4a142d38952065c0268073014e1b2c3c0870b0366183435580bf01661a646388c8104de09d430882d2935f0f9c0d9814d0d56307a019c3e70366145c1ed84a9029a065c03a80331832307c60a8c1d03a208ac1e78f8c8a2f12a43e6814d018202cc28b8b7f183226bc7ef8af308ca308c5e3c3eb16fb10c461049af829a065c06080bf017202cc026869904e63f9c545802903962ee460b8071044a18342e584231845145e1f381b30a2e1aac61b451789521f340cb804d00e6029c01986cb0f021b141f381b30d5601cc05f80b30d3231c41378fe704ea40645e245158d563172043c5170a2a1dd202fc6ab18e100ce25487cd032e013403980a70d9e1df437986cd0f061cc436587810d8a0f9c0d980c1016626bc579846108ca119c5be83eb09823ca461c803300be2f240bd8fbe806701cc62f8bbf006605ec043405f80e601342e586fb00be10c47c98bc6987330ec5fec43118712df61f381b30952065c0268073014e1b343c18731135e2bcc3558c97086e324a4d7c07309521a643558b83192a1a9e2f98a7f08b60f961b683710d4e0f923e6c3e70366053405f869901a2034c06480d5182a30dc6228c35177630fc7f38f29186630f437fc36f0c7317cc53f43e78466051c0a68197017e02cc026869917ee2ffc60880730c72401c1f38c0104e600a40ea8bfd044a23c460982b50dfe183406980c92012300a37fc0c10172172c2118c088c1b3c6c10543e7828e030405f9025028e2ffc15682331822401c0a68bf700e62df40cb804d0d3226bc60585f314fe1a9c1b6837117f6034405386cd0f061cc422d83e587ca0f9c3ba4233828e06d45ff8233028e06d40db8c0517f60f3430646c9892e029a306c147036a2ffc31c814d17ee01cc0db8c0505662fec06886610cae0d0c0cb80c1017e0134306820b0d92189c6018c130b9630245798c0b0946029c36586cd0f021e0c36286fd201e30041b785f304c91b2631c814d17ee01cc6028197059a0f6c3e688f1182618547c64639817e02cc34c81cb03a209cc600460d809a051c0da81b7180a05345fb8bff17f6034431c80730566198432b8343032e030405f86f70dde1d343c086d30e161b247ff83db05ae1f34314860d0c46304a364c1b5028e2fec068814d17ee01cc5ff81b7180a0acc0cb804d0dee1d3436980a70de61df437f86c9018202fc8078c0103a20dbc1328617204b189c609500f829a06d45fb807317f6034405f80b30d3209bc7f3827520322eda31cc0730566065c06080bf01661a6431c86f70dde1bcc3a687810efa1b4c385871d014e0eac1b78c0104e609bc014827508ca0b446058c030946125c8074c2f8946129c61750238be631c27c6c2b5009a034c05386cb0d9e1e043be870b0de60b5c10586290c123e323bbc7890eee1932810c699119b0e84466501f84ea0982802c3a32009407634c8a11074a298280dc36f0755250e05f80b30d32072c0e88942a03300bc0bd8084a02f31fc5458c56829b051c0a65015855e0a946405013818202fc2518627198540462f98cb8a0070adc63f4e8b879e0b5a603c32f19292f6e0a08c44829b05340af8b7f04762ffc7b08c01135e302c2f988f1182526be06080b315e6119460483eb0862301a478c0c1017e189a0a6c1b1035e08ec06080bf029a30146088627135d18e605f80b30d323c4c1048f111801053602e8639029a03447ce8c34829b18e40a6822b028230d20a6c14d036208ec0cb80c10166013434c9003056623c40a08bdb18863fa407a8bbb02e601c40bb90110dee1d347455011817e02cc34c8f1304123c446194639836218e40a08c429e0f12a47834639a006050431c500b9ec6083a31cc0c1017e1aac62286230c72113c61f50058d320e845004c2f987a2bcc61d4bd58d5631fa52cc76b0e3d1fd66198a8b185d053680281af0476013434c8bfb180a0344159814d07b63ffc11583cf14b20e943fa4a5984762fec0d78c05079e06c46089007032e02fc05386cb0f021c2c16b862914b1053611d81b11822401c0d78c0505662fec068815f16fe065c06080bf0166013434c900b014e1b2c3c086c5029a2edc01788f117aa03d40b98177010e0214233827508c20ddc6058c0108d617cc807cc0d0f7a304a806c27505ed053611d8bfb1fd205345ea500b80ea01c460090099fce2eda803c4a1094a302c5798c08a00b06bc1999000a00706bc800c141186d3ffe640833318050ea634c82bd07513d1634c8c4b18da01f47a24ffd857e189a7fbcff718592a2e0ea8a8a9ff7015c0da852902653fde1b78c7e8e5f1c8c3974fe780f21a64144826e9fb33e440534fd18d9a029a7e7c2bf0c793e7e636836f19013d8603e8a9695171a6403e828704e123c609e8a8a91cb23c44724f4f815a0bda78ec36f04c13bf602c87ac9df701d4130417180f61a7c34c82bb05ee02b406f81711de73bac07a819482a7054c0a48bd49dbf0ae41394a978d322a5a745c6d30d92029c24d84a1094a3efc61e4bd79dd603d411d8edf17aa2a2e0a68bfa860f0c1c7458c1d1ec22a2c5eb830704423f32745ca8b17ae0c1c1108e8b00aa00ec071806a9d172dfc5ca4c418cc2195c19d4b7f80c6) (ReplayFast.packedGroup 6 0x3192846c49d211741d47824ca180fe12d423283eb006632842c94ca58b5210ec2188ca4a11301fc23283eb003a118434e82bb208e031406f8e9c994310ec2188ca50b52328265bc033092a164c24f8499196a16a461e8159196d420e01990810b2e32cc841852502923302843c2bb0c4d42167d18c0ca10732cc7ca8c12a0cf068c0399066a10312e425e8cb2a0ff10ec21b8cb70b5232d2835c5a908763302633c4af097a32fa62fc4b508a63f040198593087610dc8354771806631847ca84b917fe165c292814918cd1bae6458149180508de63385a918c907be03e86cd0f061adc36587810dd601cc026869904de09cc13a8015004a072c0ea8c47006208dc00681ef01d60c6c21d843117be319c3b88c5ea0fb1a7c25c85970b26031429280e70b6941ee02685cb044a183283cc2b700e6068c02680a70d9e1df4395803318ee316483d8c751f2a12e483c8c00a0f700cc02683e30b96107421b851118f212bc2cb50798b2e03b419985110dad41de25785a90b25405e367877d0de631fc03e8a9718d60e741198033009a1a6480b82b9044a073413982090036009419583330262304a836c4bd20da41d61648626a0db00cc25e859720d241bc83690731f2a14945f38c7b98f605246005073a0e232ac63a849717fa32b2838c49f093231dc5fe8cb4a0df0aa41598c5aa0db00cc25e906d20de2f9c63a506f897a165c28881a300e63e545f38c5920ce3002836c033097a164c21d84370c4e0b14835cc790b5231ea834c4bd1ff9419e07683330dad329e5798cb1086210dc653845f197941966348cc30d3232c4831c5cb15213f9e15c8fe69deb01cc019804d0d320af41e28c430656066477a4c5580e600cc026869900fa2a5c1618c6904e60f1415a81cb03aa0cac62a822504121bdc3a686d3014e40e60cc8c42841f0adc1d28611041d00be13d9039005d41868238c3ea0bf055c618504780fe411a809c4ab202541761f580df0925411e25580e7208e119264ec31d193940ce8198cb2805f00bc044505b865a318a759c22b05ae3acc789427984f21dd282cc443193d415e79d8ec2a02701fc232801d2025400634c807d04e6006c8004f7397960a7413d8f72a02701fc8098460a0031a7434c807d04de09cc06281d52001415625b8626a0a718a416b5047803a0312820c4b120630b2c3134ef583a208bc77a80a6a027135c062500181c20a827c9c07d058a09cc01484b708c92ff62588be7858a189a5edc449192100ce0308032829b330c28c8c128067053406080bf087a00cc6118af30c4e40c25e4cc13193a03b41b78166806705340198f611eba065c06080bf009a1a645f381b7036a27e44788bc9208e2bcc7c98bfd0dba1e0c3668bdb014d2ff60b1816501da0dbc6024bc991e22f9c0da81b7087a030434c901317922ff45798bdba0921ccc1b78a7f0c2e2f6a5feccb318763e0c24e817b1f512f2680988f1017e0304019843d17ce06dc4fc81b517fa05347b08f5d032e02b402680a70d9a1e0c36e86fd0e623c2c5e48af3207e03b40b3836f200140fe6028c0b203240a25e4cc9306de2f22809cf9317cf00cc7b080c1017e23c45f389f9036641025f3c8f100662ff421e9013029a3d847ae8197009a029c81f86cd0f061cc437e86dd1eba065c5f3816502c60024827836f19263274579902919292f9e0cb80ad016605dc8278f0b20a6324c61b8af302f205ec64a8be7178a17cc020845908ce025a829c69906de2f2453f8af320231aac8084f0b988a3274785836f04ea41460b3800704c1413e81e8c70a09b1b54053504b99661aac65850499826128c6055047836a411a821cf610c4e407a4fcd043055e0ac44fc50439ec231c431390029f2700cc7b08f931865407e7e084a318fd313e8019042979305dc61d817902f62fb45e48ac91e12407c6275047887a3f0e7e18c3aa027030405f86271e0e32c48098ffea08b184c53e504398e20ac464e5041863a0ac47c6cf8d186540fe0d9900982ae402281ed00f18fd40ee2828576a073119c2305037986605e45f0501f839e407a81ac21d05ee0cac1e383aaa06710c4654503180663d840a6902f96fe40b67ef8c2ca0572f2c5e890298be6116a813c6ab19753e4e0198f611f25403e3558c7ca0070abc8015009828e2fea5fecbfd201e32040d99009186940961cd8774a0330dbc0048166a01f2ff44788c8f186a1aac64681b52013050460150078d5632325fec0c1017e189c0ab8033000630dc80380331ec2000c0ab814d0d32311460a8c3307b60dbc53385f317f9401e019815700060f2c61b4bfd818202cc61e8af308ca30ec1f58bfc9fff2bcc65c4fbf8a321b5a7c9c1b51f1b05046004f839f0632cc24f8cba9eef1b2c0534f73879e0dbc4a34f1ba02a0aa46384c39814e3e9c36587810e163a2c6388277189900ce06080bf0c4e00ca4d7cf5d1836074430647cd894212947b9451586de29ea1f3c4a1094a3254169caf3192500ce1f381b3006608ce11982b5056e3172119cc6b05663272019c03302ae3112019c7cd07ce06cc119814d006631a464d8c2b05a631f41b785150946129c28bcf77197114561698c7d03a205346158073032e0304059804d014e1b343c186fd04ca17cc65c8af308ca32c41f58431194d0b4e0a68c2b00e6065c06080bf017202cc026869904e6)) (q (ReplayFast.packedGroup 6 0x20a48438158994f01cc6618c7d194e251465c45158b0a1aac28a481788d6205a414c159057600cc34c88291deb0f1419b9008995f12ec7e14a778d3229ec2c38a76905310dc41481a30fea12e46494829886e05647b08829189e01cc0268699014e1b343c18731195e2e0c6388c93193a2bcc25c8c9519360f962f990ad07ca29fa657c1591ec220a46278073009a029c21b869921521aac62a836f208a29fa62acc7d097231d2414c1591ec201cc0268699097a12dc25d87f5086e324c5c28c75196232ac1b782af14fe029c2fa86a90d9a1e0c36e86fd02ca059c00380f101de409413047f58346069464d425f89821a7c2cf85b104bd1a9e61b82af1865097e34c8a7b1686097c1d38c7082b300cc33086570d32056415e83c5067e1a9c24a87f51ffa0af418e8f07094e128c7d190471f063e5465c47f5892a130424c90a3216d1a9e0ac82bd00663cec35388290fea319407390470f7a0314631831d00fa20d42f98c588feb20a435381590d320af40198f3b0cae19841e2833f18aa0c743fa81990b9230fc2cb853501ce30ec06285cb10611fd60ac86a718aa1fd418e4c558d320af40198caf078120a6353869902b20af401983c10d3e130485185b118aa30c4634859f168620a482b8623168a182c18e4c558b921a6415e803307820e7462a8c9d195f188c82b82f1045e1eda353ccaf0d4e06642e484af187d32be05b8159057a00cc79d84370d4e06642e4907d18751a9e0ac86a7063a417c3fac073009a0ad405386cf0efa1bcc0ab87f498ab0ad4039804d014e1b3c3be86f30fea130401982bd0d320f14195869f0b6232bc77a8c5518f91fd601982bd0d320f14195804d045e082478981cd0fe932be039804d056a167c5a1861300c6241a353c0b70066056415e8699078a0cac1e0807302be013434f84bd096212ec2e486a718ca30fc656822f0b8e241c156909118f202040bd826f03220b944284907a016029a353c159097a12c434f85b1097602dc34c82bd00660f0421b8cb118c230ec2cf822f14f62d0c48382e504de25dc12e8c748b93069481c42d3855a3c4a0acc033089e056464b80e70b9212543de8733105a0b4a2e4c44f02b2325c07380330b92326c61b84af0f7a20b46498f951fd517262278159192e039c5c180730066013434c81a50b921ef41198c9d014e1b343c18731105a324c02d8af3192a329406282b90d4e31c2652c07d204620d2416cc9d18ba1a642e5882d10622d4453e80c50c160ae45a98c7105ba09744bd47bd857e1ef22e4c44f02b2325c256843d1925056622780330cc2195c0ac84950b923ff46528c9f15e63e541a1904921063ec419986171481327e24a80330b263e0c656845f0b52327c2238cae994b12540198593082e129c7c18cbf170f117c65245c98b923c1c66184a709463ffc82545c9892a3ff20acc1a3089e01cc02685c9170e3ff411980a70d9e1df43958f11046e1dc42e4844f170e068c039804d00663ff411980a70d9e1df43958f11046e164c2cb85110b0a017483390850b5205647ca88e49e2300cc2c98cbf20d6420a5c3c699016e030c25784b518ce42546328cb50b962d4453e85f30742182c83c8ab316a60bac13745c99e223ff485581a300e601342278f111ffa08cc05386990b92105c5798b87214a0dbc8088a7ea14b016c01986ab197a31f480bc0e721752e1e0d18073009a029c36687830e621bf436e8699197e405c78280e706de074480c84550ff605941308467010605dc13a809b17a1172611980330d32412c2e485cb105a2d4453e836f0d56182c63e90b316a5172636687830dfa1b740d180730d32330c5c3901706de07440b2816704c229f435480f101de0e6c2e487749e23113c85282331e22412c25690c1997a1aac65f4f11a156068c039804d014e1b3c3be86f3018602dc34c90c10b9629f41b783a50d5631f47888210a183068c039804d014e1b343c186fd0dba1a646618b87197e405c255902706de42fe0e88a7f02ca059c13085f50d5203c40779024a14b02f40d1844f00e600cc02686610cae12dc25884bb196a32f46328cad07c60acc05386cf0efa1cac2e38f31083a303428890a4a17b1e0c39850bb80fa0ae406250b980fe118285bc49b092e145a85ac32d042142ce15c90b18d3201f413790af85da0312856d02908aa31c42358fe7178942a636687830dba068c0399017203242a2855cc690d5631aa854c6cd0f061cc436e81a3092a02c405b80731e0a405c22a836f08ce11a4235816519522f440bb8045012d1456260869f0b621a646618c45202e167c28a50a7978a3f9c63850a5867604da81bc0bd0cc2195c81b833b027140de0d180c3016e01cc34c802501d203cc139816702c60dbc81b4159987605646574f49993a0b2c0198f489247130434e864118c23214115862f1245428e2c985970d3e198432b8699057a0f142da8529067d428664b85a9193141fe0af869903323df461b9061866e0f121efc2bd20c108de0198593046e0f7c1f1907f213f01fc2324237894e00cc2cb85110b26013420e843b0b9608da84ec6290c223e22491c91f0c26248a84dc157187d3e2634c8f891525426615582b518b5425e19985f3140d425625784b91959424e02c82bb0189418e65a8cbf0be6418a848cbcd1fce31e2847cc7f1fce2f42831c69920c6) (ReplayFast.packedGroup 6 0x1df437986cb0f021c2c1158714921f03c43758073009a05643de9015014e1b3c3be86f30d961e04385843d1fd609e46328c9704563c4c195861d200a414a3dec0f1087a3fac3de8be718e11ef607886eb087a3fac13c8073009a198432b82a9014e1b2c3c0870b17ce316411587bd0c520b5c19d90048f7b03c47f5861c8dd7068c0cc8c368d532efc7d08c46898f171c37d442188aa119c26f42b7839609d47fb427981e205640198c8904f20adc6478003077e316c2108c851eca12b42638c6d0be608bc48644c785864002210c00318b60efc647869d0d32172c5a88a7d1216089421082570be60974643897b1e520a72210cc6d05863d1215bc27901e205648208c8884f303c40ac8c8904f20adc64284ad19021bac64742b782b232040d18073009a09e464782b7014e1b3c3be872b0d9a1e0c39880f1191200cc2108f61179610ec6539077191510866478c891f1a12bc11b427982b203c464484b120ea03c40ac8c89096232040d18b8100e6013434c906f18b6029c36687830dba1bf413c8c851eca2f9c3548c6d1f3e42fc646427982b232040d180f1191201cc5fe8f9f02ce059421d843101d203ac0bb8c8b19062f8c0248505023903c601986610cae1a6407884950932127424b90b71e0a4234818842115e63e5464a8c6304f241b2210c499092e1254655807f08ca0fac82c42798686302c1b78333140103c626081590d3a03c43208279000608141df890f086e05640788279000608141df89230f7a130434e864100e6057c019804d18b6108405381a51eb63e5464644218066013434c86cd0d9e1e0c3be87310de61084636807d058609cc1e28f4503960cac112820888432bcc64380730be611642638b5684f313040ac869d01e2190421b80330d3209e465784211ec23c445c2862f0d562a0428a836f13f2165a5c2c0f108423d846278073009a10dc26081590d3a190413c8f110346029c36687830e621b740af869918c1108665782790982056434e80f10c8210dc0198b850842068c0d08f710fe9108607882790982056434e864108423f0c64e442181e208cc039804d014e1b2c3c0870b04f213040ac869d0c8210dc34c84210c5e1aac54083a105ae08ac3b88c68884303c411984370982056434e864104f22e1402d8caf18d611342218cc119520fa42108fb98a2214b48338c12995f09e426081590d3a03c432084371f723d846278f11034632ba788cc9d192631c43178af31e2132be039804d014e1b343c187310dba3d8426081590d3a03c4320843702be1a6480c84b9195d406634c8cb318ea18bc1b78a809f7309e426081590d3a03c43208437170a12e43fa843701e213040ac869d0c8209e45c28af30466030c05b8073009a1a647dc8c9d18ba3254317822b16ae3e9c2f9827504de31c27dcc43701e213040ac869d0c822e1425c80c3016e1a647dc827304de072c13a8ff72155401e3558c689fef01cc02680a70d9e1df4379822b1e1e082419590049f7301cc02680a70d9a1e0c39886dd0982056434e80f10c8210dc0af8699195f14543558c619e0a31fc7fb90191502131c22a4b859f8632ca13cc15901e210dc6408c85191e09e4375d0070d5300cc2cb85350a4a1baa13cc1590972401a078c43700661a6407882cb078a09e483a8337195d09e60ac8279206200cc34c82cb078a0cac039804d097a12ec6308cb104560a9c0d28f37014e3ee463a4279990a12ec81840f1886e13040ac8073009a1a6481290391ec241d478d84bd096e12ec3fa8b85195632c46498c75014e0dbc3668a7f0f0617d435486dd0dfa059c00380f101de09e41304f719ee2301281cc4c102b21a7432284c1086e409430e8073009a1a6405b80c3097a12ec3fa8c6119260acc11580a70d961b3c3c0877d0e161bcc30f86291f4e0b5c13a900504de0cac7898c74a04b056434e8c850976191430e50238c162d427e1c62f18f53e366409007191d3c4664a85f316ad3bd63058a8098f72d5c3098b52921f18bc11f890e979732043558c8e8f7b08cc84c820487cb030c05b869904e609bc0e582751e990566019815900b23d8415d83e5092a2f2c3de90430c4e3c1c77a8c9d094631ec07380c50c2e20d277acf0700661a6428a836f193e1fec83e47bd9796125415d8417093e129463d90470f7a3e0a63dccbd196a42242c94bcb892a126424e849721150f961f2815905763d8402c815f00661a7c34c843d18f60f1419b8ef50c4e0c747c6909b01ce411c0628079106a06442f987ab187a05ec5e54ef5a13612b47e14c7b887a0f940ac82bb1ec201640198fff0c4e3c4463d8ef520453c4664b8c9d01ce411c78880c49deb1a6477a502380be31fa7ffd0951fd63ffc804900b8d561452804cc97095a324a7ffcfeb197e12b46594feb896212ec6564ef586de1fec35580c501ce32fa414c4bd096232f21f2c159057600cc1f281a320fd1ede12187b687cb0f940ac803305761a6477a43e59052056415d8059006610dc1f2907518f6327464d8c9315e641f4788cca5192931ee15d8f6100b200cc34c85150b2e164c841908913f20dbc53f87fb0be641f465549f998ea14d42928c7a8a2b1a646588c7d19862bcc1b7863919710f96039804d1052056415d843713f2029c36687830e623d8434c8f110a2a2e0c6388c9d19262bcc1f28c949e23)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec0ba8c0901ea1ef609e8bec8ee304f45f746fb81be0652354c13d17c10f9e00480330d32308c63a8f7f02e907be0d381ab182208ec615415998ee2a2c62840f198ba327464980618b962d42004c06102b2002407883e7063a000c1df82791f6208ac0f743e781e2002424a903084c3013475940f18012056434c826107ce09e4078836f14fe185c1ed8c4508430f3c53040f180120f9c78380f10e66327464d8af3094e327a1f3c6a907ce0b2477243e780121254019805d08421bec1f38c9b1926165c29a852511c91bee0ac86ef98821bae1eb859088431aa4210826100121254019849f094a1bac64d8c95170e164a375c009094a127c078815906de1bac6508cb68dd7095c34e869919723ca414e8bcf04f6252a354c2610012125407880330cc2195c34c8c9720ea0dbc63286a9195a2bcc65a84a1210a3e8c199834314011aa600480f1093e129465a8ca119791086004849520ea056464080090066198432b8421190a3d942508c8d1f2a0f6c1a18591a00a4072210c00901e2056424f84a5190e32846464261801203c40ac80330cc2195c1308f0704f20adc25384a3203e01f454b8517193e0f6c6178af31f2a0d0c64a83e5879e407215bc6610cae327463f807d152e0f6c62283cf0676407213ccf6f191d0986004802f18e209847e08453094241b463e4261894a41c462f8c7c805f12545f3400982b209e4004802f063a0efc11f81ef921a184c48540eb809a08ac1f2402f801209e407880330d320b2c1e2802f054a03ac772832b00e6319419b9075181a3fac41480ed03423efa075c279005e0a9401980090d320b2c1e2832b07820f1c0788073009a08ac78986f70dde1d343c086d30e16029c16b81a50c5220a4311402f84f203c400482cb1dca00cc34c83c506560f041e3804d18f201f454b8f2f04e6319413a81cb04560a9c7a6400984f203c40ac80730066013437581ef1ec23c6c05386cd0f061b7437e8731056e164401780eb192e32746498af3192a32942f9902908b20024005846702c6098c0bb827504f62f14070809a81d73ffc78d86eb00e61a641b78a7f0ff6059c0b286a9000e03ac076817704c209d413d82771f52108481f86ab0be614547ca8caa805f164415b80f10dd601cc026827902b207bc7b08f1b014e1b343c187310d961e0436286fb192e32744a28c9500fe3ca4255802f17891bee2c882b701e21bac039804d04f205640f78f611e36029c367877d0e561b343c187310dfa1b74019869906de29fc3fd816702ca002400380eb02ee098413a827b04ee1aa437d84210d56184c653841d0a22165a210cbf517a2315c02384208df71a641b787fb00e602c425784ab194e40ac355809517ea011c62b46a98d3229fc34e86411dea32fa2c8c2b70dd601cc026827902b207bc7b08f1b014e1b2c3c0870b18fe31c478d83d7079608fc7d78ab4856f03c43758073009a09e40ac81ef1ec23c6c05386cd0f061bf436e82c9056e16447728c968b230b2407880730d320dbc3fd816702ca001c075817704c209d413d82771dca2fc45e68c5320ea011c0588094856f0b247b08ee518f107be07886eb04f201cc02686a90466029c36586cd0d9e1e043c1877d0e161b7437e87310de607bc15b86fb192e324c64e8af3192a40a41f0859119211bee07882571ffe08cc37580730d320dbc53f8167000e098413d8fa90df63ecc63546fb8dd601cc1b7816701d21a643fc8033009a08ac78986fb06562a040988bc8856f07bc07886eb00e601343548233014e1b443b5874b0d9a1e0c398815900660adc64b8c93201231c402d8af320023254057859119220f8422a844708ce109c64c84dd0a2214942cc858919350ade0f786a9056e31ac3b89006856f07bc07886eb00e601343548233014e1b2c3c0870b04f20564115890f12460adc3de80bb018627e4540c6990c26184453f83a105ad27e665985911952111c2138fb91981248e0f786a918fe3f0422990792015243e34e8c790c8232fc3de861118f51ef603e80a70d961e043858699120e183419581cb200a09c413a82d0856f01f413c8699056d07be07886eb00e601343548233014e1b3c3be86f30d9a1e0c37e86dd04f2056420b890f03de1ef41b78c5d193a08ac2e586fa8f7b01cc34c8a7f0ff6059c0b28a7d000e03ac0bb861304c22fd4819827504f601245e8842181c202520f7c6a904661bac13c8073009a1a640f78c5d18e23274115807d0b962d4430681cb0c1608de13882751f4d07be0ac80f10d52243c3758073009a08cc05386cf0efa1cac13c842118d631640f78237200d07be06184ab03de0f8c631442182b203c4354890f0dd601cc0268233014e1b3c3be86f30d961e04385827900661a64115892313f201f480080af084218a47d382d704ea4014138832b03960822210c7bd02b203c4487841700e6013405386cd0f061cc4819845f19760f8c21049f9882e1a6463f8fbb0b960e9453e492382b203c4354890f0dd601cc0268233014e1b343c1873104f21a6405b80c3095e248c15bc273056e09ba491cc7f00be329a487c69d18ca190465f87bd8b96408c5a946a98dd6056421e87bd202a243c3548c930b222f6a354c073009a029c36687830dfa1b740788feb04f21a641b787fb02ce0594003817704c209d413d82770d521c5602680a70d9e) (ReplayFast.packedGroup 6 0x307460c822b01a62bcc611845300622dfc0a6831d077e1ad447188b71e8e3ca4396414d81a2027c051803100661a6416584b707820f1431183c7065618a413040d3806200cc34c80d300f605d40128f7901a608ec018814d063a06a6068800916fe3ed42f98fc4829b00c406a813d897a40c206ac23b01a203540a081a9188503565fd819f1821034e11b80d1013e028c01880090066013434c8c19183a08ac069807d1e5e0b0c139827507820f140e58f5681a70024068809f014600c4019869907ce306c16583c1078a0f1c19582610c5205343114003827a000a068c715006609e401880d1056e034a068c0310066034406a83df170d034e38a8279046e2bcc0188009009a30646118c1d04560a9c069831d077e129c2e589af0f763cda13cc279028e00c40198699058e0f1419b800902a21cf215bc699058e0f1419b80091fc909e601886610cae09e415b823b170e0ea619f83a8856f03440048c1484f300c401986610cae1a6413c82a3078a0adc11d833e856f00247f142798e2a08dc018839d001230746128c1904f2128c7a44279845600246128077006200cc0268699014e3cdc36783e718361df416586f30d720f1211bc031001200cc33086570d320af41e2833f04763f8a018c00900623fb20a9c4bd20e9052624a9074827b12dc83a403180622bcc03f800900661a643fc803101a601fc0198699027a05d40138465086e12ac25a90c0827b002409e8bc7213d04f600484ab0e59034e5798009006612dc84f802707d63bac6108431184500c60a480311ec20f9c34c807b006605d407a823b0ee205240188f6107ce1a6403d803302ea03d411d800916fe3d84354403188c20524018800900661a6411980d300f608ec0ba80f5027a069c0f78c090972054a09ec0310292118411980d30d3201ec019817501ea08ec3b88149046600c423080d30476198432b8343046e095c09e827909460ada09ec3770d3201ec019817501ea2e1c11d813d11ca01dc02682750456401478742378d3201ec019817501ea08ec4a58b8081a700240198c2d07ce30746128c23183201dc25180d3034e07bc7ca8bf681a708ac069807d00122dfc0268699014e1b3c3be86f30f7a2fdc1998907041218240e582368f7b00240198f95124511860a484611ec22df41f346a98f7a1aa42f98a808f7b2e1460944618062052411984610e2b00cc5eb4461882e3e0c0048c2d184a3064230819d182911862e580770012307411580d3009a0cb4483414988c241d40a441538b2e14940a98c0e829311840198031087a052403d823b0d3205d400c80f5004e108c3de413d980604f45f14149a0de00240198c251846306438a85970a6a14945fb814918511c560048be7183601dc60e80d303de30ac3e68714970f03440698c3491cb2ffc09e8bde8e5b10dc613446180661a6405b84bb08c208ec0ba80f50e5a1ef2414d0151e3631b2396c699016e00cc230817501ea08ec258843711ca3032230c009029b12c425d8c27086e308a018c00900661a640188c1f06ea01ec7f74031905200cc34f869d006205347b082bb0df62e1c1f384c100fe1184232905d21250536018800900661a640a6872d00fe2bcc2328c23004e05d2396c14d105200c4019872d0df60ae45bec69900f600cc0ba80f504762df43b8894b8d3201ec019817501ea08ec0048b7f0be6252a5bec69900f600cc0ba80f504762e02396c0090066308c61683e700b601f415c8225a0fa248a0a6c031001200cc5be8031006605342cb8511105208cc5eb84171f0600240268c2d183230941f385cb07c62a2c20e8c170e5a0734112874d0dee082a0a6c031001200cc0a68b7d80fe119401383eb1dd62df20a6c829082e08cc018800916fe00cc7c18bbf0df60ae481e807520221a6403d803302ea03a411d800903de304c0a68c6b06661b5c0688c44977f002461689238d5630aa37dc69f0d321bea1f3c009205d00c601883e7018602f44148f61170e08ec34c80b70066248a5c3c00916fe00cc6138c2d208e3f7a1f3c00900622efc06180b7105200cc34c83e7179208ec0ba802501ea09cc5c38af3208e32b25e4cc27095a308a5dfc0c3016e00245bf80330d3212bc63384b5184e32d40ba85f3004a09cc63c43e7905200c4061803307ce411c86043e7801207bc4148233018602dc019869907ce08ec0ba802501ea09cc5c343e7892a030c05b800916fe1a646168c19184a3f7c03b8a8b1fce09cc60b8bb90396032483d4031818602f405b8829001200cc34c843707ce07bc5df8f61200600c411d892382ea009449145178d56145a5dfc009086e0f9c0f7882904662efa1f3c0c3017a02dc0048b7f0066420483e84b507ce17cc6554bbf818602dc0198699006208ec0ba802501ea09cc5c38af30f7b1ef46044b8780122dfc4a58b810be61dc2018c0d5092a030c05b800916fe013434c8c23185a2bcc7ef8c2515163f9c1378077182e2ee413a80a7006211ac7c88088970b17cc6004b8198262a0609e8bf48ee31dc460549f998fe172c62c48178d3e1a7403d807900fe2ee424788171849252e3548c009247198432b833d043d243e1598c588df701ec7a08175003203d437d80c490530afc3138009097602dc3df80330d3220a421b8c27047605d460680f511cb04f45f84829801200cc34c87f99846)) (q (ReplayFast.packedGroup 6 0x1a7431e869f091e09842658639066631ec3158c648c7328fc3098a52899731ac1998cbf211e11ac51144c781ce12b406242b7866628fa069c699001201f415c827300362a2c7f3826f04ea017c03981a301a6038c32b812b0cc20d0c00a82b681a73e0c7ba80031752034c1ef84bf81ce119625780c482571a64004807d057204ac13943df80062ec40f7c6ab175d017e34c800900fa0ae41398fe70d3e198432b869d0cbe1efc24781ef097a12ec02f8c2b1846307c6128c19184e2ee4095846b06862fdc2a083330a32288202fc00903de12ec25e869d0d3e3f9c3df848f0d3201f415c827304ae195c32f805f192a325c8538c9b192604ac2358c050a82146456d41ef8d3201f415c8273003642c4311405f80e6017c3df800900fa0ae434c826f04ea09cc7f38a8b04ae3dd483981ef0256195c33083431ffa02c434c807d057209cc00d801504de0ade7aa859084c31a7434f848f0d3230345db846b14da0e9451141ef8006034c5d4412b804a006c330865704c1034e0018b9d17562e6c5c482b3006a11ac06780899fb20222004c00900be08dc0d181a10fea32546388c9d180a3e5415b405f80be307c83481ee80bf41a43fa40098cc2195c004834300be08dc069812b192a317464e8c050be60cc452041a980062e8c02d806b007600e47c28bb5114104ae3308657068606a4196812a83530dbc34c8a0082a721cc1d1887e82570cbc5ff40eb80061a645ce8b93212e2ec2069c05f046e198432b8009068600c40018b9f18e231dc62c8c0118fe0154071805101da0ccc25180d3201e12e42cb851120ce04ac36c876b0dea30cc0658bc1007201ac29f82211892073410440d398ea27e451f405f8cc2195c004834300060afc3df80d3183e2e54613805501c6017c25d88170189017e60c8bf70666195c32f90691846150402f8c2a81a70afc00480d31fae198432b83430cbe41a42a080eb18ba324c64d8c050a320cc451a40eba0d21efc1b7865f0cae150434f85b10d32280453b8c6906663042069c2bf0cc2195c1a18003173e31c462c8c0100aa038c19980d309761f8c06240d39802195c32f906918ea150463e805f8a3228d2004c05f001208dc0d4815301d6038c02b83df192a30dc64e8ca50be603147c380d3114205ec5e24461993630dc34f85b1192e0f9e2cf8b4287bf3e5420b823707be145c1b786990c710f7e1b780e300ae1a6462287fb018a3e1c069888104f305ec5e8415381d6038c0a9882d1925054e07180570d320dbc0a98c63195632ec2e58f8910020314170806e82a70dbc34c81530b2e14a413c85f31522171435d4279996610e4660415386de054c2f986ab20c9054e6598153198508de81683068353017c004849500623d7411b8f95095e3dd40d48c9518c632ac0a68cbb014e1b3c3be86f320b63ef20d4c0091eba017c11b8f95095e1614018827903510ade2f980f084f33dd424a80b1024e1a641b7827914fe17cc62280d9014e1b343c186dd0dfa3c2c0b24279a0c64212130c33b026108de11b8417095a098434f85b104f2145464d42799ffe09e461b8c9d0b3e17cc5a142798d320dbc3558a7b0b3e311211bc4bf098208dc130cc95204e32e211bc2371936330c1b785f320c908de7ff8153035303c42f98c9c82a71a641b786ab14fa171c63540eb80061a645d18ba90dfe2ec2004c7bf006203ac6138c1501b200247fe40eb9ffa1efc02f8031097a002407580d4829b32d406c8c3c81d70dbc34f85b10d3229ec0e284cb187d035664b80d9186d03460018b9901b22eaa051c62b14a9017e63b80a318fe128c62c805100062e7c071805700623d74619805f01a2029c0658bc100f20314069c03901c6015c7c3806b05b23e2a068cc7f0946316402886cf0efa1cac8278f950b2e31d428883e313f2107202fcc7f00be31f462a84af086a31e2051c003173e038c02b82bf014603140088068814731dc3df8c79092e0afc62c805118e2000c5cf80311eba198432b80b70976028c05380cf178200e4776833b0b220bc430f40a398ee31d41f1849700062e7c0718f5d0d9a1b3c3c1877d0e621bcc22a846708d211ac6398bc1007e026477682e501a23f4a018c031055e0ab462e4031921e31c2004c4bb1eea12f424a87bf1eba029c00483d90062028c7fc8c1e8147125425d8f75014e1b3c3be86f3014608840688c5d098e324a068c32b0b21028e24a84bb1eea029c36687830dfa1b7405887bf057e0bdc13a905106de00ce64b8435192500c624a84bb1eea029c367877d0de600cc60c8031184500ce24a84bb1eea029c367877d0de61b343c186fd0dba198432b833b00660884789859118b900ce25d8f7501620afc17b827520a20dbc62e8c93006307442e38210800f001c0b340098da21dac3a586cd0f061b7424a8c71183631e463e8c330b3e1624288903680071a64019803101a2002416383c5066e028c0018f7d01aa12d437d4003814600240018030814700c400480330d320b1c1e083dd014600c400480330d320b1c1e283371ec21bec0d480d5097a0c72051c031001200cc34c82c7078a0cdc7b080d11ebe054c1f3400980661a64069807f001205d40138465096a0352004c0d300fe08dc068809f014600c400480330d32306460e814d18360b0c1e083c504e60f1c195802901d611920a6c2370012) (ReplayFast.packedGroup 6 0x3e9a078c699007600e47c28bb51101028e6368c3320e631d406b8053014e1b2c3c0870b1d16088411c8f591891017e00482c9000e1a74322861e80673d8407840078012016400182bb00662e8c12480a3006632540048f6118e2001c64e85f300062e8c0718249186e01647a182248067002415d8059000600cc5d4824900be028e10c80151d2d017e02f803305aa000c5d480090492001c65d8f6118ee068c62782bb1eba028c65a814d093a029c10381a885ab013c0298c0b05aa32aa0d4c0e304920aec36686d10f061dac37e871f1e3a06a4806420780b2081a019c009000e00cc07182490576097e02c80eb0431081e0e5821883530dbc071824903460aec02c82eb2069028e071824905760f6417e40339ec2000c34c8bb10dfe2e7a003c0090f7e034c019800901a61efc0038cb5086a32aa003c0090576017c06987bf1ec23d74051824901c60f6417b825f06de0f7c00381a908ae30fa0d4c7bf01c6092402c8f43040d001e1b782af04ea06a40d180a70d9a1e0c36e86fd000d115e21a8c3a87bf034c25e8699009e014c3d08c09036a424a12fcf610a2e31e2107c207187e033c5dd420781b2032c5e641a9893e125c65640a380062eac21a8ba680bf00247b08f5d00b2000c3fa805f174632546388c371936092407184a10146327462785f3106606a464989450e621e0c36680a701963d0c5e240a3993612840018ba301c6092461b8f6100b21efc0698c9701aa324c12f805307c6029c36687830e62115423480a280bf00247b0805f07b2081c6218c7d06de0f341ef420797aa0dbc35583df079a311202fc7f500120aec7b08f5d0ca2195c34c87bf00be038c0698207041e115c12483d905ee09d434985910a2a0364619836f150629841b288e08b231a6461f8c7906de0f345304515814e1b343c186fd0dba145428bc43518e914561b78007800e3c7222bc2af0d4e31f412f8c78841f0aec24a8626840f1a7c2d8869900a631d46588cad18760dbc2cf87fc81a712ec83a405f80062e7c1b780d28013017c60c8051184a01dc0048c1f20de3074183869907b630540ce83cf01ae083c1038237185a01f425180a70d961e04385822d1e1e3a2c13a860904e2072c30642d5836a3e52103cc1f1832198432b8207093e308c1f2834311e23e52103c07708ae035c0ce8051014e1b443b5871f0d961e0438583cf0d323a2c16a8275040e306c241c07d1d11081e183869904ba0eac1038a64841f002402f8c1d182a035c60f83cf033a0f6c60c8051184a01dc83786610cae1a6461587cd014e1b2c36787810efa1c2c379833b1fb60cb474589fd0fba120c314820f01861874616412b807e3a4a02fc12b0012325402f8c9d19021a7431f862d18f5017e6408c3701ae06641ed8c5d054e014403983d10452145c64d805f0b22029c24f8c93097a23c428a459181ae0a9c2c8405f990230dc06b805f0b231b2c3c0870b08ae0b5a28bc0730d321284787880f14c22ad413a825d1d1231c228ac59321423e540a28c0488af12f422b43df8d32298215bc2b7007203741ef44cb80a242d2210cc7f186631e41e7862f1ed9105e0bd888687bf000c7508ba8856f31dc643869d0d323dca13cc03d1d25098636880a68257002437740f180061a645cf8ba117320dbc210405f892e029c06d80d91869003606e8f9a80131a6400480b3017e02b40608197001a307c6128c1900ee014415988f1046e30b45458fe704de09cc2518c17177209d400a803500be02240658c1480bf000c5ca846708d6309c74b82e709bd00360048197017e02cc001869900e6003402f8ba318ba01444a180f104663274399812b18e2429c5458273189a00a474a85c5044e325c067860c8257017c0788c9d192a17cc0954225992e325434f869d178a123c0c8846b02f6223a095cc9d18ba17145a840eb802a01aa051cef11921017e0068009017e02cc00186610cae1a64078805f1752318c65d812b0686302c199822518ee09cc0148e950b8a03ac0518cb4844b32ec34c836f140e184c502405f8d32002405f80b300be09cc014800d018202e421141598d3a18f465f8bd108d62b9a02fc0090cc2195c095834301e202b405c805f1e56198432b83430d3e1a640c8815906de08942f9878507b2299a112c69918d631145e88c13066605ec439415998b22f046008c33066605ec43b412b81e2003420b8009015a02fc0598699036a0f7c7c38159002a00e4139812a82b302b405c806882571a6481e836f0a2a1aac4408279188903c6478800881d71a6463b815904de089c17582e72042233a069c69f0b62000c34c8baf17562e642cf8a7a801b00240068c9518ba03047fe8c9d1926172c34f8c3701e217cc63890a71fce05ec0c8889e80bf000c5cf836f01d50036330865706760f642c840098d32002403e82b904e6006c02f800d183e30b4112800d00be30b460c8c1f0cc2195c61185cb02560d0c15b8bf6801b017c34c800900fa0ae4139801b00061a740698ba3193a038c062800d082e131c804863d0c5631ea006c00904ae034c8538a8b189a00d462e805100be1ccc64a807304661a6403e82b904e6072c64983e30256301407681a1001a1adc3c186cd014e032c61b40d380be1a64004807d057209cc00d8fe704ae198432b80d3082e41f4263812b0686098428b8cba84c3))) (q (q (ReplayFast.packedGroup 6 0x6440718f3b0ca219840338325176a21bc1ae8852801b001c32b8661067e3cec006800703660af407180390d323d541e0405f800e195c330833f03661a7c0c8805f1f2a41a418e82370be631646198bc118ea05ec2e5889e80bf1a7c00381910012038c34c82bd0cae198419f81b307823cec34e805f182a30ac60d823717721efc2478c270b62167c2358a6f111a09745da896905ca019a02fc69f000e064400480e30d320af432b8661067e06cc1e08f3b00be02dc0438c330be61eac1028bb50c460bc403340878d3e064407186990f561fec0bd8bb51782019c12e82e50f91017e00385c90012038c32b8661067e06cc79d82bd00ee031424a805f186230cc5dd8051055a17cc10287bf0976083c61f8c3b014e11ac1f186d508aa01b6391873480bf001c34c82bd0cae198419f81b30782017c178861f00c30c743058c7a80bf001c79d800901c61a7c0c8869d0d3200cc0338bb51102097442e8069053d00ce62c8bc102f608c442840098d32001c15e86570cc20cfc0d983c100061a7c5ca8b99173a00245458fe71e5e2e6c0c88b8905ca088c0bd88508013000c5ce8051172a001c5cc81990d320af432b8661067e06cc1e08f3b065601dc5cf82ad006600c403c80df0012031418e849500be12fc83e80d1174e029c7b18fbc80bf001c18e8003173a0af402f84c700c22e9a02fc003175e2e6434f8bab0b620f9a019c003173e2e545cc81990d3e00bc2f98079016e2ec40c88b890c4605ec17587a70f4500c60018b99060e1a7c0c88b8902f62282017c003173a2e7c15685f300122ec2003c0030cc2195c34e8699000e057c11d803107ae0cf41918033175232546438c0b180e01541e589fd005e3d8463b825d00be0a7414d803901ba3d2a017c033187a00cc0188c871fba318c1eb86610cae001c11d833d1816301c64a83cb0d3227f43ed81a7009e0aa40af832301ae01b463b837704ea3d9c30b802f197501b6789825d1ea1017e34c893d074224ea019c077000e057c330865704760cf4191803107ae00cc02f822100da0dd461b8c81009e066c0438c5d1ec2091c4148c71189a17cc13b8c9d02923d9a043c3d102be0dd41988a1080db001c01886610cae08ec19e86ea80bf001c0188033000e01b402a805f015a01aa02fc00700da015403d869f0d323d040ba80f51dda0652019c23b00f6000c330865717462e841ed8b9900662a5c1a183e4806708ec0018ba117262e641e7803302762e3a019c003173e2e8434e8fe917120a7413d89588063001c0af803100be08841bc82490065017e0188f6100b2001c11d815f0cc2195c34e83d9067a05c419187ad100a0a7c019801501be01aa019c0311ec2000c5d48b9f006617cc5d840358d323b7a018c0070476017c0af86610cae0d0c1918003006a0dd45d18c9518ba30dc0cd8077010e08841258c4d06620734018825706ee0ae485382e70196187c1198c9d0e661714306403180ee31740188c711e2617cc37b8c9d0e9a1efc3698c9701aa1b22043c003010e2e8a01ac0070476198432b8343006a038c0368ea0810f01b40718f1680db00ec03d869f0d32261a034c03d0a7d017e027805117fd00d60af8323047601ec0018699173a2ea45cc8b93056606741998009176217cc5cf82b904e6009477581b103dd002603b805100061a6415f87bf1756034424b80a70d9e1df437980090422072c0e88273173d002615f80030c4e12ec2e38ba6800f00247b08007184a08dc0698c23093e00d460e80d31846014c60f8f6118360abc0018b951eba30540ce80d7079e017c11082471fea3c3a02fcf61183e30540ce8c1b055e307406b83cf00062e5477c8c1d01a6308c02982c91ec2306c7ae8c1704ee3f1a01ac00700123d8411b80d318461efc21a8c268067034c0018ba70f7e10d45d5400780123d847ae805900061a740038033174632546408c71006a32742f9805f01ca01a4035803b007a00e47c2829b177a2ed442f4069993a3d846388c8100062e8c34e82470c7e313414d862d04ee264a02fc033192a00247b08c711eba001c01a8c9d0be630dc64083db0d3a190464b862f07a22b3a01acc81186e035c0cc800317463d8441482c901a605246498053006a12c43118629085e324401f8e970442091c61c4035829230dc0cc8c8101ae3d8441480d31926014c05386d10ed61d2c6388b830d3e1a6464b9075097a16c464d859f08c229ec2c485f506da0dc40434033800e0f6c0048f61000600cc5d482b7187900ce004800707b600cc02f803500da0dbc07880e500b201a2051c1d303fd01b607281a307b63d844148f5d00b21a746368c7f1866128c06b83cf00da00e40358221048e18fc3168815187101b6619869f0322105c5e0403580be002400383db00663d8402c80a306de03c40368f8f006901b624b84a3197d00d60048f61000e0f6c02f80a306de1a643fb80091ec2001c1ed803300da091c32886570d26088402f80a306de068c4148f5d0d3a1a7c2478159213a00d2036c009000e0f6c0198f6100be028c1b780f100b201b2051c69d0c821084636405f8012001c1ed803303463d844148f5d00b20b24069805f09620394311862901460dbc0788e90806b00d40a68c35019a2eea0a6c0d701962f0a01ac0a70d961e04362814d186a312c5e1817b006a09fc042414d977a) (ReplayFast.packedGroup 6 0x143a3fac7cd018a01ec1c247eb9bfe17146ee47db808e04823e6c07d05860312080c1011dd11efe67d85f319e50b460e7827f1df5017e15282d100be3bea12fc0c30162097a3dec0151e2d18be31782d6827306b407d81388f7714943d6c4b904091eae2fc839d04ae083a3d3c2950f47037c04c47a184ba182c7294795875a0c441074791857a0f123c6c78d07b91e3e74186ac8f1b1b4c2da45458a8a3b423c4c8030efd1e161978dde8f07139c2a284f68eff139c3bf47818b4a10843ce477f8a8a3fc427b873f0f311df632e82368ef715e4352416d8af208ea092c0f502d9047e0928013023d1de623087508ee703d40b7477187ca17ea3b6c2c307851dae3af84fc8ed3079457444158c06102e205801708291d9607080988ebf105c1bc475d8d123b2a3abc30b07091d5618583228e9b0c2c11b474b8d1a150219ec68d067917f61bb83e50bf91d2627482d48e8719e435245fb8c1617ea39ec73f09ed1ce60fb86ee8e6f0e1c76e473585ba42ba399c64f0d491cc608b83228e5b0bac1ee472b85d60f6a394c30b041d1c9e17586408e4707541364721822e08ca38fc2e507ad060e0e081828e3b045c16a407780ee128c22b4719a172427c1f58e9c8e2b0aa41e783aa8e1b19e410047098afa0652383c6030921104e02581ff03fa00a408b84128e0b0404185816c8e0307f40ff830d046d098e13b81cf04c51a5602486948dff15fc77146fd8b021a921fac3f507e619a237dc0e30b211bde2568eb08ca30a5432846f389763ac2377c30915d11bb602b81b301891bae0da81308dcb004475046e184423c5a169c32d05a51b7631d86a48db315fc35246d787860c441c246d587620312369c2bd036e12fa368c11d024a03dc57446cf81c63a82043c1b300ae021a366c3ef08210dce45c83728d9712e401946c986060dca362c53500651aee25684dc8d730fa429280328d6f00a420741d983b207fa35ac6750d491aa615385c50c5a3ad410546a78e02021234dc32b0dad1a5628284108d2707641014651890a0262326c1b300d5098e1528f2704c518e601280fd046e080a311c3e908210fbe1f783ed0cd10a5e14b86a48c1b10842d145f5807a3a821a0c1330d1a0cea19cc3390cba0d02044c07101111726028860c8b830144483459180763a822c4c2a91d1514fe0298fbc8a2f128479845158d323ae2263c05b098d143e33785c082c301cc0b0420980a20822131c07504c5058e039816282cf01cc0b3408580e2021220ec053083905960398164841b0144106420b80a2082a22ac07708a9116603b8458811701c4045431f8ce60c7a27cc67109f113f633884fc89f719c427d44f78ce213da132c07504c9116e03b845a89eb19c427a450d872639fa285c77f0ef114263bf874889c71dfc3ae44638f121c12230c7890dc1115e3c08f7688531ca439344278e521c62212c7290e11108e39486e488431d5c3aa44178eae1d0a1f3c7570e710f963b9876887bf1dcc39b43a98ee61d7a1c3c7950ec90e0e391876c87031e0c376437f8f221a6a1bcc78f0d350dde3c6869a86eb1dec32642af86de068c15783aa85a70144169437180b220121b6c5811d990ca63448694864f01f4271432580b63a3a04ec0790139026603c8098864719e4193421780b2085a18ec07f08c5087e02c821e8437016410d421d80b20872139c07d04e509ae03e826a84db01f4136426f80fa09ba138c07d04e10c1e34c838085ab19dc285413180ae04c209bc057026d04e602b813880df0154037409780f2025a04ac0790129026e03c809a826b015c09a413380ae04ca15bc6770a1908ee33b8508847319dc28742378cf20c92119c6790651089633a869284331a641c342118d320e0a107c69906fd05be03d816e82db01ec0b6417380f605ca103c05b0849081602d84268013114c00441ef8cf23aba0d4c3f11d51069e02c8e808007000c5d7417580062eb20b8c003175505660018ba8829b000c5d3414980062e9209dc003174103c60018b9e81d7000c5ce40d580062e62069c003172503460018b88819b000c5ca40a780062e8a043c2cb1fa901ae02b8f3480cf1dcc3834061865a003202fc70d0df900d600c8027084500ce02d842880631d34390400d856601440d1901b1e261bcc3be871c8013001c3308657001208ec1d44009800e0af434c8009078a0ef4060800d1e5e0bac311831d010e001c00482bd0d320f1406083bd001a3cbc175805e801b001c15e869900120f1406083bd001a00c401982f10c46029a019c007057a1a641e281b31482019c0018b9306622e72018c00d000e0af434c8009078a0ef434f81910062033401a88a0801b001c00482bd0d320f1406083bd00c2001c00482bd0d320f14059819703660034019806780723c0c780806a8067001c15e869900120f1406080330c4e08da019c00700120af434c83c501820ef4019806185e2017e31180608067002434f800703220af434c83c50166065c0d9800d01820ef401985f3040a188c17580351102097442e40358fd62ed2019c033186500be2c38972801b000c5c98b9d066200ba004c007057a198432b86991e760cfc0d983c10012038c006807d1e5e00d417280ea801b002400386570cc20cfc006805f0d320af40d983c100ce033615e82f10c3e029e18e808798f618445a840678d3e)) (q (ReplayFast.packedGroup 6 0x21bc1ca89bc830304340c08ec909f906060e081808297052c60b41ab821a06aa430cac7069628523bcc871069e21822d3c9b90bca26fa0d5c1c10b4e1de40c040c9821a07045ec4089821a07046d183cb1b4900de5d98bd3009e2fcc5f28be917ba2fac5c681ab006e0acc25280c9011126ae4e688651356274433785b9071e17f24d2c5b90bf923261ad88ac902f0d6c45841858ce20e6408681848fa32b441a58a188e6f0d6c56144f38a861cdc2cd85a1102e13cc6d647378fa239d42ce8e1c86a727ec4648353134917ee39b85fa8fa313cc6e3859d1b551c362be87d08c7303cc31c46a18d421c32540c2a9150118be06d862e9793035c7a946a9845a1aa25e0c0e50b2122e616088b8976f10f45e04a83887a2f42537c1a502cd1a6e33b8a6e8b13035c2c4453f856214fa28bc0530a2d115624b84548ca3160c5db451983662a0a0d0c2c9043d05ce1d18ece81db038432840eb8d3205cc0138f3f0182427c0d7800680071a6400d80bb04e6006405c8eeb1eba015c02a80d3019a03b402d814d003a02f484f8159093e2f2402c80eb054e146400185970a2206840038f9d0d360f125d1c5691745250e34c8942905f17144174c27896a42e2612c5bb0bf91ae625c86b898470c4419d410b8216248a610c0250026080260fc1d304353076333833e9837091477e4209839a088c1044c19880a1fda60bcb9519ee04fc67141558af20b520a5cb950296055466845eb8bc2175c2f58b6c97872f0c75b4c15870a0a1c28a4bc3887a2f0a609c10d0efd30460e682b30411303e01d8e9e981b07540ff4c0b83620492604c3e9064911561f0846908a9301e1c283c4864f076c1934c0585660cb42e042f785ee180417e4bcb8afa2f2a30fc1d3043d187630e80c30c3d300e02280949803152c2a78bff8aa62c225fec03f1d412fee1c883010ee92a5e2e58a9697c3015c5f08431086e37d25fbc57f04711e1e3c385a697eb16ac3524bf18892113c73747498b021d225f7c5770aea2fb62bf84e904712f8e6818d07085634125f0c05700aa33bc5efc42b19e92f0621a8bc08a33161402d805700aa197c32b80d30a82146440d4bdb8e3613e25ebc61107461ff25eac439088a34d25e8c44908a239c25e7c1d10b912f361568f96979718043524bc980aa04ec05e805900aa007484f8bc780120562236cd4908da333a5e2ce1b086e38725e1c44f08a239f25e0c42f1a712efe33186590a792ef633c8e8c977715fc3a44bb99772382c0be8d84977305fc0bc8d7e976f180c0498492976b2ec466a8cc502f6334a5d8cbb1199205f467e4bb182fe05e46634819803a003c208805b00b2015c40c883d108a2084201841b1be20cc47204baf8d0e139c39d84f88d0b139c3424bad80b62eb421b84431b752eb602d805519ba10ac66d4b9b80ae01545cd4bab99de2ea60a18d02974f10dc6f84b9f803a003c2084b87970e08945cf843500b6015c02a8d45028e37f25d2c68b16fd2e8e3448ba180b6015c274853c973f02f405c86890b29144e02d805700aa354467c85131a892e1e5c38696971f052c6734b87971e2e1a5cdcb951736053c5cec14319a12e6e02b8b9500aa2e66673813f19a92e560ab8151028e364a5c7c0bd0172164a5c3cb8f00aa000c33a80bd01562e1c26e86d9172702f405584e10bfe13725c3c05700aa2e1a5c7c57117131a241124b879c06051c6a7474f8f1e1d3a306c6b10c1a1e725c2c68b04492e0e007801b0c06080a5c0cec709e92dfe02c805706120cfa5bec05700aa2df467a81431a0d2df60ab81471ba91c36386829e9173076c45c82e704d91c560ce871495cf09cc1888306959f073454bc2b504152a2e7568eb095070b1c83041df83be085a540c3cb04820b5a53ec4ef07f219a208dc0f7002a0c3408d4a7b8cf23a6a3e8c1910e1203d477447a986ee0f942fb41078f52041c08588928f5321b408489cc8f4b1f443d2810b0f511f4608481070fa129de34c86a494df13a4536c68d0cd129862be85b094a71a8c503c191031e010404c49af861e044419148e38c06024c14e474580f201f417281f705311cee39d87450a391f8e3fd87e30f92238c4d7883584ba20d24d7c9af11e202d4059807d078a281a510c1091245281e71b83311bc128063388305074a078a4fcc9f91aee11a46b949f988d611b46fa49af816a008410f4993825237640ab8cf88ebb0be41ee456b8ad61d724a2c57b1289261e1d287a086eb10141ba8969882e13d24a2c5ff128924ee03c807b1275252e2bc85670e9106161bf84230309251603f807909a6123a4a1c0b5016601fc1e28006927715f40c8492389ce152c27b47dd874a0e843ee48e3874a1f8a3c9c7930d5d078e1c681e28d830ddc360863291c3238c4708da502fa3602471c8e31c0d243e03483dc920f138424748f78d460642478c01f016604c2472c73d0f151d7e3af84f491c736640bf8d7a91c305e40bd8d6291730b040ed8f68916f0914051488f8576074c1228f68911b011404c485d9202100447b43738c261afc3cb87fc83c709741b941e183c2078c33448538cd2078c1c248518ea21692419c4a307c6172c20e482d9c2205ec706482988d211bc6c74817902e166c2d08e20902f39e42cf8e1e900b037c14480988ffb19fc35747f98976081238ec57d0ace13a438e47f78b72) (ReplayFast.packedGroup 6 0x15bc335489386b62ac2335c89306c219aa44ac673169e286455c48938d32160c35a8891969e22262f08b5a91030d245224475803a11d22d3c4ef005515be01b866b0b4e099c2b7825706c22202181c56f05d60c0c615801d213d22062c186990d6a19cc2298b4f106e269418183911571169e01b85830d321ad42d3866a90db1a0c1d186ae8ee30d3c4ce466b8b061a6435a865193be279c2e789e08adf024c2c1807f096e427c00e83eb0ca2135c06281690321155e0138017024111d605e909e87170d9c4dc43038126160c03f82eb0e4e30ac23a84d7186205a40624037806e0c0c2ab8399071622022abc9ad071e21a2181c0370aae19ac181867304ae114c2b746c98d1214da181c0370aae095c53f88a1160a04345a583030ce61e2c76e87171f5a0c7c36481e9073a0e84486871f15691cf62bd86e389a616c2335cf930c7e18f415c84ab0a91192620b87608b4f0d845ac4557806e095c22989ab0ce230d22a4c2730052427a176c6630cb214da01bc5a7006e2bcc229825705da15ec34c8e870d4a19ac43688790aae15245998399112e177c44945498c9e19ac371873d073204342a485fd8bfa19243c546e38cd6305c1cc88a48aaf095c44488a28a93150c2a4853715550bb6436867310f20bb433985570ee20e6444d45578dc6155c452873d8bbe22722abc6730732043460b85fd0f16155c324c6490e7922261cc89a5169921e65ab8b590bbe2d2a436c9e513ce177c4ef4817902e2222435ca7d213d21864ef87d193c217344f246e3969a19cc4d2839911450b9617283dc89e313c458c45fb90d20e544da45a78cea1a64352857b06a515be4d285fb169913ce33a86990cd20c1c34583c289e318445894353844a1a5c344857085db2ccc1cc8890851b182c3098b1481930fdc01386750d321a242a08a7d062204c201bc0c9006d0a261ab891c830313c433440c9896e133c31e4089914a304c5944037806e02245d980c8820f0d1451640c9a13e0fac1fc8289187a007403f873505ce0bb4013801702460fdc61682670d322bcc12b845309261ad436e866b0caa193c78b830707721bb40c080c90fa20e444d2810717d211245c640c981922f920c0c5a710d60d4a044c03703020a3461e909f0d3215bc00e8c2d04ce095c03f845309e6031437186730ef21f441c889a51656114c12b86730722269484f8027002e048c580845304ae19cc1c889a500fe099c84f801d018a0fac57980890772218443c88ac90c307040868da9085e369a3e8c2570fa20ee443047d184d2099c12b8ae710c11de655a835b16b11b8e34c856f13c630b44da8b6100fe099c84f801d018a114c37183b90ef11b8e134826704ae2b9c37144f389ae19120c3c187114106062298af3185a427c00e83eb004e005c09180370d3215bc150847b08fa01fc133808f018a16c412b81810772225433984f310c20e444d28b2b10da2f72279c7d1157a2f64279887b90f622c244ac9e3136a2d843bcc77904ae30fa0c0c26904ce095c57388950ce606044308391134a229c1b38b62914f02245804861910e19cc1cc89a510c106063e8818106ce2d9a0c0c181160922565b089e3136a1b8e5f58bf31349061e1c8810d030e1b8c39f878306b60d1451c486d919213ce08681c11b52369c2158daa83570d5c1ad89248113022446441818112205a01bd09f004e005c09183eb185a1a64579825708a6119c13a815f06fa05bc05681ad03560a2414382e7187a2f9c4368673030211dc36e8f17117200dc44a8107134a0e4462141818ce6095c2798181110a24020c0c4f30ce6009c00b812304ae229c1c889a50302244c1af8b6283030e440c088c8914f229c5e844f3804e005c0918be513a22ad440b8abd030313cc08681c1030236842df8c3690db114c5b0886d13c52f9e35a8bb388ee2f9c31e41ab82be30b434c8c3b188206ac3398c3d04ae114c2b78c450722269461984c117ba2cfc1c885551765311612b84531887221c453c67307322694558456f8d6a11dc32241ab9882057c6168699187a30cc26084770d6a2c1455a8abd13a215540d5881681932ad433485410ade229c06488a0988330b434c825708a6278c61984770d6a2d84436c9b5187e21a2435cb610c9e15042b78c3f10d621b443285550806328a61fc395185d30f62698718987711ec6194c3987320e444434c3786b62d3a61ac9e3185f26944ef4c2d84ce01fc1758c2b213e00741f58c2d185e30c423b8c3397ce1902618c6990d4a124c32a84d70daa0c1a617c2eb18561a6403f808f08fa031435283b10caa0c1a616c37d07b530ae2678c29896e190248cc35712312a965528b10982f26942fd8b72966726942fd8b0e955726942fd8b32954b0d6c5514a3195a20d1452d4879869e21e23bfc77f154a2c6c1a78a308eff2af460b877f111221ee1a7887a8eff04343bf835b1555305e4588c1316751e6e1f2879b0d5d2fce1ca877897d727cc1a789a097cb2f645524b618cda19c44e94771934a0ddc3b88b6096570d6c5b14abd96ce0d6c55e48a7914e2d7c595810d0806151c6df4bdd86b62c425ecc35b163524064d2890106be2c425e9c4e308061fda5e8c88b06be213a5d9c1ab119128661c889a493a30e641c88888937b26e41ca886c910b26f41cc8391110926f64328395136121c633789a490df))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c3c541238f52184c5aa410d872e0f9a064c39306f100de06482eb05ba00dc85c40cf91c6099c1814037811200dc47140c9819204340678123011200dc47182e715720d5c4884123811200dc47182e7112d033e1b58453217212ac25b812304ea2d3c5728ab90722033a091c89306b6179c32182e711d5043608689e7011200dc47182e7136a0d94461410da17212ac25b89e713be179c32182e7118503260d580c9024619c44f1810d073209a44898b4b12fa07ac3c58717063e0c04520426993c60e640868b4b16b219c44be81eb0f161c5c39f831f0c961a420f3c4d32171048e0bb80c910de06ac4f1877908fa427c0148027002e080c091847d213e0fac347810d15e6079c4be867103d61e2c6d88daf0e2e1cfc18f864b085a13da0f3cac310f61dc20d5c17701120c7401390b90186030425584b70e4e06140648017024605bc1f583f907ee278c08681e705ba0b9c0d584f304d20dec14e834f080a370c6e086ab1b6d0d3e5138345153d0a7648c8ac283cf114c0648177011242e425584b70e4e21bc4f1831d004e030c060818504ae1a3c39b855f053903260bb80c901120d3c1cc867108a60d7c3d4861303ce25ea1afc67108a60a2676e83870d422d220f3c1eb08060f7a064c34f073204340bb867121720c7406180c1095612dc014802702de0324136878b0e2e0a24320838505e20bfc18f846103d6079c48442898182030c0bb818481930c7401390b9096e12ac06080c3069e0e6408681770ce22bcc2298727030a095c438835f05ba0b9c14480c9184a17f42a38b2e851321c41448ac686bf114c1cc8177217212ac25b8727063a009c06080c3030a095c43882dd05ce0d7c1ad88ec869f05dc23d834f0112277c239867108a61ea4303863d08ee19aa1a7c17700fe114c85c831d0186030425584b7004e05bc211872709f63b141ce834e884705dc85c831d004e0304061867108a6108c4de831d004e42e406080c308a6061412b8c2e88f717944ef4473873624c2238c57b10ed108e21182570309108e0bb85fb10e106160b7818504210f7e086847b0fed0b46325831e83db108c3b040cf880a19c43d48377134a18641d483df183211cc23881ed05a2033c353491386221e541d6868b064e0cea480c9f30ba227da45cc2f107ad22c67e78644910f071c3c3475f8ce21d7a43dcb8516e1215676183dc8cd719ac42a487789a616b242ac61313ed205e17982e101891dfe1938c228ee30d14526476b8982181c31e476380860272371c65d04490f9e202867106f21e2c4d283e709c611cc13f8c188daf0ddc1f286a088c319c41bb83e508a61b5c23086a11309118633884608daf0ddc1f284530d4225aa348c69109ed118620284608d4316ec30985f6869f19c436b85b9069e1014230839b12521a0c49b86a088c30de43d483e70c0e118423846d7926a0e6c1b989ec8d433c84357434f8ce224ac1cd834e8cd719d453b456f89c6306227dc311075a0c1a23ec4ab1161061e4e98187154d11ee3b08763084e105c18f864b09f51186260863c8847105c27e434f938a271c18bc6130f5109a6134826706222b9c1dc84f285bb12ac614429d90e20a7420282dd021a205a16ec6730ed50a76578835b153d075e27388e48383161c76b4187868a28ca0c1c3451489022601b88c9011211f414e829f05ba0b9c6108183030a03040d7909f03ae19aa0c2c16f0dad060e1078211062e15bc10040898dc61a6435a80371192215401b84610182427c1f58185002e0fdc01486990d6a232457984530306061c0448aaf06b62d1a0c2c017005211ec45c829d05ce1a82044c6990d6a30e40e084930102108c0c2839d035e06cc1c2865d0a8219c476e8e831fe202241a78a34830b30e40e0821102be0612211cc390846057c1088385073a06cc32e85410ce23b747418ff115510616211818510ee0d3c45244238ce2221c55886070f51061e01b818703830c441dc820e830f030484f83f70d321ad44648af3030e0e740d781b3070a19742a0877e830f1a6435a88c90182427c1f583f715e6083c10886550cba06b445c854109262af40408ab5030e070443d418388c21a6435a80371192060c1dc89b50ee2279a0c1c0c1213e0fac464820f042219540af88b9092602044ee85fb0ce20dfc2118869030626d2230c03708c20e1432a8a76915319f433f8b6c88c31a6435a80371192057c2b7816f0632083c1ce846110ab272c550835b160d1186013909f096e133c012803712021184557864305ce080414f808106b606144544461806e009c84f84cf096e240401288870722190c16682e704020a7c040846106b60d5c42a48878c860b9c100829f01020614443490193ba009432182cd05ce080414f8081136a17ec43484618382060c23083d291931a64175829b053a30ac23e8297213e19540138385041e06bc0b748b98d3222e2230c4610e4922e623d86dd05391ea62dc87a8916312dc31e45f18be2176448b48ad964e290c2c38992914f427c255849291470d6456348a181820f0a0d5c1ab15a121be4e8886e913b009c84f489b8b0e2c822b7c013002e05bc060909e8a9303040984037806e160c049856f0a92226c77481930fb604841508015057209ca44dc025004e09cc061909e8a9302fc0608548912f0d6c1af88ea8cd7005c100456f806e) (ReplayFast.packedGroup 6 0x16720dcc6990b06061455b85ad0cde06e435f879715522ad4340860b0d5906e634c8583030a2adc2d6880915522ad440686810a9e16e430586ad0f2e1e743ad87670842240c2fb85a50b4609f412d81b9038a130c3fb8fd1217a11521e9c2cf07a61ca445a850c920f087c126479b8f36240a335c3590cd5240e2dc85f890a71a6442984388983130424548f995620e4c4bc48e388021fdc0f589588adf15bc3c548c9872617f245ac1e503dd1a9e1f7840e8ac7277c4ea89c30d4e10142b148b186b22752453c3f50065225e338840518321d841d4841706ee13d427387fc912b0d8c55848938a7614f425c8592910f139c39d48858162165243dc0c109b91ca61ce82570e511b0616783930d810b763a8879705b921de277866890e312ac85c486f879a3e92432c30b0a2a07ba3fecaa9072625ca3d5c41709fa041411b478f8ce217f216ec6810b0e0b723bfca35068e24123bcca2b068e23fa3b8ca23068e23e22fec4c50bf91db61c2876d060d1dae30586830d591cde1b986130b761eaa271c4e3137e0e4c49c472795e614da23ec0b308f91b5e03c807f015202dc483456389ce1d7a2adc55b0aaa158c6008afc8ab71c9c2ad86d68e4f2ffc57b471780f6008421c46d78a8e2cb2364c4fb075a05a409983388d5f0d544ce46a792620e4c4da46a18616168608b82368b3b161c4ea421180f601f4108416b82d610e22cdc59b1cd6168470c459b8b3a166c70a46919c2e39a42cf8e6c832701ec03c81928cd70d241ae88ce8ca30d64328454995e642e42a485408ca30d841a48a1c8c8f229c24843e787220f9a30cc3490fe517f62b088868bf716ec30987ab0ff916b62c38aa889ef13a42b4823a89e712ec019447d817e06dc76243f7868a28aa1bdc3f706f5118618884f287f3182c34086ae87ef0e8c51d437b8c1617dc32386ae86eb0eb43ca868d0efd0d7e188868b09e50d6e1d683d8869f06fc76b431f869229020f3cedd0cfe18442c3878e824713a40914037806e0d3a0c2c5ff0d69041e3008a76806f00dc08381850af215b40f385ac830b00dc18f90b9095612dc0c286a30c79061601b8107063e42e418e801707ee00a433b8a770c02080c06183f915e60d2c10f812308a60614230835b06be0dec1ba85e912150dd6337861306ea1ea42c3839712e50dee2e885e912290d6e1ad8b3e830b42e4061831d005209b41fb80c108a60f0c10782ff030a0d7c2dc837b08fa0e441cb895e88fb19bc3c5808903d625ea1bdc66f0c261ea41c8837a87cf0e5c4ad4303872e07ac1814185830a0d6e44d83751691061655d8b5d148e0e8c1f341238ad21b22083c12313ce00dc083835b03090de61ac8ab886b7180433b858114ed06161ad90b9096e12ac0838379063a009c06080c30246114c0c282571129041e0918453020e11f41ec41078ce6138c1ac810688fb0e7423e44f38efe083a271c391072e259223ec3e716a911ee020847781be02520c1c1831571048e1ad831d005242e425b84ab01860d8423b837904da1e5409185cf0bce190c17888c688ef0d84144438b86c20e2a23ac933072626da239c189047110e61c2830708470b0c13643df83d622d21bdc95915660e5c36b435b806e0c7e33b85ff0afe29da18bc44b088a10e473743038f16022638b84e3063e022428741078dae2b32067c355133102261fe8105047100de01b8b0506b6033c04486990bfe1ad423b837b0c790226044835b0bfe033c33a829d006e22142ff847d213e0fdc1fc834b08a60c0c30386730f52041c55143038d3217fc181863c811300dc067835b0bfe19d414e8865011224b41cd89cd139e19bc229831686b700dc1ad842307bd1186178824e884742e425b84ab06f2114c32182f108462c2c2f48902884719cc35083e506ee0e5c2e8896e87cf184c3508f1f0ff90f7e4e685d1139d0d6e85c80c3019e030418e83f707f20d2c1e1802906b609b4371820e86b712dc25586010c790d2e33a869906221a2c33440cf86b60d2c2ff80cf06f712dc84f80270c4e02fc1d782c5041e084432a829d02dd033e2ff80cf08ea01fc1bd84ab09ae11dc84f8a77005219541ef83af05c60f5a1efc0c504da0ec4107437b8bfe18f2067c5ff019e30b446440cf85d617fc067434b86b600dc22990b9063a030c25584b700520de413689cb06962c441bc8971072e19cc1ef434b8f2a272c1a58a2d0b9e28ba1bcc6010e4d0d6e01b837906b60d84553435b86f600dc1bc839106b619cc22983df8f520e663098b1686b70d6c1bc437b806e2a941bcc03713950dd63508f1f04cd0d96180837486af25a43b0410d89ce2ca201bc0370d4617fc0868f232171048e1aa89a0821b00dc30085ff21720c74014801704060fac2558af3021a0d5c5a58ae3080a048c2e8898c824707ac71684351c5d043601b85ff063a42e425b860107d612ac229836502460de408685d112f50de62e88ae086cb277c1afc5d113c100de01b834e86af27bc2e889f4869f2d2c2e88b5085bb1ab43b585a284d310143af4037806e1a6413482dd060711dc35a42dd8c7a22c482a429d8d323a32091cadf167e048c5a441e78956079a144c3671369099e309867f0d59048e30983ff098a39da01bc453006e19441338b4f0ce226041cb812284cf114c2f2826684d311f485c42678ce225e41cb82888357)) (q (ReplayFast.packedGroup 6 0x234752447582d211f2231c6810d0628e222ac597099a16d20c2c699005e15f40c285e10ba22d4a212c0b10b2d104e273830287f3290c2e68a3e86eb0d34515430388060e4c3af42578ac6272a0d5c4d5099a0312044c58105a900be04481ab005e0c4418583f8835706ac12b837506050fe61aa83e786c2268212bc16b0356095c181c089005e0d5451e41ab805e02241b38ab0805f02240178b4e81130c0c1b0830303560224188802f07cb0d2452d43038356022418589e283570c0c0d5808906220c2c3574377984e1522181c3610355099e1b387ce83570c0c0d5808905fe199c01789810b02099a181c08906160dda133c5b90cde0c0a044c267011200bc5a343df8f2e1e643ad850907be1fda133c3610bca099a1bdc4070471099e044802f04ce27aa193c04b081e0c7e01481fe84cf16840d542578f2a0c9c36440cf86ce033a044c5e5005e0dec1f2808913ce0d241ba8a4481130f940d5802f06f626045ac8b290b72279c0f583970b0e0224522879504ae2d54309831f04cd02262dc85810cde02243c543e5805e0dec1bc40678cde1e5c3cc80670eed0f7e217851a86f30de44f3437b8b4217940d54343864e0d0a18dcab9072626020f6c1f303f200aa0d5c02f169e06ac017898083570c6c0f6802f16b206ac1bbc02f13cd07b601781ed168d0db62ff849283db00bc5ac802f06360c2c11b855903de079433c810503da2b941afc285111107b620281ed18310d5e1c385fb16a90c7e78f85f8863700bc583431986b2274a0c1c18313cd096e202829d04b613f214ec66f0add0a162ff829c8373142428e417386ae3062017c02f167e05cc0178b4283570e5c0f581aa82e72e240b941ab8cde06aa0b9c02f02e6244c0dc85b90cde27744bb8b1f14760a140f5868106020c7c2c0831b0ee906e60dc8173122600bc33a830b10ca0c645748237022e062c53b83dd0c0a0bc431b8413163e28ec56e8aff168204a420286131bed06e601781731226160c0dc82850b7227744bb8b1f147607ac340831f860219bc3c5877501120c6e2738afe850b27741cb897683731a642c1818502e600bc1858237020a045c1ec839d163e0c7c57f87970e36248a0b9c02f06360a140b9866f06ee0ea44ee897703d606e43fb4173805e0c6c2c1817306be0e741b6416b804a05aa1b6c5830d320614142866f155e3b74741835913ae0fe44f4428587ce11d20b9c699030a2abc4bb866f072605cc76e8e83070e0dec305828510da07ac4cf431f963e0fe45a2431b861616840178977005e0c6c5578393163e2bfc56e84e70a9609a218dc30b0b4200bc18f831b12ed0c7e34585711d950c6e01785830d320614557858307260c2c33783771dba0f947418b4515d20794142837a8373100456e417394920d144f4403782522eba017cb89005e244c01b842513be0d2451e403786da00bc0b9858f006d0226180866f08aa019e2728088806f244c18f8913006e0d2451a40378cde0ddc1d486bf0f2e1d4418d89130d32161c033846307a600dc770877103fa07a43fb8e3308d206e20f4c1e907bd118e1a48a4288ab0c04343850a82e70db40b9859d13c619bc35f879704ce27821b6cb8906d910a63088e3486db0db421289df072e25e2212c02f12260c2c18c8ae90b1e0f740348a3d1642226c4c944218f021ac218cc139026a009418c843886db00bc48981730bc20db42108397069224fa210c9e10ba63b8446143d38b060612033c76b00cd0db64f2839712fd05ce2c7802f122619d4185886515d208dc09c81e5020a062c08b8a7707b20f741ce806902e60db43028ee1044a19ec1e986b10f2e1d6c2108c1914560d4447f442195b61e2456a43d38b0e28d41a8890486db1a640c285e1115905ce5928789160900be017817307a623e45588adf06da277c33985fc86db0db43c78b0087a705cc1e98ab11642226c340842113be19cc7d2839d07460d7c51e44218616071c2a78ed70ce2168458043d391f205ce0b9866f005e0f4c210842512620e442fe4425805e05cc1e984210cde2322210c9c3068a2e1451143d38cde26d454e8ab512b20e5c1bb83a911c509f61d48769183105ce5c4817284b704140f2832282e709f433783d302e62e1451a825b127d05ce1d1868302e63e943ce87fd08423b4a1e9c587170a0d3451a425b8726096a13ec02f153a2ad45c28a1104fa0db4550840507a622d43fb43d38ab2101418587ab0ec109f62d68aa90a9e1a8455084e7080a2e0475e41b98a9a168a017c6990b0606141e98b4d07a600bc0dc8ab0805f0f4c017836d156225e45808393038e19c413e43d38b061a640c285e10cde2adc5ab83d306b227921e9cab712fe0e4c1858edd070e1cdc5a9428588a60b3c1c9866f06fe109414280810a1a0ddc1d487f70be60ff426086c084fb1afc1bf8725084a0f4a017c6990b0606140178b4d005e2ac444d897916962c841c981c70c161a0435687970f3e118c21483d303730d644ef406780ce2c9451a860b0d660d7a033c6811fe21ab41ce860b06be2902017c6990b060614033895912fe00bc4b9897d038e153c340860b0e9e1692033c66f0d32160c0c281b90726019c0e28b2704b7071c2a78ed6838b161c593406787261afc392837700ce07141c986bf0e4a0ddc03381c71dae0f4c2a788b0838b0e4c0e383d306b2) (ReplayFast.packedGroup 6 0x10162028b4689bb02ac05e84dc8ba713bc1fd45bd8d1a21da2dcc1e316750a0e1b48355119d04ee12e828281e304ec07880d08b5b11f43214281836e0c1a13fc2811c96362c13f8e2a850316b413b82811b1116b66c3827b1c51168e3528ef303211686056887a8b3b06b40994235817e3d3a078cf2f046a09ec078456f83aa09c22b1c35d135115360d680fb02611526175829b07b60b0c1394537a13e001a291c2390a37199c11b450d867e0cec0d98132884b02b4212450b89a61d92284c4b91d6113de1848a6c86830d0419c44f5885e350a209c6f70de6190a1d4c3a908250e1e1c385f889cb0fa423a44298852233446744e3954e0e8453a40ff867e03fc33444cd815e02b41e041818d1a0602261c10f005511d6186830f00550c4e18984748633016405d8318898314bc291866888fb02bc058862687ef15941fb4475862a00aa231c4af09b91156313864288530e8c1d288de882729ac1d28a1c880b161c59443f78aba158458443ef9532184c54a43e587420e8c4ff43df874229c21dcc3cb079a383a1d7c3af069a0d8c46e43af943a0d4447a43ad94ba0e9450643a987460e84505437586be0d9612182410462344a1afc66b11760d3445e435b8afa1ad207bc0f701f219a21a3c0f503210c6602b80b907820ce2180c3af0da9023601b8565005e15f401b8543060216d4269808d11110c06017857d0a8616bc23a845482d715740b540c98aba03220b9c1731d450a7658e854b16790a2626985b482e71c6422e8ea682d7154457d40c98aa22bf2033c57d0b6900de2f280c906b6032434c802f0afa00dc33b86a502d6019c3028319005e15b40b942859bea2e9c677406786b600bc14e856d07ca15b430c85670cee0a1449d857d07ba0f6415e839d076206ac530858508c61ac4033825b8bc2265a033c5b9072e07ac033864b06020f7c51c416b8d3200bc2be80370cee0324352816b0512181412d802f0afa1a6418cc5b506231b741ee425b805e00dc0b5825a85130a2414ec699005e15f433b86a50b6a16bc2408475047613a41b24289805e096e2b689e6822b14f4375853681930454064816b051104561b080c982d60d1c064865d06220a72064c0370cee00bc0648285068e15f434c825b129613a408a823b06321a34353431982d61a6401b8677019200bc142825b129604542be834709d208ec0c186890d4d096e0648347005e15f42d785b508ea13442cb40c9868e05ac01b8677005e15f434c80c906be0c4438b8375129613a4346869b022a08ec4298ba107de16f40b486930c3a078410783b707520c7412d899513f62dec5bb81eb0851096e12d831913cd0ea60d585b486eb0dd401b86050cee1a6401783798afa1a921bac02f06be0d1c1ba816906c90dd61888717005e15f41838439070a3afc0c883b9076e006c3e681ab0b6612e47f98bc286cb15f422a827c86bf05ac0c180c9868e09a41a38ed9005e15f434c86b50c0a0d1c01b80c909ee0d5e24085b4819300bc01b857d0d321ad41a386050cee032413e816908a90d1e0b58037005e15b41bc43438d0219fc59c431b815e02b41e1431983d62602181c4870e110326017857d0d321db423e80c8853b3b2c0c1427d8afa16ba134c65d1d95096e7148e310be638d212bc3e9040d061e26884d90fe9061612985f5049d05ae35080378bca00da09cc1ed15d103260648190806f00dc18583110dc604e40b589e702e729141a38ee1122105ae32a828506220c2c271818713ce28c44c0825715c904e601b86e3111103262be86a5090a298201bc037011a2d640b98139006e023401781850e2e15f434c883702d6096c26884d9019205a476180c5075e0f6a12dc6050e86096a0b5c037027202340178173106e061438b857d0d3229840b5858b08ea1d0c42a860484b7260457289e7072e095e0f5829c83d3181435241858cde0c6c4c08ae50f160a7439f81eb04b6279a0b9c037011a2c1a09cc037011a05cc09c802f02d6134c444416b805e05ac2be8a610b6a149c7fd81851102279a0c2c795075a0d0a0b9c67906bd04e65ac8139111217fc34c8bbd1302279c0f584030fee1d64741835682732a9c34c85e1163a17fc5de8318811b15ac0174037811a00dc09c8b59030a2b942028981165205cc4f3418595ca10140c28b288273023401b8b06819300bc2be8439070a064400a880507b900de017857d0d321ad430280c912263b8401b813903d22434520834713c507a60f4877f13a907a620184e709ea1d041d487f703d217a446141398ef2272a01bc0c9122600bc2be86990d6a181412b81390cea0f7411b8ae907b21b7431b8c1b020a07941ce8a61044a16143d6867b04d2100c13e8b25006e290213ec6c30fed09a657a8a2b160604a420d87ea84af00bc2be86990d6a1c5c183843914a60ec400d80b110a903260648ab5164a25f42098b048193032412b8af512e62b6c4ea81eb112d095e2dc827d170a139c340866f0606095c5fd8a23072209a2181c66f153a28441b289b484fb2a844e58b8507ed05ce27381eb02e503265c2866f04fa2bd44b98aa90ffa2b6c064841704b509f613e84e706060dd44b3430386062a741bac769112d09f61ba8aa0830b139c27a827d0e81023638b802f0afa061444484d30bfe16c423a8597017a12d4247802f09a617fc2be85b108ea))) (q (q (ReplayFast.packedGroup 6 0x9d41374423854e01442e48fa70396074413a84231abd1abe16b83d11ab1088e03482231ab519f63558d628c570084315862d1ad6358415e84c68bdb14d42f3c6ab1add176e2ff8a528b7f16fc69d84371ce516fe21584311a991676023811c8a6f2b041ac89ec8a3314645cb814717f114660ab8143172106c630082e703610e8e1d18a15074a298a1d1c3a30742280a0a2c14507460e8450244fb89f608720aec15d1a12051c6eb415d82ba2e3a27dc61f04a90f1e0ab81471b9d0eee00b8eb0807f00fc78b439f87d610421c2c23d0486343a14dc385035e083a12ccb950e2e2e62108c4411cf9064e178825481df045c2c081928043008441585cf106101f633787a880bb180c746402180ba008c0088021003e2a2a02ec05d170a096202ec2110502017440085d10ffd017629b8211070e03bc02e829b00fa204a1c3c2810e8a1f8a14dc2110a6e03bc02e829b00fb02d41408021043e02dc03e825103ee189c27d85190f910a6e05a80b304220a041e383bb0042087c29b80ef00ba1fa41cf8251053607dc3e5825d10850a6e03e843d1c9d04ee09d825d070e1c0a12cc25910810846077853704222124077853705360846108880f016a2e1402e80110042087c12982510cfa2e142ce85d70fe20d143eb459d8faa0d143f44599887a2fc2108c0b5016601f403d8b85044a084432e8c068a6f1edc0774519906a1fea27dc4fb0b8a170c71c44fb9caa171c71d44578b8e351a065cbb9019503be22b80ee891b1df4112445781521b9220ccd5b0b7e359212cc5d1109103be0778259170a212212cc0ef0ba22e1442040ef84b203bc20c85c7044a212220cc0b5016e189c05a8021043e01fc68d807d07c6347c2e1884286671efc67540ef8cba02d4010821f016601f403d8c07043203bc3f68843100e171c1d28d1481df23c405a8021043e02dc03e862701de0ccc1f185c70fd20e9440043e39a2217cc68f43339a4217cc69940ef816a008410f807f1a5a33cc68d80ef06661fa21d3c4e90ace14f2108c2110e3e1f8a140c07d00f61d5a12cc25905020a6e2e888408503089405b80b500421a2c313821f1a8e171468c4259909202d40108b85043e1fa468c80b5016601f403d82250cba301c1968d2a839f050c68241c98c021ad20d8c1f70535036e06d81ce830319dc37e417f8a4a06a209dc38d027505f600a86b682f30c345744177830200aa06ec1b1050100e601c80dc82cb14dc1f5800682c7160411c41619672152c58b415f84ea0dac135414594ca0e9450b4141858a09ca093c4ad040903be0778e450b863922077c5c70b8a39ea075c0eb02fa05e46c140eb9afa05fc70440cb9ace36a40bd8d9c8103020406580eb1236175448b40eb8b9e177c48f40cb8bb6179c2f68b6a8103020448e85e1124d02062f785e916e5000636a80010a0a0204045c14302ae056c67b40858cee1dea040c0010daa15e428285b5010215e428285b50b5e12bc33b874081031a6422f80070a322f1c1ee407183c209aa000c14f02ae15e436a8177129600042da85b10b3201c40408cd080e3338435c8cdd0932014c0658071078e16743928ffb0e9e13ec0128013004e03a40cc81c90dd21b9c36d86c708ae0584042872701150216151827504b21ca2040c6d5024e1232000c6d5129600040af87368003252c60486d50002055c66e4001878e032c0bb85990daa252c0a0819903921ba436390bd0db602041ce8157000216a435780ea80032e2c672845f094a337c1f1845b02c6059400080ef03c60212075cce3028a3342040c053078e032c0bb85990daa252c0a0819903921ba436d86e718120204384807101d622640b28419074e115a357c94b0af216a40da82d509da04ca0a0c14107b2015c0d986af02660ecc00f8013004e06ac20747418e820f72075ccd9087a36e2066c0eb01991d0635284810eb505de3a0875102ee120434e85790a0a16bc257867707ba1d6e36e80e709bd05de2bc86d502f61d0428285af02ee19dc53b8c0b019a1a923a0c6d512961d023acc0ad0182137a3a8c5790b6a14142b386d50e811b6600986d88e9f36746cf843719a51d060bf817b0e6f055c246859d19a51ca61358cd68e4f119c2074725836a04da38bc14f091905066c8814119a512365ca8b9c839f0aac786848c80bf073c13b805e8db3009c20746d597fa1b2607183dc8ce70cc4339469181ca01ba2cdc59b0d21076e0ed82c1042d167607d859c8d8700ec09041fd83fa028c360c309008e08da359c0e704923c5a358c0f302691abe0d9813687fb1d1c1fe8bda8d5b1b8c57446a7822e3b6a34dc6670cba14ea349c1a7049d1a1e753872688cb039402a81b708c91a0e03e82c1018919f617382028cd717fc36c45958cd62e1a289c66b0a262e1c2ba45138cd62e1c33e866b017a02e42ca882700ae144c2a781471c0919f63e983611045099e1b082668ce70cbc71e466b904e161c40d46698d1a2dfa317c05900ae199432c833e891b0aac317448b891a1a8c2454655865a3042328c2a90e261af454042e98cde1afa16dc2e905b6031230cc10911c917f60248ebb023917ee0fb8ae889eb0c3c11b43b980f601e40c84313950613d469d41818626060206ec0dd0131060e1dc8e5907a2385a067c1830ca2033a1a1c67d068517e60ca819101ea1f6a2fbc0490241) (ReplayFast.packedGroup 6 0xb046af836f01fa086405780130dc2358c6ac83cf09460b3402f8d5b048e0f5446f400b806202bc009800b044208ac11e400b894600cc6b784a9001501b613c8d6a8017014c02880fb1aae01cc0ed8f811ef61c4c792802d006a359c2e58a970b82002c195841d0a2204da01ac031018600d2019c02700da12742538d6b0066359a036c0510946014c01880fb1aae01cc0ed80270e263c940368d6300a603ec6ab80730062030c01386c51ace172c602406d81860b0c6af81d1152e1b146b3405381f609ac6ab40338a6a0c92018c053006200d46b34031820635c4036801f003200b402980c5018e00cc6b180311aba014407d8d5700e6076c07485cb094e35640cc82610b821b7c19585c902cd040e02980332062358a043d09f1ad101b600f802d00a600c46ae822d1ac21ba4036405380623574111805280db08bc66240538062357408182091abe125402880fb1aae01cc0ed80871ace12e425984bb1ade35a46b881a50be641340368052810f021c6b580130259021e08182091abe125405880331ac600c46ae80fb1aae076c00f84ad010e12bc6b38d711ade172c0d2837c820700c407d81031ae206346ac8d5d01ae35ac2568d670b9606ec44f4223845a358411782231989082607d8d57041209ae0cc8d58825b02c4096420981f6355c03981db092a00c46ae805104c21b7c05880e900260094139836b14de35bc25c84af1ace35ac096c4370e05014e24a80270026116c22c83e108ce103c6b2403381f6355c07e80e9004a0e74029812d0dbe082425e80328413189c02940339ade29bc1b78032834714d4279412d80a6040c07d8d57034600c46ae805100e6076c0138261025a35bc1048499092e359c6b4853503510826013805301f6355c0d1807303b600c46ae80510206098400f8019005a1254062812d1ade1c446b584bf01ca35646b08cc5079e08ac16b86290c4904b625286f31acd040e00c801f005a031c06b80c5096235aa029c019003e00b46b88053018e035c09680c4806700cc6af40539ae203ec6ab81a300623574028807303b6014c3898f811e4a3dec08185110bda359c2e5841d0016132a081c5e70062357402880fb1aae01cc0ed81a300a61c4c79280270d96359c2e5832d180a0824116822f1ab635840348cc480a703f407d8027095212742538d6f1ad6359c081832480670c1c139403185560cdc6b18019003e00b401880c701ae03146b584b1095e179c6b84031804a3da40198d6700a603ec6ab82ab066e358c0d1832b00e6076c1358d7104ea35ac24c871300620a1c1e68d58850f068c0ed8025055e0eac6af836b028109d607d8d5705560cac19b8d630066359c0128f6904d635c400c801f005a12c46ac80c501ca055c662426b8442014c0d1807303b6006400f8025005a129c38980310d7a10d46b5812d018a039c6ac8d6117920f3438a8275055e0dac1358d5e825b35ac25785e680670aac19b8d63025a009c27980331ae212e42f341db804a0a8c143821f050e0a8c0128f6903b6358415482a683b700b40ed42ab804a087a0edc249198a076c2278d6a854f358c3738d58850f0a8c00c801f004a00b46ae82b5054e0ab46b88d611abe0a1c13687350c410a1e6ae82b51ae212ec6b38019044e10d46b54227856a35c401684b10db5083625b909e809f013c02886c71aa907c625d802d057e008437441d58866359a0d6c2bf1fa9065e3a885b482bf00b415182ab0dd2358206cc227045a356c0348d60805b1d14662802d1ace030405683bb1d41035e06c8d5880c30754143826c805b00b46b58423005a35ac05686b8805b035c6ae8231005a0ac46b08745198a035c6ae80ad00d2356c32a81cd1ac606cc6aa833100c20832016cd59005a1b92030c727093500b606b8d5d0366358c15981ad1aae1d1466282b11ac201a46ad81cd0dea296437883811ab2065c05680bf02563a8419683cd00c2106400a802d0756357c0af81f08937171c3a742b181ae1d14662849b05620b34127449b815a17d20dac1e104e5035e6ac82b1032e055c6628249028635846aa83d101ae06cc0d681b51ac60f546ab8d6f00e61cdc6b5849b0b3e18c43288815102216c43a8c6a30c891d3e74a8d668e6f055c662812b1aca056c6b681431aaa1cdc2178d668e6f14b409346b3818202b427044a381ae3562152c2ab05490ac615883358e8a3312158c0ad00dd09061208d6082ff129c25484a31ace35bc0bf8d68854b18b416b423d9e2e33120edc021054a357c15184c71ace076c21e8cc483b709240ed823d06690a9615282b11ac235c407384b121250cd639b8d54847b092477783350d6600f46ad8419064608f44628b8506c224723a2c1571ab11d0616484bb0c411cde0a18d5884bf097c00b8f168e5335c43798727802e3a8238bc4411ac91c0e7508cc48337066c0ce8d55066e358a37ec1b70b2d097e12f8eb08dd3015407180c48dcf0cdc372c1431aa91b6e15382ad1ac2405c6af46d5832e066c0cc8d551aae14a407d81328d8f0cdc6ae46b988562ff46b246b78f7a186e05880291d6117261b583c4884710dc6624383885e35921bec075179d001606b819f000909be1be8d5f179a1be41c1826f0c350df60db837d1ab2066c78a8d5484df17cc5798d68800b18b42e2822d084601d403980051abe355c354837d0586)) (q (ReplayFast.packedGroup 6 0x1744490426f80961c02041c083000908462178210848f091c77c426b81660a041e042698d1a14f45df865f0cce05da132c66f0ce22c420bbc5bd02ed04b64fc812d1aea11bc700426389b21902130c9f106b22b1212fc36113e1096e0a3813f19b105466ca815119d9092e0fb8232849300146d9827b1b69090612d898a846b06cc1ec8234847f039c270423d891e300c244415382a60e841d28874845f13a40b6422d89a61912115c367158108a633b866a81b3175c06c40c78af6031a113c57f06f503c67a380f0844718042a440ff862a03fa110c0130c71086633c84f68193159406442178bca17c2106c0471da9082e32d8c1c809f013c2df843b086610b469c404f809e082c223843f1a81082e737844d1a69013e0278e70841304fc6ec41f185de0f720edc67111c907562be878d07b107463388618839b180c53b41cb9d8e147a0e2c57b0511013e0278e7c8387067c0d3820e837706ec5bc861316f506ee305861116ed06b62b0855d0aa22bda0d2c57f047504ee282813a834709340cfc2c7043d06760d783c2833709a457441998ada1a5a0c6c40308022b5a0bfc6370d49059e294872482bf057c42d838910b1057e1c9838d10fd01b625a806c82bb016c272415b9a7211ac69b412d93f237ca095c12b025a23ea09dc0490aae1042012c015004a0472096c3ff10b904ae201885c8207011436640fd832201040c740f981f2169a07dc3e5141d036e2eb80da81d308c41c240db8bc2245a06cc5d10bba246a06bc5eb112217942ec8b6a818f193c32b8e9a814b00a413840a18c02176a04fc025002607fa045c5ff1d09021e2048bf680ef1b0437740758c060a82039c3090dde3b6c1eb833b008e22da036c3eb213d017e59185871681014e0e28b4480a301446ec81471a1501460ab814319f1013e2df84431a8500fe300860309bd00f6045815c806b1a647f083c08067038404a40318c1216ec09d402d835e0632006c4df009a3a6a002c0050669002e02d80c500463ac2002c0fb000a35c400580e51ad612ec75883e90e2d002e3948005800a170c6b385c51aba00c400580af0c363da2005c031000a170c6b385c504be3572002c00b1ad60014074400b810e00160188005016212b46b5803f0e2d00160028241000a008401680e3212603646ae4005804200b40028d5d001635840719092801700c40028d5d0d6e35640068d6f0016358c0ce83cf006a35ac24e8032806b00c434840338c5a0b3430380311ad6190c3e187c101b5002e31682cd0c0e00c40108d59058e119410b8d6b0c86066c027849d0015003631682cd0042181c0188d5900aa00b4254819f0d56358c16380c5042e03940278d6b0c86002e3e183d101b500160058d6f0cfa12a40108d59005a00146b082bd0dd1002e010815f1ab200b400580a5033a06646b18d570c5609ba005c02102be00346b084a30c5a031c028802100aa002c387870b1f6e01dc1058acf1ad2072c6ad83f1007a00aa006c02102be015401680e321761ba46af82bd1ac60cb45e686f514b200345e686f11f3207446ac83a104ca185c0e1837c801b002c016800c806300846ac8055005a017c6b080e300da035c6b580311ae200cc25684c7057a0b842708d630d5635bc2d480528067088402f8d610496356c1248d5d005a008402a806d01ae35ac0188d710b8a2b3c37a8a59013e02840718d59001600cc85d86e91abe0af46b1832d079a00360068035075500ce6b3822100be35841258d5b04923574016802100aa01b406b8d6b006235c42e28acf0df21cbc00584ab095e35a46b788330a2e1444019406d80be35841248d5d00aa01b411382b51ad635c40f8808680db0084016805f1ac201540368d71006207c40438d6a80db0084016805f1ac201b4374849504923574028824b1ab608846ac85c5159e3edc0398f81033e35bc25786d5097235ac0ea8d6c80e720bc6ae406d80be35841248d5d0442356415182bf057a0ae46b88d631abe17140ce837d02fe014a02fc05f1ad603942fa806d1ae218b4010805500be35ac072802d01f612b406282a309460b341108d591ab603f46ae8683058e0f546af829907a201cc03a827704c61f1c7d3861512bd03f631682a3094635642e281cd04161aa47db82770e1e357c2c482c31ac501b6010805500be35ac072802d01f612b406282cd0592093c02f806c81f7017c6b580e99ace04ac1c1405f9ab21b9402f8086818f128c3574087886a359a039cd59033e35bc36a805280bf3564005802d026614b4029c15b1ad9013626f857b09c100d61b58ee91aad00ce0998d548063039c0d6400b9ab21b940ed80e9004e03ec6ab80730062014c0058d71057e0b2c16282c91ac2358c6af8d5d09460dbc02880331ace068c6b7820d1ad229bc2508f2c806700c40058d71057e35841648d5d04520b2c6b182c51abe0b4c018800b1ae20b246ae805101f6355c15f8d610946014c061807303b6009c7db8f81093e021a005c0330de200c40058d610576357415e8d630572357c01a8d67065a14fa019c0fb1aae00c40058d61057a358c15c8d5f06de0aec6ae81d10186076c0138f9904ca17cc043400b801600d46b3400b801635740198cc5047e013407d8d5700620b1c6b184a300a601cc0ed84a70e261af41e584a3054900ce07d8d570062002c6ae82c71ac6) (ReplayFast.packedGroup 6 0xa84139829e80af015c03a827385b209ca135c403143d02d605a826a88b303bc216840704cd021e18682c9010e06aa226c5430b6a156a223c66709da13ac02a43478afa0d1c384443f836e1e4221dc37b05230a443d14155826a1ac42768154870b13ec12942cb85960e4c1c4894e865f0e141974433827a190a1a5c04306950b1e178825504a6187c16383d6824b049411b442d883a07e40f9801a884b08d41ec81b70a81108e333830f022910765748233022606aa00dc1ab003608da20cc35506ce21d20cec30b03de10240ce851488130c2c0f78723041d027e5748237013e1672173c1b103ee0b9c34943e18c061bfa1eac4250b610abe2c682ae879f16645db8d35088235021e0c35507810f2e0d582c9046d0f061b088ba87772574561825d14c50eae1d583890726254a1d5c963071a29a21c2c389072625321c1c39b03810e065008a8c86fb0afc129437b8086011c0ca40c587b216bc06285b486df02b417c436b819610f421a8bb119c10d2e04a8ac90b590ce626b84cf017103de76080f6866f1a6401b43358abe154c57c432f92ba0e3453142cb92be0e34532422b8bb21794165822a85b71924287415f82be0b6c1c7839b128d0cae014801703fd004e009809885970b2c7708216864713a42a0431986121bbc0fe833a862b07f40994301815a221200cc68f06d20062099c33f061204cc07982368593046416441038912040c24742db872a057a16bc01b1db50b362cb8a6085971a3c06b42c9822200aa0e8c4e703a103fe07f850c8573048437742b586162ba40fc85150e9a0ac607a811c845b17fc11642af8af20aba117c567045d0abe2b385ae855b15f41ee83d90e5a1e440db81af14c21cf40c880fd0ec9024e049858303210a9e2ff8bbc84fb09743cd41d59276075413e42a58af629ea151c503046d07860f0827085130bbc16f80b8847308e414484ed09d607ec0fa802a825b1d642d8400f825a051c007846d08d211bc666427988ba08fa127c2510d9e093a13bc1170a3509a67f987088433298405c80e10e1101660d7805914c2121447b420d835e063a04dc0df0135000e001826882ef000c0bb420b800608320eac00303a9080e001881681f3000c07c4201800628220f6c00305b5073600183008357000c23a4187800606aa0adc003030d04e600188548243000c0f640c580061b4a05ec0031d8502ee0018ea48173000c062402b800600aa055c0030c1d00de5e5803680b7073404640598eb2298202bc60301260a7a02ac0030271007620381a48037000c08984c2803324741b088c4801f056c66540038172086413b8003001e2e940f782b90595003e00d82770032003c158856d0241000e13b80550006006c2b587e1003a208440f85cd1039006e13b805b06a5000e13b8ed9174a0a9402b80030035015e13b8ba5170e082c289405580ae015401e805904ee15b402dc2d704f1016602c85110599016602c822504ed016613b8201174a144410c80bd017602e40558019001e197411b811d05460b2c2be83d9173e0a4c3c882b5055a0c54312805b00b20a9c26f8331011a0aba100c019001e04860908b9a800709dc10c8003001e0d6c2be83dd0bf22e0c3d3401b84ee2e7c0078019024219d400180bd0156006c3d282c904020ab4006820285a710c472142cd8b2a09da158c69704ed016602c80570562055c0a38dc8858b050c67d42b180b2015c02a8ce9028633fa143c7a7032909e602b8055007a2e6c282805a839f15cc01e405b84f2016c02a8b7d056210ac22181ce84ef0a1c165821904ee0bc4425883f0b9a211a143c277050e0b2a13bc2c50f8a0b4c18c805700aa0b34334827686330b143e2805700aa0b341aa87b30dde19a401e82b50af215ca143c21905e20c8c18c82870647173c2ef884486330864178883c862b20643f742cd858a0b343e242d780062e4c37f84dc85a70d543d942b180b6015c02a8be1050a0ac46fc42cd86c21ec2105c58504150b2e1ee82188593016c02a8bad1b8a36f42188ce0858b0da441b428985120c8a161c1170e62199c0b142c1822e1cc433382d4856b0864001800f00360ad43a142b98f220f6215ac3dd052607fa159c5ff0e850806007801b040100760018675055a022c1a887b5003a003c20787b9080209e2153c2a70fcd0ac62218cf0855f016c02b88391076106c3048dfe855b0864055805905e20612155c66702a90aa608b81628513199c11c42878baa20e203ac09300e9082e02d805900ae082c3a54267822e146c0b14219850e202c154828904ce0a1c405800300b6016402b8055041618bc10c83190e9a0d9c4118847083615cc08b87af037a34140a38dd083af19c40eb428984ce0a1c405800300b2015c144820b0c5e08641b3805b00ae015441188470aa2106c6a181471bf50aa61b3834d0fe5099e14382a904ce1f62154c35910150a1e1438288854f106c3f2805b00ae015400e800f08221f7c2018d35028e37c2152c56d1746144a151c0030032003c1ad811c851302ec05c83c300b6016402b828905460a9421e86731bd10a9602c805700aa34541988cec8547016c02c805700aa0cbc1968ce9087a3772144c80b0fca17441a687e6850f02ec05c805900ae0ce4105862f06960f0213cc05700aa0f1c5d542778aea00f213ac2750bba17a45b64275923a)))) (q (q (q (ReplayFast.packedGroup 6 0x409c826b00e619e419583d7035101ce00080c7027209ac76d81a500e6141407f8ee1064d03fe2ff817280e704e41358edb018e044418480770cf207fc0b68ed90cb6197c331807301fe0c540e9823b088d07fe0008ee102720004135867903fa0cac0d4c207079e025e16c83dc800309ac1888391018e04e40ff804b035215e419881f100aa025c302874301a2000406a433183320202188c0c703fe09ac09c81a91db2035a0d4c5790a0a3b6c11b83910cc212dc0d441ff818e04e413581ff02da0c441c8844706610e4614087e2866305b432d8ecb01010c460b6865b1d96198c32f85790a460c8408881190cf203fc0e980ab04770e441898565098508c611883510a6907fe06381390ada035a0d2cac907b904e613580c70cf207fc3778ae903de08cc330830d0fc604641e581a5027214141f4850706222f0a09cc1ff15d2198406381a5045209ac37781ef0fc6199c24c819b0476119c351831302721fe431e41398b4212b409c42a3801e23420d2c0c703fe2ba41868233023209ac37781ef0fc60f2c33081a50a0e101c0d4c6050e85069613581ff15d20c340f782710cce031c198819b034a119c26d804f0352020412883e30e8221e422484ec850b0a145f182a309b90e3e23b83dc866307fc24c42a382862f7c67841ff83fe3b84151857509210c96192838f0c790c961928312854707fc1518b85058d0a8e34b81ff04d6031c33c82250cae197411b85050a061a9419582a30a7d090e1988242854718ec1ee41ff81ae1a5c13580c70cf215d40ff81f903e60f741128b850cb6195c32e8659070e08dc1e585030d4a181428284b3054611da259c12708f20fea0ffc0c70aea09ac25484a10936089432e8237023207fc014853e8937012c282870084d70b9413586ad042d1266356857484d7031c13582e50332085a151c1a9079d09ae0fd81f5018e0b94396849900fe06a41e583eb09220a8c301826a893312641ee42a38aea3bdc1514499818e0b94149888f178e0a8c248c697042d0a8e2ba82250d6a197415144678aca12ca22bc51b056d10362bf84908487090c68c85c31a3d0cc60ab81471ba2171c6e4426b89b60f3a0e7c26b1449031e0638ee10962073a0d1c2f10345073e19886ad039d0f8e739844f1a75018e2f4822b151e2dc44c5825d00c6349a024c04908210cc606383311dc23be21c7c4f317850cc619884d904b10cc60638ee106421cb404f42d989a618ec5fa8871178d090e2e2845683b3011c0ec41d183a20cc41968dec83a31e1471f40c78486031c0e88879044a19740f885f515d10746063840d121e031a0b5cb1b07fe2bc2063c0c705ca090c15a816b03a10b4e16984f483a30b645ab849908ce0e3c0e8849a818f090c063869710f1031e2b986ad0ae6031c112865d013d031e0fd85730ae219e41128b850cae197406382370816047407a802707c614fe10383ce8a6b003c513431f863e1042294c49321710f5e60d8eff07ad145e01380170239144e36882328a1f0af43ac83c489ef2fd40c386048487090c06b41cf839e13661cd8309093908fe256823e881b08cc01d86c91e2d0e461fa8ead114d090e33c84d909622e1434b82250cae19745748237008e0d4c08e802701ea081c1f18391081a0f3a118c24304610f8e5fa83dd182a0a4c1b7423184620f8a27ac4f51a39034e06a814301a513d668b842b1a310b4e1698443086e3902169c2d31c8d13b66938d530be6352a1f1c3e31a351396129819f07ad136633c835303e22e1434b822505ca18741cd86570cba0ad4574823703f217d42b7811d004e104410383cf17ea181423c84d908920f1a26cc4d9085e1392199c33302860cc467f44d99a4634f42f98d36850b051c26c828489cb34fc6a385f31a4913765d4828489b3110c2188df88347068c1eb44d581e20f5a265c049009608ca263c5d70bc22c2c525898514022a22261c551104911de3028477091505c60b881490856053225fc5f51d42046411944bd83e2025225bc505092b101c24a44b38ac2154459640558afe111c0d282d5080e0444043805489633f3477c82328953030c058875c8237306c1b88ae9023608ca18ac6ef06120ed418a41338dde0c2434583b3076a3dac09944a79e66263a252ca7304ba25ba251c25d12e1128611f83dc893f030c7d5449d95d208dc0238e9e89371734598449996261734586438f966e2a441c781d0892f012434a8027023911c63dd83fa88b7116c119446791561734457436f87ba0f643c882bd06dd0e46112865d018e027a0b9c4d302e611c219ac39108ce266214fc09509aa16d2139c33504e509d613a829e824b1c140924495810e08da23ac5770229108e32e8577084509be390811704de099a237c35506ce179450a439187220e4c494446d96de2f5c5b440f781ee0472234c2bb043d0e5633c8378866b0e541c4887284eb0e541c98856810f199c043405b8b06016a10bc21704e90b062c082c084cb19b4132422789d6089a0b0c33502c1119e1cb893c88cb06fc509445b80921b421cdc6b109ea04d216cc2d907360e3444142d992a20e3c42f42a1822e1d2213bc27712ae0e3452e427787260e244a44089822e09dc044429f90ea0e6c49e427393fa0e3c43a4091812225841c68a6681230e4c1c4895080eb180c0fb824b0bf60c3402b86d10122) (ReplayFast.packedGroup 6 0x2ba402281f70101011600189430cc208dc57480470cae1a6432f8001034a0dbc0f98009026604f457985770a0a0f2c0d681708013001c0ac80f118360022001c0011712000c396804500061ce4040400380020114346830900ee3b6c37781010cf2046c06b82f1045215dc74f86cd0006008c20980ea80ab0c2404f404587ba018c043810105e20bac1c88af3008a08cc11b8ac90256023c245404580c60bac1788101010e015423d8045008e01e4047c32b0ded01e6579831f09150116043800100aa0112031c08700aa01e4031808f03360202047c08f008e188c0764079810e0154080823f00f2068c11b812b01d9068e0808055010e08fc579808f1592011c0d14079802201e403f81a38c46122a047c001008b2ba4333865d0089021e1ee80550002021c047419385d6109405e408780aa035c77082eb010e0c8404f408f884608da043c00108462ba202ac101000215fc159819300aa068c5798087011e08dc0958bec811f0004579857f056619e408c8111011e3ac454581f50951023e2bf84070656107c0d48707011e0032043c57f034600041198ae9023204ac043841f094206a62448603071d068e14081a90fc501560c98101000213a433c838700aa12dc2958bef0222068c105832107e9068e574830d034613920c9c1010afe0acc0c98080835b117425041a98c061b5a0c9c1010afe0acc000838700aa12dc5f78111032607cc09084e505be0bbc1e786b31d3204c410083230cb2174a0c9c38700aa12dc00084e915d21994186808707f6139413c83ce8203064c08040458aee1b4400b85091d62011429d41018202035a0d1c2df15d20944186821e833f102c1e740e995d203a41868370819715dc1fb80ca833708cc0f984e4820304040c9cb89000105fe24f83d8820300041ee82f105d604043778edb02370c2404f868d0cf213a40ec41018236040420580ec82370f74171811b01820f643c8806106161d3406087731829046e1ee82f105ea0bac1c882e3017208d408d82588257132c0ae411b87b20f7417882eb05c60bd41c880b9046a046c080809b0cf2073485c8f19007a04ac281817f04620a8c0b6890c82030f7417a86790202168400083d90f221d342d0806b0326140c2bb41938d76118c29c40038d1a0cfc0e9800307ea104a0beceb1009d05d6579869f0cae197c2d48f290a8215340c8417385420fdc0ba414d829a03b62bb80ec81df15f436e80ef14c1058e2da85af01ce1b7425784de829b13a41544149829a10bc0a4413d95e60454013868682670ddc013831c825714142fe41278576077a080c6dd09b503be2c6858b017903b60258451088a112c69c40eb86262a0c5ea40c781d6031c21884431cc903ae72f8d29086e396a065c4db01dd00160658bb5086203ac00280ed02f6366a077c40b009503b66d384311b510116060806a80030004022890f04650006022800102263f340f88ea080c31bbc0f783c4808b0004099858307b201143a682370202063a022c127170a0004022812b024e04cc0778571022603b419083d907ba0af40308189182a089432b83c506b601660db805880c300040958127026603bc2b8811301da0f7460d839b0b060f6415e8061127606440d78fc9030e0a942d8813d078a1eec0468597096a090c09ccb6902da292a076c3d907ba24ec2c1841d03de2ba433386610cca0d6c080819101da121c23f84710b6103be07784b704cd04ce000813302720f742be823308761c2209cc0010226049c09983d907ba15f4022867902720a440c881af0b460a4c302413987b20f740f78ae90cc20d6c3d388f7020306bc0804133800204ac2b88581022e08dc330874304ce132c14383dc82571a5c093c04501ad02160778117092901ce234825480c712b4250404b87c611042248d4c808b018c000804b008a132c039840b08223b841ee83d907a600a41f58bc70266067a022c0010ae615d402280ef096d011608b8581031e3b8433c86d9008a0c9c5e58f390e5501162c081170e1201140be87310eaa198411180850a1604aa025c0630002012c76586570cba0f4c11b81170815012e0318001024e04e408b82c100960b5209cc0630192102c0ba82b2824f018c00080ff8b02160c20540638002018c07f82670f5a049c530857081ff018c33c80ff000204e413385711dc20f741ec82e30266087416c83ce827300042b9857501de045c16181630e1208e432f837b0a1608a43a1812b8b621e9c21983da80c71cb4031812b024e04e417887f90c8504e619582068257000434b826701920c4a031c0ff00021a5c13380c902ea1d0c2ff872d03aa00bc3778ae9061a0c4c09383e30326032409580e900c60dc432140638906018a07fc0010b0215f42b88ee10e5a03fc00085810afa06b4351832b064903fe377839b0079012e32f84eb009608a420740c79a5610ac6974001818e000425f81f1096101ce11286970cba141411b4001818e09ac09c857900021bbc57482330722198418681190e860f2c03984070c0a068c0008233018e01cc282819b042d01ce00080ff00e609420b6c333028e055c6e98dcb0be6376a07fc0c702720004574866702da15b410b407380022ba418686ef033e0f62000c0011dc209ac00080c7027201cc24d804b0af20c9c14f80fe80e704e4063807302da196c765821680e7)) (q (ReplayFast.packedGroup 6 0xca402f407d80020ef4005846f04662ba44d781190a0a140c32e81ab044a03b40068ff301ca02b41b68131024a0ea423780ef00fa0fc44528ae5105204aa03ec07d020210ac095c82d1b19040670981431bd103c607784350882396a077cdeb02863852076cae90cba08941198505061a199433085030a020464000867900c603b423d809501de0932076c575077a11bc1b683a901e2032a031c6dd04a9002e000800b00870c2c3a6819d022202fc04b400b8016006e34b80d68017002c00680ed03e607e41e580e51fe6000400d848d01ad006e01380ad026202c40af846f0cf20c84282806300360c041de8042803719642b4852b0ba606ec229801a80c7009c09883bd00f20fd42c98063008701c40218100801703b40f981f90796002c01e8027024f000409880bf0247026c1c2400b81da00040f981f90016046e1de808780e2032a005c3cb004e0ef433c8135026215a4043852f01821acc784903b0642140c03c800b0d490436086800c80e702fc056807281db2ba4119811901da0034186810d815e087c12741019bde050c70c40f18a5a04cc1fd40ef815e087a076c23315d20c3408c805c81d32bcc14240c5877a014406280cb8196055c0a18cec819737340a38d00818b0e8c2f0818d078e1aac69e40bd877a031c16983a302a60cb405e8be3178a10040e740bd879a1192001c679001a3fcc07180af0005028e2b88b890aed027e2f085d114aa0d345654071828a17441d14055846e1974333874d0cf209640068069048e02bc0c181d100e2015449e409b817e02b417d409782de1db2047c54d0c9a0c1a043c3cb044e027426d8237004e02ac098854d0dd602b425f807702ba14b415b4077877a048c03b808191c201f620c887d069a222a03bc36b02a500161de800502a6031a039c2fb120d018e098859306450186233827f030626042f2895c80bf0ea4063405d80e6093a029c10d03b5010e021805280ab092409f8d791bca09ec6f1404b8b9a2d3a021c04300be173444d404380be173459f401b96b201f45a7400d8bea3a8401d8232800706d414c40018006243c000400987ea14f2001c3dd00021bec1194001800219e400180090dde01dc006893b0afa0f741ec83b50766006c34e85a301be0a4405c81870b16298200dc3d907660ed41ee81d512761bbc33c837901de0a4c02a81f10172162c27b8a60801b000400480030d4e00345c28042801b0024000868d044a00347708216801b0024000868d00061a9c18480770cf2012c366801b015202dc0068b850299006e00480770612000434680030d4e19e402586cd00ba006a025c0090002000c353830900ee19e40258b850d1a1b3405480b709c2008c2bb817c8097002403b830900021a3400186a70cf21b3476d86ef00c207640518663067e13042998ed90095018600480770612000434680030d4e19e4366842d00bb0fd45c2804b8aee03aa004c003000200240ea83dd07b2012c3308f3d15d2163460d8a6102ea2f1a025c0030002002438e83d907ba24ec33c837901de01640258055054a006c14981ed03de107c287819e80ab19e449d83dd01de0f6415e81d505f2039c06f8a610e12148429381d900c1012e001800907ba0f6415e80010e3a24ec21681f1004e13bc05c81310b16107c5308541030e080432c840b0ba5002600080030012198411b81171712010e2bb81728013002439680011712010c1ee401b883a07d40fd801a80870024001867900ba032c3908293030100b62648a28801729f4245860480130f7400180010012002c02582f105ea00b411b8113063e2e242bb8679029a03ac35d85830db900b6004804b05e2000c1c88321065606ac021802d061605fa016c0bd005a0f62025c0011712035a022ca47150a2d7c4c38982801f26240078a4e8017000c2c0811704ce132c0428291032900261c8800300021c840f78ae9083a199c32e800905c60bd4022841f00160f6437681b70d3608942bb404585e205fc0c9400980062ba432e8233021e0e443908001044a0022007cb0f07022dba004c65d0cce0fdc2bb8475047e04ac02540038002000c2b58009001e1ce4022400f8012003c00180010ad6015406b4009801e19845748001000615ac00481f7008b1cb404040098006003c3308ae9046e0694000865700122bcc022800f15e619845748237008e0004001856b01ae018c18f8148808b0abc03583a6801f0f740078003000219e4022868d06121bbc24e888f067d01162b38579045e01141ab86a4801f0f7404382eb00060bc400780010722023c1ec809f06160c843c8823504b1003e0008003010e0bac1c883d90cf2022c04d82e305e215ac57480610cce197411a858d084a049c34d8af30256025c07482a3001e0d5447e408f8ace15e40624087800600042b580d6808b159c2bc81628007000c32b8225008a000c00080d70e5a01563308ae9034a13540318087076a0b8c3308ae9034a1a7c32b869d0cbe0cac02a81fd178e404c18e86870936124a043c657063101e634f869d000e059429440638cc208dc574804703ee12f417880f1117101160018661046e2ba4023869900020f7460d8bc7008a0ca40bf889d02390116001866115d20f7456482370002011477089430d3e195c34e865f001204cc09e8af30aee141424984cf03261352022c0030cc2) (ReplayFast.packedGroup 6 0x141338001077a019400383f3005201a403585fb03ee000a035c3bd00d601ce00785d7098e2da2035c4db0bc21744576818d16ca131472f405f8756024430482ca8083018402e854b00bd00f60028001077a0104003803d0cf203fc2058117049607a2020c3eb007b000401e40038cba000c027403d89b60ef403880411cb61104732401780020ef4002803d00ca001c035803d0de6001401e8065097600a41f481a104ce187400b82250cba08dc23e86270b220df200bc029028206c4000846f075200a40a083e9002e12ec1de803b1cba393423e86270d76026415f8e5f1b1a395c235827b12d9019603f83f1085900f600083bd000a00f4032800700d70a9c30e402b951e29444c5802b1621019601e80050c3a019477b83d280cb0014000803d00fe10b423783eb04ce0ea430e85ff077a15dc1fb8c99177900f6002803d00c71a5c112865d046e045c051405f874601840a2805d09ce16dc16d84f8807b001402f8089081603ac066803c80bf001402f81f70e4215da02fc0050aee045c133858108fa22340ca40558cde015202ec0fb074a0f9452f403d862e084473984351ce100ee01d803d1621006e23783a9003501563388c6f094a2c32027c25508d2094200dca8f14a22dc4182801a808739840218e50809b00ec024c5d10fee2dda021c16b0076129401ec3ff08062baa01dc40108062b62015ca0116e1009653c85b912e9006e54781e3131500461108134801706fc0de8abe800b002c002800d01c60394008819700350046002800d00ca004428981f7000a0034056800100ca004401d851301ca02c418d8ff300f2002c01580250ad6089432e82370a2e1a5401e4041886a10bc72f403d840a01c407840258076144c015867901ae022c205802480770c2c3a682b10ed90096031802480570884098402581de11046f381431c210046002800d01ca002c2b3857907a90016002830b0e9a07bc0fc85fb0022047407a8514803f070c1294011800a1d34088830b0bf6000404b80bf0339001600580050022007c05980b7007604742bc80250ada15ac2cb85ae804b0014478803d000a004400f803b023a015400540058016017400280250bf607dc12582e7061e00f436880410a2e116c03586eb015a03042d9803f009a191c26f4025800a009411b865d1d96000401282370cc2001400586790056022c0a582330ec60ef42a6846f07520202015c14b061e049a012c05d0a2e01240028025007a017428b802b00161344002849d0d6203cc333865d1d620452012c05d000a0092015c005009e017428b800b0a1216ca002c05d000a17ec32e8225049607dc22d85fb0cc20b9c00083bd001615cc1528063005616ac063852d019500ae03183bd0196059c096806a800b002c0218237061e00142b5805e800b010c11b830f046607cc0fc802b0cca1974330866700ba002c00086790ae609640988005017e102c0458122800b1534296813107f602b404a800517ea11e409940438016010c2b586b100020ef40658069800201c2030c3df0759010e02e8497000201741de800b00c2010c000849d02ce01ac190873d01360952030c05d00c200041de804280c70e8c2f283a880c315cc00083bd001619e424e852d00d61984190846f0752031c2d580630eb1010e237804280bb002c02e8061055608da030c00b00ba01840aa803c80c30174005803d055e01aa02ec00b0ace017411b830f00bf04d412c405d801615b402ac567000211bc1de86b100870ea4065400b8002002c0548281016a003447880cb0fba1fea01dc8f104b1002e000846f001617ec0fb86670cc2197418580030076010c765805e8087002c12581f7007617ec33086670616197400182e700ea136c22d8001061a15c430e8043050a149406240438ae214b403580bf043e136c05e403b801617ec33081f70cce0c2c32e8003049604642fd830d03ee0172005c00b056a002c00083bd008600ec11982370cc219741878061001a3fcc0568ecb02620fdc02a40618cba0004765846f00bd00ee00083bd08de0184006803b181e038c36882470d2e0fdc0c181d114390186000846f0d2e017e1fb83bd075234c40ab8e16804b009401e40438016028a012c02500021274035832100e5002e00580010085002e00083bd00be1a5c0058233046e115c0fc86670cc2197418781ab07d2007408a809d026a119c02a400b80be04440058fcb1e1201a2005c1190222002c02f800100c22f04043807d03e60484055801d00ed01f65e081110cf2018c2bf80778b4201a6098803c80c30444000800b00be11bc030807700d200f2030c00100be1a5c1de867915d201f433386610cba003407181e1015a018408881310cba199c4494077877a04d43758329075201da03ec11100020ef42378ae90cba08941d4803d0dd601de2cd8b4680bf002c03e81f303f20f2c013805f044e027403b85a102620964066c0e5001901de00082370cba089403482590aea009c2a68ffb0a5a01da02fc07d03e607e41e5802700161414281805f1f96027404a8f090bfe135c09880e90911017e281807d03e607e41e5800b000219e402f8bc1010e1b7408d8027026202fc1c24087877a029c06680d501a205ec0a9405f80fa07cc0fc83cb0002002c237805f00d3003403485ac80bf009c00083bd010e14141de81350a5a))) (q (q (ReplayFast.packedGroup 6 0x461b483c0801f004c386400d8afa281a005c3af06ce0a0a004c00304dd0016001821b183e05e2001c02f005208ac000800500061ce4005868d00121a9c132805f011a11840dd8ac7131622a41ce83930f25002e00280031db6041439c80290456000400486a7011a2b1c4c58b3516220e4c2a581d6801300e4002c029000219e400285830016003400183091db61bbc346811303e6035c2ff800f07720b5c07c8577009205cc0bb83f5007a002417684cf025e164a007c0290bfe1bbc1848001072a134c020863d1dce0cea006c00b00520014115800100061ce476d86ef020a09940f2800d0022156c0078053005500462ff8edb021e1bbc18483950082195c286400d837600345698a9b132e2dcc5bd8343074209f2006c0630376003401d80110b9a2ddc1a183a10f350046006803b0482173412e8b76801b2a3c5b6898b16e20b3c018400b80521164002c0d7000a002c0228003061208dc0fc868d005217fc000867901ee1274036833d1dce0132005c00501ae00040018739045600a40288105008a07e4006855b001500362ff857b003d002e0af82650f161cfc01b802b00160e840ed81d70c960092002c0d7000a014401080030dde04640068245042a07cc34680290bfe0c2439c867900b6007416484b70672133c019840d025e189c53e83bf0679003600186ef03e61a3401485ff06121ce4000867906760cfc26680b5025e025402d801d096e00d4267801108190016028804503f2000c39c80d7005215fc2ff800509a601540068492800b15fc00187390456119c2ba80050b1e101471381571aa10106122822c80772a5454785cd153500de53a8a790f062a1a014c029005f2e14001402980d600ec18585fb000600a402f80d68053000c115803b061617ec0f7806b0e9a043c08281f30d421a6400086790a2a00bc014804103162d3c02583b702b6113401b404b80ca015c14e804b02c1015e02b83930481015e0298b171622173458e403b80062e1401d4049848e015c750403b80061ce403586ef03ca1a9c1158001007500ae271802a807700ec007804880d701ac01cc74d061617ec0f781f3007101b60018309093a0cfa035c003170a0004115804500061ce40f2815f00922d3c20085d115dd01265a7866f1d560122034cacd069a295a032cad300c72b1c2e68acc80bf1a3423083b7061207bc0f98029050200bc0ad8a610b16080c22a405b9db604442bf86a70572101c1b6834b0ddd015e266833a807b29f4081401f80aa007c179803c80ab025406f803c80a33b6c001404d848a18fa022c6ef0005010618481ef03e600a42048215068100f623e8262803b13a400e82c9177500e621c8773005302fc136829a8017222c4b28abf155a002c1c140278a9a1db40d983068047083c14d83c2801b00341ea823c801f008c007401f89a63a741cf823c8037006c694843d1cb5006e224842f1a550046297886a801b117c03685b0800b3f2c5e08ea1000a123c0588407213d00167e58bc10925000e0008679000a000c2be80270022041c0ce830b03de0b8405781f3001a007a008c005000619e4013801b0022022c32b8661044a08dc08b8573038900460008003000a15f401481f703ca15bc00d801100720664112865d046e041401e83bd0082032a021c449089e397a01cc3bd08de0ea401c811704d20112015cb1b04ee0dcc58b401b800200140018679004e11bc2b583a9077a006c2ff808b128a134c00380a7085a11747f9871880370004001856b0052001423783a90e3a07dc2b781e5077a102c01d8e4d00ea00ac11b81050076099400d804d0ec2105c2ae84fc805707e40fb857d061e0c840c7802b032900e620585730192010a014c00515d20c3411981130051009e013830b03de07cc0e1874d000a023c00080030bf61a642be86790a2a06740b480af0186003406b856b06b608142cb86050b62016c240847900a2015406585310c3a04e402b8a4f0c2200e202bc34d02da2b0a02ac61d0d5600e601c8157058900e67118e2508623432013c005000615f401c80d7004e1232022c25b02a1009e002800301ae011400083bd0afa15ac0208105022e2ba40f2803d004e04d406540458dc6035a020c00d17820f5201ec0610746100c0204039877210b2015c099015a3ba2014c10d009d008e1c6839314d5000e0028003061617ec017401781862282001c00500060084216400f92aa0e244b2400380060b9c000800500c6005c23783a9004600a41de8271007a0fa41f6800f0056011472985d100ea015454a400f81fe045c16a84b7046e0bfc01c8057001e0fbc33785d11322078c5bb40579cce10f469940398072065201ec02904e2000423783bd04ce0d4c1d4802b007a01161f780450ba201564c88b771402295a022c399163500f67318e53080601d2007cb6d0c262dc2001c029002e00041de8005000600f40528045010a01c402a806500be1afc3cb800f00ae17842e88b75131e2a4c5008a5480cb0ef4729807900e5011600b8003000a01a4022400f80d6003a022c001077a00a401e8267014a015403b832f001e011403286bf099215543b787970f0e01ac729863307a20eea03cc5d10bc2129c5ba40778002027a03acb1b094629d2035c60b158611b4526406594e62c343d0896e80af0a34278403d83ee015a001c03d07d2) (ReplayFast.packedGroup 6 0x36003800500520034008856311b90036000800c800f0014006834906aa0d4400380011195001e1a48355000a000c48040058052003400280071dc2003c52a85e11495003e014800d000a001c77085d71485001e014800d0002001400389a30bba22ea003c02906ba2352002c349000a06640068001044a19ec34b8543000e003c4ec88671392042400985d713b5004e000800510ce066408f802905e21cb4163822d125e3fcc04189c0801f066400680010692272c1a4800d0002003c20d89e0801f139c0948005001a000434b8543044a19ec1a4851f0e8e1c6c5108868800f0d441a4884d118e014400388be801b0014014800b0d2e066411285430cf60034001800f069a0d4442788e911de239c0198a210836139c0e5400f801a000c01488d506c62842006c00d0052003c1ac899c801f00a4508400d86920d3443189b1136626ec003c4e7144204a420d81ca800b0034005800f015e004c2fa856b005202fc09b8007044a081432b8021002a000c1ad8005002e00641b188d90bae090c31a88da8033233c2ee8a16802f0d341a888ef0bae090c31a88f2802b0054014899d069a26d200ac02906920d645084013801a002c01482250cba2ba4009835f0bba00c2009c00d0016089432e8ae9033215f4009804504a9004e006800b044a1974574800f05c200a40358068801f00a4003800d00161a5c01082250cba16a42be801d002601ec00780ad01ce039410c838500a603d40898ae900463ba2007c0290afa001c006800b0042089400e801300f615ac0cc8657001e081432e80b9007e05a400a81951782005c17d83850071005e00580290c7600bc1c284fb06ca10a400d40159fe60624242823709be18ec0294013832203f40708062801f19d42be83c3077a0c6c0b486a500be0162006c0070afa0f641ee81d512760af40068a61036e02e437480df032a0d1c37e80010a4a01341e7400d801a0f641ee82bd1276001c01480e7039a02e4156836f035e024c26f400d87b20f7415e893b000e15f40f882e505121bb410681b7035e29840c8800d1782121406985190d49001e2be8029016e030c05880c1002a12bc0c384d1095a001c1ec81d51e7a004c172800d0a9a003c00b82250032194c3028a768033061c2a085730c0a060200bc007018602dc0608015030e004c17284d10afa181400e4013802a134401c40078032005426880c3018212ac0588029001615ac00b8137044a001c32e801305fa08741b2805306b62ba411b8047003e008e01d8022803f00a421480ca802700542be84ab001600a400b8007033219d400c84d1018202c40618003070a0bec00986b5009e0944145829500921c3200cc0b100b9005605880c30afa00a400c8041044a0f6432b865d003e008c35a81a7007a3a840378015030a0a2c136403d807a00642b583cf0f5a298201ec0290032089402083d90186197400f8023034e15f432b86b5033202c4021818500a62ba4265803b851e303200fc01900820f64014856b0162030c00f805d09f60e141b284290076095c01e4053805213ec1c28374803f15f400f85b0808702c4061802f082a0bea00fc01900820f6434b8543018200a42b58137033215f425c801f0006011402d401f818202c406180b705ee02ec17e40198052002c1ec83dd14c210fc00c800b8016010a00cc6990162019c53080010a8612e42c585730cee060400c805305ca007c1e7805d9fe61644384401f8afa141427f8709031e007c446405387ba019c032806f052a0f3c282870880330f741788337003101062be80290cea15ac34b8199002e127c53b8a6100021eb402080459fe60112020c00100a60f3a010c2250cae19d4014804100420ef415683dd06f201643c840218082089432e856b00420ec416640218afa00a401080bf00b901062be82250cba15ac020830702d201762cb85b0808315ac01480410ad6066434b8543040a01b402d403b8076399421e8d2e80b70f640148a6104b2032c2c2810500ba051403084e700b60ff41e7406d833215f47f982691f9a000c022406b8ba21f442f083f9068a2b2a034c2610bae14da032c3dd07b20af417c4063890a00fc3b2405f81421ad202dc5470d09015e02b802900d1015e00089f700520d2452b4055800200a446b834d11d9014e09d83030815002e001800a80a30d441a488c0809b14142fb404984260774011400b8052002a022c195032203d436140438052033a020c72514c100f60218d2f088234a201dc44f086a34aa01cc0390bde03642f48b6a8073036406d891e8067233c09488e8805300e40018029000222544844019803200ea018c031006500ee020891c8073011401e804500763b8402280390052097a022c029170a01045c2802913e62e14014891d008a0122025c67f084101265c28029114501165c2803900523b845b9404186ba27ca01ec029003100ee014838a80732e142f5402980522e1410b403789ce1a042c38037029e050c39d8782806f139c2d285450ea604fc0dc4033806623ba018c363006100d62c3868110063e92019c359118d00c61ae89ba805f0f4c205402b8056053c104402b9b2e050c6d64029970a00a477080d68053000c2e88ab306b22782012c6810b0e21bc0e0402187860374530401f8b06121c239401d8cae1cca009c2970bf1003e006800f1dd1)) (q (ReplayFast.packedGroup 4 0xd3a008c029127a153c3378999066a07ac1748ed706fe1d1c0a1814f084e0b4428e400f80520d641b1800f0026001c337800b00220cd40148697044a150c3448025133500463378029000622cc1c986970a86089401286890021001e0148007142a000c1b180548017003c0028029002e00341ac836300160042006c013001a003a00bc013001e001401485110a9e161c00b86970c02089416e86570cba00641748037039228342c085030b1e09cc013802a8033005c2a7860105ba161c34081c708420f241744017802600a400b83591436173450b40178036006400185870a9e19bc0148999134e005c4d1401b80520d8c2f18a1a8033161c2a7866f0052233c46c88db002f071c02583c903cd004e000800f003219bc11286890052006c4d18a3706ba004c2c388d9145e005c4a083970069006e2e88018802f1a5c2a182250cf6195c014872d0e3e0f841ce80170c1900660148a3c801f08ac014800e802f131401640138ab2161c340810b00261c6c0a188508027221c08540119336000c469400d800a00a4507800b86520d4a003c02913420d6450a4005800a002c003856b005222042b589e6800f001c005c0050ad60004005400786aa0d8401485e5134100160148007001a000c00285e507cd00160028029000e003e02b85d114a1) (ReplayFast.packedGroup 2 0xa00040148003000e23ac1a688d4800f001c014836306a22842003c001000b00140038ee100290016002834910c1001e0048007000900261a8802906ba2672003c349118500160028029147600a400980070cde002c007800d0a9e1a042c38037141a0044004887504ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29414 : (runProg 6 (evenMask 217) (s29414,get4 s29414 0) p29414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h36 h45 h46 h52 h54 h63 h64 h76 h80 h94 h100 h109 h114 h115 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4404 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z914 u114 114),(R (R Z5423 u45 45) u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1724 36),Z6188,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2813 126),Z7278,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z247,(R (R Z4971 u45 45) u109 109),Z247,Z247⟩,⟨Z1088,(R (R Z5563 u45 45) u109 109),Z1088,Z1088⟩,⟨Z1962,Z6500,Z1962,Z1962⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z430 65),(R Z5151 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5762 u45 45) u109 109) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,(R Z6784 u80 80),Z2166,Z2166⟩,Z3524⟩,⟨⟨(R Z675 u46 46),(R (R Z5290 u45 45) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1496 u94 94),Z5910,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2393 126),(R Z6937 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4610,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,Z5455,Z970,Z970⟩,⟨(R Z1813 u100 100),Z6264,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2874 u115 115) u117 117),(R Z7465 u80 80),(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5032 u45 45) u109 109) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R (R Z5609 u45 45) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),Z6612,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z490 u76 76),(R Z5185 u115 115),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1322,(R (R (R Z5790 u45 45) u109 109) u114 114),Z1322,Z1322⟩,⟨Z2216,Z6820,Z2216,Z2216⟩,Z3611⟩,⟨⟨(R u7 Z716 7),(R Z5321 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1557 63),Z5988,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2472,(R Z7068 u80 80),Z2472,Z2472⟩,Z3918⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4688 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u52 (R u28 Z988 28) 52),(R (R (R Z5484 u45 45) u109 109) u117 117),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z6336 u80 80),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R Z2928 u128 128),Z7605,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z5079,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R Z5638 u114 114) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6700,Z2030,Z2030⟩,Z3335⟩,⟨⟨(R u12 Z551 12),(R Z5217 u115 115),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1392 u92 92),(R (R (R Z5818 u45 45) u109 109) u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2241,Z6864,Z2241,Z2241⟩,Z3712⟩,⟨⟨Z774,Z5364,Z774,Z774⟩,⟨(R Z1603 u127 127),Z6056,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2585 u54 54),Z7149,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z4177⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4937,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1044,(R (R Z5513 u45 45) u109 109),Z1044,Z1044⟩,⟨(R (R Z1921 u109 109) u117 117),Z6424,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),Z7772,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5107 u45 45) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1215,(R (R (R Z5727 u45 45) u109 109) u115 115),Z1215,Z1215⟩,⟨(R Z2081 u100 100),Z6743,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3452⟩,⟨⟨Z620,(R Z5243 u117 117),Z620,Z620⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5840 u114 114),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6890,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3782⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5392 u45 45) u109 109) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z6124,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7229,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4437 u45 45) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,Z5428,Z938,Z938⟩,⟨Z1756,Z6208,Z1756,Z1756⟩,⟨Z2826,(R Z7299 u80 80),Z2826,Z2826⟩⟩,⟨⟨Z270,(R Z4987 u117 117),Z270,Z270⟩,⟨Z1105,(R (R Z5572 u114 114) u115 115),Z1105,Z1105⟩,⟨Z1971,Z6516,Z1971,Z1971⟩,(R u121 Z3047 121)⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5166 u45 45) u109 109) u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1265 121),Z5772,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2183,(R Z6789 u80 80),Z2183,Z2183⟩,Z3534⟩,⟨⟨Z683,(R Z5300 u114 114),Z683,Z683⟩,⟨(R u62 Z1504 62),Z5956,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2423 u45 45),Z6978,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4624 u45 45) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),Z5461,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1817 u115 115),Z6280,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2878,Z7508,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z5040,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5617 u45 45) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6628,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u12 Z503 12),Z5193,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5794 u45 45) u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2222,Z6848,Z2222,Z2222⟩,Z3620⟩,⟨⟨(R u7 Z723 7),Z5325,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1569 63),Z6008,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2485,(R Z7075 u80 80),Z2485,Z2485⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4704 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,Z5491,Z1002,Z1002⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6356,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u57 Z2945 57),Z7622,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5084 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z5643 u115 115) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2047 36),(R Z6716 u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3378⟩,⟨⟨(R u12 Z555 12),Z5225,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R (R (R Z5823 u45 45) u109 109) u114 114) u115 115),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2245,Z6869,Z2245,Z2245⟩,Z3719⟩,⟨⟨Z782,Z5373,Z782,Z782⟩,⟨(R u28 Z1607 28),Z6076,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2629,(R Z7189 u80 80),Z2629,Z2629⟩,(R (R Z4224 u45 45) u109 109)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4944 u45 45) u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1054,Z5518,Z1054,Z1054⟩,⟨Z1925,Z6440,Z1925,Z1925⟩,⟨(R u121 Z2964 121),Z7787,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,Z5118,Z387,Z387⟩,⟨Z1222,(R Z5740 u114 114),Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z6751,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3470⟩,⟨⟨Z628,Z5261,Z628,Z628⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2271,Z6895,Z2271,Z2271⟩,Z3806⟩,⟨⟨Z879,Z5400,Z879,Z879⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7258,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,(R Z4352 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4441,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5435 u45 45) u109 109),Z943,Z943⟩,⟨(R (R Z1762 u100 100) u114 114),Z6224,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2830 63),(R Z7453 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z292,(R (R Z5013 u45 45) u109 109),Z292,Z292⟩,⟨Z1114,(R (R Z5577 u115 115) u117 117),Z1114,Z1114⟩,⟨Z1975,Z6572,Z1975,Z1975⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨Z476,(R (R Z5170 u45 45) u109 109),Z476,Z476⟩,⟨(R u121 Z1274 121),(R Z5777 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6806,Z2189,Z2189⟩,Z3548⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5305 u115 115),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u62 Z1513 62),Z5962,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7037,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4632 u45 45) u109 109) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5469 u117 117),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u36 Z1822 36),(R Z6300 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2897 52),Z7553,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5052 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5626 u45 45) u109 109) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6644,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z540 u76 76),(R (R Z5200 u45 45) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1349 28),(R (R Z5803 u114 114) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2226,Z6852,Z2226,Z2226⟩,Z3663⟩,⟨⟨(R u71 Z746 71),Z5342,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,Z6028,Z1582,Z1582⟩,⟨(R (R Z2504 u80 80) u128 128),Z7088,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z4126⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4913 u45 45) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5497 u114 114),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6380,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u121 Z2950 121),Z7656,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z339 7),Z5091,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1203,(R Z5648 u117 117),Z1203,Z1203⟩,⟨Z2064,Z6731,Z2064,Z2064⟩,Z3386⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5231 u117 117),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R (R (R (R Z5828 u45 45) u109 109) u115 115) u117 117),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6878,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3759⟩,⟨⟨(R u1 Z823 1),(R Z5378 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u28 Z1623 28),Z6100,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u52 (R u36 Z2669 36) 52),(R Z7195 u80 80),(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4950,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5543 u45 45) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6460,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7799,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5123 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1226,(R Z5748 u117 117),Z1226,Z1226⟩,⟨(R u121 Z2125 121),Z6757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3500⟩,⟨⟨(R Z649 u109 109),Z5275,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1464,(R (R Z5858 u114 114) u117 117),Z1464,Z1464⟩,⟨(R (R Z2290 u76 76) u100 100),Z6900,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3829⟩,⟨⟨Z887,(R Z5405 u114 114),Z887,Z887⟩,⟨(R u65 Z1698 65),Z6152,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z7265,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u115 115),(R Z5439 u117 117),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u36 Z1770 36),Z6244,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2840 63),(R Z7458 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z296,(R (R Z5021 u45 45) u109 109),Z296,Z296⟩,⟨(R Z1123 u94 94),(R Z5582 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),Z6588,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z486,(R (R Z5179 u114 114) u117 117),Z486,Z486⟩,⟨(R u121 Z1280 121),(R Z5783 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6811,Z2207,Z2207⟩,Z3570⟩,⟨⟨(R u7 Z707 7),Z5314,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1519 62),(R Z5972 u80 80),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2454,Z7059,Z2454,Z2454⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4674 u114 114) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z983 52),Z5479,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z6320 u80 80),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2914,Z7571,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z327 71),(R Z5069 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R Z5630 u45 45) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6664,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3320⟩,⟨⟨Z545,Z5206,Z545,Z545⟩,⟨(R Z1388 u92 92),(R Z5809 u115 115),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2237,Z6858,Z2237,Z2237⟩,Z3677⟩,⟨⟨(R u12 Z765 12),(R Z5346 u114 114),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1591,Z6040,Z1591,Z1591⟩,⟨(R u57 Z2512 57),Z7138,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4923,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R Z5503 u117 117),Z1025,Z1025⟩,⟨(R Z1895 u45 45),Z6404,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u121 Z2955 121),Z7701,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5097 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1209,Z5715,Z1209,Z1209⟩,⟨Z2076,Z6739,Z2076,Z2076⟩,Z3427⟩,⟨⟨(R u12 Z564 12),(R (R Z5239 u45 45) u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R (R Z5833 u45 45) u109 109) u117 117),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2255 12),(R Z6886 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3775⟩,⟨⟨(R u65 Z847 65),(R Z5385 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z6110 u80 80),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z7199 u80 80),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4960 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1078,Z5557,Z1078,Z1078⟩,⟨Z1953,Z6476,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7812,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5140 u45 45) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1231,(R Z5756 u115 115),Z1231,Z1231⟩,⟨Z2160,Z6761,Z2160,Z2160⟩,Z3506⟩,⟨⟨Z653,(R (R (R Z5286 u45 45) u109 109) u114 114),Z653,Z653⟩,⟨(R Z1472 u61 61),(R Z5866 u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2386 126),Z6913,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3837⟩,⟨⟨Z904,(R Z5412 u117 117),Z904,Z904⟩,⟨(R u65 Z1704 65),(R Z6174 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7273,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4390 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4405 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z915 u114 114),(R Z5425 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1726 36),Z6192,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2818 126),Z7284,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R Z4975 u117 117),Z267,Z267⟩,⟨(R Z1098 u54 54),(R (R Z5564 u45 45) u109 109),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1963,Z6504,Z1963,Z1963⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z436,(R Z5152 u115 115),Z436,Z436⟩,⟨(R u57 Z1242 57),(R (R (R Z5763 u45 45) u109 109) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2175,(R Z6785 u80 80),Z2175,Z2175⟩,Z3527⟩,⟨⟨(R Z676 u46 46),(R Z5292 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1497 u94 94),Z5918,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2394 126),(R Z6938 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z972 28),(R (R Z5456 u45 45) u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6268,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7467 u80 80),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5033 u45 45) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5611 u114 114),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6614,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3207 126)⟩,⟨⟨Z491,(R Z5187 u117 117),Z491,Z491⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5791 u45 45) u109 109) u115 115),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2219,Z6821,Z2219,Z2219⟩,Z3613⟩,⟨⟨(R u7 Z719 7),(R Z5322 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1560 63),Z5996,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7071 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4696 u115 115) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R Z5485 u45 45) u109 109),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u36 Z1831 36),(R Z6340 u80 80),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7607,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5080 u45 45) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z5639 u114 114) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2038,Z6708,Z2038,Z2038⟩,Z3341⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5218 u117 117),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1393,(R (R (R Z5819 u45 45) u109 109) u117 117),Z1393,Z1393⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,Z3713⟩,⟨⟨(R u12 Z775 12),(R (R Z5365 u45 45) u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1604 u127 127),Z6060,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u52 Z2619 52),Z7151,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z4179⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4939,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1046,(R Z5515 u114 114),Z1046,Z1046⟩,⟨(R (R Z1922 u109 109) u117 117),Z6428,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z7775,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5110 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1217,(R (R (R Z5728 u45 45) u109 109) u117 117),Z1217,Z1217⟩,⟨(R Z2082 u100 100),Z6744,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3454⟩,⟨⟨(R Z621 u45 45),Z5244,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5841 u114 114),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u12 Z2261 12),Z6892,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3783⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5393 u45 45) u109 109) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z6128,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2679 52),Z7234,(R u52 Z2679 52),(R u52 Z2679 52)⟩,(R (R Z4340 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4438 u45 45) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z5429,Z940,Z940⟩,⟨(R (R Z1759 u100 100) u114 114),Z6212,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2827 63),(R Z7300 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z271,Z4989,Z271,Z271⟩,⟨Z1106,(R (R Z5573 u114 114) u117 117),Z1106,Z1106⟩,⟨Z1972,Z6520,Z1972,Z1972⟩,(R u121 Z3048 121)⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5167 u45 45) u109 109) u115 115),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1268 121),(R (R Z5774 u114 114) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2185,(R Z6790 u80 80),Z2185,Z2185⟩,Z3545⟩,⟨⟨Z685,(R Z5301 u114 114),Z685,Z685⟩,⟨(R u62 Z1507 62),Z5957,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2432,Z6988,Z2432,Z2432⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4628 u45 45) u109 109) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R (R Z5465 u45 45) u109 109),Z976,Z976⟩,⟨(R u36 Z1819 36),Z6284,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2884 52),Z7518,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5043 u114 114) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5621 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6632,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z3231 63)⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨Z1341,(R Z5798 u117 117),Z1341,Z1341⟩,⟨Z2223,Z6849,Z2223,Z2223⟩,Z3645⟩,⟨⟨(R u7 Z725 7),Z5330,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,Z6012,Z1574,Z1574⟩,⟨Z2491,(R Z7077 u80 80),Z2491,Z2491⟩,(R (R Z4092 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R (R Z5494 u114 114) u115 115),Z1008,Z1008⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6360,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u57 Z2947 57),Z7639,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z5086,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5644 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2048 36),Z6723,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3382⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5227 u45 45) u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 Z1398 28),(R (R (R (R Z5824 u45 45) u109 109) u114 114) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u12 Z2246 12),Z6870,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3754⟩,⟨⟨Z811,(R (R Z5374 u45 45) u109 109),Z811,Z811⟩,⟨(R u28 Z1611 28),Z6080,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2632,(R Z7190 u80 80),Z2632,Z2632⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4945,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1070,Z5519,Z1070,Z1070⟩,⟨Z1928,Z6448,Z1928,Z1928⟩,⟨Z2965,Z7788,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5119 u45 45) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,(R Z5741 u114 114),Z1223,Z1223⟩,⟨(R u121 Z2117 121),Z6752,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3488⟩,⟨⟨Z631,(R Z5263 u115 115),Z631,Z631⟩,⟨Z1447,(R (R Z5854 u114 114) u115 115),Z1447,Z1447⟩,⟨Z2274,Z6896,Z2274,Z2274⟩,Z3823⟩,⟨⟨Z882,Z5401,Z882,Z882⟩,⟨(R u65 Z1692 65),Z6142,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7260,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,(R Z4354 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4452 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z944,Z5436,Z944,Z944⟩,⟨(R Z1763 u114 114),Z6232,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 Z2836 63),(R Z7454 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z293,(R Z5015 u114 114),Z293,Z293⟩,⟨Z1115,(R Z5578 u115 115),Z1115,Z1115⟩,⟨Z1976,Z6576,Z1976,Z1976⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨Z483,(R Z5172 u114 114),Z483,Z483⟩,⟨(R u121 Z1276 121),(R (R Z5779 u115 115) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6807,Z2198,Z2198⟩,Z3550⟩,⟨⟨(R Z703 u94 94),(R Z5307 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1515 62),Z5964,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7038 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4633 u45 45) u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z980 52),Z5471,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u36 Z1823 36),(R Z6304 u80 80),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7554,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z5058,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5627 u45 45) u109 109) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6652,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z541 u76 76),Z5201,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1358,(R Z5804 u114 114),Z1358,Z1358⟩,⟨Z2230,Z6855,Z2230,Z2230⟩,Z3668⟩,⟨⟨(R u71 Z748 71),Z5343,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,Z6030,Z1584,Z1584⟩,⟨(R (R Z2505 u80 80) u128 128),Z7114,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z4130⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4917 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5499 u115 115) u117 117),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1871,Z6384,Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z7659,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),Z5093,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,Z5650,Z1205,Z1205⟩,⟨Z2070,Z6732,Z2070,Z2070⟩,Z3388⟩,⟨⟨(R u12 Z561 12),Z5232,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u28 Z1403 28),(R (R (R Z5829 u45 45) u109 109) u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u12 Z2252 12),Z6880,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3760⟩,⟨⟨(R u65 Z840 65),Z5380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1630 u64 64),Z6102,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u52 Z2670 52),(R Z7196 u80 80),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4952,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5545 u114 114),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6464,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7808,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z5124,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1227,Z5750,Z1227,Z1227⟩,⟨Z2151,Z6758,Z2151,Z2151⟩,Z3501⟩,⟨⟨(R Z650 u109 109),(R (R Z5277 u45 45) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1469 u61 61),(R Z5860 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6909,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3830⟩,⟨⟨Z892,(R Z5406 u114 114),Z892,Z892⟩,⟨(R u65 Z1700 65),Z6158,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z7266,Z2735,Z2735⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4590 u45 45) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u115 115),Z5440,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u36 Z1773 36),Z6248,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2848,(R Z7461 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z297,(R (R Z5029 u45 45) u109 109),Z297,Z297⟩,⟨(R Z1124 u94 94),Z5584,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z6592,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R Z487 u76 76),(R Z5180 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1288,(R Z5784 u117 117),Z1288,Z1288⟩,⟨Z2210,Z6812,Z2210,Z2210⟩,Z3589⟩,⟨⟨(R u7 Z710 7),Z5318,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1520 62),Z5976,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2459,Z7060,Z2459,Z2459⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4678 u114 114) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z984 28),(R (R Z5481 u45 45) u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1827 36),(R Z6324 u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2920,Z7577,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z328 71),Z5073,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5632 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6672,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3322⟩,⟨⟨(R u12 Z547 12),Z5208,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1389 u92 92),(R Z5812 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2238,Z6859,Z2238,Z2238⟩,Z3707⟩,⟨⟨(R u12 Z769 12),(R Z5347 u115 115),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1600,(R Z6044 u80 80),Z1600,Z1600⟩,⟨(R u57 Z2518 57),Z7145,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4171 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R Z5504 u117 117),Z1027,Z1027⟩,⟨(R Z1897 u45 45),Z6408,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2956 121),Z7769,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z5099,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R (R Z5717 u45 45) u109 109),Z1210,Z1210⟩,⟨(R Z2077 u100 100),Z6740,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3441⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5240,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1407 28),(R (R Z5835 u45 45) u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2256 36),Z6887,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3776⟩,⟨⟨(R u65 Z849 65),Z5387,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6112 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u52 Z2675 52),(R Z7201 u80 80),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4962 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5559 u45 45) u109 109),Z1079,Z1079⟩,⟨Z1954,Z6480,Z1954,Z1954⟩,⟨Z3018,Z7822,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z5142 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,(R Z5757 u117 117),Z1232,Z1232⟩,⟨(R Z2161 u46 46),Z6763,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3517⟩,⟨⟨Z654,(R (R (R Z5287 u45 45) u109 109) u115 115),Z654,Z654⟩,⟨Z1484,(R Z5869 u117 117),Z1484,Z1484⟩,⟨(R u126 Z2388 126),Z6923,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3840⟩,⟨⟨Z907,(R Z5413 u117 117),Z907,Z907⟩,⟨Z1706,(R Z6176 u80 80),Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z7274,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4392 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4407 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z916 u114 114),(R Z5426 u115 115),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1729,Z6200,Z1729,Z1729⟩,⟨(R (R Z2821 u114 114) u117 117),Z7287,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨Z268,Z4981,Z268,Z268⟩,⟨(R Z1102 u54 54),(R Z5566 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1966,Z6508,Z1966,Z1966⟩,(R u57 Z3032 57)⟩,⟨⟨Z440,(R (R Z5157 u45 45) u109 109),Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R (R Z5764 u45 45) u109 109) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,(R Z6786 u80 80),Z2177,Z2177⟩,Z3528⟩,⟨⟨(R Z677 u46 46),(R (R Z5298 u114 114) u115 115),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1498 u94 94),Z5926,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2401,(R Z6939 u80 80),Z2401,Z2401⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R Z5458 u114 114),Z973,Z973⟩,⟨(R (R Z1815 u100 100) u115 115),Z6272,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z7473 u80 80),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5034 u45 45) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5613 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6616,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R Z492 u76 76),(R Z5188 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5792 u45 45) u109 109) u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2220,Z6822,Z2220,Z2220⟩,Z3615⟩,⟨⟨(R u7 Z720 7),(R Z5323 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1566 63),Z6000,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7073 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4698 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,(R (R Z5486 u45 45) u109 109),Z997,Z997⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z6348 u80 80),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7612,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5082 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z5640 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2041 36),Z6713,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3372⟩,⟨⟨(R u12 Z553 12),Z5219,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u28 Z1395 28),(R (R Z5820 u45 45) u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2243,Z6866,Z2243,Z2243⟩,Z3716⟩,⟨⟨(R u12 Z776 12),(R Z5367 u114 114),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1605 u127 127),Z6068,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u52 Z2620 52),Z7153,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z4182⟩⟩,⟨⟨⟨Z179,Z4942,Z179,Z179⟩,⟨Z1049,(R Z5516 u115 115),Z1049,Z1049⟩,⟨(R (R Z1923 u109 109) u117 117),Z6432,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z7777,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5111 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1219,(R (R Z5730 u45 45) u109 109),Z1219,Z1219⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,Z3458⟩,⟨⟨(R Z623 u45 45),Z5245,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u28 Z1412 28),(R Z5844 u115 115),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6893,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3801⟩,⟨⟨Z864,(R (R Z5394 u45 45) u109 109),Z864,Z864⟩,⟨(R u1 Z1677 1),Z6134,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7244,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,(R Z4346 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4439 u45 45) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z5433,Z941,Z941⟩,⟨(R Z1760 u100 100),Z6216,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2828,Z7362,Z2828,Z2828⟩⟩,⟨⟨Z288,Z5005,Z288,Z288⟩,⟨Z1108,(R Z5574 u114 114),Z1108,Z1108⟩,⟨Z1973,Z6524,Z1973,Z1973⟩,(R u121 Z3060 121)⟩,⟨⟨Z459,(R (R (R Z5168 u45 45) u109 109) u117 117),Z459,Z459⟩,⟨(R u121 Z1270 121),(R (R Z5775 u114 114) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,(R Z6792 u80 80),Z2186,Z2186⟩,Z3546⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5303 u115 115) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u62 Z1509 62),Z5958,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2434,Z7001,Z2434,Z2434⟩,Z3877⟩⟩,⟨⟨⟨Z35,(R (R (R Z4630 u45 45) u109 109) u115 115),Z35,Z35⟩,⟨(R u52 Z977 52),(R Z5467 u114 114),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u36 Z1820 36),Z6292,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2885 52),Z7539,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5045 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5623,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6636,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z535,Z5198,Z535,Z535⟩,⟨(R u28 Z1346 28),Z5800,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2224,Z6850,Z2224,Z2224⟩,Z3649⟩,⟨⟨(R u71 Z742 71),(R (R Z5332 u45 45) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,Z6016,Z1580,Z1580⟩,⟨(R Z2501 u128 128),(R Z7079 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z5495 u114 114) u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z1836 36),Z6368,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7652,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z5088,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5645 u115 115),Z1182,Z1182⟩,⟨Z2058,Z6725,Z2058,Z2058⟩,Z3384⟩,⟨⟨(R u12 Z557 12),(R Z5229 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R (R (R Z5825 u45 45) u109 109) u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u36 Z2247 36),Z6874,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z5376 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1612 28),Z6084,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u52 Z2667 52),(R Z7193 u80 80),(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4946 u114 114),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1072 u117 117),(R (R Z5534 u45 45) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1931,Z6452,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7791,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5121 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R Z5744 u115 115),Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z6755,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3489⟩,⟨⟨Z646,Z5266,Z646,Z646⟩,⟨Z1455,(R (R Z5855 u114 114) u115 115),Z1455,Z1455⟩,⟨Z2280,Z6897,Z2280,Z2280⟩,Z3825⟩,⟨⟨Z884,(R (R Z5403 u114 114) u115 115),Z884,Z884⟩,⟨(R u65 Z1694 65),Z6144,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2684 52),Z7261,(R u52 Z2684 52),(R u52 Z2684 52)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4457,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,(R Z5437 u114 114),Z948,Z948⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6236 u80 80),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2837,(R Z7456 u80 80),Z2837,Z2837⟩⟩,⟨⟨Z294,(R Z5017 u117 117),Z294,Z294⟩,⟨Z1118,(R Z5579 u115 115),Z1118,Z1118⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z484,(R Z5173 u115 115),Z484,Z484⟩,⟨(R u121 Z1277 121),(R Z5780 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,Z6809,Z2200,Z2200⟩,Z3563⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5308 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u62 Z1516 62),Z5968,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2452 u127 127),Z7044,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4636 u45 45) u109 109) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z981 28),(R (R Z5473 u45 45) u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z6308 u80 80),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2907,Z7563,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5065 u45 45) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5628 u45 45) u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6656,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318⟩,⟨⟨(R Z543 u76 76),(R Z5202 u114 114),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1381,(R Z5805 u114 114),Z1381,Z1381⟩,⟨Z2233,Z6856,Z2233,Z2233⟩,Z3670⟩,⟨⟨(R u71 Z749 71),(R (R Z5344 u45 45) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,Z6032,Z1585,Z1585⟩,⟨(R (R Z2506 u80 80) u128 128),Z7124,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z4146⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5500 u115 115),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1893 u45 45),Z6392,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2953 121),Z7672,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5094 u45 45) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,(R (R Z5709 u45 45) u109 109),Z1206,Z1206⟩,⟨Z2071,(R Z6733 u80 80),Z2071,Z2071⟩,Z3390⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5233,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R (R Z5830 u45 45) u109 109) u115 115),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u36 Z2253 36),Z6884,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3762⟩,⟨⟨(R u65 Z843 65),(R (R Z5382 u45 45) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6104,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u52 Z2671 52),(R Z7197 u80 80),(R u52 Z2671 52),(R u52 Z2671 52)⟩,(R Z4296 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4953,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5549,Z1076,Z1076⟩,⟨Z1951,Z6468,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7809,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5125,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R (R Z5753 u45 45) u109 109),Z1228,Z1228⟩,⟨(R Z2157 u46 46),Z6759,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3503⟩,⟨⟨(R Z651 u109 109),Z5283,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1470 u61 61),(R (R Z5863 u115 115) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6911,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3833⟩,⟨⟨Z895,(R (R Z5408 u115 115) u117 117),Z895,Z895⟩,⟨(R u65 Z1701 65),Z6168,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,Z7267,Z2738,Z2738⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4598 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u115 115),Z5441,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1791,Z6252,Z1791,Z1791⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),(R Z7463 u80 80),(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z298,(R (R (R Z5030 u45 45) u109 109) u114 114),Z298,Z298⟩,⟨(R Z1126 u94 94),(R (R Z5600 u45 45) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z6600,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z488 u76 76),(R Z5181 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1302 28),Z5786,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2212,Z6813,Z2212,Z2212⟩,Z3609⟩,⟨⟨(R u7 Z713 7),(R (R Z5319 u45 45) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z5980,Z1553,Z1553⟩,⟨Z2461,Z7061,Z2461,Z2461⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4682 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 (R u28 Z985 28) 52),(R (R (R Z5482 u45 45) u109 109) u114 114),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z6328 u80 80),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7598,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z5075,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5634 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6680,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3326⟩,⟨⟨(R u12 Z548 12),Z5209,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1390 u92 92),Z5814,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2239,Z6862,Z2239,Z2239⟩,Z3708⟩,⟨⟨(R u12 Z770 12),(R Z5348 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1601 u127 127),Z6048,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z7147,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,(R Z4174 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z4929 u45 45) u109 109),Z141,Z141⟩,⟨Z1032,Z5511,Z1032,Z1032⟩,⟨Z1898,Z6416,Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z7770,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z5100,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R (R Z5725 u45 45) u109 109),Z1212,Z1212⟩,⟨(R Z2078 u100 100),Z6741,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3443⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5241 u114 114),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5838 u114 114) u115 115),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6888,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3778⟩,⟨⟨(R u65 Z851 65),(R (R Z5390 u45 45) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6118,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z7220,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,Z4320⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4964,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1081,(R (R (R Z5561 u45 45) u109 109) u115 115),Z1081,Z1081⟩,⟨Z1959,Z6484,Z1959,Z1959⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7823,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z5146,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1233,Z5759,Z1233,Z1233⟩,⟨(R Z2162 u46 46),(R Z6764 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3519⟩,⟨⟨Z657,(R (R (R Z5288 u45 45) u109 109) u117 117),Z657,Z657⟩,⟨Z1487,Z5886,Z1487,Z1487⟩,⟨(R u126 Z2390 126),Z6924,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3854⟩,⟨⟨(R Z912 u114 114),Z5418,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1712,Z6180,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),Z7275,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4408 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R Z5427 u117 117),Z926,Z926⟩,⟨Z1743,Z6204,Z1743,Z1743⟩,⟨Z2825,(R Z7298 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z269,(R (R Z4983 u45 45) u109 109),Z269,Z269⟩,⟨Z1103,Z5570,Z1103,Z1103⟩,⟨Z1969,Z6512,Z1969,Z1969⟩,(R u57 Z3034 57)⟩,⟨⟨(R u12 Z452 12),(R (R Z5165 u45 45) u109 109),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1253 57),(R (R Z5766 u45 45) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,(R Z6788 u80 80),Z2180,Z2180⟩,Z3531⟩,⟨⟨(R Z678 u46 46),(R (R Z5299 u114 114) u117 117),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1499,Z5950,Z1499,Z1499⟩,⟨(R u63 Z2407 63),Z6955,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4622 u45 45) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z974 52),(R Z5460 u117 117),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6276,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z7483 u80 80),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5038 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5615,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6620,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z3228 63)⟩,⟨⟨Z493,Z5190,Z493,Z493⟩,⟨(R Z1339 u94 94),(R (R Z5793 u45 45) u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2221,Z6825,Z2221,Z2221⟩,Z3619⟩,⟨⟨(R u7 Z722 7),Z5324,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1568 63),Z6004,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7074 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4702 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R Z5488 u114 114),Z999,Z999⟩,⟨(R u36 Z1833 36),Z6352,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z2939 57),Z7613,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z5083 u115 115),Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z5641 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2042 36),Z6715,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3373⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5222,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1396 28),(R (R Z5821 u45 45) u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2244 36),Z6868,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3718⟩,⟨⟨(R u12 Z777 12),(R Z5368 u115 115),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1606,Z6072,Z1606,Z1606⟩,⟨(R u52 Z2623 52),Z7164,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z4201⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4943,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1051,(R Z5517 u117 117),Z1051,Z1051⟩,⟨Z1924,Z6436,Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z7781,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z5117,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,(R (R Z5738 u114 114) u115 115),Z1221,Z1221⟩,⟨(R u57 Z2086 57),(R Z6749 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3469⟩,⟨⟨(R Z625 u45 45),(R (R Z5260 u45 45) u109 109),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5848 u117 117),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2269,Z6894,Z2269,Z2269⟩,Z3803⟩,⟨⟨Z875,(R (R Z5395 u45 45) u109 109),Z875,Z875⟩,⟨(R u1 Z1678 1),Z6136,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2681 52),Z7257,(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4440 u45 45) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,Z5434,Z942,Z942⟩,⟨(R (R Z1761 u100 100) u114 114),Z6220,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2829,(R Z7440 u80 80),Z2829,Z2829⟩⟩,⟨⟨Z289,(R Z5008 u117 117),Z289,Z289⟩,⟨Z1109,(R Z5575 u114 114),Z1109,Z1109⟩,⟨Z1974,Z6532,Z1974,Z1974⟩,Z3071⟩,⟨⟨Z472,(R (R Z5169 u45 45) u109 109),Z472,Z472⟩,⟨(R u121 Z1271 121),(R Z5776 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z6793,Z2187,Z2187⟩,Z3547⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5304 u115 115),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u62 Z1510 62),Z5960,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7003,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4631 u45 45) u109 109) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),(R Z5468 u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z6296 u80 80),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2888,Z7541,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5047 u115 115) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R Z5625 u45 45) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z6640,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z538,Z5199,Z538,Z538⟩,⟨(R u28 Z1347 28),(R (R Z5802 u114 114) u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2225,Z6851,Z2225,Z2225⟩,Z3651⟩,⟨⟨(R u71 Z745 71),(R Z5336 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z6020,Z1581,Z1581⟩,⟨(R (R Z2503 u80 80) u128 128),Z7087,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5496 u114 114),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6376,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u121 Z2949 121),Z7653,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),Z5089,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,(R Z5647 u117 117),Z1197,Z1197⟩,⟨Z2059,Z6726,Z2059,Z2059⟩,Z3385⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5230 u115 115),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1401 28),(R (R (R Z5826 u45 45) u109 109) u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u12 Z2249 12),Z6875,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3758⟩,⟨⟨(R u1 Z817 1),(R Z5377 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1614,Z6092,Z1614,Z1614⟩,⟨(R u52 Z2668 52),(R Z7194 u80 80),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4262⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4948 u117 117),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1073 u117 117),Z5535,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1937,Z6457,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7798,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5122 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1225,(R Z5745 u115 115),Z1225,Z1225⟩,⟨(R u121 Z2123 121),Z6756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3498⟩,⟨⟨(R Z647 u109 109),(R Z5271 u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1461,(R (R Z5857 u114 114) u117 117),Z1461,Z1461⟩,⟨(R Z2289 u100 100),Z6898,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3827⟩,⟨⟨Z885,(R (R Z5404 u114 114) u117 117),Z885,Z885⟩,⟨(R u65 Z1695 65),Z6148,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7262,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4524 u45 45) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R Z5438 u115 115),Z964,Z964⟩,⟨Z1765,Z6240,Z1765,Z1765⟩,⟨(R u63 Z2839 63),(R Z7457 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z295,Z5019,Z295,Z295⟩,⟨Z1121,(R Z5581 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z6584,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,⟨⟨Z485,(R (R Z5178 u114 114) u115 115),Z485,Z485⟩,⟨(R u121 Z1279 121),(R Z5781 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2206,Z6810,Z2206,Z2206⟩,Z3566⟩,⟨⟨Z705,Z5310,Z705,Z705⟩,⟨(R u62 Z1518 62),(R Z5970 u80 80),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7050,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4642 u45 45) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z5476 u115 115),Z982,Z982⟩,⟨(R u36 Z1825 36),(R Z6316 u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2908,Z7569,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z326 71),(R Z5068 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R Z5629 u45 45) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6660,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3319⟩,⟨⟨(R Z544 u76 76),(R Z5203 u115 115),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1384,(R (R Z5807 u115 115) u117 117),Z1384,Z1384⟩,⟨Z2236,Z6857,Z2236,Z2236⟩,Z3675⟩,⟨⟨(R u71 Z751 71),Z5345,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z6036,Z1590,Z1590⟩,⟨(R u57 Z2509 57),Z7137,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4160 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5501 u115 115),Z1023,Z1023⟩,⟨Z1894,Z6400,Z1894,Z1894⟩,⟨(R u121 Z2954 121),Z7697,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5096 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1207,Z5714,Z1207,Z1207⟩,⟨Z2072,Z6736,Z2072,Z2072⟩,Z3425⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5237,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1405 28),(R (R (R Z5832 u45 45) u109 109) u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2254,Z6885,Z2254,Z2254⟩,Z3763⟩,⟨⟨(R u65 Z845 65),Z5383,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6108,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u52 (R u36 Z2672 36) 52),(R Z7198 u80 80),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z4304⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4958 u45 45) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z5551 u45 45) u109 109),Z1077,Z1077⟩,⟨Z1952,Z6472,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7811,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5138,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1229,Z5754,Z1229,Z1229⟩,⟨(R Z2159 u46 46),Z6760,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3505⟩,⟨⟨Z652,(R (R Z5285 u45 45) u109 109),Z652,Z652⟩,⟨(R Z1471 u61 61),(R (R Z5864 u115 115) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6912,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3835⟩,⟨⟨Z901,(R Z5410 u115 115),Z901,Z901⟩,⟨(R u65 Z1703 65),Z6172,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7271,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4389 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4602 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u115 115),Z5454,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1802,Z6260,Z1802,Z1802⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),(R Z7464 u80 80),(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5031 u45 45) u109 109) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),(R Z5604 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z6604,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z489 u76 76),(R Z5184 u115 115),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1313,(R (R Z5789 u45 45) u109 109),Z1313,Z1313⟩,⟨Z2213,Z6817,Z2213,Z2213⟩,Z3610⟩,⟨⟨(R u7 Z714 7),Z5320,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1554,Z5984,Z1554,Z1554⟩,⟨Z2463,Z7063,Z2463,Z2463⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4686 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z987 28),(R (R (R Z5483 u45 45) u109 109) u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1829 36),(R Z6332 u80 80),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7601,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z5078,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5636,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,Z6688,Z2024,Z2024⟩,Z3331⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5214 u45 45) u109 109),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R Z1391 u92 92),(R (R (R Z5817 u45 45) u109 109) u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2240,Z6863,Z2240,Z2240⟩,Z3710⟩,⟨⟨(R u12 Z771 12),Z5350,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1602 u127 127),Z6052,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u52 Z2576 52),Z7148,(R u52 Z2576 52),(R u52 Z2576 52)⟩,(R Z4176 u117 117)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4933 u117 117),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1038,Z5512,Z1038,Z1038⟩,⟨(R Z1919 u109 109),Z6420,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2959 121),Z7771,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z5102,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1213,(R (R (R Z5726 u45 45) u109 109) u114 114),Z1213,Z1213⟩,⟨(R Z2079 u100 100),Z6742,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3446⟩,⟨⟨Z599,(R Z5242 u115 115),Z599,Z599⟩,⟨(R u28 Z1409 28),(R (R Z5839 u114 114) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u12 Z2258 12),Z6889,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3780⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5391 u45 45) u109 109) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,Z6120,Z1659,Z1659⟩,⟨(R u52 Z2677 52),Z7223,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4966,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R (R Z5562 u45 45) u109 109) u117 117),Z1082,Z1082⟩,⟨Z1960,Z6492,Z1960,Z1960⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z428 65),(R (R Z5149 u45 45) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5761 u45 45) u109 109),Z1235,Z1235⟩,⟨Z2164,(R Z6780 u80 80),Z2164,Z2164⟩,Z3521⟩,⟨⟨Z663,(R (R Z5289 u45 45) u109 109),Z663,Z663⟩,⟨(R Z1495 u94 94),Z5890,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2391 126),Z6925,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3861⟩,⟨⟨(R Z913 u114 114),Z5422,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1723 36),Z6184,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2812 126),Z7277,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4400 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29414 ok29414)
